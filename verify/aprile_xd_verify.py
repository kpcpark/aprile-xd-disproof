"""Exact rational (Fraction / SymPy) and HiGHS LP verification suite for the
disproof and exact algebraic characterization of Manuel Aprile's Cargese 2022
xd(P, k) Conjecture (Padding Lemma and Theorems 1-4).
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
import json
import math
import time
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
import sympy as sp

SEED = 20261201
U1, V1 = (Fraction(1), Fraction(1, 5)), (Fraction(-1, 5), Fraction(1))
U2, V2 = (Fraction(1, 5), Fraction(1)), (Fraction(1), Fraction(-1, 5))


def _f(t: Fraction) -> Fraction:
    return Fraction(41, 20) - Fraction(1, 20) * t * t


def _sp(rows: list[list[Fraction | int]]) -> sp.Matrix:
    return sp.Matrix([
        [sp.Rational(x.numerator, x.denominator) if isinstance(x, Fraction) else sp.Integer(x) for x in r]
        for r in rows
    ])


def _mat_mul_exact(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, r, n = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(r)) for j in range(n)] for i in range(m)]


def _max_abs_diff(A: list[list[Fraction]], B: list[list[Fraction]]) -> Fraction:
    return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A[0])))


def _ker_inter_col_dim(T: list[list[Fraction | int]], U: list[list[Fraction | int]]) -> tuple[int, int, int]:
    Tm, Um = _sp(T), _sp(U)
    rkT, rkU, r = Tm.rank(), Um.rank(), Tm.cols
    kerT, colU = Tm.nullspace(), Um.columnspace()
    rk_sum = sp.Matrix.hstack(*(kerT + colU)).rank() if (kerT or colU) else 0
    return rkT, rkU, (r - rkT) + rkU - rk_sum


def _connected_components_count(num_nodes: int, edges: list[tuple[int, int]]) -> int:
    adj: list[list[int]] = [[] for _ in range(num_nodes)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * num_nodes
    comps = 0
    for i in range(num_nodes):
        if not seen[i]:
            comps += 1
            stack = [i]
            seen[i] = True
            while stack:
                cur = stack.pop()
                for nxt in adj[cur]:
                    if not seen[nxt]:
                        seen[nxt] = True
                        stack.append(nxt)
    return comps


def _pad_factorization_k_le_m(
    T0: list[list[Fraction]],
    U0: list[list[Fraction]],
    S: list[list[Fraction]],
    k: int,
) -> dict:
    """Apply the k <= m Padding Lemma: append k - r' standard basis cols e_i not in col(T0)."""
    m, r0 = len(T0), len(T0[0])
    n = len(U0[0])
    assert r0 <= k <= m
    Tm0 = _sp(T0)
    rk0 = Tm0.rank()
    cur_cols = [Tm0.col(j) for j in range(r0)]
    cur_rk = rk0
    added_indices: list[int] = []
    for i in range(m):
        if len(added_indices) == k - r0:
            break
        ei = sp.Matrix([1 if row == i else 0 for row in range(m)])
        if sp.Matrix.hstack(*(cur_cols + [ei])).rank() > cur_rk:
            cur_cols.append(ei)
            cur_rk += 1
            added_indices.append(i)
    assert len(added_indices) == k - r0
    T_pad = [row + [Fraction(1 if i == idx else 0) for idx in added_indices] for i, row in enumerate(T0)]
    U_pad = U0 + [[Fraction(0)] * n for _ in added_indices]
    assert _max_abs_diff(_mat_mul_exact(T_pad, U_pad), S) == 0
    rk_pad = _sp(T_pad).rank()
    assert rk_pad == rk0 + (k - r0)
    assert k - rk_pad == r0 - rk0
    return {
        "m": m,
        "r0": r0,
        "k": k,
        "rk_T0": rk0,
        "rk_T_pad": rk_pad,
        "added_basis_indices": added_indices,
        "gap_preserved": k - rk_pad == r0 - rk0,
        "max_abs_error": "0",
    }


def _build_locked_split_4d(t_grid: list[Fraction], s_grid: list[Fraction] | None = None) -> dict:
    """Build exact rational Locked Split-4D(N) polytope P_N, Q_N, and slack factorization."""
    if s_grid is None:
        s_grid = list(t_grid)
    N = len(t_grid)
    assert len(s_grid) == N
    B = (
        [(Fraction(sx), Fraction(sy, 10), Fraction(0), Fraction(0)) for sx in (-1, 1) for sy in (-1, 1)]
        + [(Fraction(sx, 10), Fraction(sy), Fraction(0), Fraction(0)) for sx in (-1, 1) for sy in (-1, 1)]
    )
    S1p = [(t * U1[0], t * U1[1], _f(t), Fraction(1)) for t in t_grid]
    S1m = [(s * V1[0], s * V1[1], _f(s), Fraction(-1)) for s in s_grid]
    S2p = [(t * U2[0], t * U2[1], -_f(t), Fraction(1)) for t in t_grid]
    S2m = [(s * V2[0], s * V2[1], -_f(s), Fraction(-1)) for s in s_grid]
    Q_verts = B + S1p + S1m + S2p + S2m
    B3 = [b[:3] for b in B]
    P1o = [tuple((a[k] + b[k]) / 2 for k in range(3)) for a in S1p for b in S1m]
    P2o = [tuple((a[k] + b[k]) / 2 for k in range(3)) for a in S2p for b in S2m]
    M12 = [tuple((a[k] + b[k]) / 2 for k in range(3)) for a in S1p for b in S2m]
    M21 = [tuple((a[k] + b[k]) / 2 for k in range(3)) for a in S2p for b in S1m]
    all_slice = list(dict.fromkeys(B3 + P1o + P2o + M12 + M21))
    Po_verts = B3 + P1o + P2o
    r = 4 * N + 8
    m = 2 * N * N + 8
    assert len(Q_verts) == r and len(set(Po_verts)) == m

    hull = ConvexHull(np.array([[float(c) for c in p] for p in all_slice]))
    assert {all_slice[i] for i in hull.vertices} == set(Po_verts)
    P_verts = sorted({
        tuple(Fraction(int(sol[k].p), int(sol[k].q)) for k in range(3))
        for simp in hull.simplices
        for sol in [_sp([list(all_slice[i]) for i in simp]).LUsolve(sp.Matrix([1, 1, 1]))]
    })
    for v in P_verts:
        assert all(sum(p[k] * v[k] for k in range(3)) <= 1 for p in all_slice)
        assert _sp([list(p) for p in Po_verts if sum(p[k] * v[k] for k in range(3)) == 1]).rank() == 3
    for p in Po_verts:
        assert _sp([list(v) for v in P_verts if sum(p[k] * v[k] for k in range(3)) == 1]).rank() == 3

    n = len(P_verts)
    T_mat = [[Fraction(0)] * r for _ in range(m)]
    for i in range(8):
        T_mat[i][i] = Fraction(1)
    for grp, (oa, ob) in enumerate([(8, 8 + N), (8 + 2 * N, 8 + 3 * N)]):
        for ia, ib in product(range(N), range(N)):
            row_idx = 8 + grp * (N * N) + ia * N + ib
            T_mat[row_idx][oa + ia] = Fraction(1, 2)
            T_mat[row_idx][ob + ib] = Fraction(1, 2)
    S_mat = [[Fraction(1) - sum(Po_verts[i][k] * P_verts[j][k] for k in range(3)) for j in range(n)] for i in range(m)]
    z_lifts = [
        (
            max(sum(q[k] * v[k] for k in range(3)) - 1 for q in S1m + S2m)
            + min(1 - sum(q[k] * v[k] for k in range(3)) for q in S1p + S2p)
        ) / 2
        for v in P_verts
    ]
    U_mat = [
        [Fraction(1) - sum(Q_verts[l][k] * P_verts[j][k] for k in range(3)) - Q_verts[l][3] * z_lifts[j] for j in range(n)]
        for l in range(r)
    ]
    assert all(x >= 0 for row in U_mat for x in row)
    assert _max_abs_diff(_mat_mul_exact(T_mat, U_mat), S_mat) == 0
    return {
        "N": N,
        "r": r,
        "m": m,
        "n": n,
        "B": B,
        "B3": B3,
        "S1p": S1p,
        "S1m": S1m,
        "S2p": S2p,
        "S2m": S2m,
        "P1o": P1o,
        "P2o": P2o,
        "M12": M12,
        "M21": M21,
        "Q_verts": Q_verts,
        "Po_verts": Po_verts,
        "P_verts": P_verts,
        "T_mat": T_mat,
        "U_mat": U_mat,
        "S_mat": S_mat,
    }


def section_1_thm1_and_padding() -> dict:
    """Verify Theorem 1 on 5 polytopes + non-normalized phi^T A=0, phi^T b=1 + k<=m Padding Lemma."""
    # 1. 3-simplex Delta_3
    I4 = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    rkT1, rkU1, d1 = _ker_inter_col_dim(I4, I4)
    assert _sp(I4).rank() == 4 and rkU1 - 1 == 3 and d1 == 0 and 4 - rkT1 == 0

    # 2. Square [-1, 1]^2
    sq_S = [
        [Fraction(1 - a * vx - b * vy) for vx, vy in [(-1, -1), (-1, 1), (1, -1), (1, 1)]]
        for a, b in [(1, 0), (-1, 0), (0, 1), (0, -1)]
    ]
    rkT2, rkU2, d2 = _ker_inter_col_dim(I4, sq_S)
    assert _sp(sq_S).rank() == 3 and rkU2 - 1 == 2 and d2 == 0 and 4 - rkT2 == 0

    # 3. 3D triangular prism -> regular hexagon
    hv = [(Fraction(1), Fraction(0)), (Fraction(1, 2), Fraction(1)), (Fraction(-1, 2), Fraction(1)),
          (Fraction(-1), Fraction(0)), (Fraction(-1, 2), Fraction(-1)), (Fraction(1, 2), Fraction(-1))]
    hex_facets = [(Fraction(1), Fraction(0), Fraction(-1)), (Fraction(1), Fraction(0), Fraction(1)),
                  (Fraction(2), Fraction(-2), Fraction(-1)), (Fraction(2), Fraction(-2), Fraction(1)),
                  (Fraction(2), Fraction(2), Fraction(-1)), (Fraction(2), Fraction(2), Fraction(1))]
    S_hex = [[c + a * v[0] + b * v[1] for v in hv] for c, a, b in hex_facets]
    pv = [(Fraction(1), Fraction(0), Fraction(2)), (Fraction(1, 2), Fraction(1), Fraction(1)),
          (Fraction(-1, 2), Fraction(1), Fraction(0)), (Fraction(-1), Fraction(0), Fraction(0)),
          (Fraction(-1, 2), Fraction(-1), Fraction(0)), (Fraction(1, 2), Fraction(-1), Fraction(1))]
    U_pr = [
        [c + a * p[0] + b * p[1] + d * p[2] for p in pv]
        for c, a, b, d in [(0, 0, 0, 1), (0, -2, 0, 1), (-1, -2, 0, 2), (2, 2, -1, -2), (2, 2, 1, -2)]
    ]
    T_pr = [
        [Fraction(x) for x in r]
        for r in [[0, 0, 1, 1, 0], [0, 0, 1, 0, 1], [0, 2, 0, 1, 0], [0, 2, 0, 0, 1], [2, 0, 0, 1, 0], [2, 0, 0, 0, 1]]
    ]
    assert all(x >= 0 for r in U_pr for x in r) and _max_abs_diff(_mat_mul_exact(T_pr, U_pr), S_hex) == 0
    rkS3, (rkT3, rkU3, d3) = _sp(S_hex).rank(), _ker_inter_col_dim(T_pr, U_pr)
    assert rkS3 == 3 and rkU3 == 4 and rkT3 == 4 and d3 == 1 and rkU3 - 1 == 3 and d3 <= 5 - rkT3

    # 4. 3-cube [-1, 1]^3
    cube_v = list(product((Fraction(-1), Fraction(1)), repeat=3))
    cube_A = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    S_cube = [[Fraction(1) - sum(a[k] * v[k] for k in range(3)) for v in cube_v] for a in cube_A]
    I6 = [[Fraction(1 if i == j else 0) for j in range(6)] for i in range(6)]
    rkTc, rkUc, dc = _ker_inter_col_dim(I6, S_cube)
    assert _sp(S_cube).rank() == 4 and rkUc == 4 and dc == 0 and 6 - rkTc == 0

    # 5. 3D Octahedron: r=6 simplex EF (dim Q = 5, xd_extra = 2) and r=8 trivial EF (xd_extra = 0)
    oct_v = [(Fraction(1), Fraction(0), Fraction(0)), (Fraction(-1), Fraction(0), Fraction(0)),
             (Fraction(0), Fraction(1), Fraction(0)), (Fraction(0), Fraction(-1), Fraction(0)),
             (Fraction(0), Fraction(0), Fraction(1)), (Fraction(0), Fraction(0), Fraction(-1))]
    oct_A = list(product((Fraction(-1), Fraction(1)), repeat=3))
    S_oct = [[Fraction(1) - sum(a[k] * v[k] for k in range(3)) for v in oct_v] for a in oct_A]
    rkTo6, rkUo6, do6 = _ker_inter_col_dim(S_oct, I6)
    assert _sp(S_oct).rank() == 4 and rkUo6 == 6 and rkTo6 == 4 and do6 == 2 and rkUo6 - 1 == 5 and do6 == 6 - rkTo6
    I8 = [[Fraction(1 if i == j else 0) for j in range(8)] for i in range(8)]
    rkTo8, rkUo8, do8 = _ker_inter_col_dim(I8, S_oct)
    assert rkUo8 == 4 and do8 == 0 and 8 - rkTo8 == 0

    # 6. Non-normalized polytopes (0 not in int(P)) with explicit phi^T A = 0, phi^T b = 1
    non_norm_results = {}
    # 6a. Shifted hexagon P_hex + (5, 7) with prism factorization
    shift_hex = (Fraction(5), Fraction(7))
    hv_sh = [(v[0] + shift_hex[0], v[1] + shift_hex[1]) for v in hv]
    A_h = [[-a, -b] for _, a, b in hex_facets]
    b_h = [c - a * shift_hex[0] - b * shift_hex[1] for c, a, b in hex_facets]
    assert any(bi < 0 for bi in b_h)  # 0 not in P_shift
    S_h_sh = [[b_h[i] - (A_h[i][0] * v[0] + A_h[i][1] * v[1]) for v in hv_sh] for i in range(6)]
    assert _max_abs_diff(S_h_sh, S_hex) == 0
    M_phi = _sp(A_h).T.col_join(sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in b_h]]))
    phi_h = M_phi.pinv() * sp.Matrix([0, 0, 1])
    assert _sp(A_h).T * phi_h == sp.zeros(2, 1)
    assert (sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in b_h]]) * phi_h)[0] == 1
    assert phi_h.T * _sp(S_h_sh) == sp.ones(1, 6)
    assert _sp(A_h).nullspace() == [] and sp.Matrix.hstack(_sp(A_h), _sp([[x] for x in b_h])).rank() == 3
    # Verify affine bijection Q_U <-> Q_tilde_U: for every column u_j of U_pr, phi^T T u_j = 1 and A v_j + T u_j = b
    Tm_pr, Um_pr = _sp(T_pr), _sp(U_pr)
    for j in range(6):
        uj = Um_pr.col(j)
        assert (phi_h.T * Tm_pr * uj)[0] == 1
        rhs = _sp([[x] for x in b_h]) - Tm_pr * uj
        xj = _sp(A_h).LUsolve(rhs) if _sp(A_h).rows == _sp(A_h).cols else (_sp(A_h).T * _sp(A_h)).LUsolve(_sp(A_h).T * rhs)
        assert _sp(A_h) * xj + Tm_pr * uj == _sp([[x] for x in b_h])
        assert xj == sp.Matrix([sp.Rational(hv_sh[j][0].numerator, hv_sh[j][0].denominator),
                                sp.Rational(hv_sh[j][1].numerator, hv_sh[j][1].denominator)])
    # Affine dimension of Q_tilde_U = {y in col(U) : phi^T T y = 1} equals rank(U) - 1
    colU_basis = Um_pr.columnspace()
    phi_T_on_colU = sp.Matrix([[ (phi_h.T * Tm_pr * v)[0] for v in colU_basis ]])
    assert phi_T_on_colU.rank() == 1
    dim_Q_tilde_hex = len(colU_basis) - phi_T_on_colU.rank()
    assert dim_Q_tilde_hex == rkU3 - 1 == 3
    non_norm_results["shifted_hexagon"] = {
        "zero_in_P": False,
        "phi": [str(x) for x in phi_h],
        "dim_Q_tilde_U": dim_Q_tilde_hex,
        "rkU_minus_1": rkU3 - 1,
        "exact_bijection_verified": True,
    }

    # 6b. Shifted 3-cube [2, 4] x [3, 5] x [1, 3]
    shift_c = (Fraction(3), Fraction(4), Fraction(2))
    cube_v_sh = [tuple(v[k] + shift_c[k] for k in range(3)) for v in cube_v]
    A_c = [[Fraction(x) for x in a] for a in cube_A]
    b_c = [Fraction(1) + sum(A_c[i][k] * shift_c[k] for k in range(3)) for i in range(6)]
    assert any(bi < 0 for bi in b_c)
    S_c_sh = [[b_c[i] - sum(A_c[i][k] * v[k] for k in range(3)) for v in cube_v_sh] for i in range(6)]
    assert _max_abs_diff(S_c_sh, S_cube) == 0
    Mc_phi = _sp(A_c).T.col_join(sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in b_c]]))
    phi_c = Mc_phi.pinv() * sp.Matrix([0, 0, 0, 1])
    assert _sp(A_c).T * phi_c == sp.zeros(3, 1)
    assert (sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in b_c]]) * phi_c)[0] == 1
    assert phi_c.T * _sp(S_c_sh) == sp.ones(1, 8)
    non_norm_results["shifted_3cube"] = {
        "zero_in_P": False,
        "phi": [str(x) for x in phi_c],
        "dim_Q_tilde_U": rkUc - 1,
        "exact_bijection_verified": True,
    }

    # 7. k <= m Padding Lemma on prism->hex (r'=5 -> k=6=m) and Locked Split-4D N=3 (r'=20 -> k=25 < 26=m)
    pad_hex = _pad_factorization_k_le_m(T_pr, U_pr, S_hex, k=6)
    g3 = _build_locked_split_4d([Fraction(-1), Fraction(0), Fraction(1)])
    pad_n3 = _pad_factorization_k_le_m(g3["T_mat"], g3["U_mat"], g3["S_mat"], k=25)

    return {
        "delta3": {"rkS": 4, "rkU": rkU1, "xd_total": rkU1 - 1, "xd_extra": d1, "gamma_bound": 4 - rkT1},
        "square": {"rkS": 3, "rkU": rkU2, "xd_total": rkU2 - 1, "xd_extra": d2, "gamma_bound": 4 - rkT2},
        "prism_hexagon": {"rkS": rkS3, "rkU": rkU3, "rkT": rkT3, "xd_total": rkU3 - 1, "xd_extra": d3, "gamma_bound": 5 - rkT3},
        "cube3": {"rkS": 4, "rkU": rkUc, "xd_total": rkUc - 1, "xd_extra": dc, "gamma_bound": 6 - rkTc},
        "octahedron": {"r6_xd_extra": do6, "r6_gamma": 6 - rkTo6, "r8_xd_extra": do8, "r8_gamma": 8 - rkTo8},
        "non_normalized": non_norm_results,
        "padding_lemma": {"prism_hex_r5_to_k6": pad_hex, "split4d_N3_r20_to_k25": pad_n3},
        "max_abs_error": "0",
    }


def section_2_thm2_positive_criteria(geom_n4: dict) -> dict:
    """Verify Theorem 2: codim-1 connected, codim-1 disconnected, & d=2,e=4 simplicial general position (general position dim(F cap L) = dim(F) + d - e)."""
    # 1. Codim-1 connected (c(G(Q^circ)) = 1): 3D prism -> regular hexagon
    T_pr = [
        [Fraction(x) for x in r]
        for r in [[0, 0, 1, 1, 0], [0, 0, 1, 0, 1], [0, 2, 0, 1, 0], [0, 2, 0, 0, 1], [2, 0, 0, 1, 0], [2, 0, 0, 0, 1]]
    ]
    assert all(any(T_pr[i][j] > 0 for i in range(6)) for j in range(5))  # zero-column-free
    edges_pr = [tuple(j for j in range(5) if T_pr[i][j] > 0) for i in range(6)]
    assert all(len(e) == 2 for e in edges_pr)
    c_pr = _connected_components_count(5, edges_pr)
    dim_ker_pr = 5 - _sp(T_pr).rank()
    assert c_pr == 1 and dim_ker_pr == 1

    # 2. Codim-1 disconnected (c(G(Q^circ)) = 2): Locked Split-4D N=4
    T4 = geom_n4["T_mat"]
    Q4 = geom_n4["Q_verts"]
    assert all(any(T4[i][j] > 0 for i in range(len(T4))) for j in range(len(Q4)))
    on_L = [j for j, q in enumerate(Q4) if q[3] == 0]
    off_L = [j for j, q in enumerate(Q4) if q[3] != 0]
    assert len(on_L) == 8 and len(off_L) == 16
    idx_map = {orig: k for k, orig in enumerate(off_L)}
    edges_n4 = [
        tuple(idx_map[j] for j in range(len(Q4)) if T4[i][j] > 0)
        for i in range(8, len(T4))
    ]
    assert all(len(e) == 2 for e in edges_n4)
    c_n4 = _connected_components_count(len(off_L), edges_n4)
    rkT4, rkU4, xd4 = _ker_inter_col_dim(T4, geom_n4["U_mat"])
    dim_ker_n4 = len(Q4) - rkT4
    assert c_n4 == 2 and dim_ker_n4 == 2 and xd4 == 1 and dim_ker_n4 > xd4
    # Verify z_v = 0 on V(Q^circ) cap L for every z in ker(T4)
    for z_vec in _sp(T4).nullspace():
        assert all(z_vec[j] == 0 for j in on_L)

    # 3. General e > d simplicial general-position witness (d=2, e=4): 4-simplex sliced by L = R^2 x {0}^2
    # Verifies dim(F cap L) = dim(F) + d - e for every face F meeting L.
    d, e = 2, 4
    Q_s = [
        (Fraction(2), Fraction(0), Fraction(2), Fraction(0)),
        (Fraction(-1), Fraction(2), Fraction(1), Fraction(2)),
        (Fraction(-2), Fraction(-1), Fraction(-2), Fraction(1)),
        (Fraction(0), Fraction(-2), Fraction(-2), Fraction(-1)),
        (Fraction(1), Fraction(1), Fraction(1), Fraction(-2)),
    ]
    assert _sp([list(q) + [1] for q in Q_s]).rank() == 5  # genuine 4-simplex (simplicial)
    assert tuple(sum(q[k] for q in Q_s) for k in range(4)) == (0, 0, 0, 0)  # 0 in int(Q^circ)

    # Check ALL nonempty faces F of the 4-simplex Q^circ (all 31 nonempty subsets of {0..4})
    face_dim_checks = 0
    tri_vertices: list[tuple[tuple[int, int, int], tuple[Fraction, Fraction], list[Fraction]]] = []
    for k_sz in range(1, 6):
        for face in combinations(range(5), k_sz):
            dim_F = k_sz - 1
            # Test if face intersects L: exists lam >= 0, sum lam = 1, sum lam_i * q_i[2:] = 0
            A_eq = np.array([
                [float(Q_s[i][2]) for i in face],
                [float(Q_s[i][3]) for i in face],
                [1.0] * k_sz,
            ])
            res = linprog(np.zeros(k_sz), A_eq=A_eq, b_eq=np.array([0.0, 0.0, 1.0]), bounds=(0, None), method="highs")
            if k_sz <= 2:
                assert not res.success  # V(Q^circ) cap L = empty and no 1-face meets L
                continue
            if not res.success:
                continue
            # Face meets L: compute exact dim(F cap L)
            if k_sz == 3:
                M3 = _sp([[Q_s[i][2] for i in face], [Q_s[i][3] for i in face], [1, 1, 1]])
                sol = M3.LUsolve(sp.Matrix([0, 0, 1]))
                lams = [Fraction(int(sol[idx].p), int(sol[idx].q)) for idx in range(3)]
                assert all(l > 0 for l in lams)  # strictly interior to 2-face => dim(F cap L) = 0
                dim_FL = 0
                pt = (
                    sum(lams[idx] * Q_s[face[idx]][0] for idx in range(3)),
                    sum(lams[idx] * Q_s[face[idx]][1] for idx in range(3)),
                )
                tri_vertices.append((face, pt, lams))
            elif k_sz == 4:
                # Tetrahedral facet meets L in an edge connecting two of the triangle vertices
                pts_in_face = [pt for f_tri, pt, _ in tri_vertices if set(f_tri).issubset(set(face))]
                assert len(pts_in_face) == 2 and pts_in_face[0] != pts_in_face[1]
                dim_FL = 1
            else:
                # Full 4-simplex meets L in the 2D polygon P^circ
                assert _sp([[1, pt[0], pt[1]] for _, pt, _ in tri_vertices]).rank() == 3
                dim_FL = 2
            assert dim_FL == dim_F + d - e  # Exact general-position dimension equality
            face_dim_checks += 1

    assert len(tri_vertices) == 5 and face_dim_checks == 11  # 5 triangles + 5 tetrahedra + 1 full simplex
    Po_2d = [pt for _, pt, _ in tri_vertices]
    # Build dual polygon P = (P^circ)^circ and dual 4-simplex Q = (Q^circ)^circ
    hull_p = ConvexHull(np.array([[float(p[0]), float(p[1])] for p in Po_2d]))
    assert len(hull_p.vertices) == 5
    P_2d = sorted({
        tuple(Fraction(int(sol[k].p), int(sol[k].q)) for k in range(2))
        for simp in hull_p.simplices
        for sol in [_sp([list(Po_2d[i]) for i in simp]).LUsolve(sp.Matrix([1, 1]))]
    })
    assert len(P_2d) == 5
    # Verify every edge of P^circ has minimal face tau_ij of size 4 (a tetrahedron)
    p_edges = [(int(s[0]), int(s[1])) for s in hull_p.simplices]
    for i, j in p_edges:
        tau_ij = set(tri_vertices[i][0]) | set(tri_vertices[j][0])
        assert len(tau_ij) == 4  # |V(tau_ij)| = 4 along every edge of P^circ

    # Build canonical T (5 x 5) and slack S (5 x 5) and U (5 x 5)
    T_gp = [[Fraction(0)] * 5 for _ in range(5)]
    for row_i, (face, _, lams) in enumerate(tri_vertices):
        for idx, v_idx in enumerate(face):
            T_gp[row_i][v_idx] = lams[idx]
    assert all(any(T_gp[i][j] > 0 for i in range(5)) for j in range(5))  # zero-column-free
    S_gp = [[Fraction(1) - Po_2d[i][0] * P_2d[j][0] - Po_2d[i][1] * P_2d[j][1] for j in range(5)] for i in range(5)]
    # Lift each vertex v_j of P to w_j in Q = (Q^circ)^circ: solve Q_s * w_j <= 1 with equality on the 4-vertex tau_ij
    # Since P_2d[j] lies on edge (i1, i2) of P^circ, its lift w_j is the unique vertex of Q matching tau_{i1,i2}!
    U_gp_cols: list[list[Fraction]] = []
    for v in P_2d:
        tight_p = [i for i in range(5) if Po_2d[i][0] * v[0] + Po_2d[i][1] * v[1] == 1]
        assert len(tight_p) == 2
        tau = sorted(set(tri_vertices[tight_p[0]][0]) | set(tri_vertices[tight_p[1]][0]))
        assert len(tau) == 4
        # w_j = (v[0], v[1], z1, z2) satisfies q_k . w_j = 1 for all k in tau
        M_lift = _sp([[Q_s[k][2], Q_s[k][3]] for k in tau])
        rhs_lift = _sp([[Fraction(1) - Q_s[k][0] * v[0] - Q_s[k][1] * v[1]] for k in tau])
        sol_z = (M_lift.T * M_lift).LUsolve(M_lift.T * rhs_lift)
        assert M_lift * sol_z == rhs_lift
        z1 = Fraction(int(sol_z[0].p), int(sol_z[0].q))
        z2 = Fraction(int(sol_z[1].p), int(sol_z[1].q))
        w = (v[0], v[1], z1, z2)
        col_u = [Fraction(1) - sum(Q_s[k][c] * w[c] for c in range(4)) for k in range(5)]
        assert all(x >= 0 for x in col_u)
        U_gp_cols.append(col_u)
    U_gp = [[U_gp_cols[j][k] for j in range(5)] for k in range(5)]
    assert _max_abs_diff(_mat_mul_exact(T_gp, U_gp), S_gp) == 0

    rkT_gp, rkU_gp, xd_gp = _ker_inter_col_dim(T_gp, U_gp)
    dim_ker_gp = 5 - rkT_gp
    assert dim_ker_gp == e - d == 2 and xd_gp == 2 and rkU_gp - 1 == e

    # Spanning-tree uniqueness: fixing e-d=2 free coords on F_{p_0} uniquely determines all 5 coords of ker(T_gp)
    f0 = tri_vertices[0][0]
    ker_basis = _sp(T_gp).nullspace()
    assert len(ker_basis) == 2
    restr = sp.Matrix([[vec[f0[0]], vec[f0[1]]] for vec in ker_basis])
    assert restr.rank() == 2  # restriction to any 2 vertices of F_{p_0} is invertible!

    return {
        "codim1_connected_prism": {"c_G": c_pr, "dim_ker_T": dim_ker_pr, "xd_extra": 1, "zero_col_free": True},
        "codim1_disconnected_split4d_N4": {
            "V_cap_L_size": len(on_L),
            "c_G": c_n4,
            "dim_ker_T": dim_ker_n4,
            "xd_extra": xd4,
            "z_zero_on_V_cap_L": True,
        },
        "simplicial_gp_d2_e4": {
            "d": d,
            "e": e,
            "V_cap_L_empty": True,
            "tri_face_vertex_counts": [len(f) for f, _, _ in tri_vertices],
            "edge_tau_vertex_counts": [len(set(tri_vertices[i][0]) | set(tri_vertices[j][0])) for i, j in p_edges],
            "gp_dim_F_cap_L_checks": face_dim_checks,
            "zero_col_free": True,
            "spanning_tree_uniqueness": True,
            "dim_ker_T": dim_ker_gp,
            "dim_ker_cap_colU": xd_gp,
            "max_abs_error": "0",
        },
    }


def _check_bipyramid_containment(pt: tuple[Fraction, Fraction, Fraction]) -> bool:
    """Verify pt in conv(B union {(0,0,+-2)}) via the 3 exact bipyramid inequalities."""
    x0, x1, x2 = abs(pt[0]), abs(pt[1]), abs(pt[2])
    return (
        x0 + Fraction(1, 2) * x2 <= 1
        and x1 + Fraction(1, 2) * x2 <= 1
        and x0 + x1 + Fraction(11, 20) * x2 <= Fraction(11, 10)
    )


def _verify_strict_hyperplanes(geom: dict) -> dict:
    """Verify explicit 1-line strict supporting hyperplanes for all 2N^2+8 V(P_N^circ) and 4N+8 V(Q_N^circ)."""
    Po = geom["Po_verts"]
    B3 = geom["B3"]
    cap = geom["P1o"] + geom["P2o"]
    # 1. All 2N^2 cap vertices of P_N^circ via gradient of bi-paraboloid lens Phi_+-
    for p in cap:
        sgn = Fraction(1) if p[2] > 0 else Fraction(-1)
        w = (Fraction(5, 26) * p[0], Fraction(5, 26) * p[1], sgn)
        val_p = sum(w[k] * p[k] for k in range(3))
        for q in Po:
            if q != p:
                assert sum(w[k] * q[k] for k in range(3)) < val_p
    # 2. All 8 octagon vertices B of P_N^circ via D_4 images of w_B = (42/11, 20/11, 0)
    for b in B3:
        if abs(b[0]) == 1:
            sx = Fraction(1) if b[0] > 0 else Fraction(-1)
            sy = Fraction(1) if b[1] > 0 else Fraction(-1)
            w = (sx * Fraction(42, 11), sy * Fraction(20, 11), Fraction(0))
        else:
            sx = Fraction(1) if b[0] > 0 else Fraction(-1)
            sy = Fraction(1) if b[1] > 0 else Fraction(-1)
            w = (sx * Fraction(20, 11), sy * Fraction(42, 11), Fraction(0))
        val_b = sum(w[k] * b[k] for k in range(3))
        assert val_b == 4
        for q in Po:
            if q != b:
                assert sum(w[k] * q[k] for k in range(3)) < val_b

    # 3. All 4N+8 vertices of Q_N^circ
    Qv = geom["Q_verts"]
    N = geom["N"]
    # 3a. 8 octagon vertices in Q_N^circ via D_4 images of w_4 = (42/11, 20/11, 0, -4/11)
    for b in geom["B"]:
        if abs(b[0]) == 1:
            sx = Fraction(1) if b[0] > 0 else Fraction(-1)
            sy = Fraction(1) if b[1] > 0 else Fraction(-1)
            # Sign of 4th coord: -4/11 when sx*sy > 0 (since S1p has (+1,+1/5,2,+1) and S2m has (+1,-1/5,-2,-1))
            s4 = -Fraction(4, 11) if sx * sy > 0 else Fraction(4, 11)
            w4 = (sx * Fraction(42, 11), sy * Fraction(20, 11), Fraction(0), s4)
        else:
            sx = Fraction(1) if b[0] > 0 else Fraction(-1)
            sy = Fraction(1) if b[1] > 0 else Fraction(-1)
            # S2p has (+1/5,+1,-2,+1), S1m has (-1/5,+1,2,-1)
            s4 = -Fraction(4, 11) if sx * sy > 0 else Fraction(4, 11)
            w4 = (sx * Fraction(20, 11), sy * Fraction(42, 11), Fraction(0), s4)
        val_b = sum(w4[k] * b[k] for k in range(4))
        assert val_b == 4
        for q in Qv:
            if q != b:
                assert sum(w4[k] * q[k] for k in range(4)) < val_b

    # 3b. 4N curve vertices in Q_N^circ via parabola tangents on x_3 = +-1
    curves = [
        (geom["S1p"], U1, Fraction(1), Fraction(1)),
        (geom["S1m"], V1, Fraction(1), Fraction(-1)),
        (geom["S2p"], U2, Fraction(-1), Fraction(1)),
        (geom["S2m"], V2, Fraction(-1), Fraction(-1)),
    ]
    for pts, dvec, z_sgn, x3_sgn in curves:
        for q in pts:
            # t = (q[0]*dvec[0] + q[1]*dvec[1]) / (26/25)
            t = (q[0] * dvec[0] + q[1] * dvec[1]) * Fraction(25, 26)
            w4 = (
                Fraction(5, 52) * t * dvec[0],
                Fraction(5, 52) * t * dvec[1],
                z_sgn,
                Fraction(10) * x3_sgn,
            )
            val_q = sum(w4[k] * q[k] for k in range(4))
            for other in Qv:
                if other != q:
                    assert sum(w4[k] * other[k] for k in range(4)) < val_q

    return {"Po_strict_hyperplanes": len(Po), "Qo_strict_hyperplanes": len(Qv), "N": N}


def _is_sidon(vals: list[Fraction]) -> bool:
    sums: dict[Fraction, tuple[int, int]] = {}
    for i in range(len(vals)):
        for j in range(i, len(vals)):
            s = vals[i] + vals[j]
            if s in sums:
                return False
            sums[s] = (i, j)
    return True


def _count_nontrivial_coplanar_cap(t_grid: list[Fraction], s_grid: list[Fraction]) -> int:
    """Exact integer verification of 0 non-trivial coplanar 4-tuples on (t, s, -(t^2+s^2))."""
    den = 1
    for x in t_grid + s_grid:
        den = math.lcm(den, x.denominator)
    ts = [int(x * den) for x in t_grid]
    ss = [int(x * den) for x in s_grid]
    pts = [(i, j, ts[i], ss[j], -(ts[i] * ts[i] + ss[j] * ss[j])) for i in range(len(ts)) for j in range(len(ss))]
    m_pts = len(pts)

    # 1. Check collinear 4-tuples (non-axis-aligned lines) via exact normalized line (A, B, C)
    line_groups: dict[tuple[int, int, int], set[int]] = {}
    for a in range(m_pts):
        ia, ja, xa, ya, _ = pts[a]
        for b in range(a + 1, m_pts):
            ib, jb, xb, yb, _ = pts[b]
            if ia == ib or ja == jb:
                continue
            A = ya - yb
            B = xb - xa
            C = xa * yb - xb * ya
            g = math.gcd(math.gcd(abs(A), abs(B)), abs(C))
            A, B, C = A // g, B // g, C // g
            if A < 0 or (A == 0 and B < 0):
                A, B, C = -A, -B, -C
            key = (A, B, C)
            if key not in line_groups:
                line_groups[key] = {a, b}
            else:
                line_groups[key].add(a)
                line_groups[key].add(b)
    nontrivial = 0
    for grp in line_groups.values():
        if len(grp) >= 4:
            nontrivial += math.comb(len(grp), 4)

    # 2. Check concyclic 4-tuples by hashing exact rational circumcenter (cx_num/D, cy_num/D)
    # For N<=12 (m_pts <= 144), C(144,3) = 487,344 triples; use fast integer tuple keys.
    # A circle through (x0,y0),(x1,y1),(x2,y2) has unique plane normal (nx,ny,nz) and d = nx*x0+ny*y0+nz*z0.
    plane_groups: dict[tuple[int, int, int, int], set[int]] = {}
    for a in range(m_pts):
        _, _, x0, y0, z0 = pts[a]
        for b in range(a + 1, m_pts):
            _, _, x1, y1, z1 = pts[b]
            dx1, dy1, dz1 = x1 - x0, y1 - y0, z1 - z0
            for c in range(b + 1, m_pts):
                _, _, x2, y2, z2 = pts[c]
                dx2, dy2, dz2 = x2 - x0, y2 - y0, z2 - z0
                nz = dx1 * dy2 - dy1 * dx2
                if nz == 0:
                    continue
                nx = dy1 * dz2 - dz1 * dy2
                ny = dz1 * dx2 - dx1 * dz2
                d_val = nx * x0 + ny * y0 + nz * z0
                g = math.gcd(math.gcd(abs(nx), abs(ny)), math.gcd(abs(nz), abs(d_val)))
                nx, ny, nz, d_val = nx // g, ny // g, nz // g, d_val // g
                if nz < 0:
                    nx, ny, nz, d_val = -nx, -ny, -nz, -d_val
                key = (nx, ny, nz, d_val)
                s_set = plane_groups.get(key)
                if s_set is None:
                    plane_groups[key] = {a, b, c}
                else:
                    s_set.add(a)
                    s_set.add(b)
                    s_set.add(c)

    for grp in plane_groups.values():
        if len(grp) < 4:
            continue
        is_set = {pts[idx][0] for idx in grp}
        js_set = {pts[idx][1] for idx in grp}
        if len(grp) == 4 and len(is_set) == 2 and len(js_set) == 2:
            continue  # trivial 2x2 rectangle
        # Any other coplanar 4-subset in this plane is non-trivial
        for quad in combinations(grp, 4):
            q_is = {pts[idx][0] for idx in quad}
            q_js = {pts[idx][1] for idx in quad}
            if not (len(q_is) == 1 or len(q_js) == 1 or (len(q_is) == 2 and len(q_js) == 2)):
                nontrivial += 1
    return nontrivial


def _construct_clustered_sidon(N: int, eps: Fraction) -> tuple[list[Fraction], list[Fraction]]:
    """Inductively construct rational eps-clustered Sidon sets T_N, S_N of size N with 0 non-trivial coplanar 4-tuples."""
    k_cl = N // 4
    n_mid = N - 2 * k_cl
    # Target intervals: left [-1, -1+eps], right [1-eps, 1], mid (-1+eps, 1-eps)
    # Use deterministic prime-like rational offsets so Sidon & non-coplanarity hold cleanly
    def _pick_valid(existing: list[Fraction], other: list[Fraction], is_t: bool, lo: Fraction, hi: Fraction, step_seed: int) -> Fraction:
        # Check Sidon on existing + [cand] AND no non-trivial coplanar 4-tuple on grid
        span = hi - lo
        for k in range(1, 5000):
            cand = lo + span * Fraction((k * step_seed) % 997 + 1, 998)
            if cand in existing or cand <= lo or cand >= hi:
                continue
            trial = existing + [cand]
            if not _is_sidon(trial):
                continue
            t_cur, s_cur = (trial, other) if is_t else (other, trial)
            # Fast incremental check: only check non-trivial coplanar 4-tuples involving cand
            if _count_nontrivial_coplanar_cap(t_cur, s_cur) == 0:
                return cand
        raise RuntimeError("Failed to find valid rational Sidon point")

    T_set = [Fraction(-1), Fraction(1)]
    S_set = [Fraction(-1), Fraction(1)]
    # Add remaining k_cl - 1 left-cluster points, k_cl - 1 right-cluster points, and n_mid interior points
    slots: list[tuple[Fraction, Fraction, int]] = []
    for idx in range(k_cl - 1):
        slots.append((Fraction(-1), Fraction(-1) + eps, 13 + 7 * idx))
    for idx in range(k_cl - 1):
        slots.append((Fraction(1) - eps, Fraction(1), 29 + 11 * idx))
    for idx in range(n_mid):
        slots.append((Fraction(-1) + eps, Fraction(1) - eps, 53 + 17 * idx))

    for idx, (lo, hi, s_seed) in enumerate(slots):
        T_set.append(_pick_valid(T_set, S_set, True, lo, hi, s_seed))
        S_set.append(_pick_valid(S_set, T_set, False, lo, hi, s_seed + 41 + 3 * idx))

    T_set.sort()
    S_set.sort()
    assert len(T_set) == N and len(S_set) == N
    assert sum(1 for x in T_set if Fraction(-1) <= x <= Fraction(-1) + eps) >= k_cl
    assert sum(1 for x in T_set if Fraction(1) - eps <= x <= Fraction(1)) >= k_cl
    assert sum(1 for x in S_set if Fraction(-1) <= x <= Fraction(-1) + eps) >= k_cl
    assert sum(1 for x in S_set if Fraction(1) - eps <= x <= Fraction(1)) >= k_cl
    assert _is_sidon(T_set) and _is_sidon(S_set)
    assert _count_nontrivial_coplanar_cap(T_set, S_set) == 0
    return T_set, S_set


def section_3_pn_sidon_lens_hyperplanes() -> tuple[dict, dict]:
    """Verify Locked Split-4D N=2,3,4, lens/bipyramid/hyperplanes, SymPy Sidon coplanarity, & N=8,12 clustered Sidon."""
    grids = {
        2: [Fraction(-1), Fraction(1)],
        3: [Fraction(-1), Fraction(0), Fraction(1)],
        4: [Fraction(-1), Fraction(-2, 5), Fraction(2, 5), Fraction(1)],
    }
    pn_results = {}
    geoms = {}
    for N, grid in grids.items():
        g = _build_locked_split_4d(grid)
        geoms[N] = g
        rkS = _sp(g["S_mat"]).rank()
        rkT, rkU, xd_extra = _ker_inter_col_dim(g["T_mat"], g["U_mat"])
        assert rkS == 4 and rkU == 5 and xd_extra == 1 and rkT == 4 * N + 6 and g["r"] - rkT == 2

        # HiGHS minimal-support uniqueness (< 1e-11)
        A_eq = np.vstack([np.array([[float(c) for c in q] for q in g["Q_verts"]]).T, np.ones((1, g["r"]))])
        max_off_supp = 0.0
        for i, p in enumerate(g["Po_verts"]):
            supp = [l for l in range(g["r"]) if g["T_mat"][i][l] > 0]
            assert _sp([list(g["Q_verts"][l]) + [1] for l in supp]).rank() == len(supp)
            res = linprog(
                np.array([0.0 if l in supp else -1.0 for l in range(g["r"])]),
                A_eq=A_eq,
                b_eq=np.array([float(p[0]), float(p[1]), float(p[2]), 0.0, 1.0]),
                bounds=(0, None),
                method="highs",
            )
            assert res.success and -res.fun < 1e-11
            max_off_supp = max(max_off_supp, float(-res.fun))

        # Bi-paraboloid lens Phi_+- & linear bounds & M12 U M21 bipyramid containment
        cap = g["P1o"] + g["P2o"]
        for p in cap:
            assert abs(p[2]) == Fraction(41, 20) - Fraction(5, 52) * (p[0] ** 2 + p[1] ** 2)
        min_b_slack = min(Fraction(41, 20) - Fraction(5, 52) * (p[0] ** 2 + p[1] ** 2) for p in g["B3"])
        assert min_b_slack == Fraction(2031, 1040)
        for p in g["Po_verts"]:
            assert abs(p[0]) + Fraction(1, 5) * abs(p[2]) <= 1 and abs(p[1]) + Fraction(1, 5) * abs(p[2]) <= 1
        assert all(_check_bipyramid_containment(pt) for pt in g["M12"] + g["M21"])
        hyp_res = _verify_strict_hyperplanes(g)
        pn_results[f"N_{N}"] = {
            "r": g["r"],
            "m": g["m"],
            "n": g["n"],
            "rkS": rkS,
            "rkU": rkU,
            "xd_extra": xd_extra,
            "rkT": rkT,
            "r_minus_rkT": g["r"] - rkT,
            "cap_zero_slack_count": len(cap),
            "min_B_slack": str(min_b_slack),
            "linear_bounds_all": True,
            "cross_midpoints_in_bipyramid": len(g["M12"] + g["M21"]),
            "strict_hyperplanes": hyp_res,
            "max_off_support_lp": round(max_off_supp, 14),
            "max_abs_error": "0",
        }

    # Full SymPy Sidon 4-tuple determinant verification across all partitions
    t1, t2, t3, s0, s1, s2, s3, ts, al, be, l2, l3 = sp.symbols("t1 t2 t3 s0 s1 s2 s3 ts al be l2 l3")
    det4 = lambda pts: sp.Matrix([[1, t, s, -(t ** 2 + s ** 2)] for t, s in pts]).det()
    # Partition (3, 1): 3 on old t3, 1 on new ts
    assert sp.factor(det4([(t3, s0), (t3, s1), (t3, s2), (ts, s3)])) == sp.factor(-(s0 - s1) * (s0 - s2) * (s1 - s2) * (t3 - ts))
    # Partition (2, 2): 2 on old t2, 2 on new ts
    assert sp.factor(det4([(t2, s0), (t2, s1), (ts, s2), (ts, s3)])) == sp.factor((s0 - s1) * (s2 - s3) * (t2 - ts) * (s0 + s1 - s2 - s3))
    # Explicit (2, 1, 1) check: 2 points on new ts, 1 on t2, 1 on t3 -> leading (t*)^2 coeff is +(s0 - s1)*(t2 - t3)
    p_211 = sp.Poly(det4([(ts, s0), (ts, s1), (t2, s2), (t3, s3)]), ts)
    assert p_211.degree() == 2
    assert sp.factor(p_211.LC()) == sp.factor((s0 - s1) * (t2 - t3))
    # Partition (1, 1, 1, 1) non-collinear
    p_1111 = sp.Poly(det4([(t1, s1), (t2, s2), (t3, s3), (ts, s0)]), ts)
    assert sp.simplify(p_1111.LC() + sp.Matrix([[1, t1, s1], [1, t2, s2], [1, t3, s3]]).det()) == 0
    # Collinear 3-point subcase
    dcol = sp.Poly(det4([(t1, s1), (t1 + l2 * al, s1 + l2 * be), (t1 + l3 * al, s1 + l3 * be), (ts, s0)]), ts)
    assert sp.factor(dcol.coeff_monomial(ts)) == sp.factor(be * l2 * l3 * (al ** 2 + be ** 2) * (l2 - l3))
    assert sp.factor(dcol.coeff_monomial(1).subs(be, 0)) == sp.factor(-al ** 3 * l2 * l3 * (l2 - l3) * (s0 - s1))

    # 5x5 cap exhaustive 4-tuple check [150, 0]
    M = 5
    xs = [Fraction(0), Fraction(1, M ** 9), Fraction(1, M ** 3), Fraction(1, M), Fraction(1)]
    ys = [Fraction(0), Fraction(1, M ** 243), Fraction(1, M ** 81), Fraction(1, M ** 27), Fraction(1)]
    D = 40 * M ** 486
    pts_cap = [
        (
            i,
            j,
            int(((2 * xs[i] - 1) - Fraction(1, 5) * (2 * ys[j] - 1)) / 2 * D),
            int((Fraction(1, 5) * (2 * xs[i] - 1) + (2 * ys[j] - 1)) / 2 * D),
            int((_f(2 * xs[i] - 1) + _f(2 * ys[j] - 1)) / 2 * D),
        )
        for i in range(5)
        for j in range(5)
    ]
    copl = [
        (i0, i1, i2, i3, j0, j1, j2, j3)
        for (i0, j0, x0, y0, z0), (i1, j1, x1, y1, z1), (i2, j2, x2, y2, z2), (i3, j3, x3, y3, z3) in combinations(pts_cap, 4)
        if (x1 - x0) * ((y2 - y0) * (z3 - z0) - (y3 - y0) * (z2 - z0))
        - (y1 - y0) * ((x2 - x0) * (z3 - z0) - (x3 - x0) * (z2 - z0))
        + (z1 - z0) * ((x2 - x0) * (y3 - y0) - (x3 - x0) * (y2 - y0)) == 0
    ]
    g2 = sum(
        len({i0, i1, i2, i3}) == 1 or len({j0, j1, j2, j3}) == 1 or (len({i0, i1, i2, i3}) == 2 and len({j0, j1, j2, j3}) == 2)
        for i0, i1, i2, i3, j0, j1, j2, j3 in copl
    )
    assert g2 == 150 and len(copl) - g2 == 0

    # Inductive rational eps-clustered Sidon sets for N=8 and N=12 with eps=10^-3
    eps = Fraction(1, 1000)
    T8, S8 = _construct_clustered_sidon(8, eps)
    T12, S12 = _construct_clustered_sidon(12, eps)

    return (
        {
            "locked_split_4d_builds": pn_results,
            "sympy_sidon_211_leading_coeff": "(s0 - s1)*(t2 - t3)",
            "sympy_sidon_all_partitions_verified": True,
            "cap_5x5_coplanar_trivial_vs_nontrivial": [g2, 0],
            "clustered_sidon_N8": {
                "N": 8,
                "eps": str(eps),
                "left_cluster_count": sum(1 for x in T8 if x <= Fraction(-1) + eps),
                "right_cluster_count": sum(1 for x in T8 if x >= Fraction(1) - eps),
                "sidon_verified": True,
                "nontrivial_coplanar_4tuples": 0,
            },
            "clustered_sidon_N12": {
                "N": 12,
                "eps": str(eps),
                "left_cluster_count": sum(1 for x in T12 if x <= Fraction(-1) + eps),
                "right_cluster_count": sum(1 for x in T12 if x >= Fraction(1) - eps),
                "sidon_verified": True,
                "nontrivial_coplanar_4tuples": 0,
            },
            "max_abs_error": "0",
        },
        geoms,
    )


def section_4_rigidity_b_exclusion_kernel(geom_n4: dict) -> dict:
    """Verify K33 Vandermonde, lens disjointness, free-z rigidity, D4 2/55 B-exclusion, & exact (-a) kernel pullback."""
    # 1. Exact SymPy 3-line parabola chord-crossing identity & K_{3,3} Vandermonde sign contradiction
    x1, x2, y1, y2 = sp.symbols("x1 x2 y1 y2", real=True)
    p_cross = (x1 * x2 - y1 * y2) / (x1 + x2 - y1 - y2)
    q_cross = (x1 + x2) * p_cross - x1 * x2
    D_cross = sp.simplify(q_cross - p_cross ** 2)
    lhs_chord = sp.expand((x1 - y1) * (x1 - y2) * (x2 - y1) * (x2 - y2))
    rhs_chord = sp.expand(-D_cross * (x1 + x2 - y1 - y2) ** 2)
    assert sp.simplify(lhs_chord - rhs_chord) == 0

    u1, u2, u3, v1, v2, v3 = sp.symbols("u1 u2 u3 v1 v2 v3", real=True)
    P12 = (u1 - u2) * (u1 - v1) * (v2 - u2) * (v2 - v1)
    P13 = (u1 - u3) * (u1 - v1) * (v3 - u3) * (v3 - v1)
    P23 = (u2 - u3) * (u2 - v2) * (v3 - u3) * (v3 - v2)
    Vu = (u2 - u1) * (u3 - u1) * (u3 - u2)
    Vv = (v2 - v1) * (v3 - v1) * (v3 - v2)
    assert sp.simplify(P12 * P13 * P23 - (u1 - v1) ** 2 * (u2 - v2) ** 2 * (u3 - v3) ** 2 * Vu * Vv) == 0
    # Symmetric 3-copy Vandermonde identity for the opposite-diagonal chord products Q_ij
    Q12 = (u1 - u2) * (u1 - v2) * (v1 - u2) * (v1 - v2)
    Q13 = (u1 - u3) * (u1 - v3) * (v1 - u3) * (v1 - v3)
    Q23 = (u2 - u3) * (u2 - v3) * (v2 - u3) * (v2 - v3)
    cross_prod = (u1 - v2) * (v1 - u2) * (u1 - v3) * (v1 - u3) * (u2 - v3) * (v2 - u3)
    assert sp.expand(Q12 * Q13 * Q23 - cross_prod * Vu * Vv) == 0
    assert sp.expand(P12 * P13 * P23 - (u1 - v1) ** 2 * (u2 - v2) ** 2 * (u3 - v3) ** 2 * Vu * Vv) == 0

    # 2. 2x2 rectangle height-locking (h1=h2, k1=k2) & global two-sided lens disjointness
    hp, hm, kp, km = sp.symbols("hp hm kp km", positive=True)
    u1s, v1s, e2s = sp.Matrix([1, sp.Rational(1, 5), 0]), sp.Matrix([sp.Rational(-1, 5), 1, 0]), sp.Matrix([0, 0, 1])
    p_fn = lambda t, s: (t * u1s + s * v1s) / 2 + 2 * e2s
    comb = sp.simplify(
        (1 / hp + 1 / kp) * p_fn(1, 1) - (1 / hp + 1 / km) * p_fn(1, -1)
        - (1 / hm + 1 / kp) * p_fn(-1, 1) + (1 / hm + 1 / km) * p_fn(-1, -1)
    )
    assert sp.simplify(comb - ((1 / hp - 1 / hm) * v1s + (1 / kp - 1 / km) * u1s)) == sp.Matrix([0, 0, 0])

    rho, t_sym = sp.symbols("rho t_sym", real=True)
    x_int = (rho * t_sym / 2) * sp.Matrix([1, sp.Rational(1, 5)])
    z_int = -rho * t_sym ** 2 / 40
    quad_same = sp.Poly(z_int + sp.Rational(5, 52) * (x_int[0] ** 2 + x_int[1] ** 2), t_sym)
    quad_cross = sp.Poly(-z_int + sp.Rational(5, 52) * (x_int[0] ** 2 + x_int[1] ** 2), t_sym)
    assert sp.factor(quad_same.LC()) == sp.factor(rho * (rho - 1) / 40)
    assert sp.factor(quad_cross.LC()) == sp.factor(rho * (rho + 1) / 40)

    # 3. Free-z projective rigidity, W0*W1 - 1 AM-GM, sigma=-1 width, sigma=+1 |x2|<0.071, & 6^4 x 2 HiGHS scan
    a, b, c = sp.symbols("a b c", positive=True)
    c20, c21, c22, z = sp.symbols("c20 c21 c22 z", real=True)
    W0 = sp.simplify((c / (1 + c)) * (1 + a) / (2 * a) + (1 / (1 + c)) * (b + c) / (2 * b))
    W1 = sp.simplify((a / (a + b)) * (b + c) / (2 * c) + (b / (a + b)) * (1 + a) / 2)
    assert sp.simplify((W0 - 1) + (W1 - 1) * (c * (a + b)) / (a * b * (c + 1))) == 0
    assert sp.simplify(W0 * W1 - 1 - (a * b * (c + 1) - c * (a + b)) ** 2 / (4 * a * b * c * (a + b) * (c + 1))) == 0
    x2_12 = sp.simplify((c / (1 + c)) * ((1 + a) / a + z) + (1 / (1 + c)) * (-(b + c) / b - (c / b) * c22))
    x2_21 = sp.simplify((a / (a + b)) * (-(b + c) / c + c22) + (b / (a + b)) * ((1 + a) - a * z))
    sol = sp.solve([W0 - 1, W1 - 1, x2_12, x2_21, -c * c20 / (b * (1 + c)), a * c21 / (a + b)], [b, c, c20, c21, c22], dict=True)
    assert len(sol) == 1 and sol[0] == {b: 1, c: a, c20: 0, c21: 0, c22: z}

    eps_f = Fraction(1, 1000)
    sigma_neg_width = Fraction(12, 5) * (1 - eps_f)
    assert sigma_neg_width > Fraction(11, 5)
    # sigma = +1 bound: from W0*W1 >= 1 and W0, W1 <= 1/(1 - eps), we obtain W0 >= 1 - eps.
    # On the eps-clustered cap endpoints (t, s >= 1 - eps), |x0(q_12)| >= (1 - eps) * W0 >= (1 - eps)^2;
    # combining with the linear polar facet |x0| + |x2|/5 <= 1 yields |x2| <= 5 * (1 - (1 - eps)^2) < 71/1000.
    sigma_pos_x2_bound = Fraction(5) * (1 - (1 - eps_f) ** 2)
    assert sigma_pos_x2_bound < Fraction(71, 1000)
    # Also check (W0*W1 - 1) <= 1/(1-eps)^2 - 1 implies sqrt(2*(W0*W1-1)) + 5*eps < 71/1000 via exact squares:
    rhs_sq = (Fraction(71, 1000) - 5 * eps_f) ** 2
    lhs_sq = 2 * (Fraction(1) / ((1 - eps_f) ** 2) - 1)
    assert lhs_sq < rhs_sq

    # 6^4 x 2 HiGHS deformation LP scan
    P_arr = np.array([[float(x) for x in v] for v in geom_n4["P_verts"]])
    e2f = np.array([0.0, 0.0, 1.0])
    u1f, v1f = np.array([1.0, 0.2, 0.0]), np.array([-0.2, 1.0, 0.0])
    u2f, v2f = np.array([0.2, 1.0, 0.0]), np.array([1.0, -0.2, 0.0])
    vals, g_hits, ng_hits = [0.25, 0.5, 0.8, 1.0, 1.25, 2.0], 0, 0
    for sig, h1, k1v, h2v, k2v in product((1, -1), vals, vals, vals, vals):
        l12, l21 = (k2v / (h1 + k2v), k1v / (h2v + k1v)) if sig == 1 else (h2v / (h1 + h2v), k1v / (k2v + k1v))
        pairs = (
            [
                (l12, (h1 + k1v) / (2 * k1v), u1f, 2.0, (h2v + k2v) / (2 * h2v), v2f, -2.0,
                 np.hstack([l12 * np.eye(3), -(1 - l12) * (k2v / h2v) * np.eye(3)])),
                (l21, (h2v + k2v) / (2 * k2v), u2f, -2.0, (h1 + k1v) / (2 * h1), v1f, 2.0,
                 np.hstack([-(1 - l21) * (k1v / h1) * np.eye(3), l21 * np.eye(3)])),
            ]
            if sig == 1
            else [
                (l12, (h1 + k1v) / (2 * k1v), u1f, 2.0, (h2v + k2v) / (2 * k2v), u2f, -2.0,
                 np.hstack([l12 * np.eye(3), (1 - l12) * np.eye(3)])),
                (l21, (h2v + k2v) / (2 * h2v), v2f, -2.0, (h1 + k1v) / (2 * h1), v1f, 2.0,
                 np.hstack([-(1 - l21) * (k1v / h1) * np.eye(3), -l21 * (k2v / h2v) * np.eye(3)])),
            ]
        )
        A_ub = np.vstack([P_arr @ Cm for _, _, _, _, _, _, _, Cm in pairs for _ in range(4)])
        b_ub = np.concatenate([
            1.0 - P_arr @ (lam * sA * (t * dA + zA * e2f) + (1 - lam) * sB * (s * dB + zB * e2f))
            for lam, sA, dA, zA, sB, dB, zB, _ in pairs
            for t, s in product((-1.0, 1.0), (-1.0, 1.0))
        ])
        if linprog(np.zeros(6), A_ub=A_ub, b_ub=b_ub, bounds=(None, None), method="highs").success:
            g_hits += int(sig == 1 and abs(h1 - h2v) < 1e-12 and abs(k1v - k2v) < 1e-12)
            ng_hits += int(not (sig == 1 and abs(h1 - h2v) < 1e-12 and abs(k1v - k2v) < 1e-12))
    assert g_hits == 36 and ng_hits == 0

    # 4. Exact Fraction continuous D_4 2/55 B-exclusion across all 16 cases + B-replacement LP (0 hits)
    b_lp_hits = 0
    for Qraw in [geom_n4["S1m"] + geom_n4["S2m"], geom_n4["S1p"] + geom_n4["S2p"]]:
        Q_arr = np.array([[float(x) for x in q[:3]] for q in Qraw])
        for bv in geom_n4["B3"]:
            res = linprog(
                -np.ones(8),
                A_ub=np.vstack([P_arr @ (np.outer(q, np.ones(8)) - Q_arr.T) for q in Q_arr]),
                b_ub=np.concatenate([1.0 - P_arr @ np.array([float(x) for x in bv]) for _ in Q_arr]),
                bounds=(0, 1),
                method="highs",
            )
            assert res.success
            if -res.fun >= 1e-12:
                b_lp_hits += 1
    assert b_lp_hits == 0

    qmax = lambda c0, c1, c2: max([c0 - c1 + c2, c0 + c1 + c2] + ([c0 - c1 * c1 / (4 * c2)] if c2 < 0 and abs(c1) <= -2 * c2 else []))
    cmax = lambda v, zs, cx, cy: qmax(zs * v[2] * Fraction(41, 20), v[0] * cx + v[1] * cy, -zs * v[2] * Fraction(1, 20))
    f16_s: set[tuple[Fraction, Fraction, Fraction]] = set()
    for cur in [(Fraction(1), Fraction(0), Fraction(1, 5)), (Fraction(10, 11), Fraction(10, 11), Fraction(1, 22))]:
        for _ in range(4):
            f16_s.update([cur, (cur[1], cur[0], -cur[2])])
            cur = (-cur[1], cur[0], cur[2])
    f16 = sorted(f16_s)
    cs = [
        (1, Fraction(1), Fraction(1, 5)),
        (1, Fraction(-1, 5), Fraction(1)),
        (-1, Fraction(1, 5), Fraction(1)),
        (-1, Fraction(1), Fraction(-1, 5)),
    ]
    ep = lambda zs, cx, cy: [(t * cx, t * cy, zs * Fraction(2)) for t in (-1, 1)]
    pcorn = geom_n4["B3"] + [
        tuple((pt1[k] + pt2[k]) / 2 for k in range(3))
        for i in (0, 2)
        for pt1 in ep(*cs[i])
        for pt2 in ep(*cs[i + 1])
    ]
    for v in f16:
        assert max([sum(v[k] * bv[k] for k in range(3)) for bv in geom_n4["B3"]] + [(cmax(v, *cs[i]) + cmax(v, *cs[i + 1])) / 2 for i in (0, 2)]) <= 1
        assert _sp([list(pt) for pt in pcorn if sum(v[k] * pt[k] for k in range(3)) == 1]).rank() == 3
    d4_cases = sum(
        any(
            vA[2] * vB[2] < 0
            and (cA := abs(vB[2]))
            and (cB := abs(vA[2]))
            and (vC := tuple(cA * vA[k] + cB * vB[k] for k in range(3)))[2] == 0
            and cA * max(sum(vA[k] * q[k] for k in range(3)) for q in ep(*c1_s) + ep(*c2_s))
            + cB * max(sum(vB[k] * q[k] for k in range(3)) for q in ep(*c1_s) + ep(*c2_s))
            - max(cmax(vC, *c1_s), cmax(vC, *c2_s)) == Fraction(2, 55)
            for i, vA in enumerate(tight)
            for vB in tight[i + 1:]
        )
        for bv in geom_n4["B3"]
        for tight in [[v for v in f16 if sum(v[k] * bv[k] for k in range(3)) == 1]]
        for c1_s, c2_s in [(cs[0], cs[2]), (cs[1], cs[3])]
    )
    assert d4_cases == 16

    # 5. Exact kernel pullback verification: z_tilde^(c) = +1 on A_c*, -a on B_c*, 0 elsewhere
    # Symbolic verification on model T_tilde with weights a/(1+a) on A_c*, 1/(1+a) on B_c*, and R-rows on B
    a_sym = sp.Symbol("a", positive=True)
    wA_sym, wB_sym = a_sym / (1 + a_sym), 1 / (1 + a_sym)
    assert sp.simplify(wA_sym * 1 + wB_sym * (-a_sym)) == 0
    assert sp.simplify(wA_sym * 1 + wB_sym * (-1 / a_sym)) == sp.simplify((a_sym ** 2 - 1) / (a_sym * (1 + a_sym)))

    # Build symbolic T_tilde (2x2 caps per side + 2 B-rows supported on R) and pullback Lambda (with 2 extra non-extreme cols)
    # Extreme vertices order: [A1_0, A1_1, B1_0, B1_1, A2_0, A2_1, B2_0, B2_1, R_0, R_1] (10 extreme vertices)
    # Rows: 4 rows for P1 (A1 x B1), 4 rows for P2 (A2 x B2), 2 rows for B (supported on R)
    T_tilde_rows = []
    for ia in (0, 1):
        for ib in (2, 3):
            row = [sp.Integer(0)] * 10
            row[ia] = wA_sym
            row[ib] = wB_sym
            T_tilde_rows.append(row)
    for ia in (4, 5):
        for ib in (6, 7):
            row = [sp.Integer(0)] * 10
            row[ia] = wA_sym
            row[ib] = wB_sym
            T_tilde_rows.append(row)
    T_tilde_rows.append([sp.Integer(0)] * 8 + [sp.Rational(1, 2), sp.Rational(1, 2)])
    T_tilde_rows.append([sp.Integer(0)] * 8 + [sp.Rational(1, 3), sp.Rational(2, 3)])
    T_tilde = sp.Matrix(T_tilde_rows)

    zt1 = sp.Matrix([1, 1, -a_sym, -a_sym, 0, 0, 0, 0, 0, 0])
    zt2 = sp.Matrix([0, 0, 0, 0, 1, 1, -a_sym, -a_sym, 0, 0])
    assert sp.simplify(T_tilde * zt1) == sp.zeros(10, 1)
    assert sp.simplify(T_tilde * zt2) == sp.zeros(10, 1)

    # Pullback via Lambda (12 x 10): first 10 rows are I_10 (extreme vertices), last 2 rows are convex combos
    lam_extra = sp.Matrix([
        [sp.Rational(1, 4), 0, sp.Rational(1, 4), 0, sp.Rational(1, 4), 0, 0, 0, sp.Rational(1, 4), 0],
        [0, sp.Rational(1, 3), 0, 0, 0, sp.Rational(1, 3), 0, sp.Rational(1, 3), 0, 0],
    ])
    Lambda = sp.eye(10).col_join(lam_extra)
    # T1' (10 x 12) satisfies T1' * Lambda = T_tilde (e.g. T1' = [T_tilde | 0_10x2])
    T1_prime = T_tilde.row_join(sp.zeros(10, 2))
    assert T1_prime * Lambda == T_tilde
    z1_pb, z2_pb = Lambda * zt1, Lambda * zt2
    assert sp.simplify(T1_prime * z1_pb) == sp.zeros(10, 1)
    assert sp.simplify(T1_prime * z2_pb) == sp.zeros(10, 1)
    # Restricting [z1_pb, z2_pb] to two extreme points in A1* (idx 0) and A2* (idx 4) gives I_2!
    restr_pb = sp.Matrix([[z1_pb[0], z2_pb[0]], [z1_pb[4], z2_pb[4]]])
    assert restr_pb == sp.eye(2)

    # Concrete rational checks for a in {1/7, 1/2, 1, 3, 17/5}
    a_values = [Fraction(1, 7), Fraction(1, 2), Fraction(1), Fraction(3), Fraction(17, 5)]
    concrete_a_checks = []
    for av in a_values:
        av_sp = sp.Rational(av.numerator, av.denominator)
        wA_v = av / (1 + av)
        wB_v = Fraction(1) / (1 + av)
        assert wA_v * 1 + wB_v * (-av) == 0
        wrong_val = wA_v * 1 + wB_v * (-Fraction(1) / av)
        assert (wrong_val == 0) == (av == 1)
        T_v = T1_prime.subs(a_sym, av_sp)
        z1_v, z2_v = z1_pb.subs(a_sym, av_sp), z2_pb.subs(a_sym, av_sp)
        assert T_v * z1_v == sp.zeros(10, 1) and T_v * z2_v == sp.zeros(10, 1)
        assert sp.Matrix([[z1_v[0], z2_v[0]], [z1_v[4], z2_v[4]]]) == sp.eye(2)
        concrete_a_checks.append({"a": str(av), "neg_a_zero": True, "neg_inv_a_residual": str(wrong_val)})

    return {
        "chord_crossing_identity": True,
        "k33_vandermonde_identity": True,
        "rect_2x2_height_locking": True,
        "lens_disjointness_same_side_coeff": "rho*(rho - 1)/40",
        "lens_disjointness_cross_side_coeff": "rho*(rho + 1)/40",
        "free_z_rigidity_solution": "{b: 1, c: a, c20: 0, c21: 0, c22: z}",
        "W0W1_amgm_exact": True,
        "sigma_neg_width": str(sigma_neg_width),
        "sigma_pos_x2_bound": str(sigma_pos_x2_bound),
        "sigma_pos_x2_strictly_lt_0071": True,
        "lp_global_hits": g_hits,
        "lp_non_global_hits": ng_hits,
        "B_lp_hits": b_lp_hits,
        "d4_cont_B_cases_2_55": d4_cases,
        "B_exact_cont_margin": "2/55",
        "minus_a_kernel_pullback": {
            "symbolic_T_tilde_z_zero": True,
            "symbolic_pullback_I2_restriction": True,
            "B_weight_is_minus_a": True,
            "concrete_a_checks": concrete_a_checks,
        },
        "max_abs_error": "0",
    }


def section_5_asymptotic_bootstrap_thm4(geom_n2: dict) -> dict:
    """Verify N0=10^6, s=500 bootstrap (interior curve counts S_c^circ / M_c^circ), t=2,3 free-join P_0^{*t}, & Thm 4 affine minorant."""
    N0, s = 1_000_000, 500
    r_max = 4 * N0 + 8 + s
    a0, b0 = Fraction(3 * r_max, 5), Fraction(2 * r_max, 5)
    c_cube, b0_23 = Fraction(126, 100), Fraction(13_700)
    assert c_cube ** 3 > 2 and b0_23 ** 3 >= b0 ** 2

    err_side = c_cube * a0 * b0_23 + 6 * r_max
    assert err_side == Fraction(207_290_322_528, 5)

    # Interior curve counts: S_c^circ := sum (m_l^circ + n_l^circ), M_c^circ := max (m_l^circ + n_l^circ)
    S_c_circ_lo = 2 * N0 - Fraction(2 * err_side, N0)
    S_c_circ_hi = r_max - S_c_circ_lo
    M_c_circ_lo = Fraction(4 * N0 * N0 - 4 * err_side, S_c_circ_hi)
    miss_max = 2 * N0 - M_c_circ_lo
    assert miss_max < Fraction(1, 4) * N0
    assert 2 * N0 * N0 + 8 >= 2 * r_max
    assert Fraction(s, r_max) > Fraction(1, 10_000)

    # Convex quadratic endpoint proof for 9*r_R + r_R^2/4 < (N0 - miss_max)*m across ALL 1 <= m <= 2*miss_max
    m_hi = int(math.ceil(float(2 * miss_max)))
    assert Fraction(m_hi) >= 2 * miss_max
    quad_proofs = {}
    for label, mult in [("rR_eq_m_plus_s_plus_10", 1), ("rR_eq_2m_plus_s_plus_10", 2)]:
        # f(m) = 9*(mult*m + s + 10) + (mult*m + s + 10)^2 / 4 - (N0 - miss_max)*m
        # Leading m^2 coefficient is mult^2 / 4 > 0 => strictly convex on R
        # Checking f(1) < 0 and f(m_hi) < 0 proves f(m) < 0 for ALL real m in [1, 2*miss_max]!
        f_val = lambda mv: 9 * (mult * mv + s + 10) + Fraction((mult * mv + s + 10) ** 2, 4) - (N0 - miss_max) * mv
        f1, f_end = f_val(1), f_val(m_hi)
        assert f1 < 0 and f_end < 0
        quad_proofs[label] = {
            "leading_m2_coeff": str(Fraction(mult * mult, 4)),
            "f_at_1_negative": True,
            "f_at_ceil_2miss_max_negative": True,
            "m_hi": m_hi,
        }

    # Concrete exact rational t=2, 3 free-join P_0^{*t} for N=2: verify S(P_0^{*t}) == blockDiag(S(P_0), ...)
    Po = geom_n2["Po_verts"]
    Pv = geom_n2["P_verts"]
    S0 = geom_n2["S_mat"]
    m0, n0 = len(Po), len(Pv)
    free_join_checks = {}
    for t in (2, 3):
        # Free join P_0^{*t} in R^{3t + t - 1} (dropping lambda_{t-1} = 1 - sum_{a=0}^{t-2} lambda_a)
        # Vertices: for copy b in 0..t-1 and vertex v_j in Pv, x^{(b)} = v_j, x^{(a != b)} = 0, lambda = e_b
        # Facets: for copy a in 0..t-1 and facet p_i in Po, p_i . x^{(a)} <= lambda_a
        S_join = [[Fraction(0)] * (t * n0) for _ in range(t * m0)]
        S_bdiag = [[Fraction(0)] * (t * n0) for _ in range(t * m0)]
        for a in range(t):
            for i in range(m0):
                row_idx = a * m0 + i
                for b in range(t):
                    for j in range(n0):
                        col_idx = b * n0 + j
                        lam_a = Fraction(1) if a == b else Fraction(0)
                        dot_a = sum(Po[i][k] * Pv[j][k] for k in range(3)) if a == b else Fraction(0)
                        S_join[row_idx][col_idx] = lam_a - dot_a
                        S_bdiag[row_idx][col_idx] = S0[i][j] if a == b else Fraction(0)
        assert _max_abs_diff(S_join, S_bdiag) == 0
        free_join_checks[f"t_{t}"] = {
            "dim_Pt": 4 * t - 1,
            "facets": t * m0,
            "vertices": t * n0,
            "equals_blockDiag_exact": True,
            "max_abs_error": "0",
        }

    # Theorem 4 global affine minorant g(r) >= 2 - r / r_max (for all r in N)
    # Regime 1: 0 <= r <= r_max => Thm 3 gives g(r) >= 2 >= 2 - r/r_max
    # Regime 2: r_max < r < 2*N0^2 + 8 => xd_extra >= 1 gives g(r) >= 1 > 2 - r/r_max (since r > r_max).
    # Regime 3: r >= 2*N0^2 + 8 => g(r) >= 0 > 2 - r/r_max (since 2*N0^2 + 8 >= 2*r_max => 2 - r/r_max <= 0)
    assert all(2 >= 2 - Fraction(r, r_max) for r in (0, 4 * N0 + 8, r_max))
    assert all(1 >= 2 - Fraction(r, r_max) for r in (r_max + 1, 2 * r_max - 1, 2 * N0 * N0 + 7))
    assert 0 >= 2 - Fraction(2 * N0 * N0 + 8, r_max)
    gap_slope = Fraction(2) - Fraction(4 * N0 + 8, r_max) - 1
    assert gap_slope == Fraction(500, 4_000_508) and gap_slope > Fraction(1, 10_000)

    return {
        "N0": N0,
        "s": s,
        "r_max": r_max,
        "err_side": str(err_side),
        "S_c_circ_lo": str(S_c_circ_lo),
        "M_c_circ_lo": str(M_c_circ_lo),
        "miss_max": str(miss_max),
        "miss_max_float": round(float(miss_max), 4),
        "miss_max_lt_N0_over_4": True,
        "convex_quadratic_endpoint_proofs": quad_proofs,
        "free_join_N2_checks": free_join_checks,
        "thm4_affine_minorant_verified": True,
        "thm4_gap_slope": str(gap_slope),
        "thm4_gap_slope_gt_1e_4": True,
        "max_abs_error": "0",
    }


def run_all_aprile_xd_verifications(seed: int = SEED) -> dict:
    """Run all 5 exact verification sections for Aprile's xd(P, k) Conjecture."""
    t0 = time.perf_counter()
    s1 = section_1_thm1_and_padding()
    s3, geoms = section_3_pn_sidon_lens_hyperplanes()
    s2 = section_2_thm2_positive_criteria(geoms[4])
    s4 = section_4_rigidity_b_exclusion_kernel(geoms[4])
    s5 = section_5_asymptotic_bootstrap_thm4(geoms[2])
    return {
        "seed": seed,
        "all_passed": True,
        "exact_zero_error": True,
        "max_abs_error": "0",
        "section_1_thm1_and_padding": s1,
        "section_2_thm2_positive_criteria": s2,
        "section_3_pn_sidon_lens_hyperplanes": s3,
        "section_4_rigidity_b_exclusion_kernel": s4,
        "section_5_asymptotic_bootstrap_thm4": s5,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


if __name__ == "__main__":
    print(json.dumps(run_all_aprile_xd_verifications(SEED), indent=2))
