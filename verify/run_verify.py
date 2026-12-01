"""
Standalone verification runner for AprileXd.
Executes exact rational / symbolic / LP checks in `aprile_xd_verify.py`
and exits non-zero if any check fails.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import aprile_xd_verify as av


def main() -> int:
    summary = av.run_all_aprile_xd_verifications(seed=av.SEED)
    s5 = summary["section_5_asymptotic_bootstrap_thm4"]
    print(
        json.dumps(
            {
                "seed": summary["seed"],
                "all_passed": summary["all_passed"],
                "exact_zero_error": summary["exact_zero_error"],
                "max_abs_error": summary["max_abs_error"],
                "N0": s5["N0"],
                "s": s5["s"],
                "r_max": s5["r_max"],
                "err_side": s5["err_side"],
                "thm4_gap_slope": s5["thm4_gap_slope"],
                "thm4_gap_slope_gt_1e_4": s5["thm4_gap_slope_gt_1e_4"],
            },
            indent=2,
        )
    )
    if not (summary["all_passed"] and summary["exact_zero_error"] and summary["max_abs_error"] == "0"):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
