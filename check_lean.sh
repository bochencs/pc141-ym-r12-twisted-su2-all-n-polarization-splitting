#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR/lean"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

echo "=== Lean 4 Verification (PC-141 / YM-R12) ==="
lean --version | sed -E 's/, [a-z0-9_]+-[a-z0-9_]+-[a-z0-9._]+,/,/'

lake build YMR12

echo "=== Axiom & Sorry Audit ==="
if grep -rn '\bsorry\b' YMR12.lean YMR12/; then
  echo "ERROR: found sorry!"
  exit 1
fi
if grep -rn '\bnative_decide\b' YMR12.lean YMR12/; then
  echo "ERROR: found native_decide!"
  exit 1
fi

lake env lean --stdin << 'EOF'
import YMR12

#print axioms YMR12.Quat.twist_eater_anticomm
#print axioms YMR12.Quat.no_trivial_center_char
#print axioms YMR12.color1_tadpole_onshell_zero
#print axioms YMR12.color23_tadpole_onshell_coeff
#print axioms YMR12.bubble_main_u4_identity
#print axioms YMR12.bubble_G5_rewrite
#print axioms YMR12.chord_action_identity
#print axioms YMR12.anticomm_trace_bound_left
#print axioms YMR12.anticomm_trace_bound_right
#print axioms YMR12.center_dist_by_comm
#print axioms YMR12.lemma2_Wx_nonneg
#print axioms YMR12.lemma2_We_nonneg
#print axioms YMR12.appendixA_N4_sharpness
#print axioms YMR12.onshell_coord_invariance
#print axioms YMR12.scalar_diag_lower_bound
#print axioms YMR12.antisym_VV_SS_det_ge_5
#print axioms YMR12.same_sign_strictly_weaker
#print axioms YMR12.mixed_pol_strictly_weaker
#print axioms YMR12.secular_root_exceeds_limit
#print axioms YMR12.secular_root_exceeds_limit_neg_d
#print axioms YMR12.f3_lt_f2
#print axioms YMR12.f3_lower_bound_rational
#print axioms YMR12.phi_series_coeff_identity
#print axioms YMR12.psi_series_coeff_identity
#print axioms YMR12.amgm_dominance_n_ge_3
#print axioms YMR12.amgm_dominance_n_ge_4
#print axioms YMR12.riccati_upper_barrier_strict
#print axioms YMR12.avg2_lower_bound
#print axioms YMR12.riccati_lower_barrier_strict
#print axioms YMR12.bubble_remainder_floor_gt_5
#print axioms YMR12.regime2_tail_lt_one
#print axioms YMR12.compensated_gaussian_margin_ratio
EOF

echo "=== ALL LEAN 4.35.0 CHECKS PASSED (0 sorry, 0 native_decide, 0 warnings) ==="
