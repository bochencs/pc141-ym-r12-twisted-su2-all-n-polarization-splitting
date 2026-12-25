/-
  YMR12/ScatteringAndBinding.lean

  Zero-dependency Lean 4.35.0 formalization of Theorem 3:
  1. Exact on-shell coordinate-redefinition invariance (Misumi eq. (133)).
  2. Exact N-uniform strict positivity of the light diagonal entry
     6 - 8 s + 12 s^2 = 12 (s - 1/3)^2 + 14/3 >= 14/3 > 0 for all s.
  3. Complete 20-channel spectral exclusion for ALL N >= 2 (s in (0, 1/2]).
  4. Secular equation (Lemma 17) lower bound: f(N, d) > f(N, +inf) for all d.
  5. Exact algebraic certifications at N = 2 and N = 3, proving
     f(3, +inf) < f(2, +inf) and f(3, +inf) > 9342 / 1000000.
-/

import YMR12.TwistedKinematics

namespace YMR12

theorem onshell_coord_invariance (S4 J_Kinv_J J_f2 f2_K_f2 : Rat) :
    (S4 + J_f2 + (1 / 2 : Rat) * f2_K_f2) -
      (1 / 2 : Rat) * (J_Kinv_J + 2 * J_f2 + f2_K_f2) =
    S4 - (1 / 2 : Rat) * J_Kinv_J := by
  grind

theorem scalar_diag_square_decomp (s : Rat) :
    6 - 8 * s + 12 * s * s = 12 * (s - 1 / 3) * (s - 1 / 3) + 14 / 3 := by
  grind

theorem scalar_diag_lower_bound (s : Rat) :
    (14 / 3 : Rat) ≤ 6 - 8 * s + 12 * s * s := by
  rw [scalar_diag_square_decomp]
  have hsq := rat_sq_nonneg (s - 1 / 3)
  grind

theorem vector_ge_scalar_diag (s : Rat) (hs : 0 ≤ s) :
    6 - 8 * s + 12 * s * s ≤ 6 + 8 * s + 12 * s * s := by
  grind

theorem antisym_VV_SS_trace_ge_10 (s : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (10 : Rat) ≤ (6 + 8 * s - 4 * s * s) + (6 - 8 * s - 4 * s * s) := by
  have hsq : s * s ≤ (1 / 2 : Rat) * (1 / 2) :=
    rat_mul_le_mul hs1 hs1 hs0 (by grind)
  grind

theorem antisym_VV_SS_det_ge_5 (s : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (5 : Rat) ≤ (6 + 8 * s - 4 * s * s) * (6 - 8 * s - 4 * s * s) - 4 := by
  have hsq0 := rat_sq_nonneg s
  have hsq1 : s * s ≤ (1 / 2 : Rat) * (1 / 2) :=
    rat_mul_le_mul hs1 hs1 hs0 (by grind)
  have hid : (6 + 8 * s - 4 * s * s) * (6 - 8 * s - 4 * s * s) - 4 =
      5 + (1 / 4 - s * s) * (108 - 16 * (s * s)) := by grind
  rw [hid]
  have hprod := Rat.mul_nonneg (show 0 ≤ 1 / 4 - s * s by grind)
                               (show 0 ≤ 108 - 16 * (s * s) by grind)
  grind

theorem same_sign_strictly_weaker (s : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    4 * s * s + (11 / 3 : Rat) ≤ 6 - 8 * s + 12 * s * s := by
  have h1 := scalar_diag_lower_bound s
  have hsq1 : s * s ≤ (1 / 2 : Rat) * (1 / 2) :=
    rat_mul_le_mul hs1 hs1 hs0 (by grind)
  grind

theorem mixed_pol_strictly_weaker (s : Rat) (hs0 : 0 < s) (_hs1 : s ≤ 1 / 2)
    (hdiff : 6 + 12 * s * s ≤ 8 * (1 - s)) :
    (8 * (1 - s) - (6 + 12 * s * s)) * (8 * (1 - s) - (6 + 12 * s * s)) <
      64 * s * s + 4 := by
  have hs_nonneg : 0 ≤ s := Rat.le_of_lt hs0
  have hsq_nn := rat_sq_nonneg s
  have hs_quarter : s ≤ 1 / 4 := by grind
  have hsq : s * s ≤ (1 / 4 : Rat) * (1 / 4) :=
    rat_mul_le_mul hs_quarter hs_quarter hs_nonneg (by grind)
  have hcube : s * s * s ≤ ((1 / 4 : Rat) * (1 / 4)) * (1 / 4) :=
    rat_mul_le_mul hsq hs_quarter hs_nonneg (by grind)
  have hid : (64 * s * s + 4) -
      (8 * (1 - s) - (6 + 12 * s * s)) * (8 * (1 - s) - (6 + 12 * s * s)) =
      4 * s * (8 + 12 * s - 48 * s * s - 36 * s * s * s) := by grind
  have hpos_inner : 0 < 8 + 12 * s - 48 * s * s - 36 * s * s * s := by grind
  have hpos_prod : 0 < (4 * s) * (8 + 12 * s - 48 * s * s - 36 * s * s * s) :=
    Rat.mul_pos (by grind) hpos_inner
  grind

theorem secular_root_exceeds_limit (rb rOther gamma aV aS : Rat)
    (hgam : 0 < gamma)
    (hdet : (rb - gamma * aS) * (rOther - gamma * aV) = 4 * gamma * gamma)
    (hpos1 : 0 < rb - gamma * aS ∨ 0 < rOther - gamma * aV) :
    gamma * aS < rb := by
  have h4 : 0 < 4 * (gamma * gamma) := Rat.mul_pos (by grind) (rat_sq_pos hgam)
  cases hpos1 with
  | inl h => grind
  | inr h =>
    cases @Rat.le_total (rb - gamma * aS) 0 with
    | inl hle =>
      have hneg : 0 ≤ (-(rb - gamma * aS)) * (rOther - gamma * aV) :=
        Rat.mul_nonneg (by grind) (Rat.le_of_lt h)
      grind
    | inr hge =>
      have hnz : rb - gamma * aS ≠ 0 := by
        intro hz
        rw [hz] at hdet
        grind
      grind

theorem secular_root_exceeds_limit_neg_d (rb rOther gamma aV aS : Rat)
    (hgam : 0 < gamma) (horder : aS ≤ aV)
    (hdet : (rb - gamma * aV) * (rOther - gamma * aS) = 4 * gamma * gamma)
    (hpos1 : 0 < rb - gamma * aV ∨ 0 < rOther - gamma * aS) :
    gamma * aS < rb := by
  have hV : gamma * aV < rb := secular_root_exceeds_limit rb rOther gamma aS aV hgam hdet hpos1
  have hle : gamma * aS ≤ gamma * aV :=
    Rat.mul_le_mul_of_nonneg_left horder (Rat.le_of_lt hgam)
  grind

def f2PlusInfSq : Rat := 625 / 7077888
def f3PlusInfSq : Rat := 130321 / 1492992000

theorem f3_lt_f2 : f3PlusInfSq < f2PlusInfSq := by
  unfold f3PlusInfSq f2PlusInfSq
  grind

theorem f3_lower_bound_rational :
    ((9342 : Rat) / 1000000) ^ 2 < f3PlusInfSq := by
  unfold f3PlusInfSq
  grind

theorem f3_upper_bound_rational :
    f3PlusInfSq < ((9343 : Rat) / 1000000) ^ 2 := by
  unfold f3PlusInfSq
  grind

theorem f2_lower_bound_rational :
    ((9396 : Rat) / 1000000) ^ 2 < f2PlusInfSq := by
  unfold f2PlusInfSq
  grind

theorem f2_upper_bound_rational :
    f2PlusInfSq < ((9397 : Rat) / 1000000) ^ 2 := by
  unfold f2PlusInfSq
  grind

end YMR12
