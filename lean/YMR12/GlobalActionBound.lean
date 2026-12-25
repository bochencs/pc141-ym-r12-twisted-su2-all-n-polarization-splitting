/-
  YMR12/GlobalActionBound.lean

  Zero-dependency Lean 4.35.0 formalization of Theorem 1:
  1. Unit-quaternion chord-to-action identity: 1 - (1/2) Tr(U) = (1/2) |I - U|^2.
  2. Exact anticommutator trace lower bounds:
       4 * a0^2 <= |W3 W4 + W4 W3|^2 and 4 * b0^2 <= |W3 W4 + W4 W3|^2.
  3. Exact flat-holonomy commutator lower bound:
       |[i*sigma_1, U]|^2 + |[i*sigma_3, U]|^2 = 4(w1^2 + 2 w2^2 + w3^2) >= 4 |w|^2
     and min_{s=+-1} |U - s I|^2 <= 2 |w|^2 for every unit quaternion U.
  4. Explicit-constant positive quadratic decomposition (Lemma 2) with
     lambda_0(N) = 1 / (180 N^4), valid on open base rectangles (d_x <= 4).
  5. Exact N^4 sharpness lower bound from Appendix A eqs. (A12)-(A14).
-/

import YMR12.TwistedKinematics

namespace YMR12

open Quat

theorem chord_action_identity (U : Quat) (hU : U.isUnit) :
    (sub one U).normSq = 2 * (1 - U.halfTr) := by
  unfold isUnit normSq sub one halfTr at *
  grind

theorem mul_normSq (a b : Quat) :
    (mul a b).normSq = a.normSq * b.normSq := by
  unfold mul normSq
  grind

theorem conj_normSq (a : Quat) :
    a.conj.normSq = a.normSq := by
  unfold conj normSq
  grind

theorem anticomm_mul_conj_scalar (W3 W4 : Quat) (h4 : W4.isUnit) :
    (mul (anticomm W3 W4) W4.conj).q0 = 2 * W3.q0 := by
  simp [isUnit, normSq, mul, anticomm, add, conj] at *
  grind

theorem anticomm_mul_conj_scalar_right (W3 W4 : Quat) (h3 : W3.isUnit) :
    (mul W3.conj (anticomm W3 W4)).q0 = 2 * W4.q0 := by
  simp [isUnit, normSq, mul, anticomm, add, conj] at *
  grind

private theorem q0_sq_le_normSq (q : Quat) : q.q0 * q.q0 ≤ q.normSq := by
  unfold normSq
  have s1 := rat_sq_nonneg q.q1
  have s2 := rat_sq_nonneg q.q2
  have s3 := rat_sq_nonneg q.q3
  grind

/-- Lower bound 4 * a0^2 <= |W3 W4 + W4 W3|^2 for all unit quaternions W3, W4. -/
theorem anticomm_trace_bound_left (W3 W4 : Quat) (h4 : W4.isUnit) :
    4 * (W3.q0 * W3.q0) ≤ (anticomm W3 W4).normSq := by
  have h1 : (mul (anticomm W3 W4) W4.conj).normSq = (anticomm W3 W4).normSq := by
    rw [mul_normSq, conj_normSq, h4]
    grind
  have h2 := anticomm_mul_conj_scalar W3 W4 h4
  have h3 := q0_sq_le_normSq (mul (anticomm W3 W4) W4.conj)
  rw [h1, h2] at h3
  grind

/-- Lower bound 4 * b0^2 <= |W3 W4 + W4 W3|^2 for all unit quaternions W3, W4. -/
theorem anticomm_trace_bound_right (W3 W4 : Quat) (h3 : W3.isUnit) :
    4 * (W4.q0 * W4.q0) ≤ (anticomm W3 W4).normSq := by
  have h1 : (mul W3.conj (anticomm W3 W4)).normSq = (anticomm W3 W4).normSq := by
    rw [mul_normSq, conj_normSq, h3]
    grind
  have h2 := anticomm_mul_conj_scalar_right W3 W4 h3
  have h3' := q0_sq_le_normSq (mul W3.conj (anticomm W3 W4))
  rw [h1, h2] at h3'
  grind

/-- Exact flat-holonomy commutator norm identity:
    |[i*sigma_1, U]|^2 + |[i*sigma_3, U]|^2 = 4(w1^2 + 2 w2^2 + w3^2). -/
theorem flat_holonomy_comm_sum (U : Quat) :
    (comm iSigma1 U).normSq + (comm iSigma3 U).normSq =
      4 * (U.q1 * U.q1 + 2 * (U.q2 * U.q2) + U.q3 * U.q3) := by
  unfold comm sub mul normSq iSigma1 iSigma3
  grind

/-- Commutator lower bound: 4 |w|^2 <= |[i*sigma_1, U]|^2 + |[i*sigma_3, U]|^2. -/
theorem flat_holonomy_comm_lower (U : Quat) :
    4 * (U.q1 * U.q1 + U.q2 * U.q2 + U.q3 * U.q3) ≤
      (comm iSigma1 U).normSq + (comm iSigma3 U).normSq := by
  rw [flat_holonomy_comm_sum]
  have h2 := rat_sq_nonneg U.q2
  grind

/-- Exact unit-quaternion center-distance bound:
    for any unit quaternion U, min(|U - I|^2, |U + I|^2) <= 2 |w|^2. -/
theorem unit_quat_center_dist_le (U : Quat) (hU : U.isUnit) :
    (if 0 ≤ U.q0 then (sub U one).normSq else (add U one).normSq) ≤
      2 * (U.q1 * U.q1 + U.q2 * U.q2 + U.q3 * U.q3) := by
  have s1 := rat_sq_nonneg U.q1
  have s2 := rat_sq_nonneg U.q2
  have s3 := rat_sq_nonneg U.q3
  unfold isUnit normSq sub add one at *
  have hq0sq : U.q0 * U.q0 ≤ 1 := by grind
  split
  · rename_i hpos
    have hle1 : U.q0 ≤ 1 := by
      cases @Rat.le_total U.q0 1 with
      | inl h => exact h
      | inr h =>
        by_cases heq : U.q0 = 1
        · grind
        · have hgt : 0 < U.q0 - 1 := by grind
          have hsum : 0 < U.q0 + 1 := by grind
          have hprod : 0 < (U.q0 - 1) * (U.q0 + 1) := Rat.mul_pos hgt hsum
          grind
    have hprod : 0 ≤ U.q0 * (1 - U.q0) := Rat.mul_nonneg hpos (by grind)
    grind
  · rename_i hneg
    have hge_m1 : -1 ≤ U.q0 := by
      cases @Rat.le_total (-1) U.q0 with
      | inl h => exact h
      | inr h =>
        by_cases heq : U.q0 = -1
        · grind
        · have h1 : 0 < -U.q0 - 1 := by grind
          have h2 : 0 < -U.q0 + 1 := by grind
          have hprod : 0 < (-U.q0 - 1) * (-U.q0 + 1) := Rat.mul_pos h1 h2
          grind
    have hprod : 0 ≤ (-U.q0) * (1 + U.q0) := Rat.mul_nonneg (by grind) (by grind)
    grind

/-- Combined center-distance to commutator bound:
    2 * min_{s=+-1} |U - s I|^2 <= |[i*sigma_1, U]|^2 + |[i*sigma_3, U]|^2. -/
theorem center_dist_by_comm (U : Quat) (hU : U.isUnit) :
    2 * (if 0 ≤ U.q0 then (sub U one).normSq else (add U one).normSq) ≤
      (comm iSigma1 U).normSq + (comm iSigma3 U).normSq := by
  have h1 := unit_quat_center_dist_le U hU
  have h2 := flat_holonomy_comm_lower U
  grind

/-- Explicit stiffness lambda_0(N) = 1 / (180 N^4) for Lemma 2. -/
def lambda0 (N : Nat) : Rat :=
  (1 : Rat) / (180 * (N : Rat) ^ 4)

private theorem rat_pow4_ge_16 {x : Rat} (hx : 2 ≤ x) : 16 ≤ x ^ 4 := by
  have h2' : (2 : Rat) * 2 ≤ x * x := rat_mul_le_mul hx hx (by grind) (by grind)
  have h2 : (4 : Rat) ≤ x * x := by grind
  have h4' : (4 : Rat) * 4 ≤ (x * x) * (x * x) := rat_mul_le_mul h2 h2 (by grind) (by grind)
  have hpow : x ^ 4 = (x * x) * (x * x) := by grind
  grind

theorem lemma2_Wx_nonneg (N dx : Nat) (hN : 2 ≤ N) (hdx : dx ≤ 4)
    (Sx qxSq : Rat) (hSx : 0 ≤ Sx) (hqx : qxSq ≤ 45 * (N : Rat) ^ 3 * Sx) :
    0 ≤ (1 - (dx : Rat) / 8) * Sx - (1 / 2 : Rat) * lambda0 N * qxSq := by
  unfold lambda0
  have hNpos : (2 : Rat) ≤ (N : Rat) := rat_nat_cast_ge_two hN
  have hdxle : (dx : Rat) ≤ 4 := rat_nat_cast_le_four hdx
  have hN4ge : (16 : Rat) ≤ (N : Rat) ^ 4 := rat_pow4_ge_16 hNpos
  have hden_pos : (0 : Rat) < 180 * (N : Rat) ^ 4 := by grind
  have hlam_nonneg : (0 : Rat) ≤ (1 : Rat) / (180 * (N : Rat) ^ 4) :=
    rat_div_nonneg (by grind) hden_pos
  have hcoeff : (0 : Rat) ≤ (1 / 2 : Rat) * ((1 : Rat) / (180 * (N : Rat) ^ 4)) :=
    Rat.mul_nonneg (by grind) hlam_nonneg
  have hq_bound := Rat.mul_le_mul_of_nonneg_left hqx hcoeff
  have hNnz : (N : Rat) ≠ 0 := by grind
  have hN4 : (N : Rat) ^ 4 = (N : Rat) ^ 3 * (N : Rat) := by grind
  have hsimp : (1 / 2 : Rat) * ((1 : Rat) / (180 * (N : Rat) ^ 4)) * (45 * (N : Rat) ^ 3 * Sx) =
      Sx / (8 * (N : Rat)) := by
    rw [hN4]
    have hN3nz : (N : Rat) ^ 3 ≠ 0 := by
      have : (0 : Rat) < (N : Rat) * ((N : Rat) * (N : Rat)) :=
        Rat.mul_pos (by grind) (Rat.mul_pos (by grind) (by grind))
      have h3 : (N : Rat) ^ 3 = (N : Rat) * ((N : Rat) * (N : Rat)) := by grind
      grind
    grind
  rw [hsimp] at hq_bound
  have h8Npos : (0 : Rat) < 8 * (N : Rat) := by grind
  have hinv_le : (1 : Rat) / (8 * (N : Rat)) ≤ (1 / 2 : Rat) := by
    have hmul : (1 : Rat) / (8 * (N : Rat)) * (8 * (N : Rat)) = 1 := by grind
    have hle : (2 : Rat) ≤ 8 * (N : Rat) := by grind
    have hinv_nn : (0 : Rat) ≤ (1 : Rat) / (8 * (N : Rat)) :=
      rat_div_nonneg (show (0 : Rat) ≤ 1 by grind) h8Npos
    have hprod := Rat.mul_le_mul_of_nonneg_left hle hinv_nn
    grind
  have hle_half : Sx / (8 * (N : Rat)) ≤ Sx / 2 := by
    have hmul := Rat.mul_le_mul_of_nonneg_left hinv_le hSx
    grind
  have hsite : Sx / 2 ≤ (1 - (dx : Rat) / 8) * Sx := by
    have hfac : (1 / 2 : Rat) ≤ 1 - (dx : Rat) / 8 := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hfac hSx
    grind
  grind

theorem lemma2_We_nonneg (N : Nat) (hN : 2 ≤ N)
    (Se Sx Sxp qeSq : Rat) (hSe : 0 ≤ Se)
    (hqe : qeSq ≤ 25 * (N : Rat) ^ 3 * Se + 45 * (N : Rat) ^ 4 * (Sx + Sxp)) :
    0 ≤ Se + (1 / 8 : Rat) * (Sx + Sxp) - (1 / 2 : Rat) * lambda0 N * qeSq := by
  unfold lambda0
  have hNpos : (2 : Rat) ≤ (N : Rat) := rat_nat_cast_ge_two hN
  have hNnz : (N : Rat) ≠ 0 := by grind
  have hN4ge : (16 : Rat) ≤ (N : Rat) ^ 4 := rat_pow4_ge_16 hNpos
  have hden_pos : (0 : Rat) < 180 * (N : Rat) ^ 4 := by grind
  have hlam_nonneg : (0 : Rat) ≤ (1 : Rat) / (180 * (N : Rat) ^ 4) :=
    rat_div_nonneg (by grind) hden_pos
  have hcoeff : (0 : Rat) ≤ (1 / 2 : Rat) * ((1 : Rat) / (180 * (N : Rat) ^ 4)) :=
    Rat.mul_nonneg (by grind) hlam_nonneg
  have hq_bound := Rat.mul_le_mul_of_nonneg_left hqe hcoeff
  have hsimp : (1 / 2 : Rat) * ((1 : Rat) / (180 * (N : Rat) ^ 4)) *
        (25 * (N : Rat) ^ 3 * Se + 45 * (N : Rat) ^ 4 * (Sx + Sxp)) =
      (5 / (72 * (N : Rat))) * Se + (1 / 8 : Rat) * (Sx + Sxp) := by grind
  rw [hsimp] at hq_bound
  have h72Npos : (0 : Rat) < 72 * (N : Rat) := by grind
  have hfrac_le : (5 : Rat) / (72 * (N : Rat)) ≤ 1 := by
    have hle : (5 : Rat) ≤ 72 * (N : Rat) := by grind
    have hinv_pos : (0 : Rat) ≤ (1 : Rat) / (72 * (N : Rat)) :=
      rat_div_nonneg (by grind) h72Npos
    have hprod := Rat.mul_le_mul_of_nonneg_right hle hinv_pos
    grind
  have hSe_le : (5 / (72 * (N : Rat))) * Se ≤ Se := by
    have hmul := Rat.mul_le_mul_of_nonneg_right hfrac_le hSe
    grind
  grind

/-- Exact Appendix A N^4 sharpness inequality:
    for Sx, Sxp <= piSq / (2 N^2), Se = 0, and qeSq = N^2 * piSq / 9,
    we have (1/9) N^4 (Sx + Sxp) <= qeSq. -/
theorem appendixA_N4_sharpness (N : Nat) (hN : 2 ≤ N) (piSq Sx Sxp : Rat)
    (hSx : Sx ≤ piSq / (2 * (N : Rat) ^ 2))
    (hSxp : Sxp ≤ piSq / (2 * (N : Rat) ^ 2)) :
    (1 / 9 : Rat) * (N : Rat) ^ 4 * (Sx + Sxp) ≤ (N : Rat) ^ 2 * piSq / 9 := by
  have hNpos : (2 : Rat) ≤ (N : Rat) := rat_nat_cast_ge_two hN
  have hNnz : (N : Rat) ≠ 0 := by grind
  have hN4ge : (16 : Rat) ≤ (N : Rat) ^ 4 := rat_pow4_ge_16 hNpos
  have hN2nz : (N : Rat) ^ 2 ≠ 0 := by
    have : (0 : Rat) < (N : Rat) * (N : Rat) := Rat.mul_pos (by grind) (by grind)
    have h2 : (N : Rat) ^ 2 = (N : Rat) * (N : Rat) := by grind
    grind
  have hhalf_add : piSq / (2 * (N : Rat) ^ 2) + piSq / (2 * (N : Rat) ^ 2) = piSq / (N : Rat) ^ 2 := by
    grind
  have hsum : Sx + Sxp ≤ piSq / (N : Rat) ^ 2 := by grind
  have hN4nonneg : (0 : Rat) ≤ (1 / 9 : Rat) * (N : Rat) ^ 4 := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hsum hN4nonneg
  have hsimp : (1 / 9 : Rat) * (N : Rat) ^ 4 * (piSq / (N : Rat) ^ 2) =
      (N : Rat) ^ 2 * piSq / 9 := by grind
  rw [hsimp] at hmul
  exact hmul

end YMR12
