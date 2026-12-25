/-
  YMR12/TwistedKinematics.lean

  Zero-dependency Lean 4.35.0 formalization of:
  1. Rational order/algebra helpers over core `Rat`.
  2. Exact rational quaternion / SU(2) algebra and twist-eater transition matrices
     Gamma_3 = i*sigma_1, Gamma_4 = i*sigma_3.
  3. Exact adjoint center characters (+,-), (-,-), (-,+) showing absence of
     compact zero modes under one unit of magnetic 't Hooft flux.
  4. On-shell dispersion algebraic identities:
       cosh(omega_0) + cos(pi/N) = 2,
     exact on-shell vanishing of the color-1 gluon tadpole difference,
     and exact on-shell 2-line reduction of the 1-loop polarization splitting.
-/

namespace YMR12

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  cases @Rat.le_total 0 a with
  | inl h => exact Rat.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by grind
    have hp : 0 ≤ (-a) * (-a) := Rat.mul_nonneg hn hn
    grind

theorem rat_sq_pos {a : Rat} (ha : 0 < a) : 0 < a * a :=
  Rat.mul_pos ha ha

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_mul_le_mul {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left hcd hb
  grind

theorem rat_nat_cast_ge_two {N : Nat} (hN : 2 ≤ N) : (2 : Rat) ≤ (N : Rat) := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => grind
      | succ r =>
        have hprev : (2 : Rat) ≤ ((r + 2 : Nat) : Rat) := ih (by omega)
        have hstep : ((r + 3 : Nat) : Rat) = ((r + 2 : Nat) : Rat) + 1 := by
          grind
        grind

theorem rat_nat_cast_le_four {dx : Nat} (hdx : dx ≤ 4) : (dx : Rat) ≤ 4 := by
  have : dx = 0 ∨ dx = 1 ∨ dx = 2 ∨ dx = 3 ∨ dx = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> grind

/-- Exact rational quaternion representing q0*I + q1*(i*sigma_1) + q2*(i*sigma_2) + q3*(i*sigma_3). -/
structure Quat where
  q0 : Rat
  q1 : Rat
  q2 : Rat
  q3 : Rat
  deriving DecidableEq, Repr

namespace Quat

def one : Quat := ⟨1, 0, 0, 0⟩
def negOne : Quat := ⟨-1, 0, 0, 0⟩
def iSigma1 : Quat := ⟨0, 1, 0, 0⟩
def iSigma2 : Quat := ⟨0, 0, 1, 0⟩
def iSigma3 : Quat := ⟨0, 0, 0, 1⟩

def add (a b : Quat) : Quat :=
  ⟨a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3⟩

def sub (a b : Quat) : Quat :=
  ⟨a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2, a.q3 - b.q3⟩

def neg (a : Quat) : Quat :=
  ⟨-a.q0, -a.q1, -a.q2, -a.q3⟩

/-- Quaternion multiplication with (i*sigma_a)(i*sigma_b) = -delta_{ab} I - eps_{abc}(i*sigma_c). -/
def mul (a b : Quat) : Quat :=
  ⟨a.q0 * b.q0 - a.q1 * b.q1 - a.q2 * b.q2 - a.q3 * b.q3,
   a.q0 * b.q1 + a.q1 * b.q0 - a.q2 * b.q3 + a.q3 * b.q2,
   a.q0 * b.q2 + a.q1 * b.q3 + a.q2 * b.q0 - a.q3 * b.q1,
   a.q0 * b.q3 - a.q1 * b.q2 + a.q2 * b.q1 + a.q3 * b.q0⟩

def conj (a : Quat) : Quat :=
  ⟨a.q0, -a.q1, -a.q2, -a.q3⟩

/-- Normalized squared quaternion norm |M|^2 = (1/2) Tr(M^dag M). -/
def normSq (a : Quat) : Rat :=
  a.q0 * a.q0 + a.q1 * a.q1 + a.q2 * a.q2 + a.q3 * a.q3

/-- Half-trace (1/2) Tr(M) = q0. -/
def halfTr (a : Quat) : Rat := a.q0

def comm (a b : Quat) : Quat := sub (mul a b) (mul b a)
def anticomm (a b : Quat) : Quat := add (mul a b) (mul b a)

def isUnit (a : Quat) : Prop := a.normSq = 1

theorem gamma3_sq : mul iSigma1 iSigma1 = negOne := by
  simp [mul, iSigma1, negOne]; grind

theorem gamma4_sq : mul iSigma3 iSigma3 = negOne := by
  simp [mul, iSigma3, negOne]; grind

/-- Twist-eater anticommutation: Gamma_3 * Gamma_4 = - Gamma_4 * Gamma_3. -/
theorem twist_eater_anticomm : mul iSigma1 iSigma3 = neg (mul iSigma3 iSigma1) := by
  simp [mul, neg, iSigma1, iSigma3]; grind

theorem twist_eater_anticomm_zero : anticomm iSigma1 iSigma3 = ⟨0, 0, 0, 0⟩ := by
  simp [anticomm, add, mul, iSigma1, iSigma3]; grind

/-- Adjoint action of Gamma_3 = i*sigma_1 on Pauli generators. -/
theorem conj_gamma3_s1 : mul (mul iSigma1 iSigma1) (conj iSigma1) = iSigma1 := by
  simp [mul, conj, iSigma1]; grind

theorem conj_gamma3_s2 : mul (mul iSigma1 iSigma2) (conj iSigma1) = neg iSigma2 := by
  simp [mul, conj, neg, iSigma1, iSigma2]; grind

theorem conj_gamma3_s3 : mul (mul iSigma1 iSigma3) (conj iSigma1) = neg iSigma3 := by
  simp [mul, conj, neg, iSigma1, iSigma3]; grind

/-- Adjoint action of Gamma_4 = i*sigma_3 on Pauli generators. -/
theorem conj_gamma4_s1 : mul (mul iSigma3 iSigma1) (conj iSigma3) = neg iSigma1 := by
  simp [mul, conj, neg, iSigma1, iSigma3]; grind

theorem conj_gamma4_s2 : mul (mul iSigma3 iSigma2) (conj iSigma3) = neg iSigma2 := by
  simp [mul, conj, neg, iSigma2, iSigma3]; grind

theorem conj_gamma4_s3 : mul (mul iSigma3 iSigma3) (conj iSigma3) = iSigma3 := by
  simp [mul, conj, iSigma3]; grind

/-- Center characters for colors 1, 2, 3 under (Gamma_3, Gamma_4):
    color 1 -> (+1, -1) -> compact shift (0, 1/2),
    color 2 -> (-1, -1) -> compact shift (1/2, 1/2),
    color 3 -> (-1, +1) -> compact shift (1/2, 0).
    No color has trivial character (+1, +1), removing all compact adjoint zero modes. -/
def centerChar : Fin 3 → Int × Int
  | ⟨0, _⟩ => (1, -1)
  | ⟨1, _⟩ => (-1, -1)
  | ⟨2, _⟩ => (-1, 1)

theorem no_trivial_center_char (c : Fin 3) : centerChar c ≠ (1, 1) := by
  match c with
  | ⟨0, _⟩ => simp [centerChar]
  | ⟨1, _⟩ => simp [centerChar]
  | ⟨2, _⟩ => simp [centerChar]

end Quat

/-- Exact on-shell dispersion relation cosh(omega_0) + cos(pi/N) = 2. -/
theorem onshell_cosh_plus_cos (cw cp s : Rat)
    (h1 : cw = 1 + 2 * s) (h2 : cp = 1 - 2 * s) :
    cw + cp = 2 := by
  rw [h1, h2]
  grind

/-- Exact on-shell vanishing of the color-1 gluon tadpole difference coefficient:
    1 - (1/2)(cosh(omega_0) + cos(pi/N)) = 0. -/
theorem color1_tadpole_onshell_zero (cw cp s : Rat)
    (h1 : cw = 1 + 2 * s) (h2 : cp = 1 - 2 * s) :
    1 - (1 / 2 : Rat) * (cw + cp) = 0 := by
  have h := onshell_cosh_plus_cos cw cp s h1 h2
  rw [h]
  grind

/-- Exact on-shell combination of color-2,3 gluon tadpole and ghost tadpole coefficients:
    11/6 + (1/2)(cosh(omega_0) + cos(pi/N)) - 1/3 = 5/2. -/
theorem color23_tadpole_onshell_coeff (cw cp s : Rat)
    (h1 : cw = 1 + 2 * s) (h2 : cp = 1 - 2 * s) :
    (11 / 6 : Rat) + (1 / 2 : Rat) * (cw + cp) - (1 / 3 : Rat) = (5 / 2 : Rat) := by
  have h := onshell_cosh_plus_cos cw cp s h1 h2
  rw [h]
  grind

/-- Exact on-shell reduction of the bubble (cos 2q_2 - cos 2q_3) coefficient:
    2 + (1/2)(cosh(omega_0) + cos(pi/N)) = 3. -/
theorem bubble_cos2_onshell_coeff (cw cp s : Rat)
    (h1 : cw = 1 + 2 * s) (h2 : cp = 1 - 2 * s) :
    (2 : Rat) + (1 / 2 : Rat) * (cw + cp) = 3 := by
  have h := onshell_cosh_plus_cos cw cp s h1 h2
  rw [h]
  grind

/-- Exact algebraic equivalence between the trigonometric bubble numerator and
    the (u_3 - u_2) / (u_3^2 - u_2^2) decomposition, where c_i = 1 - 2 u_i
    and sin^2(q_i) = 4 u_i (1 - u_i). -/
theorem bubble_main_u4_identity (u2 u3 : Rat) :
    let c2 := 1 - 2 * u2
    let c3 := 1 - 2 * u3
    let s2sq := 4 * u2 * (1 - u2)
    let s3sq := 4 * u3 * (1 - u3)
    (-5 : Rat) * (s2sq - s3sq) - 2 * (c2 - c3) =
      16 * (u3 - u2) - 20 * (u3 * u3 - u2 * u2) := by
  dsimp only
  grind

/-- Exact rewrite of 5(c2 - c3) - 20(u3^2 - u2^2) into -5(c2 - c3) + (5/2)(cos 2q2 - cos 2q3),
    where cos(2q_i) = 2 c_i^2 - 1 and u_i = (1 - c_i)/2. -/
theorem bubble_G5_rewrite (c2 c3 : Rat) :
    let u2 := (1 - c2) / 2
    let u3 := (1 - c3) / 2
    let cos2_2 := 2 * c2 * c2 - 1
    let cos2_3 := 2 * c3 * c3 - 1
    (5 : Rat) * (c2 - c3) - 20 * (u3 * u3 - u2 * u2) =
      -5 * (c2 - c3) + (5 / 2 : Rat) * (cos2_2 - cos2_3) := by
  dsimp only
  grind

end YMR12
