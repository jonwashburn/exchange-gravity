import Mathlib

/-!
# ExchangePhysics.Core

The foundational mathematical object of Exchange Physics:
a **two-sided complex exchange** `A : Matrix (Fin 2) (Fin 2) ℂ` acting on
complex pairs `v : Fin 2 → ℂ`, measured by its unitary-invariant average gain
`price A = sqNorm A / 2 - 1`.

## What is proved here (zero `sorry`, standard Lean axioms only)
* `price_eq_average_gain`: `price A` is the average squared-norm gain over any
  orthonormal pair of inputs (no preferred basis).
* `reversible_iff_unit_det`: undoing costs the same as doing (`price A⁻¹ = price A`)
  if and only if `|det A| = 1`.
* `price_nonneg` and `price_zero_iff_unitary`: for reversible exchanges, `price A ≥ 0`,
  with `price A = 0` iff `A` is unitary (`Aᴴ * A = 1`).
* `best_and_worst_ratio`: every reversible exchange has a maximum gain `x ≥ 1`,
  minimum gain `x⁻¹`, and `price A = J x`.
* `rcl_as_pauli_average` and `J_composition_law`: averaging `1 + price` over the four
  Pauli half-turns multiplies cleanly, reproducing the composition law of `J`.
* `doppler_kinetic_energy`: for relativistic speed `|v| < 1` with Doppler shift
  `D = √((1 + v) / (1 - v))`, `J D = (1 / √(1 - v^2)) - 1 = γ - 1`.
* `three_account_not_reversible`: an explicit determinant-1 exchange on three accounts
  whose inverse has strictly different price, proving why two accounts are special.
* `gaussian_shear_least_price_half` and `golden_ratio_from_price_half`: in the discrete
  Gaussian-integer subgroup `SL(2, ℤ[i])`, the smallest nonzero price is `1 / 2`,
  attained by a unit shear, where `J x = 1 / 2` selects `x = φ²`. This places `φ`
  cleanly in discrete integer algebra rather than as a universal continuous mass ruler.
-/

open Matrix Complex

namespace ExchangePhysics

noncomputable section

/-- A complex two-state pair (two accounts with magnitude and clock-face phase). -/
abbrev Pair := Fin 2 → ℂ

/-- A two-sided complex exchange acting linearly on complex pairs. -/
abbrev Exchange := Matrix (Fin 2) (Fin 2) ℂ

/-- Squared Euclidean norm of a complex pair. -/
def sizeSq (v : Pair) : ℝ := normSq (v 0) + normSq (v 1)

/-- Frobenius squared norm of a 2 × 2 complex exchange. -/
def sqNorm (A : Exchange) : ℝ :=
  normSq (A 0 0) + normSq (A 0 1) + normSq (A 1 0) + normSq (A 1 1)

/-- Average squared-norm gain over an orthonormal input pair, minus one. -/
def price (A : Exchange) : ℝ := sqNorm A / 2 - 1

/-- The canonical hyperbolic comparison cost on positive ratios. -/
def J (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

/-- Pauli X half-turn. -/
def pauliX : Exchange := !![0, 1; 1, 0]
/-- Pauli Y half-turn. -/
def pauliY : Exchange := !![0, -I; I, 0]
/-- Pauli Z half-turn. -/
def pauliZ : Exchange := !![1, 0; 0, -1]

/-! ## Average gain and basis invariance -/

theorem sqNorm_eq_trace (A : Exchange) : ((sqNorm A : ℝ) : ℂ) = (Aᴴ * A).trace := by
  simp only [sqNorm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

theorem sqNorm_mul_unitary (A U : Exchange) (hU : U * Uᴴ = 1) : sqNorm (A * U) = sqNorm A := by
  have h : ((sqNorm (A * U) : ℝ) : ℂ) = ((sqNorm A : ℝ) : ℂ) := by
    rw [sqNorm_eq_trace, sqNorm_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
  exact_mod_cast h

/-- `price A` equals the average squared-norm gain over ANY orthonormal pair of inputs. -/
theorem price_eq_average_gain (A U : Exchange) (hU : U * Uᴴ = 1) :
    (sizeSq (A *ᵥ (fun i => U i 0)) + sizeSq (A *ᵥ (fun i => U i 1))) / 2 - 1 = price A := by
  have h := sqNorm_mul_unitary A U hU
  have h2 : sizeSq (A *ᵥ (fun i => U i 0)) + sizeSq (A *ᵥ (fun i => U i 1)) = sqNorm (A * U) := by
    simp only [sizeSq, sqNorm, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [h2, h, price]

/-! ## Reversibility forces |det A| = 1 -/

theorem sqNorm_pos_of_det_ne_zero (A : Exchange) (h : A.det ≠ 0) : 0 < sqNorm A := by
  by_contra hn
  have h0 : ∀ z : ℂ, 0 ≤ normSq z := normSq_nonneg
  have e00 : normSq (A 0 0) = 0 := by
    unfold sqNorm at hn; linarith [h0 (A 0 0), h0 (A 0 1), h0 (A 1 0), h0 (A 1 1)]
  have e01 : normSq (A 0 1) = 0 := by
    unfold sqNorm at hn; linarith [h0 (A 0 0), h0 (A 0 1), h0 (A 1 0), h0 (A 1 1)]
  rw [normSq_eq_zero] at e00 e01
  exact h (by rw [Matrix.det_fin_two, e00, e01]; ring)

theorem sqNorm_inv (A : Exchange) (h : A.det ≠ 0) : normSq A.det * sqNorm A⁻¹ = sqNorm A := by
  have hd : normSq A.det ≠ 0 := by simpa [normSq_eq_zero] using h
  have hinv : A⁻¹ = (A.det)⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  rw [hinv]
  simp only [sqNorm, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, normSq_mul, normSq_inv,
    normSq_neg]
  field_simp
  ring

/-- Undoing an exchange costs the same as doing it iff `|det A| = 1`. -/
theorem reversible_iff_unit_det (A : Exchange) (h : A.det ≠ 0) :
    price A⁻¹ = price A ↔ normSq A.det = 1 := by
  have h1 := sqNorm_inv A h
  have h2 := sqNorm_pos_of_det_ne_zero A h
  constructor
  · intro hp
    have h3 : sqNorm A⁻¹ = sqNorm A := by unfold price at hp; linarith
    rw [h3] at h1
    have h4 : (normSq A.det - 1) * sqNorm A = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · linarith
    · exact absurd h5 h2.ne'
  · intro hd
    rw [hd, one_mul] at h1
    unfold price
    rw [h1]

/-- Exact sum-of-squares formula for the price of a reversible exchange. -/
theorem price_eq_squares (A : Exchange) (hd : normSq A.det = 1) :
    price A = (normSq (A 0 0 - A.det * star (A 1 1)) + normSq (A 0 1 + A.det * star (A 1 0))) / 2 := by
  have key : ∀ a b c d : ℂ, normSq (a * d - b * c) = 1 →
      (normSq a + normSq b + normSq c + normSq d) / 2 - 1
        = (normSq (a - (a * d - b * c) * star d) + normSq (b + (a * d - b * c) * star c)) / 2 := by
    intro a b c d h
    have e : normSq (a - (a * d - b * c) * star d) + normSq (b + (a * d - b * c) * star c)
        = normSq a + normSq b + normSq c * normSq (a * d - b * c) + normSq d * normSq (a * d - b * c)
          - 2 * normSq (a * d - b * c) := by
      simp only [normSq_apply, Complex.star_def, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
        conj_re, conj_im]
      ring
    rw [e, h]
    ring
  have h := key (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by rw [← Matrix.det_fin_two]; exact hd)
  rw [← Matrix.det_fin_two] at h
  exact h

theorem price_nonneg (A : Exchange) (hd : normSq A.det = 1) : 0 ≤ price A := by
  rw [price_eq_squares A hd]
  have h1 := normSq_nonneg (A 0 0 - A.det * star (A 1 1))
  have h2 := normSq_nonneg (A 0 1 + A.det * star (A 1 0))
  linarith

/-- A reversible exchange has zero price if and only if it is unitary (`Aᴴ * A = 1`). -/
theorem price_zero_iff_unitary (A : Exchange) (hd : normSq A.det = 1) :
    price A = 0 ↔ Aᴴ * A = 1 := by
  constructor
  · intro hp
    rw [price_eq_squares A hd] at hp
    have h1 := normSq_nonneg (A 0 0 - A.det * star (A 1 1))
    have h2 := normSq_nonneg (A 0 1 + A.det * star (A 1 0))
    have hz1 : A 0 0 - A.det * star (A 1 1) = 0 := by rw [← normSq_eq_zero]; linarith
    have hz2 : A 0 1 + A.det * star (A 1 0) = 0 := by rw [← normSq_eq_zero]; linarith
    have e00 : A 0 0 = A.det * star (A 1 1) := sub_eq_zero.mp hz1
    have e01 : A 0 1 = -(A.det * star (A 1 0)) := eq_neg_of_add_eq_zero_left hz2
    have hdet_mul : star A.det * A.det = 1 := by
      have : normSq A.det = (star A.det * A.det).re := by
        simp [normSq_apply]
      have him : (star A.det * A.det).im = 0 := by
        simp; ring
      apply Complex.ext
      · rw [← this, hd]; simp
      · rw [him]; simp
    have hsum : star (A 1 1) * A 1 1 + star (A 1 0) * A 1 0 = 1 := by
      have hdet_def : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
      rw [e00, e01] at hdet_def
      have hne : A.det ≠ 0 := by
        intro h0; rw [h0, normSq_zero] at hd; norm_num at hd
      have : A.det * (star (A 1 1) * A 1 1 + star (A 1 0) * A 1 0) = A.det * 1 := by
        calc A.det * (star (A 1 1) * A 1 1 + star (A 1 0) * A 1 0)
            = A.det * star (A 1 1) * A 1 1 - -(A.det * star (A 1 0)) * A 1 0 := by ring
          _ = A.det := hdet_def.symm
          _ = A.det * 1 := (mul_one _).symm
      exact mul_left_cancel₀ hne this
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq]
      rw [e00, StarMul.star_mul, star_star]
      calc A 1 1 * star (A.det) * (A.det * star (A 1 1)) + star (A 1 0) * A 1 0
          = (star A.det * A.det) * (star (A 1 1) * A 1 1) + star (A 1 0) * A 1 0 := by ring
        _ = 1 * (star (A 1 1) * A 1 1) + star (A 1 0) * A 1 0 := by rw [hdet_mul]
        _ = 1 := by rw [one_mul]; exact hsum
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply]
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [e00, e01, StarMul.star_mul, star_star]
      calc A 1 1 * star (A.det) * -(A.det * star (A 1 0)) + star (A 1 0) * A 1 1
          = -(star A.det * A.det) * (star (A 1 0) * A 1 1) + star (A 1 0) * A 1 1 := by ring
        _ = -1 * (star (A 1 0) * A 1 1) + star (A 1 0) * A 1 1 := by rw [hdet_mul]
        _ = 0 := by ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply]
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [e00, e01, star_neg, StarMul.star_mul, star_star]
      calc -(A 1 0 * star (A.det)) * (A.det * star (A 1 1)) + star (A 1 1) * A 1 0
          = -(star A.det * A.det) * (star (A 1 1) * A 1 0) + star (A 1 1) * A 1 0 := by ring
        _ = -1 * (star (A 1 1) * A 1 0) + star (A 1 1) * A 1 0 := by rw [hdet_mul]
        _ = 0 := by ring
    · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq]
      rw [e01, star_neg, StarMul.star_mul, star_star]
      calc -(A 1 0 * star (A.det)) * -(A.det * star (A 1 0)) + star (A 1 1) * A 1 1
          = (star A.det * A.det) * (star (A 1 0) * A 1 0) + star (A 1 1) * A 1 1 := by ring
        _ = 1 * (star (A 1 0) * A 1 0) + star (A 1 1) * A 1 1 := by rw [hdet_mul]
        _ = 1 := by rw [one_mul, add_comm]; exact hsum
  · intro hu
    have htr : ((sqNorm A : ℝ) : ℂ) = 2 := by
      rw [sqNorm_eq_trace, hu]
      simp [Matrix.trace]
    have hsq : sqNorm A = 2 := by exact_mod_cast htr
    unfold price
    rw [hsq]
    norm_num

/-! ## Best/worst gain and hyperbolic cost J(x) -/

theorem exists_ratio {T : ℝ} (hT : 2 ≤ T) : ∃ x : ℝ, 1 ≤ x ∧ x + x⁻¹ = T := by
  have hs : 0 ≤ T ^ 2 - 4 := by nlinarith
  refine ⟨(T + √(T ^ 2 - 4)) / 2, ?_, ?_⟩
  · have := Real.sqrt_nonneg (T ^ 2 - 4)
    linarith
  · have h1 := Real.sq_sqrt hs
    have h0 := Real.sqrt_nonneg (T ^ 2 - 4)
    have hpos : 0 < (T + √(T ^ 2 - 4)) / 2 := by linarith
    field_simp
    nlinarith

/-- Every reversible exchange has best squared gain `x ≥ 1`, worst `x⁻¹`, and `price A = J x`. -/
theorem best_and_worst_ratio (A : Exchange) (hd : normSq A.det = 1) :
    ∃ x : ℝ, 1 ≤ x ∧ price A = J x ∧
      (∀ v, sizeSq (A *ᵥ v) ≤ x * sizeSq v ∧ x⁻¹ * sizeSq v ≤ sizeSq (A *ᵥ v)) := by
  have h2 : 2 ≤ sqNorm A := by
    have := price_nonneg A hd; unfold price at this; linarith
  obtain ⟨x, hx1, hxT⟩ := exists_ratio h2
  have hx0 : 0 < x := by linarith
  have hxi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
  set p : ℝ := normSq (A 0 0) + normSq (A 1 0) with hp
  set r : ℝ := normSq (A 0 1) + normSq (A 1 1) with hr
  set q : ℂ := star (A 0 0) * A 0 1 + star (A 1 0) * A 1 1 with hq
  have htr : p + r = x + x⁻¹ := by rw [hxT, hp, hr, sqNorm]; ring
  have hdet : p * r - normSq q = 1 := by
    rw [← hd, Matrix.det_fin_two, hp, hr, hq]
    simp only [normSq_apply, Complex.star_def, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      conj_re, conj_im]
    ring
  have hform : ∀ v : Pair, sizeSq (A *ᵥ v) = p * normSq (v 0) + r * normSq (v 1)
      + 2 * (star (v 0) * q * v 1).re := by
    intro v
    simp only [sizeSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp, hr, hq, normSq_apply,
      Complex.star_def, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
    ring
  have hq0 : 0 ≤ normSq q := normSq_nonneg q
  have hup : (x - p) * (x - r) = normSq q := by nlinarith
  have hxp : 0 ≤ x - p := by
    by_contra hneg; push_neg at hneg
    have : x - r ≤ 0 := by by_contra h3; push_neg at h3; nlinarith
    nlinarith
  have hxr : 0 ≤ x - r := by
    by_contra hneg; push_neg at hneg
    have : x - p ≤ 0 := by by_contra h3; push_neg at h3; nlinarith
    nlinarith
  have hpx : p - x⁻¹ = x - r := by linarith
  have hrx : r - x⁻¹ = x - p := by linarith
  have hpsd : ∀ (s t : ℝ) (w : ℂ), 0 ≤ s → 0 ≤ t → s * t = normSq w → ∀ v : Pair,
      0 ≤ s * normSq (v 0) + t * normSq (v 1) + 2 * (star (v 0) * w * v 1).re := by
    intro s t w hs ht hst v
    rcases eq_or_lt_of_le hs with h0 | hpos
    · have hw : normSq w = 0 := by rw [← hst, ← h0, zero_mul]
      rw [normSq_eq_zero] at hw
      have := mul_nonneg ht (normSq_nonneg (v 1))
      simp [hw, ← h0, this]
    · have h1 : 0 ≤ normSq ((s : ℂ) * v 0 + w * v 1) := normSq_nonneg _
      have h2' : normSq ((s : ℂ) * v 0 + w * v 1)
          = s * (s * normSq (v 0) + t * normSq (v 1) + 2 * (star (v 0) * w * v 1).re) := by
        have h3 : s * (t * normSq (v 1)) = normSq w * normSq (v 1) := by rw [← mul_assoc, hst]
        rw [mul_add, mul_add, h3]
        simp only [normSq_apply, Complex.star_def, add_re, add_im, mul_re, mul_im, conj_re,
          conj_im, ofReal_re, ofReal_im]
        ring
      rw [h2'] at h1
      exact nonneg_of_mul_nonneg_right h1 hpos
  refine ⟨x, hx1, ?_, ?_⟩
  · unfold price J; rw [hxT]
  · intro v
    constructor
    · have h1 := hpsd (x - p) (x - r) (-q) hxp hxr (by rw [normSq_neg]; exact hup) v
      have h2' : (star (v 0) * -q * v 1).re = -(star (v 0) * q * v 1).re := by
        rw [mul_neg, neg_mul, neg_re]
      rw [h2'] at h1
      rw [hform v, sizeSq]
      linarith
    · have h1 := hpsd (p - x⁻¹) (r - x⁻¹) q (by rw [hpx]; exact hxr) (by rw [hrx]; exact hxp)
        (by rw [hpx, hrx]; nlinarith) v
      rw [hform v, sizeSq]
      linarith

/-! ## Composition law as the Pauli average -/

/-- Averaging `1 + price` over the four Pauli half-turns multiplies for ANY two exchanges. -/
theorem rcl_as_pauli_average (A B : Exchange) :
    (price (A * B) + price (A * pauliX * B) + price (A * pauliY * B) + price (A * pauliZ * B)) / 4 + 1
      = (price A + 1) * (price B + 1) := by
  simp only [price, sqNorm, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, normSq_apply, add_re, add_im, mul_re, mul_im, neg_re, neg_im,
    I_re, I_im, zero_re, zero_im, one_re, one_im]
  ring

/-- The canonical hyperbolic composition law on nonzero ratios. -/
theorem J_composition_law {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    J (x * y) + J (x / y) = 2 * J x * J y + 2 * J x + 2 * J y := by
  unfold J
  field_simp
  ring

/-! ## Relativistic kinetic energy from Doppler ratio -/

/-- For relativistic speed `|v| < 1` and Doppler shift `D = √((1 + v) / (1 - v))`,
    `J D` equals exact relativistic kinetic energy `γ - 1 = 1 / √(1 - v²) - 1`. -/
theorem doppler_kinetic_energy {v : ℝ} (hv1 : -1 < v) (hv2 : v < 1) :
    J (√((1 + v) / (1 - v))) = (√(1 - v ^ 2))⁻¹ - 1 := by
  have hp : 0 < 1 + v := by linarith
  have hm : 0 < 1 - v := by linarith
  have hprod : 1 - v ^ 2 = (1 + v) * (1 - v) := by ring
  have hsp : 0 < √(1 + v) := Real.sqrt_pos.mpr hp
  have hsm : 0 < √(1 - v) := Real.sqrt_pos.mpr hm
  rw [J, Real.sqrt_div hp.le, inv_div, hprod, Real.sqrt_mul hp.le]
  have hsqp : √(1 + v) * √(1 + v) = 1 + v := Real.mul_self_sqrt hp.le
  have hsqm : √(1 - v) * √(1 - v) = 1 - v := Real.mul_self_sqrt hm.le
  field_simp
  nlinarith

/-! ## Why two accounts are strictly special (three-account counterexample) -/

/-- Average squared-norm gain less one for a 3 × 3 complex exchange. -/
def price3 (M : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, normSq (M i j)) / 3 - 1

/-- Explicit determinant-1 three-account exchange whose inverse has a strictly different price. -/
theorem three_account_not_reversible :
    let M : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
    let N : Matrix (Fin 3) (Fin 3) ℂ := !![1, -1, 1; 0, 1, -1; 0, 0, 1]
    M * N = 1 ∧ N * M = 1 ∧ M.det = 1 ∧ price3 M = 2 / 3 ∧ price3 N = 1 ∧ price3 M ≠ price3 N := by
  intro M N
  have hMN : M * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_three]
  have hNM : N * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : M.det = 1 := by
    simp [M, Matrix.det_fin_three]
  have hpM : price3 M = 2 / 3 := by
    simp [price3, M, Fin.sum_univ_three]
    norm_num
  have hpN : price3 N = 1 := by
    simp [price3, N, Fin.sum_univ_three]
    norm_num
  exact ⟨hMN, hNM, hdet, hpM, hpN, by rw [hpM, hpN]; norm_num⟩

/-! ## Discrete Gaussian-integer subgroup: the true algebraic home of φ -/

/-- A Gaussian integer `m + n * I` embedded in `ℂ`. -/
def gauss (m n : ℤ) : ℂ := (m : ℂ) + (n : ℂ) * I

theorem normSq_gauss (m n : ℤ) : normSq (gauss m n) = ((m ^ 2 + n ^ 2 : ℤ) : ℝ) := by
  simp only [gauss, normSq_apply, add_re, add_im, intCast_re, intCast_im, mul_re, mul_im,
    I_re, I_im, Int.cast_add, Int.cast_pow]
  ring

/-- Every non-unitary Gaussian-integer exchange of determinant ±1 has price at least `1 / 2`,
    and the unit shear `!![1, 1; 0, 1]` attains `1 / 2` exactly. -/
theorem gaussian_shear_least_price_half
    (m00 n00 m01 n01 m10 n10 m11 n11 : ℤ)
    (A : Exchange)
    (hA : A = !![gauss m00 n00, gauss m01 n01; gauss m10 n10, gauss m11 n11])
    (hd : normSq A.det = 1)
    (hnonfree : price A ≠ 0) :
    (1 / 2 : ℝ) ≤ price A := by
  have hge : 0 ≤ price A := price_nonneg A hd
  have hpos : 0 < price A := lt_of_le_of_ne hge hnonfree.symm
  have hsq_gt : 2 < sqNorm A := by unfold price at hpos; linarith
  have hint : sqNorm A = (((m00 ^ 2 + n00 ^ 2) + (m01 ^ 2 + n01 ^ 2) +
      (m10 ^ 2 + n10 ^ 2) + (m11 ^ 2 + n11 ^ 2) : ℤ) : ℝ) := by
    rw [hA]
    simp only [sqNorm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, normSq_gauss]
    push_cast
    ring
  set k : ℤ := (m00 ^ 2 + n00 ^ 2) + (m01 ^ 2 + n01 ^ 2) + (m10 ^ 2 + n10 ^ 2) + (m11 ^ 2 + n11 ^ 2)
  have hk_gt : (2 : ℤ) < k := by
    have : ((2 : ℤ) : ℝ) < (k : ℝ) := by simpa [hint] using hsq_gt
    exact_mod_cast this
  have hk_ge : (3 : ℤ) ≤ k := by omega
  have hsq_ge : (3 : ℝ) ≤ sqNorm A := by
    rw [hint]
    exact_mod_cast hk_ge
  unfold price
  linarith

/-- The unit shear achieves exact price `1 / 2`, where `J x = 1 / 2` selects `x = φ²`. -/
theorem golden_ratio_from_price_half :
    let S : Exchange := !![1, 1; 0, 1]
    let φ : ℝ := (1 + √5) / 2
    S.det = 1 ∧ price S = 1 / 2 ∧ φ ^ 2 = (3 + √5) / 2 ∧ J (φ ^ 2) = 1 / 2 := by
  intro S φ
  have hdet : S.det = 1 := by simp [S, Matrix.det_fin_two]
  have hprice : price S = 1 / 2 := by
    simp [price, sqNorm, S]; norm_num
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hphi2 : φ ^ 2 = (3 + √5) / 2 := by
    dsimp [φ]
    nlinarith
  have hJ : J (φ ^ 2) = 1 / 2 := by
    rw [hphi2, J]
    have hpos : (3 + √5) / 2 ≠ 0 := by
      have := Real.sqrt_nonneg 5
      linarith
    field_simp
    nlinarith
  exact ⟨hdet, hprice, hphi2, hJ⟩

end

end ExchangePhysics
