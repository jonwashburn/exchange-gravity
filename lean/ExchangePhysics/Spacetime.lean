import ExchangePhysics.Core

/-!
# ExchangePhysics.Spacetime

3+1 Minkowski spacetime, future light cones, the Hopf fibration `S³ → S²`,
3D spatial rotations `SU(2) → SO(3)`, spin-1/2 sign flip at `2π`, and the
8-step (`4π = 720°`) double-cover phase return — all derived directly from
a single complex two-sided exchange, with NO rigid 3D voxel lattice and
NO mandatory 8-corner cube walk.
-/

open Matrix Complex

namespace ExchangePhysics

noncomputable section

/-- The canonical Hermitian 2 × 2 matrix encoding a 3+1 spacetime vector `(t, x, y, z)`. -/
def herm (t x y z : ℝ) : Exchange :=
  !![((t + z : ℝ) : ℂ), (x : ℂ) - (y : ℂ) * I;
     (x : ℂ) + (y : ℂ) * I, ((t - z : ℝ) : ℂ)]

theorem herm_isHermitian (t x y z : ℝ) : (herm t x y z)ᴴ = herm t x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem trace_herm (t x y z : ℝ) : (herm t x y z).trace = ((2 * t : ℝ) : ℂ) := by
  simp only [herm, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

/-- The determinant of the Hermitian 2 × 2 observable IS Einstein's 3+1 Minkowski interval. -/
theorem det_herm_eq_minkowski (t x y z : ℝ) :
    (herm t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  simp only [herm, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  calc ((t : ℂ) + (z : ℂ)) * ((t : ℂ) - (z : ℂ)) - ((x : ℂ) - (y : ℂ) * I) * ((x : ℂ) + (y : ℂ) * I)
      = (t : ℂ) ^ 2 - (z : ℂ) ^ 2 - (x : ℂ) ^ 2 + (y : ℂ) ^ 2 * I ^ 2 := by ring
    _ = (t : ℂ) ^ 2 - (x : ℂ) ^ 2 - (y : ℂ) ^ 2 - (z : ℂ) ^ 2 := by rw [hI]; ring

/-- Every `SL(2, ℂ)` exchange acts on Hermitian 2 × 2 observables preserving Hermiticity
    and preserving the exact 3+1 Minkowski interval `t² - x² - y² - z²`. -/
theorem sl2c_preserves_minkowski (M : Exchange) (hM : M.det = 1) (t x y z : ℝ) :
    (M * herm t x y z * Mᴴ)ᴴ = M * herm t x y z * Mᴴ ∧
    (M * herm t x y z * Mᴴ).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      herm_isHermitian, Matrix.mul_assoc]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hM, star_one, one_mul, mul_one,
      det_herm_eq_minkowski]

/-! ## Pure complex pairs as future-directed light rays & Hopf fibration S³ → S² -/

/-- Outer-product Hermitian observable `|ψ⟩⟨ψ|` of a single complex pair `ψ`. -/
def pureObs (ψ : Pair) : Exchange := Matrix.of fun i j => ψ i * star (ψ j)

/-- Time / energy coordinate of a pure pair (half the squared norm). -/
def hopfT (ψ : Pair) : ℝ := (normSq (ψ 0) + normSq (ψ 1)) / 2
/-- X spatial coordinate of the Hopf projection. -/
def hopfX (ψ : Pair) : ℝ := (ψ 0 * star (ψ 1)).re
/-- Y spatial coordinate of the Hopf projection. -/
def hopfY (ψ : Pair) : ℝ := -(ψ 0 * star (ψ 1)).im
/-- Z spatial coordinate of the Hopf projection. -/
def hopfZ (ψ : Pair) : ℝ := (normSq (ψ 0) - normSq (ψ 1)) / 2

theorem pureObs_eq_herm (ψ : Pair) :
    pureObs ψ = herm (hopfT ψ) (hopfX ψ) (hopfY ψ) (hopfZ ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pureObs, herm, hopfT, hopfX, hopfY, hopfZ, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one] <;>
    apply Complex.ext <;>
    simp [normSq_apply] <;>
    ring

/-- Every pure complex pair `ψ` naturally lies on the future 3+1 light cone `t² = x² + y² + z²`, `t ≥ 0`. -/
theorem pure_state_on_future_lightcone (ψ : Pair) :
    0 ≤ hopfT ψ ∧
    (hopfT ψ) ^ 2 = (hopfX ψ) ^ 2 + (hopfY ψ) ^ 2 + (hopfZ ψ) ^ 2 ∧
    (pureObs ψ).det = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hopfT
    have h0 := normSq_nonneg (ψ 0)
    have h1 := normSq_nonneg (ψ 1)
    linarith
  · simp only [hopfT, hopfX, hopfY, hopfZ, normSq_apply, Complex.star_def, mul_re, mul_im,
      conj_re, conj_im]
    ring
  · rw [pureObs_eq_herm, det_herm_eq_minkowski]
    have hlight : (hopfT ψ) ^ 2 - (hopfX ψ) ^ 2 - (hopfY ψ) ^ 2 - (hopfZ ψ) ^ 2 = 0 := by
      simp only [hopfT, hopfX, hopfY, hopfZ, normSq_apply, Complex.star_def, mul_re, mul_im,
        conj_re, conj_im]
      ring
    rw [hlight]
    simp

/-- Common complex phase `e^{iθ}` leaves the 3+1 light-ray observable invariant (exact `S¹` Hopf fiber). -/
theorem hopf_phase_invariance (θ : ℝ) (ψ : Pair) :
    pureObs (fun i => Complex.exp (I * (θ : ℂ)) * ψ i) = pureObs ψ := by
  have hunit : Complex.exp (I * (θ : ℂ)) * star (Complex.exp (I * (θ : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    have : I * (θ : ℂ) + -I * (θ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  ext i j
  simp only [pureObs, Matrix.of_apply, StarMul.star_mul]
  calc Complex.exp (I * (θ : ℂ)) * ψ i * (star (ψ j) * star (Complex.exp (I * (θ : ℂ))))
      = (Complex.exp (I * (θ : ℂ)) * star (Complex.exp (I * (θ : ℂ)))) * (ψ i * star (ψ j)) := by ring
    _ = ψ i * star (ψ j) := by rw [hunit, one_mul]

/-! ## Cost-free SU(2) exchanges are 3D spatial rotations with spin-1/2 double cover -/

/-- Every cost-free (`SU(2)`) exchange leaves the time coordinate `t` invariant
    and preserves the 3D Euclidean length squared `x² + y² + z²`. -/
theorem su2_preserves_time_and_3d_norm (U : Exchange) (hU : U * Uᴴ = 1) (hdet : U.det = 1)
    (t x y z : ℝ) :
    (U * herm t x y z * Uᴴ).trace = ((2 * t : ℝ) : ℂ) ∧
    (U * herm t x y z * Uᴴ).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  have hUl : Uᴴ * U = 1 := Matrix.mul_eq_one_comm.mp hU
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, trace_herm]
  · exact (sl2c_preserves_minkowski U hdet t x y z).2

/-- Explicit `SU(2)` rotation about the Z axis by spatial angle `θ`. -/
def rotZ (θ : ℝ) : Exchange :=
  !![Complex.exp (-((θ / 2 : ℝ) : ℂ) * I), 0;
     0, Complex.exp (((θ / 2 : ℝ) : ℂ) * I)]

private theorem exp_imag_mul_conj (a : ℝ) :
    Complex.exp ((a : ℂ) * I) * (starRingEnd ℂ) (Complex.exp ((a : ℂ) * I)) = 1 := by
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_add]
  have : (a : ℂ) * I + (a : ℂ) * -I = 0 := by ring
  rw [this, Complex.exp_zero]

private theorem exp_neg_imag_mul_conj (a : ℝ) :
    Complex.exp (-((a : ℂ)) * I) * (starRingEnd ℂ) (Complex.exp (-((a : ℂ)) * I)) = 1 := by
  have h : -((a : ℂ)) * I = (((-a : ℝ) : ℂ) * I) := by push_cast; ring
  rw [h]
  exact exp_imag_mul_conj (-a)

theorem rotZ_det (θ : ℝ) : (rotZ θ).det = 1 := by
  simp only [rotZ, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
  rw [← Complex.exp_add]
  have : -((θ / 2 : ℝ) : ℂ) * I + ((θ / 2 : ℝ) : ℂ) * I = 0 := by ring
  rw [this, Complex.exp_zero]

theorem rotZ_unitary (θ : ℝ) : rotZ θ * (rotZ θ)ᴴ = 1 := by
  have h1 : Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I)) = 1 := exp_neg_imag_mul_conj (θ / 2)
  have h2 : Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) = 1 := exp_imag_mul_conj (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, rotZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, Complex.star_def, map_zero, mul_zero, add_zero]
    exact h1
  · simp [rotZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · simp [rotZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · simp only [Fin.mk_one, rotZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, Complex.star_def, map_zero, zero_mul, zero_add]
    exact h2

/-- Conjugating `herm t x y z` by `rotZ θ` rotates `(x, y)` in 3D space by exact angle `θ`. -/
theorem rotZ_acts_on_space (θ t x y z : ℝ) :
    rotZ θ * herm t x y z * (rotZ θ)ᴴ =
      herm t (x * Real.cos θ - y * Real.sin θ) (x * Real.sin θ + y * Real.cos θ) z := by
  have h1 : Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I)) = 1 := exp_neg_imag_mul_conj (θ / 2)
  have h2 : Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) = 1 := exp_imag_mul_conj (θ / 2)
  have hexp_neg : Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (Complex.exp (((θ / 2 : ℝ) : ℂ) * I))
      = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    have harg : -((θ / 2 : ℝ) : ℂ) * I + ((θ / 2 : ℝ) : ℂ) * -I = (-(θ : ℂ)) * I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hexp_pos : Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I))
      = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    have harg : ((θ / 2 : ℝ) : ℂ) * I + -((θ / 2 : ℝ) : ℂ) * -I = (θ : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, rotZ, herm, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, map_zero, mul_zero, zero_mul,
      add_zero]
    calc Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * ((t + z : ℝ) : ℂ) *
            (starRingEnd ℂ) (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I))
        = (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) *
            (starRingEnd ℂ) (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I))) * ((t + z : ℝ) : ℂ) := by ring
      _ = ((t + z : ℝ) : ℂ) := by rw [h1, one_mul]
  · simp only [Fin.zero_eta, Fin.mk_one, rotZ, herm, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, map_zero, mul_zero, zero_mul,
      add_zero, zero_add]
    calc Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) * ((x : ℂ) - (y : ℂ) * I) *
            (starRingEnd ℂ) (Complex.exp (((θ / 2 : ℝ) : ℂ) * I))
        = (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I) *
            (starRingEnd ℂ) (Complex.exp (((θ / 2 : ℝ) : ℂ) * I))) * ((x : ℂ) - (y : ℂ) * I) := by ring
      _ = ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I) * ((x : ℂ) - (y : ℂ) * I) := by rw [hexp_neg]
      _ = ((x * Real.cos θ - y * Real.sin θ : ℝ) : ℂ) -
            ((x * Real.sin θ + y * Real.cos θ : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp <;> ring
  · simp only [Fin.zero_eta, Fin.mk_one, rotZ, herm, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, map_zero, mul_zero, zero_mul,
      add_zero, zero_add]
    calc Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * ((x : ℂ) + (y : ℂ) * I) *
            (starRingEnd ℂ) (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I))
        = (Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
            (starRingEnd ℂ) (Complex.exp (-((θ / 2 : ℝ) : ℂ) * I))) * ((x : ℂ) + (y : ℂ) * I) := by ring
      _ = ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) * ((x : ℂ) + (y : ℂ) * I) := by rw [hexp_pos]
      _ = ((x * Real.cos θ - y * Real.sin θ : ℝ) : ℂ) +
            ((x * Real.sin θ + y * Real.cos θ : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp <;> ring
  · simp only [Fin.mk_one, rotZ, herm, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, map_zero, mul_zero, zero_mul,
      zero_add]
    calc Complex.exp (((θ / 2 : ℝ) : ℂ) * I) * ((t - z : ℝ) : ℂ) *
            (starRingEnd ℂ) (Complex.exp (((θ / 2 : ℝ) : ℂ) * I))
        = (Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
            (starRingEnd ℂ) (Complex.exp (((θ / 2 : ℝ) : ℂ) * I))) * ((t - z : ℝ) : ℂ) := by ring
      _ = ((t - z : ℝ) : ℂ) := by rw [h2, one_mul]

/-- A full `360°` (`2π`) spatial rotation flips the sign of the complex pair (spin-1/2!). -/
theorem spin_half_sign_flip_2pi : rotZ (2 * Real.pi) = -1 := by
  have hp : (((2 * Real.pi) / 2 : ℝ) : ℂ) * I = (Real.pi : ℂ) * I := by push_cast; ring
  have hm : -(((2 * Real.pi) / 2 : ℝ) : ℂ) * I = -((Real.pi : ℂ) * I) := by push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, rotZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.neg_apply, Matrix.one_apply_eq]
    rw [hm, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · simp [rotZ]
  · simp [rotZ]
  · simp only [Fin.mk_one, rotZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.neg_apply, Matrix.one_apply_eq]
    rw [hp, Complex.exp_pi_mul_I]

/-- Two full spatial rotations (`720° = 4π`, i.e., 8 quarter-turns of 3D space) return the pair to `+1`. -/
theorem eight_quarter_turns_return :
    rotZ (4 * (Real.pi / 2)) = -1 ∧ rotZ (8 * (Real.pi / 2)) = 1 := by
  have h4 : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
  rw [h4]
  refine ⟨spin_half_sign_flip_2pi, ?_⟩
  have hp : (((8 * (Real.pi / 2)) / 2 : ℝ) : ℂ) * I = (2 * Real.pi : ℂ) * I := by push_cast; ring
  have hm : -(((8 * (Real.pi / 2)) / 2 : ℝ) : ℂ) * I = -((2 * Real.pi : ℂ) * I) := by push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, rotZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    rw [hm, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    norm_num
  · simp [rotZ]
  · simp [rotZ]
  · simp only [Fin.mk_one, rotZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    rw [hp, Complex.exp_two_pi_mul_I]

end

end ExchangePhysics
