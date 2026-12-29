import ExchangePhysics.ClockGravity.Readback

/-!
One planar writing h has two operations. Keep the signed comparison in
a reversible table at the least price, or pass an additive change through
the same reference. The latter operation preserves a prepared column.
We do not identify right multiplication on an arbitrary table with this
operation. Nor do we assume that arbitrary local tables always minimize.
-/

open Matrix Complex

noncomputable section
namespace ExchangePhysics.ClockGravity

abbrev Dial := ℝ × ℝ

def pairing (x y : Dial) : ℝ := x.1*y.1 + x.2*y.2
def spin (x y : Dial) : ℝ := x.1*y.2 - x.2*y.1
def bill (x : Dial) : ℝ := pairing x x / 2
def scaleOf (x : Dial) : ℝ := Real.sqrt (1 + pairing x x)
def stored (x : Dial) : ℝ := scaleOf x - 1
def readZ (x : Dial) : ℂ := (x.1 : ℂ) - x.2 * I

def pass (x : Dial) : Exchange := !![1, readZ x; 0, 1]
def holdAt (x : Dial) (d : ℝ) : Exchange :=
  !![(d : ℂ), readZ x / d; 0, (d : ℂ)⁻¹]
def hold (x : Dial) : Exchange := holdAt x (Real.sqrt (scaleOf x))

theorem positive_scale (x : Dial) : 0 < scaleOf x ∧ scaleOf x ^ 2 = 1 + pairing x x := by
  have h : 0 < 1 + pairing x x := by
    unfold pairing
    nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  exact ⟨Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩

theorem read_sq (x : Dial) : normSq (readZ x) = pairing x x := by
  simp [readZ, pairing, normSq_apply]

theorem pass_cost (x : Dial) : (pass x).det = 1 ∧ price (pass x) = bill x := by
  constructor
  · simp [pass, Matrix.det_fin_two]
  · simp [price, sqNorm, pass, read_sq, bill]
    ring

theorem pass_preserves_reference (x y : Dial) (d : ℝ) :
    pass x * holdAt y d = holdAt (x+y) d := by
  have h : readZ (x+y) = readZ x + readZ y := by simp [readZ]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pass, holdAt, h, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  ring

theorem keep_cost (x : Dial) {d : ℝ} (hd : 0 < d) :
    (holdAt x d).det = 1 ∧
    price (holdAt x d) = stored x + (d^2 - scaleOf x)^2 / (2*d^2) := by
  constructor
  · simp [holdAt, Matrix.det_fin_two, hd.ne']
  · have h := (positive_scale x).2
    simp [price, sqNorm, holdAt, read_sq, stored]
    field_simp
    nlinarith

theorem least_writing (x : Dial) : (hold x).det = 1 ∧ price (hold x) = stored x ∧
    ∀ d : ℝ, 0 < d → price (hold x) ≤ price (holdAt x d) := by
  have hx := (positive_scale x).1
  have H := keep_cost x (Real.sqrt_pos.2 hx)
  rw [Real.sq_sqrt hx.le, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at H
  refine ⟨H.1, H.2, ?_⟩
  intro d hd
  rw [show price (hold x) = stored x from H.2, (keep_cost x hd).2]
  exact le_add_of_nonneg_right (by positivity)

/-- Optimal storage presents the actual two-coordinate signed Gram.
The off-diagonal reading is accessible only against a reference. -/
theorem gram_read (x : Dial) : (hold x)ᴴ * hold x = herm (scaleOf x) x.1 x.2 0 := by
  let d := Real.sqrt (scaleOf x)
  have hx := (positive_scale x).1
  have hd : d^2 = scaleOf x := Real.sq_sqrt hx.le
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  have hs : (↑(scaleOf x) : ℂ)^2 = 1 + (↑x.1 : ℂ) * x.1 + (↑x.2 : ℂ) * x.2 := by
    exact_mod_cast (show scaleOf x ^ 2 = 1 + x.1*x.1 + x.2*x.2 by
      rw [(positive_scale x).2]; unfold pairing; ring)
  have hd' : (d : ℂ)^2 = ↑(scaleOf x) := by exact_mod_cast hd
  change (holdAt x d)ᴴ * holdAt x d = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm, holdAt, readZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
  all_goals field_simp
  · linear_combination hd'
  · linear_combination - (↑(scaleOf x) : ℂ) * hd' - hs - (↑x.2 : ℂ)^2 * Complex.I_sq

end ExchangePhysics.ClockGravity
