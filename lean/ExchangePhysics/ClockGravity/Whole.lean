import ExchangePhysics.ClockGravity.Realized

/-!
Compare the full stored pair on the same two input accounts.
A direct passage implements the entire change, including the
reference. Its bill is independent of output basis.
-/
open Matrix Complex

noncomputable section
namespace ExchangePhysics.ClockGravity

def comparePrice (x y : Dial) : ℝ := scaleOf x * scaleOf y - pairing x y - 1

/-- t is average gain, u half the difference of the two gains.
In a reversible exchange the Gram has unit determinant. -/
def Reads (A : Exchange) (x : Dial) (t u : ℝ) : Prop :=
  Aᴴ * A = herm t x.1 x.2 u ∧ 0 < t ∧ t^2-u^2 = (scaleOf x)^2

theorem balanced_read (x : Dial) : Reads (hold x) x (scaleOf x) 0 :=
  ⟨gram_read x,(positive_scale x).1,by ring⟩

theorem read_storage {A : Exchange} {x : Dial} {t u : ℝ} (rd : Reads A x t u) :
    price A = t-1 ∧ stored x ≤ price A ∧ (price A = stored x ↔ u = 0) := by
  have r := sqNorm_eq_trace A
  rw [rd.1,trace_herm] at r
  have h : sqNorm A = 2*t := by exact_mod_cast r
  rw [price,h,show 2*t/2-1 = t-1 by ring,stored]
  obtain ⟨_,a,b⟩ := rd
  have s := (positive_scale x).1
  refine ⟨rfl,by nlinarith,?_⟩
  constructor <;> intro e <;> nlinarith

/-- This comparison needs only the actual Gram readings on the
two sides of a common move W. No choice of triangular gauge. -/
theorem whole_price {A B W : Exchange} {x y : Dial} {t u v w : ℝ}
    (rd : Reads A x t u) (rd' : Reads B y v w) (step : W*A = B) :
    price W = t*v-u*w-pairing x y-1 := by
  let J := (Aᴴ*A).adjugate
  have d : (Aᴴ*A).det = 1 := by
    rw [rd.1,det_herm_eq_minkowski]
    have a : t^2-x.1^2-x.2^2-u^2 = 1 := by
      have b := rd.2.2
      rw [(positive_scale x).2] at b
      unfold pairing at b
      linarith
    simp [a]
  have l : Aᴴ * (A * J) = 1 := by
    rw [← Matrix.mul_assoc]
    unfold J
    rw [Matrix.mul_adjugate,d,one_smul]
  have k : A * J * Aᴴ = 1 := Matrix.mul_eq_one_comm.mp l
  have c : ((sqNorm W : ℝ) : ℂ) = (Bᴴ*B*J).trace := by
    rw [sqNorm_eq_trace,← step,Matrix.conjTranspose_mul]
    calc
      _ = (Wᴴ*W*(A*J*Aᴴ)).trace := by rw [k,Matrix.mul_one]
      _ = (Aᴴ*Wᴴ*(W*A)*J).trace := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm Aᴴ]
        simp only [Matrix.mul_assoc]
  unfold J at c
  rw [rd.1,rd'.1] at c
  have r : ((sqNorm W : ℝ) : ℂ) = ↑(2*(t*v-u*w-pairing x y)) := by
    rw [c]
    simp [Matrix.adjugate_fin_two,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      Fin.sum_univ_two,herm,pairing]
    linear_combination (2*(x.2:ℂ)*y.2) * Complex.I_sq
  have e : sqNorm W = 2*(t*v-u*w-pairing x y) := by exact_mod_cast r
  unfold price
  rw [e]
  ring

def wholeStep (x y : Dial) : Exchange := hold y * (hold x)⁻¹

theorem direct_move (x y : Dial) :
    wholeStep x y * hold x = hold y ∧ price (wholeStep x y) = comparePrice x y ∧
    ∀ W : Exchange, W * hold x = hold y → W = wholeStep x y := by
  have u : IsUnit (hold x).det := by rw [(least_writing x).1]; exact isUnit_one
  have a : wholeStep x y * hold x = hold y := by
    rw [wholeStep,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ u,Matrix.mul_one]
  refine ⟨a,?_,?_⟩
  · rw [whole_price (balanced_read x) (balanced_read y) a,comparePrice]
    ring
  · intro W h
    rw [wholeStep,← h,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u,Matrix.mul_one]

/-- Passing only the off-diagonal shift costs more exactly
when the two minimum gains differ. -/
theorem shift_gap (x y : Dial) :
    price (pass (y-x)) = price (wholeStep x y) + (scaleOf y-scaleOf x)^2/2 := by
  rw [(pass_cost _).2,(direct_move ..).2.1,comparePrice]
  have a := (positive_scale x).2
  have b := (positive_scale y).2
  simp only [bill,pairing,Prod.fst_sub,Prod.snd_sub] at *
  linear_combination -a/2-b/2

/-- A common choice of balanced preparations simultaneously
minimizes every local cost and every direct pair cost at fixed
off-diagonal readings. No cancellation elsewhere is needed. -/
theorem least_step {A B W : Exchange} {x y : Dial} {t u v w : ℝ}
    (rd : Reads A x t u) (rd' : Reads B y v w) (step : W*A = B) :
    price (wholeStep x y) ≤ price W ∧
    (price W = price (wholeStep x y) ↔ t*w = v*u) := by
  have a := rd.2.1
  have b := rd'.2.1
  have s := (positive_scale x).1
  have p := (positive_scale y).1
  have e : (t*v-u*w)^2 = (scaleOf x * scaleOf y)^2 + (t*w-v*u)^2 := by
    rw [mul_pow,← rd.2.2,← rd'.2.2]
    ring
  have f : 0 < t*v-u*w := by
    have tx : 0 < t^2-u^2 := by rw [rd.2.2]; positivity
    have vy : 0 < v^2-w^2 := by rw [rd'.2.2]; positivity
    have x₁ : 0 < t-u := by nlinarith
    have x₂ : 0 < t+u := by nlinarith
    have y₁ : 0 < v-w := by nlinarith
    have y₂ : 0 < v+w := by nlinarith
    nlinarith [mul_pos x₁ y₂, mul_pos x₂ y₁]
  have g := mul_pos s p
  rw [whole_price rd rd' step,(direct_move ..).2.1,comparePrice]
  constructor
  · nlinarith [sq_nonneg (t*w-v*u)]
  · constructor
    · intro q
      have q' : t*v-u*w = scaleOf x * scaleOf y := by linarith
      rw [q'] at e
      nlinarith
    · intro q
      rw [q,sub_self] at e
      nlinarith

theorem reads_of_gram {A : Exchange} {x : Dial} {t u : ℝ}
    (rev : normSq A.det = 1) (gram : Aᴴ*A = herm t x.1 x.2 u) : Reads A x t u := by
  have nz : A.det ≠ 0 := by intro h; simp [h] at rev
  have e := sqNorm_eq_trace A
  rw [gram,trace_herm] at e
  have p : sqNorm A = 2*t := by exact_mod_cast e
  have d := congrArg Matrix.det gram
  rw [det_herm_eq_minkowski,Matrix.det_mul, Matrix.det_conjTranspose,
    Complex.star_def,← Complex.normSq_eq_conj_mul_self,rev] at d
  have a : 1 = t^2-x.1^2-x.2^2-u^2 := by exact_mod_cast d
  refine ⟨gram,by linarith [sqNorm_pos_of_det_ne_zero A nz],?_⟩
  rw [(positive_scale x).2]
  unfold pairing
  linarith

/-- Subdivision composes exactly on the full tables. The paid
cost is a cost of making the specified comparison, not in
general an additive function of its endpoints. -/
theorem steps_compose (x y z : Dial) :
    wholeStep y z * wholeStep x y = wholeStep x z := by
  apply (direct_move x z).2.2
  rw [Matrix.mul_assoc,(direct_move x y).1,(direct_move y z).1]

end ExchangePhysics.ClockGravity
