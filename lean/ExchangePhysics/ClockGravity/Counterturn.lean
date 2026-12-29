import ExchangePhysics.ClockGravity.Material

/-!
A common positive angular speed in the writing band. A radial
component balances the two energy fluxes. On that band p=L J w,
with L=C/r, so the free motion of the other component also has
compact support after the two direct fronts pass.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def turningTime (L f z θ t : ℝ) : Dial :=
  acrossHand z θ - atHand (L*f*t) θ

theorem launch_balance (L f j z θ t : ℝ) (off : (z-L*j)*t = 0) :
    let a := atHand f θ
    let p := turningTime L f z θ t
    let w := bend f j θ t
    prices a p w =
      (stored (f,0), (z^2+(L*f*t)^2)/2, (j^2+(f*t)^2)/2, 0, f*z,
        (z^2+(L*f*t)^2+j^2+(f*t)^2)/8, (z^2+(L*f*t)^2+j^2+(f*t)^2)/8) ∧
      spin a (cu p w) = f*(z-f*t)/2 ∧ spin a (cv p w) = f*(z+f*t)/2 := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [prices,Prod.mk.injEq,stored,hand_price]
  simp only [bill,pairing,spin,cu,cv,bend,turningTime,acrossHand,atHand,quarter,
    hand,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,true_and]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · linear_combination (z^2+(L*f*t)^2)/2 * h
  · linear_combination (j^2+(f*t)^2)/2 * h
  · linear_combination f*t*(z-L*j) * h + f*off
  · linear_combination f*z * h
  · linear_combination (z^2+(L*f*t)^2+j^2+(f*t)^2-2*f*t*(z-L*j))/8 * h - f/4 * off
  · linear_combination (z^2+(L*f*t)^2+j^2+(f*t)^2+2*f*t*(z-L*j))/8 * h + f/4 * off
  · linear_combination f*(z-f*t)/2*h
  · linear_combination f*(z+f*t)/2*h

theorem moving_twins {f j z θ t L : ℝ} (hf : 0 < f)
    (off : (z-L*j)*t = 0) (small : |f*t| < z) :
    let a := atHand f θ
    let p := turningTime L f z θ t
    let w := bend f j θ t
    prices a p w =
      prices (atHand f (-θ)) (turningTime L f z (-θ) (-t)) (bend f j (-θ) (-t)) ∧
    0 < spin a (cu p w) ∧ 0 < spin a (cv p w) := by
  obtain ⟨a,b,c⟩ := launch_balance _ _ _ _ θ _ off
  have j1 := (launch_balance L f j z (-θ) (-t) (by simp [off])).1
  dsimp only
  rw [a,b,c,j1]
  simp only [mul_neg,neg_sq,true_and]
  exact ⟨half_pos (mul_pos hf (sub_pos.mpr (abs_lt.mp small).2)),
    half_pos (mul_pos hf (by linarith [(abs_lt.mp small).1]))⟩

/-- In ordinary fixed axes. The derivative of the second entry
of the initial h is the second entry of w. Thus the signed
difference of the time data for r h has an exact primitive. -/
theorem radial_primitive {r : ℝ} (hr : 0 < r) (C f j θ t : ℝ) :
    let p := turningTime (C/r) f (C/r*j) θ t
    let q := turningTime (C/r) f (C/r*j) (-θ) (-t)
    p = (C/r) • quarter (bend f j θ t) ∧
    r • (p-q) = ((-2*C*(bend f j θ t).2,0) : Dial) := by
  constructor <;> ext <;> simp [turningTime,bend,acrossHand,atHand,quarter,hand] <;>
    field_simp <;> ring

/-- Solving for a common C restores the original total charge.
A slope of one strict sign throughout the band prevents cancellation
in D. The ratio is the only one for this normalized preparation. -/
theorem restore_charge {N D : ℝ} (neg : D < 0) (q : ℝ) :
    ∃! C : ℝ, q-N+C*D = q := by
  refine ⟨N/D, by dsimp only; rw [div_mul_cancel₀ _ neg.ne]; ring, ?_⟩
  intro a h
  apply (eq_div_iff neg.ne).2
  linarith

/-- Leading difference of the term in l_uv due to passing prices.
Input n is the derivative of χ at the inner foot, m at the outer. -/
def inwardRow (L f j z n : ℝ) : Dial := ((-j-L*f*n)/2,(z-f*n)/2)
def outwardRow (L f j z m : ℝ) : Dial := ((j-L*f*m)/2,(z+f*m)/2)

theorem flight_difference {L f j z : ℝ} (turn : L*j = z) (n m : ℝ) :
    pairing (inwardRow L f j z n) (outwardRow L f j z m) -
    pairing (inwardRow L f j z (-n)) (outwardRow L f j z (-m)) =
      z*f*(m-n) := by
  simp only [pairing,inwardRow,outwardRow]
  linear_combination f*(m-n)/2*turn

/-- The double integral of χ'(η)−χ'(ξ) is −2I outside both
fronts, using the primitive J of the prepared shape. -/
theorem triangle_moment {a b : ℝ} {χ d J : ℝ → ℝ}
    (left : χ a = 0) (right : χ b = 0)
    (shape : ∀ x ∈ Set.uIcc a b, HasDerivAt χ (d x) x)
    (integral : ∀ x ∈ Set.uIcc a b, HasDerivAt J (χ x) x)
    (hi : IntervalIntegrable (fun x => (x-a)*d x - (χ x-χ a)) MeasureTheory.volume a b) :
    (∫ x in a..b, (x-a)*d x - (χ x-χ a)) = -2*(J b-J a) := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun t => (t-a)*χ t-2*J t) ((x-a)*d x-(χ x-χ a)) x := by
    intro x hx
    have e := (((hasDerivAt_id' x).sub_const a).mul (shape x hx)).sub
      ((integral x hx).const_mul 2)
    convert e using 1
    rw [left]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi,left,right]
  ring

end ExchangePhysics.ClockGravity
