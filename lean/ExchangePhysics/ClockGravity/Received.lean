import ExchangePhysics.ClockGravity.Message

/-!
Read a message after both incoming paths have ended.
The same transverse row sets the body clock, the energy slope
and the change of the next affine opening. The quantity d below
is a time integral, not a switch on those responses.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open MeasureTheory

/-- On a given incident radius history r(v), the derivative
(r α)_v is insensitive to sign of the incoming writing. -/
theorem same_price_area {r : ℝ} (hr : r ≠ 0) (O k α β : ℝ) (h : Dial) :
    β*α+r*areaStep r O k α β h = -O/4+k*O*r^2*stored h/4 := by
  unfold areaStep share
  field_simp
  ring

theorem identical_run {a b : ℝ} {X Y R : ℝ → ℝ}
    (same : X a = Y a)
    (plus : ∀ v ∈ Set.uIcc a b, HasDerivAt X (R v) v)
    (minus : ∀ v ∈ Set.uIcc a b, HasDerivAt Y (R v) v) :
    X b = Y b := by
  have h : ∀ v ∈ Set.uIcc a b, HasDerivAt (X-Y) (0 : ℝ) v := by
    intro v hv
    simpa only [sub_self] using (plus v hv).sub (minus v hv)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt h intervalIntegrable_const
  rw [intervalIntegral.integral_zero,Pi.sub_apply,Pi.sub_apply,same,sub_self,sub_zero] at e
  exact sub_eq_zero.mp e.symm

theorem positive_tail {r O k α β : ℝ} {h : Dial}
    (hr : 0 < r) (ho : 0 < O)
    (mass : 0 ≤ share O α β) (weak : k * stored h * scaleOf h < 1) :
    0 < tailPrice r O k α β h := by
  have hs := (positive_scale h).1
  have e : tailPrice r O k α β h =
      O/(4*scaleOf h)*(1-k*stored h*scaleOf h) + share O α β/r^2 := by
    unfold tailPrice areaStep
    field_simp
    ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sub_pos.mpr weak))
    (div_nonneg mass (sq_nonneg _))

/-- The signed response on an arbitrary subsequent writing z
is its projection onto the original paid axis. -/
theorem later_query {X Y : Dial} {d : ℝ}
    (gap : X - Y = (0,-2*d)) (z : Dial) :
    4*Real.pi*spin z X - 4*Real.pi*spin z Y = -8*Real.pi*z.1*d := by
  rw [← mul_sub]
  have k : spin z X - spin z Y = spin z (X-Y) := by simp [spin]; ring
  rw [k,gap]
  unfold spin
  ring

def actualU (r α : ℝ) (h X : Dial) := r⁻¹ • (X - α • h)
def properRate (F α β : ℝ) (h a b : Dial) :=
  spin h ((Real.sqrt F/2) • (β⁻¹ • b - α⁻¹ • a)) / pairing h h
def changeInMass (r F α : ℝ) (h a : Dial) :=
  sphere r * density F h (α⁻¹ • a)
def changeInRun (r k α : ℝ) (a : Dial) := -k*r*bill (α⁻¹ • a)

/-- At a later cut ψ=(ρ,0), put X=ψ_u in the plus experiment
and Y=ψ_u in the minus experiment. β=r_v, b=h_v are common.
The last two observables use slopes per radius, so they are
independent of the label calibration. -/
theorem one_reading {r α ρ : ℝ} {X Y : Dial} {d : ℝ}
    (hr : 0 < r) (ha : α < 0) (hp : 0 < ρ)
    (F k β : ℝ) (b : Dial) (gap : X-Y = (0,-2*d)) :
    let h : Dial := (ρ/r,0)
    let a := actualU r α h X
    let a' := actualU r α h Y
    let spinRow := (X.2+Y.2)/2
    properRate F α β h a b - properRate F α β h a' b =
      Real.sqrt F * d/(α*ρ) ∧
    changeInMass r F α h a - changeInMass r F α h a' =
      -8 * Real.pi*F*d*spinRow/α^2 ∧
    changeInRun r k α a - changeInRun r k α a' =
      2*k*d*spinRow/(r*α^2) := by
  have e : X = (0,-2*d) + Y := sub_eq_iff_eq_add.mp gap
  have hn := ha.ne
  rw [e]
  dsimp only
  simp only [properRate, changeInMass, changeInRun, actualU, sphere,
    density, bill, pairing, spin, Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- A finite nonzero message and a common continuation through c.
The changed clock rate has a definite sign even on a running
background. The mass response in one_reading also needs a
nonzero common transverse row at the reading. -/
theorem received_after {a b c ρ F r α β : ℝ} {P θ : ℝ → ℝ}
    {X Y R : ℝ → Dial}
    (lt : a < b) (pos : 0 < ρ) (hr : 0 < r) (ha : α < 0) (hf : 0 < F)
    (ok : ∀ v ∈ Set.Ioo a b, 0 < P v ∧ 0 < θ v ∧ θ v < Real.pi)
    (hi : IntervalIntegrable (driveY ρ P θ) volume a b)
    (same : X a = Y a)
    (plus : Drives X ρ P θ a b) (minus : Drives Y ρ P (-θ) a b)
    (post₁ : ∀ v ∈ Set.uIcc b c, HasDerivAt X (R v) v)
    (post₂ : ∀ v ∈ Set.uIcc b c, HasDerivAt Y (R v) v)
    (w : Dial) :
    let h : Dial := (ρ/r,0)
    properRate F α β h (actualU r α h (X c)) w <
      properRate F α β h (actualU r α h (Y c)) w := by
  have j := (no_erasure post₁ post₂).trans (remember_turn same plus minus hi)
  have m := (one_reading hr ha pos F 0 β w j).1
  exact sub_neg.mp (m.trans_lt (div_neg_of_pos_of_neg
    (mul_pos (Real.sqrt_pos.2 hf) (strict_response lt pos ok hi))
    (mul_neg_of_neg_of_pos ha pos)))

end ExchangePhysics.ClockGravity
