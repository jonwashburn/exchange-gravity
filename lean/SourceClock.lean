import Projection

/-! A finite ray segment with v chosen to coincide with area radius on
this ray only. The same k is used in the equal-rate link and the field.
No assertion of existence, of a material realization or of stationarity. -/
noncomputable section
namespace ExchangePhysics.ClockGravity.Projection
set_option autoImplicit false

def rayPrice (h b : ℝ → Dial) (r : ℝ) := 2*r*rateCost (h r) (b r)
def layer (O : ℝ → ℝ) (h b : ℝ → Dial) (r : ℝ) :=
  2*O r*r^2*(stored (h r) + rateCost (h r) (b r))

/-- α is the transverse derivative of r in double-null coordinates.
B is the derivative of O on the chosen ray. -/
structure RadiusRay (k a R : ℝ) (O α B : ℝ → ℝ) (h b : ℝ → Dial) : Prop where
  pos : ∀ r ∈ Set.uIcc a R, 0 < r
  lapse : ∀ r ∈ Set.uIcc a R, 0 < O r
  material : ∀ r ∈ Set.uIcc a R, HasDerivAt h (b r) r
  slope : ∀ r ∈ Set.uIcc a R, HasDerivAt O (B r) r
  side : ∀ r ∈ Set.uIcc a R, directSide r k 1 0 (B r / O r) (h r) (b r) = 0
  mixed : ∀ r ∈ Set.uIcc a R, HasDerivAt α (areaStep r (O r) k (α r) 1 (h r)) r

variable {k a R : ℝ} {O α B : ℝ → ℝ} {h b : ℝ → Dial}

theorem log_slope (law : Spectator k) (ray : RadiusRay k a R O α B h b)
    {r : ℝ} (hr : r ∈ Set.uIcc a R) :
    B r / O r = rayPrice h b r := by
  have q := ray.side r hr
  rw [(spectator_iff k).mp law] at q
  unfold directSide at q
  unfold rayPrice
  linarith

theorem ray_weight (law : Spectator k) (ray : RadiusRay k a R O α B h b)
    (hi : IntervalIntegrable (rayPrice h b) MeasureTheory.volume a R) :
    O a / O R = Real.exp (-(∫ r in a..R, rayPrice h b r)) := by
  have d : ∀ r ∈ Set.uIcc a R,
      HasDerivAt (fun x => Real.log (O x)) (rayPrice h b r) r := by
    intro r hr
    rw [← log_slope law ray hr]
    exact (ray.slope r hr).log (ray.lapse r hr).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hi, neg_sub, Real.exp_sub,
      Real.exp_log (ray.lapse a Set.left_mem_uIcc),
      Real.exp_log (ray.lapse R Set.right_mem_uIcc)]

theorem weighted_length (law : Spectator k) (ray : RadiusRay k a R O α B h b)
    (hi : IntervalIntegrable (layer O h b) MeasureTheory.volume a R) :
    O R * mLength R (O R) (α R) 1 - O a * mLength a (O a) (α a) 1 =
      ∫ r in a..R, layer O h b r := by
  have e : ∀ r ∈ Set.uIcc a R,
      O r * mLength r (O r) (α r) 1 = r * (O r + 4 * α r) := by
    intro r hr
    have hn := (ray.lapse r hr).ne'
    unfold mLength openRun
    field_simp
    ring
  have d : ∀ r ∈ Set.uIcc a R,
      HasDerivAt (fun x => x * (O x + 4 * α x)) (layer O h b r) r := by
    intro r hr
    have bp := (div_eq_iff (ray.lapse r hr).ne').mp (log_slope law ray hr)
    have m := ray.mixed r hr
    rw [(spectator_iff k).mp law] at m
    have s := ray.slope r hr
    rw [bp] at s
    have hn := (ray.pos r hr).ne'
    convert (hasDerivAt_id' r).mul (s.add (m.const_mul 4)) using 1
    simp only [Pi.add_apply]
    unfold layer areaStep share rayPrice
    field_simp
    ring
  rw [e R Set.right_mem_uIcc, e a Set.left_mem_uIcc]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt d hi).symm

/-- At fixed radius dv/du = -α on this ray. For a physical clock in
the proposed metric, the square of dτ/du is -Oα. -/
def tickSq (o p : ℝ) := -o*p

theorem tick_geometry (o p : ℝ) (ho : 0 < o) :
    tickSq o p = (o / 2)^2 * openRun o p 1 := by
  unfold tickSq openRun
  field_simp
  ring

/-- Empty interior boundary. The second equality eliminates the outer
geometry from the ratio of the squared clock rates. -/
theorem shell_clocks (law : Spectator k) (ray : RadiusRay k a R O α B h b)
    (inner : openRun (O a) (α a) 1 = 1)
    (hi : IntervalIntegrable (rayPrice h b) MeasureTheory.volume a R)
    (hj : IntervalIntegrable (layer O h b) MeasureTheory.volume a R)
    (outer : 0 < openRun (O R) (α R) 1) :
    let μ := (∫ r in a..R, layer O h b r) / O R
    mLength R (O R) (α R) 1 = μ ∧
    tickSq (O a) (α a) / tickSq (O R) (α R) =
      Real.exp (-(∫ r in a..R, rayPrice h b r))^2 / (1 - μ/R) := by
  have oa := ray.lapse a Set.left_mem_uIcc
  have oR := ray.lapse R Set.right_mem_uIcc
  have rp := ray.pos R Set.right_mem_uIcc
  have z : mLength a (O a) (α a) 1 = 0 := by simp [mLength,inner]
  have e := weighted_length law ray hj
  rw [z, mul_zero, sub_zero] at e
  have eq := (eq_div_iff oR.ne').mpr ((mul_comm _ _).trans e)
  refine ⟨eq, ?_⟩
  dsimp only
  rw [← eq, ← ray_weight law ray hi, tick_geometry _ _ oa,
      tick_geometry _ _ oR, inner, mLength, mul_div_cancel_left₀ _ rp.ne',
      sub_sub_cancel]
  field_simp

/-- A clock at the inner edge compared with a unit-normalized ray
label in the empty exterior. No limit at infinity is taken here. -/
theorem inner_clock (law : Spectator k) (ray : RadiusRay k a R O α B h b)
    (inner : openRun (O a) (α a) 1 = 1) (norm : O R = 2)
    (hi : IntervalIntegrable (rayPrice h b) MeasureTheory.volume a R) :
    Real.sqrt (tickSq (O a) (α a)) =
      Real.exp (-(∫ r in a..R, rayPrice h b r)) := by
  have oa := ray.lapse a Set.left_mem_uIcc
  rw [← ray_weight law ray hi, tick_geometry _ _ oa, inner, mul_one,
    Real.sqrt_sq (by positivity), norm]

end ExchangePhysics.ClockGravity.Projection
