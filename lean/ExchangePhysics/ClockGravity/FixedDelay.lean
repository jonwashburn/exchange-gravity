import ExchangePhysics.ClockGravity.Carried

/-!
Separate pulse width from propagation distance. Direct absolute
bounds on the product h_u·h_v would lose a power of the width.
Putting the two endpoint contributions back into the area and
normalization equations removes all derivatives of h from the
source estimates.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def correctedLog (l k : ℝ) (h : Dial) := l+k*pairing h h/2
def edgeRead (r α : ℝ) (h : Dial) := α/r*pairing h h
def edgeSlope (r α β E : ℝ) (h b : Dial) :=
  (E/r-α*β/r^2)*pairing h h+2*α/r*pairing h b

def quietSource (r O k α β : ℝ) (h : Dial) :=
  2*share O α β/r^2-k*O/4*pairing h (gradCost h)+
    k*(areaStep r O k α β h/r-α*β/r^2)*pairing h h

/-- The left is (l + k|h|²/2)_uv. The right is a derivative-free
source and a divergence with derivative-free boundary readings.
This identity applies before, inside, and after both fronts. -/
theorem no_front_derivatives {r : ℝ} (hr : 0 < r)
    (O k α β : ℝ) (h a b : Dial) :
    let E := areaStep r O k α β h
    clockStep r O k α β a b +
      k*(pairing a b+pairing h (writeStep r O α β h a b)) =
    quietSource r O k α β h -
      k/2*(edgeSlope r α β E h b + edgeSlope r β α E h a) := by
  simp only [clockStep,writeStep,quietSource,edgeSlope,pairing,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  field_simp
  ring

/-- For L=C/r, the free time datum of the corrected log is
−2k L f² θ'. Integrating once leaves only endpoints and a
bounded coefficient times the small angle itself. -/
theorem initial_log (L f z θ t : ℝ) :
    pairing (atHand f θ) (turningTime L f z θ t) -
      pairing (atHand f (-θ)) (turningTime L f z (-θ) (-t)) =
    -2*L*f^2*t := by
  simp [pairing,atHand,turningTime,acrossHand,quarter,hand]
  linear_combination -2*L*f^2*t*Real.sin_sq_add_cos_sq θ

/-- The diagonal integration by parts contributes the first
term. Both sides of the triangle contribute to the second term.
Their sum is the post-pulse normalization, also obtained directly
in triangle_moment for short triangles. -/
theorem log_recovery {R : ℝ} (hr : 0 < R) (L k f j z : ℝ) (turn : L*j = z) :
    k*((-L/R)*f^2+2*L*f*j) -
      k/2*((-1/2)/R*(2*f^2*L)+(1/2)/R*(-2*f^2*L)) =
    2*k*z*f := by
  rw [← turn]
  field_simp
  ring

/-- w=e times two strip indicators plus N e². A single leg
has length at most d and intersects the moving strip for at most
e. One indicator may remain constant along the leg. -/
def frontWeight (N e a b : ℝ) := N*e^2+e*(a+b)
theorem leg_absorption {N e d a b : ℝ} (hn : 0 < N) (he : 0 < e)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    d*(N*e^2+e*a)+e*e ≤ (d+1/N)*frontWeight N e a b := by
  unfold frontWeight
  field_simp
  linarith only [show 0 ≤ d*N*b by positivity, ha, hb]

/-- A strict leading sign on a time interval persists uniformly
for small nonzero width if the error is bounded by distance times
width squared. Distance can be fixed first. -/
theorem fixed_delay_sign {d e q I C a : ℝ}
    (shape : 0 < I) (width : 0 < e) (neg : q < 0)
    (small : C*d ≤ (-q*I)/2) (err : |a-q*I*e^2| ≤ C*d*e^2) :
    a < 0 := by
  have h := mul_le_mul_of_nonneg_right small (sq_nonneg e)
  have n := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg shape) (pow_pos width 2)
  linarith only [(abs_le.mp err).2,h,n]

end ExchangePhysics.ClockGravity
