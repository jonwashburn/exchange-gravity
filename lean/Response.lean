import Number

/-! Physical conversion of finite exchange prices.
Every material response used here is nongravitational input.
No finite projection or quantum of physical area is assumed. -/
open Filter Topology
noncomputable section
namespace ExchangePhysics.ClockGravity.Projection.Response
set_option autoImplicit false

def turn (h : Dial) : Dial := (-h.2,h.1)

/-- Unknown amplitude map. v may contain a drift along the phase direction.
A, B, C are the entries of the symmetric physical response matrix.
q converts the laboratory phase to native radians. -/
structure Chart (Z q A B C dC : ℝ) : Prop where
  represented : ∃ h v : Dial,
    A = Z * tangentPrice h v v ∧
    B = Z * tangentPrice h v (q • turn h) ∧
    C = Z * tangentPrice h (q • turn h) (q • turn h) ∧
    dC = 2*Z*q^2*pairing h v

theorem twist (h : Dial) (q : ℝ) :
    tangentPrice h (q • turn h) (q • turn h) = q^2*pairing h h := by
  simp only [tangentPrice,gainSlope,turn,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,pairing]
  ring

theorem twist_derivative {x y : ℝ → ℝ} {i a b : ℝ} (Z q : ℝ)
    (hx : HasDerivAt x a i) (hy : HasDerivAt y b i) :
    HasDerivAt (fun t => Z*tangentPrice (x t,y t) (q • turn (x t,y t))
      (q • turn (x t,y t))) (2*Z*q^2*pairing (x i,y i) (a,b)) i := by
  simp only [twist,pairing]
  convert (((hx.mul hx).add (hy.mul hy)).const_mul (q^2)).const_mul Z using 1
  ring

theorem gram (h v : Dial) (q : ℝ) :
    (1+pairing h h)*(tangentPrice h v v*tangentPrice h (q • turn h) (q • turn h)
       - (tangentPrice h v (q • turn h))^2) = q^2*(pairing h v)^2 := by
  have b : tangentPrice h v (q • turn h) = q*spin h v := by
    simp only [tangentPrice,gainSlope,turn,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,pairing,spin]
    ring
  have a : (1+pairing h h)*tangentPrice h v v = pairing v v + spin h v^2 := by
    have r := (radial_discount h v).1
    rw [(positive_scale h).2,rateCost] at r
    linarith
  rw [twist,b,mul_sub,← mul_assoc,a]
  simp only [pairing,spin]
  ring

def ratio (A B C dC : ℝ) := dC^2 / (4*(A*C-B^2))

theorem chart_line {Z q A B C dC : ℝ} (hz : 0 < Z)
    (state : Chart Z q A B C dC) (rank : 0 < A*C-B^2) :
    ratio A B C dC = q^2+C/Z := by
  obtain ⟨h,v,rfl,rfl,rfl,rfl⟩ := state.represented
  unfold ratio
  apply (div_eq_iff (by positivity)).mpr
  rw [mul_div_cancel_left₀ _ hz.ne']
  have g := gram h v q
  rw [twist] at g ⊢
  linear_combination -4*Z^2*q^2*g

/-- Unit phase, no mixed response, exactly linear phase stiffness.
The difference from a flat gradient is the first quantity to resolve. -/
theorem deficit {Z k n A : ℝ} (hz : 0 < Z) (hk : 0 < k) (hn : 0 < n)
    (state : Chart Z 1 A 0 (k*n) k) (rank : 0 < A*(k*n)-(0:ℝ)^2) :
    k/(4*n)-A = k^2/(4*(Z+k*n)) := by
  have e := chart_line hz state rank
  unfold ratio at e
  have e' := (div_eq_iff (show (4:ℝ)*(A*(k*n)-0^2) ≠ 0 by positivity)).mp e
  have m : k^2*Z = (Z+k*n)*(4*(A*(k*n)-0^2)) := by
    rw [e']
    field_simp
  have t : k*Z = 4*A*n*(Z+k*n) := by
    apply mul_left_cancel₀ hk.ne'
    linear_combination m
  field_simp
  linear_combination t

end ExchangePhysics.ClockGravity.Projection.Response
