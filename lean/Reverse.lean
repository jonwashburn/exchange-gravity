import SourceClock

/-! Finite work, continuum selection, and the inverse clock problem.
The finite equation describes the scalar work of a single cell.
No existence or convergence of solutions is asserted. -/
open Filter Topology
noncomputable section
namespace ExchangePhysics.ClockGravity.Projection
open SignalGeometry
set_option autoImplicit false

/-- Time endpoints x,y with radii a,b, side neighbors l,p, stored
prices X,Y and exponential divided difference s. -/
structure WorkCell where
  a : ℝ
  b : ℝ
  l : ℝ
  p : ℝ
  X : ℝ
  Y : ℝ
  s : ℝ

def WorkCell.load (d : WorkCell) :=
  ((d.a + d.b)/2)*((d.a*d.X + d.b*d.Y)/2)
def WorkCell.jump (d : WorkCell) := d.a^2+d.b^2-d.l^2-d.p^2
def WorkCell.residual (d : WorkCell) (k e : ℝ) :=
  e^2*d.s*(k*d.load - 1) - d.jump

/-- z allows an initially unknown *common* step conversion.
The mixed derivative limit uses u=t-x, v=t+x. No assumed relation
between the continuum response W and the finite coefficient k. -/
structure Refinement (d : ℝ → WorkCell) (k r S O z W : ℝ) : Prop where
  pos : 0 < O
  weight : Tendsto (fun e => (d e).s) (𝓝[≠] 0) (𝓝 (2*O*z))
  material : Tendsto (fun e => (d e).load) (𝓝[≠] 0) (𝓝 (r^2*S))
  geometry : Tendsto (fun e => (d e).jump / e^2) (𝓝[≠] 0) (𝓝 (2*O*r^2*W))
  work : Tendsto (fun e => (d e).residual k e / e^2) (𝓝[≠] 0) (𝓝 0)

theorem jump_conversion {r : ℝ} (hr : 0 < r) (O α β W : ℝ) :
    4 * (2*α*β + 2*r*meetStep r O α β W) = 2*O*r^2*W := by
  unfold meetStep
  field_simp
  ring

theorem work_limit {d : ℝ → WorkCell} {k r S O z W : ℝ}
    (f : Refinement d k r S O z W) :
    r^2*W = z*(k*(r^2*S) - 1) := by
  have m := f.weight.mul (((tendsto_const_nhds (x := k)).mul f.material).sub
    (tendsto_const_nhds (x := (1:ℝ))))
  have q : Tendsto (fun e => (d e).residual k e / e^2) (𝓝[≠] 0)
      (𝓝 (2*O*z*(k*(r^2*S)-1) - 2*O*r^2*W)) := by
    apply (m.sub f.geometry).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have h : e ≠ 0 := he
    unfold WorkCell.residual
    field_simp
  have eq := tendsto_nhds_unique q f.work
  have hO := f.pos
  apply mul_left_cancel₀ (show 2*O ≠ 0 by positivity)
  linear_combination -eq

/-- The same site and kinetic coefficient is part of the finite
account. Its equality to the continuum coupling is a conclusion.
The positive store and blank must share the calibration z. -/
theorem select_from_work {c : ℝ → ℝ → ℝ → Oriented}
    {k r S O P z t : ℝ} {d blank : ℝ → WorkCell}
    (inv : Spectator k) (phase : PhaseLaw c) (hr : 0 < r) (hs : 0 < S)
    (flat : meetStep r 4 (-1) 1 (c r 0 0).W = 0)
    (empty : Refinement blank k r 0 P z (c r 0 0).W)
    (live : Refinement d k r S O z (c r S t).W) :
    z = 1 ∧ (c 1 0 0).k = 2 ∧ ∀ R T u : ℝ, 0 < R → 0 < T →
      (c R T u).k = 2 := by
  have a := work_limit empty
  rw [empty_calibration hr flat] at a
  have hz : z = 1 := by
    rw [show r^2 * (-1 / r^2) = -1 by field_simp] at a
    linarith
  have b := work_limit live
  rw [hz, (spectator_iff k).mp inv, (phase.classify hr hs t).2,
      empty_calibration hr flat] at b
  have hk : (c 1 0 0).k = 2 := by
    apply mul_right_cancel₀ (show r^2*S ≠ 0 by positivity)
    rw [mul_add, show r^2 * (-1 / r^2) = -1 by field_simp] at b
    linear_combination b
  exact ⟨hz,hk,fun _ _ u hp hq => (phase.classify hp hq u).1.trans hk⟩

/-- Q is squared proper time per unit outgoing label.
A fixed common rescaling of Q cancels. -/
def reverseE (r F dF Q dQ : ℝ) := (dQ/Q - dF/F)/(4*r)
def reverseS (r F dF Q dQ : ℝ) :=
  (1-F-r*dF)/(2*r^2) - F*reverseE r F dF Q dQ

theorem recover_prices {r O α B : ℝ} {h b : Dial}
    (hr : 0 < r) (ho : 0 < O) (hf : 0 < openRun O α 1)
    (side : directSide r 2 1 0 (B/O) h b = 0) :
    let J := areaStep r O 2 α 1 h
    let F := openRun O α 1
    let dF := (-4*J*O + 4*α*B)/O^2
    let Q := tickSq O α
    let dQ := -B*α - O*J
    reverseE r F dF Q dQ = rateCost h b ∧
    reverseS r F dF Q dQ = stored h := by
  have ha : α ≠ 0 := by
    intro e
    simp [e,openRun] at hf
  have hb : B = (2*r*rateCost h b)*O := by
    apply (div_eq_iff ho.ne').mp
    unfold directSide at side
    linarith
  dsimp only
  rw [hb]
  unfold reverseS reverseE tickSq openRun areaStep share
  constructor <;> field_simp <;> ring

/-- Slope is the directional derivative of the store. -/
theorem turn_square (h b : Dial) :
    2*rateCost h b*stored h*(stored h+2) - gainSlope h b^2 = spin h b^2 := by
  obtain ⟨p,q⟩ := radial_discount h b
  unfold bill at q
  unfold stored
  linear_combination p + 2*q

/-- The two scalar prices cannot see the handedness of a turn. -/
theorem turn_ambiguity (x v w : ℝ) :
    rateCost (x,0) (v,w) = rateCost (x,0) (v,-w) ∧
    gainSlope (x,0) (v,w) = gainSlope (x,0) (v,-w) ∧
    spin (x,0) (v,w) = -spin (x,0) (v,-w) := by
  simp only [rateCost,tangentPrice,gainSlope,pairing,spin]
  exact ⟨by ring,by ring,by ring⟩

/-- One independent nonzero physical stress calibration. The price
E and stress T use the same physical affine parameter. -/
theorem stress_scale {G c Z T E : ℝ} (live : 0 < E) (hz : 0 < Z)
    (stress : T = Z*(2*E)) (matchG : 4*Real.pi*G*Z = c^4) :
    G = c^4*E/(2*Real.pi*T) := by
  rw [stress]
  apply (eq_div_iff (by positivity)).mpr
  linear_combination E*matchG

/-- In native radius units M is the derivative of r(1-F), and C
is the scaled log clock gradient with its vacuum part removed. -/
def massSlope (r F dF : ℝ) := 1-F-r*dF
def clockExcess (r F Q dQ : ℝ) := r*F*(dQ/Q) - (1-F)

/-- D = (ρ-p)/2, N = ρ+p-2j in the fixed-radius frame, j outward.
Only the two conditional stress identifications are used. -/
theorem stress_test {r F dF Q dQ U ρ p j : ℝ}
    (hr : 0 < r) (hf : 0 < F) (hu : 0 < U)
    (store : U*reverseS r F dF Q dQ = (ρ-p)/2)
    (null : 2*U*F*reverseE r F dF Q dQ = ρ+p-2*j) :
    U*massSlope r F dF = 2*r^2*(ρ-j) ∧
    U*clockExcess r F Q dQ = 2*r^2*(p-j) ∧
    (ρ-j)*clockExcess r F Q dQ = (p-j)*massSlope r F dF := by
  have a : massSlope r F dF =
      2*r^2*(reverseS r F dF Q dQ + F*reverseE r F dF Q dQ) := by
    unfold reverseS massSlope
    field_simp
    ring
  have b : clockExcess r F Q dQ =
      2*r^2*(F*reverseE r F dF Q dQ - reverseS r F dF Q dQ) := by
    unfold clockExcess reverseS reverseE
    generalize dQ / Q = y
    field_simp
    ring
  have m : U*massSlope r F dF = 2*r^2*(ρ-j) := by
    rw [a]
    linear_combination 2*r^2*store + r^2*null
  have c : U*clockExcess r F Q dQ = 2*r^2*(p-j) := by
    rw [b]
    linear_combination r^2*null - 2*r^2*store
  refine ⟨m,c,?_⟩
  apply mul_left_cancel₀ hu.ne'
  linear_combination (ρ-j)*c - (p-j)*m

/-- H² is the square of the independently calibrated outgoing
derivative of D, in native length units. The unobserved turning
term enters with a definite sign. -/
theorem gradient_budget {h b : Dial} {U F D N H : ℝ}
    (hu : 0 < U) (store : D = U*stored h)
    (null : N = 2*U*F*rateCost h b)
    (grad : H^2 = F*U^2*gainSlope h b^2) :
    H^2 - 2*N*D = N*D^2/U - F*U^2*spin h b^2 := by
  rw [grad,store,null]
  field_simp
  linear_combination -F*turn_square h b

/-- L is the physical length of one native unit. This lower bound
is an equality for an independently established zero turn. -/
theorem scale_bound {U F D N H L G c ω : ℝ}
    (hu : 0 < U) (hf : 0 < F) (hd : 0 < D) (hn : 0 < N)
    (hl : 0 < L) (hc : 0 < c)
    (budget : H^2 - 2*N*D = N*D^2/U - F*U^2*ω^2)
    (matching : 4*Real.pi*G*(U*L^2) = c^4) :
    let g := c^4*(H^2 - 2*N*D)/(4*Real.pi*L^2*N*D^2)
    g ≤ G ∧ (g = G ↔ ω = 0) := by
  have diff : G*(4*Real.pi*L^2*N*D^2) - c^4*(H^2 - 2*N*D) = c^4*F*U^2*ω^2 := by
    rw [budget]
    apply mul_left_cancel₀ hu.ne'
    field_simp
    linear_combination N*D^2*matching
  have den : 0 < 4*Real.pi*L^2*N*D^2 := by positivity
  dsimp only
  rw [div_le_iff₀ den,div_eq_iff den.ne']
  constructor
  · exact sub_nonneg.mp (diff.symm ▸ (show 0 ≤ c^4*F*U^2*ω^2 by positivity))
  · constructor
    · intro e
      rw [e,sub_self] at diff
      by_contra h
      exact (show 0 < c^4*F*U^2*ω^2 by positivity).ne diff
    · intro e
      rw [e] at diff
      linarith

/-- d is the derivative of D per physical length along the locally
normalized outgoing null direction. This is data, not a fitted lapse. -/
def gradientRatio (D N d : ℝ) := d^2 / (N*D)

/-- For a nonturning source the gradient ratio is affine in D.
Neither a clock shift nor a measured Newton constant enters the ratio. -/
theorem nonturning_line {U L D N d : ℝ} (hu : 0 < U) (hl : 0 < L)
    (hd : 0 < D) (hn : 0 < N)
    (budget : (L*d)^2 - 2*N*D = N*D^2/U) :
    gradientRatio D N d = 2/L^2 + D/(U*L^2) := by
  have b := (eq_div_iff hu.ne').mp budget
  unfold gradientRatio
  field_simp
  linear_combination b

/-- Difference of two independently nonturning preparations removes
the unknown common native length. Newton matching is still explicit. -/
theorem two_gradients {U L G c D N d X Y x : ℝ}
    (hu : 0 < U) (hl : 0 < L) (hd : 0 < D) (hn : 0 < N)
    (hx : 0 < X) (hy : 0 < Y) (ne : X ≠ D)
    (first : (L*d)^2 - 2*N*D = N*D^2/U)
    (second : (L*x)^2 - 2*Y*X = Y*X^2/U)
    (matching : 4*Real.pi*G*(U*L^2) = c^4) :
    G = c^4*(gradientRatio X Y x - gradientRatio D N d)/(4*Real.pi*(X-D)) := by
  rw [nonturning_line hu hl hx hy second, nonturning_line hu hl hd hn first,
    add_sub_add_left_eq_sub, ← sub_div, ← matching]
  have h := sub_ne_zero.mpr ne
  field_simp

/-- Changes of local normalization of the null direction rescale
the directional derivative once and the contraction twice. -/
theorem null_units {t : ℝ} (ht : t ≠ 0) (D N d : ℝ) :
    gradientRatio D (t^2*N) (t*d) = gradientRatio D N d := by
  unfold gradientRatio
  rw [mul_pow, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

/-- A set of preparations at the same D. One must actually have
access to an aligned slope. Neither its identity nor a value of G
is an input to maximizing the observed ratio. -/
theorem highest_ratio {ι : Type} {U L D : ℝ} {N d F ω : ι → ℝ}
    (hu : 0 < U) (hl : 0 < L) (hd : 0 < D)
    (hn : ∀ i, 0 < N i) (hf : ∀ i, 0 < F i)
    (budget : ∀ i, (L*d i)^2 - 2*N i*D =
      N i*D^2/U - F i*U^2*(ω i)^2)
    (access : ∃ i, ω i = 0) :
    IsGreatest (Set.range fun i => gradientRatio D (N i) (d i))
      (2/L^2 + D/(U*L^2)) := by
  constructor
  · obtain ⟨i,e⟩ := access
    have b := budget i
    rw [e] at b
    exact ⟨i, nonturning_line hu hl hd (hn i) (by simpa using b)⟩
  · rintro y ⟨i,rfl⟩
    have ni := hn i
    have fi := hf i
    have w : (L*d i)^2 - 2*N i*D ≤ N i*D^2/U := by
      rw [budget i]
      exact sub_le_self _ (by positivity)
    have q := (le_div_iff₀ hu).mp w
    unfold gradientRatio
    field_simp
    linear_combination q

end ExchangePhysics.ClockGravity.Projection
