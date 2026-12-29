import ExchangePhysics.ClockGravity.BlindDirection

/-!
Infinitesimal energy in a general frame. A differentiable
boundary-only reading at a shrinking sphere has a linear first
variation in the curvature data of the normal slice. Isotropy and
a round calibration determine the entire even part. No integration
rule over angular directions and no equation for spacetime is an
input to the algebra below.
-/
open Filter Topology

noncomputable section
namespace ExchangePhysics.ClockGravity

abbrev ThreeReadings := ℝ × ℝ × ℝ
/-- Diagonal Ricci readings, then off-diagonals 23,31,12. -/
abbrev SliceRicci := ThreeReadings × ThreeReadings
def diag3 (x y z : ℝ) : SliceRicci := ((x,y,z),0)
def ricciSum (R : SliceRicci) := R.1.1 + R.1.2.1 + R.1.2.2

/-- Half turns about each axis and one cyclic change of axes.
The unit round calibration is section curvature one, Ricci two
in each spatial direction. -/
def RoundRead (f : SliceRicci →ₗ[ℝ] ℝ) : Prop :=
  (∀ a b c x y z : ℝ,
    f ((a,b,c),(x,-y,-z)) = f ((a,b,c),(x,y,z)) ∧
    f ((a,b,c),(-x,y,-z)) = f ((a,b,c),(x,y,z)) ∧
    f ((a,b,c),(-x,-y,z)) = f ((a,b,c),(x,y,z))) ∧
  (∀ a b c, f (diag3 b c a) = f (diag3 a b c)) ∧
  f (diag3 2 2 2) = 1

theorem sphere_first {f : SliceRicci →ₗ[ℝ] ℝ} (read : RoundRead f) (R : SliceRicci) :
    f R = ricciSum R / 6 := by
  obtain ⟨rot,turn,unit⟩ := read
  obtain ⟨⟨a,b,c⟩,x,y,z⟩ := R
  obtain ⟨u,v,w⟩ := rot a b c x y z
  have e :
      (((a,b,c),(x,y,z)):SliceRicci) + ((a,b,c),(x,-y,-z)) +
        ((a,b,c),(-x,y,-z)) + ((a,b,c),(-x,-y,z)) = (4:ℝ) • diag3 a b c := by
    ext <;> simp [diag3] <;> ring
  have t : diag3 a b c + diag3 b c a + diag3 c a b = ((a+b+c)/2) • diag3 2 2 2 := by
    ext <;> simp [diag3] <;> ring
  have e' := congrArg f e
  have t' := congrArg f t
  simp only [map_add,map_smul,smul_eq_mul,u,v,w] at e'
  simp only [map_add,map_smul,smul_eq_mul,turn b c a,turn a b c,unit] at t'
  simp only [ricciSum]
  linarith

/-- Reversing the normal exchanges the two opening families.
Dependence linear in the odd curvature data cancels. -/
theorem odd_input {B : Type*} [AddCommGroup B] [Module ℝ B]
    (f : (SliceRicci × B) →ₗ[ℝ] ℝ)
    (swap : ∀ R b, f (R,-b) = f (R,b)) (R : SliceRicci) (b : B) :
    f (R,b) = f (R,0) := by
  have p : (R,b) + (R,-b) = (R,(0:B)) + (R,0) := by simp
  have q := congrArg f p
  rw [map_add,map_add,swap] at q
  linarith

/-- An area radius r is used in both limits. The first limit
is a smooth first variation of the calibrated reading g m/r.
The second counts the actual energy in a vanishing volume. -/
theorem charge_to_curvature {f : SliceRicci →ₗ[ℝ] ℝ} (read : RoundRead f)
    (R : SliceRicci) (g e : ℝ) (m : ℝ → ℝ)
    (area : Tendsto (fun r => (g*m r/r)/r^2) (𝓝[>] 0) (𝓝 (f R)))
    (energy : Tendsto (fun r => m r/r^3) (𝓝[>] 0) (𝓝 (4*Real.pi*e/3))) :
    ricciSum R / 2 = 4*Real.pi*g*e := by
  have a : Tendsto (fun r => (g*m r/r)/r^2) (𝓝[>] 0) (𝓝 (g*(4*Real.pi*e/3))) := by
    apply (energy.const_mul g).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    field_simp
  have b := tendsto_nhds_unique area a
  rw [sphere_first read] at b
  linarith

/-- A symmetric quadratic equation that holds on future timelike
vectors holds on all vectors. Evaluate the time polynomial at
three admissible positive times. -/
theorem all_directions (a : ℝ) (b d : SpaceRows → ℝ)
    (time : ∀ t x, 0 < t → spatialSq x < t^2 → a*t^2+2*t*b x+d x = 0)
    (x : SpaceRows) : a = 0 ∧ b x = 0 ∧ d x = 0 := by
  let u := spatialSq x + 1
  have h : 0 ≤ spatialSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p : 0 < u := by unfold u; positivity
  have g : spatialSq x < u^2 := by unfold u; nlinarith
  have t₁ := time u x p g
  have t₂ := time (2*u) x (by positivity) (by nlinarith)
  have t₃ := time (3*u) x (by positivity) (by nlinarith)
  have a₀ : a*u^2 = 0 := by linarith
  have b₀ : u*b x = 0 := by linarith
  have A := (mul_eq_zero.mp a₀).resolve_right (pow_ne_zero _ p.ne')
  have B := (mul_eq_zero.mp b₀).resolve_left p.ne'
  rw [A,B] at t₁
  exact ⟨A,B, by linarith⟩

/-- A rival that is rotation invariant but nondifferentiable
at an isotropic sphere can add a norm of the trace-free response.
On diagonal data only, the scalar trace misses no smooth linear
alternative, yet sees none of this rival at round calibration. -/
def unevenRead (a b c : ℝ) := (a+b+c)/6 + |a-b|+|b-c|+|c-a|

theorem uneven_rival (a b c k : ℝ) (n : a ≠ b) :
    unevenRead k k k = k/2 ∧ unevenRead b c a = unevenRead a b c ∧
      0 < unevenRead a b c + unevenRead (-a) (-b) (-c) := by
  simp only [unevenRead,sub_self,abs_zero]
  have p := abs_pos.mpr (sub_ne_zero.mpr n)
  refine ⟨by ring,by ring,?_⟩
  linarith [abs_nonneg (b-c),abs_nonneg (c-a),
    abs_nonneg (-a - -b),abs_nonneg (-b - -c),abs_nonneg (-c - -a)]

end ExchangePhysics.ClockGravity
