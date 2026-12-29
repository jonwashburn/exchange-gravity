import ExchangePhysics.ClockGravity.Dilute

/-!
A local restoring inequality at fixed turn is distinct from
a global minimum, or a theorem controlling solutions for all time.
Use physical amplitudes and the two direct-transfer prices in
the open local comparison. No second mass for the disturbance.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity
open MeasureTheory

def sphericalCost (p : ℝ → ℝ) := ∫ x in Set.Ioi (0:ℝ), sphere x * p x

def cutPrice (h p w : Dial) := rateCost h p + rateCost h w

/-- h and p are coordinate rows, w the radial derivative of h. -/
structure RegularCut where
  h : ℝ → Dial
  p : ℝ → Dial
  w : ℝ → Dial
  B : ℝ → ℝ
  m : ℝ → ℝ

def RegularCut.turn (b : RegularCut) := sphericalCost fun x => spin (b.h x) (b.p x)
def RegularCut.mass (b : RegularCut) :=
  sphericalCost fun x => b.B x * (cutPrice (b.h x) (b.p x) (b.w x) + stored (b.h x))

def RegularCut.satisfies (b : RegularCut) (g : ℝ) : Prop :=
  b.m 0 = 0 ∧ b.w 0 = 0 ∧
  Continuous b.h ∧ Continuous b.w ∧ Continuous b.p ∧
  Continuous b.m ∧ Continuous b.B ∧ Filter.Tendsto b.B Filter.atTop (nhds 1) ∧
  Filter.Tendsto b.m Filter.atTop (nhds b.mass) ∧
  IntegrableOn (fun x => sphere x * spin (b.h x) (b.p x)) (Set.Ioi (0:ℝ)) ∧
  IntegrableOn (fun x => sphere x *
    (cutPrice (b.h x) (b.p x) (b.w x) + stored (b.h x))) (Set.Ioi (0:ℝ)) ∧
  ∀ x, 0 < x →
    let k := sphere x * cutPrice (b.h x) (b.p x) (b.w x)
    0 < room g x (b.m x) ∧ 0 < b.B x ∧ HasDerivAt b.h (b.w x) x ∧
    HasDerivAt b.m (room g x (b.m x)*k + sphere x * stored (b.h x)) x ∧
    HasDerivAt b.B (-slope g x*k*b.B x) x

def rotorSection (b : Rotor) (t : ℝ) : RegularCut :=
  ⟨bodyH b t, bodyP b t, turnSlope b t, b.B, b.m⟩

def weakDistanceSq (a b : RegularCut) :=
  sphericalCost fun x => pairing (a.h x-b.h x) (a.h x-b.h x) +
    pairing (a.w x-b.w x) (a.w x-b.w x) + pairing (a.p x-b.p x) (a.p x-b.p x)

def smallCut (a b : RegularCut) (d : ℝ) : Prop :=
  ∃ J Z : ℝ → Dial,
    (∀ x, 0 < x → HasDerivAt (a.w-b.w) (J x) x ∧ HasDerivAt (a.p-b.p) (Z x) x) ∧
    let T := fun x => pairing (a.h x-b.h x) (a.h x-b.h x) +
      pairing (a.w x-b.w x) (a.w x-b.w x) + pairing (a.p x-b.p x) (a.p x-b.p x) +
      pairing (J x) (J x) + pairing (Z x) (Z x) +
      2/x^2*pairing (a.w x-b.w x) (a.w x-b.w x)
    IntegrableOn (fun x => sphere x*T x) (Set.Ioi (0:ℝ)) ∧ sphericalCost T < d^2

/-- A strong neighborhood with a lower bound in the physical
energy norm modulo the common turn. This is an open specification. -/
def RestoringFamily : Prop :=
  ∀ g : ℝ, 0 < g → ∃ d : ℝ, 0 < d ∧ ∀ e, 0 < e → e < d →
    ∃ Q M : ℝ, ∃ b : Rotor, SelfHeld g Q M b ∧ b.ω^2 = 1-e^2 ∧
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ a : RegularCut, a.satisfies g → a.turn = Q →
        smallCut a (rotorSection b 0) R →
        ∃ t : ℝ, M + c*weakDistanceSq a (rotorSection b t) ≤ a.mass

/-- X and Y are integrated local and exterior contributions to
the second variation. The order identity is Fubini with m varied
by the same radial equation. -/
theorem weighted_hessian (δ localTerm X Y : ℝ) (order : X = Y) :
    localTerm - δ*X - δ*Y = localTerm - 2*δ*X := by rw [order]; ring

/-- A zero constrained mode must be a multiple of the scaling
direction. Its mass projection is nonzero. -/
theorem no_scaling_mode {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] E) (a : E →ₗ[ℝ] ℝ) (w u v : E)
    (inj : Function.Injective L)
    (scale : L w = (-2:ℝ) • u) (mass : 0 < a w)
    (c : ℝ) (mode : L v = c • u) (tangent : a v = 0) : v = 0 := by
  have e : v = (-c/2) • w := by
    apply inj
    rw [mode,L.map_smul,scale,smul_smul,show -c/2*(-2) = c by ring]
  rw [e,a.map_smul,smul_eq_mul] at tangent
  rw [e,(mul_eq_zero.mp tangent).resolve_right mass.ne',zero_smul]

/-- p is the squared distance to the relation Y = J U,
a the squared H¹ displacement, k the scaled loss to the mass
projection, z the full price excess at equal charge. -/
theorem restore_from_bounds (p a k δ c z : ℝ)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hd : 0 < δ) (hc : 0 < c)
    (loss : k ≤ p/8+δ*c*a/4)
    (form : p/4+δ*c*a/2-k ≤ z) :
    p/8+δ*c*a/4 ≤ z ∧ (z ≤ 0 → p = 0 ∧ a = 0) := by
  have t : p/8+δ*c*a/4 ≤ z := by linarith
  refine ⟨t,fun h => ?_⟩
  have u : 0 ≤ δ*c*a := by positivity
  have v : δ*c*a = 0 := by linarith
  exact ⟨by linarith,(mul_eq_zero.mp v).resolve_left (by positivity)⟩

end ExchangePhysics.ClockGravity
