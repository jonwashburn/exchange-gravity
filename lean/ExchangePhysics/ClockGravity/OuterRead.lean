import ExchangePhysics.ClockGravity.Sufficiency

/-!
On any annulus: exact finite difference between arbitrary interiors
and arbitrary smooth shell data. The integrating factor is the very
same B from rate_is_weight. One spatial energy budget measures both
a finite clock change and a passing pulse. No linear-response
approximation is needed for the change of an entire interior.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

def slope (g r : ℝ) := -g/r

def CostCut (g a b : ℝ) (m K W : ℝ → ℝ) : Prop :=
  ∀ r ∈ Set.uIcc a b, HasDerivAt m (room g r (m r) * K r + W r) r

def RateCut (g a b : ℝ) (B K : ℝ → ℝ) : Prop :=
  ∀ r ∈ Set.uIcc a b, HasDerivAt B (-slope g r * K r * B r) r

def pricedDifference (g : ℝ) (B n K W L V : ℝ → ℝ) (r : ℝ) :=
  B r * (room g r (n r) * (L r - K r) + (V r - W r))

/-- A new layer with a different kinetic and stored price. The
coefficient of the kinetic difference uses the NEW opening, the
outer weighting uses the OLD kinetic price. -/
theorem finite_marginal (g r m n B K W L V : ℝ) :
    -slope g r * K * B * (n-m) +
    B * ((room g r n*L + V) - (room g r m*K + W)) =
    B * (room g r n * (L-K) + (V-W)) := by
  unfold slope room
  ring

/-- The exact price seen at the outer boundary, at finite amplitude.
Both solutions must use the same radius coordinate and the same g. -/
theorem outer_difference {g a b : ℝ} {B m n K W L V : ℝ → ℝ}
    (c : CostCut g a b m K W) (d : CostCut g a b n L V) (w : RateCut g a b B K)
    (hi : IntervalIntegrable (pricedDifference g B n K W L V) MeasureTheory.volume a b) :
    B b * (n b-m b) - B a * (n a-m a) =
      ∫ r in a..b, pricedDifference g B n K W L V r := by
  have h : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun x => B x * (n x-m x)) (pricedDifference g B n K W L V r) r := by
    intro r hr
    have u := (w r hr).mul ((d r hr).sub (c r hr))
    rw [Pi.sub_apply, finite_marginal] at u
    exact u
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt h hi).symm

/-- Leave all the outer material rows untouched, even with nonzero
pressure and flux. Every possible finite difference of the inner
energy is weighted by the same strictly local-to-the-annulus factor. -/
theorem same_exterior {g a b : ℝ} {B m n K W : ℝ → ℝ}
    (c : CostCut g a b m K W) (d : CostCut g a b n K W) (w : RateCut g a b B K)
    (unitB : B b = 1) :
    n b - m b = B a * (n a-m a) := by
  have hz : pricedDifference g B n K W K W = fun _ => 0 := by
    funext r
    simp [pricedDifference]
  have hi : IntervalIntegrable (pricedDifference g B n K W K W)
      MeasureTheory.volume a b := by
    rw [hz]
    exact intervalIntegrable_const
  have h := outer_difference c d w hi
  rw [hz,unitB,one_mul,intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h

/-- An empty comparator gives the full accounting formula without
adding any exterior binding resource. -/
theorem outer_total {g a b : ℝ} {B m K W : ℝ → ℝ}
    (c : CostCut g a b m K W) (w : RateCut g a b B K) (unitB : B b = 1)
    (hi : IntervalIntegrable (fun r => B r * (K r + W r)) MeasureTheory.volume a b) :
    m b = B a * m a + ∫ r in a..b, B r * (K r + W r) := by
  have h : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun x => B x * m x)
      (B r * (K r + W r)) r := by
    intro r hr
    have u := (w r hr).mul (c r hr)
    have z : -slope g r * K r * B r * m r + B r * (room g r (m r) * K r + W r) =
        B r * (K r + W r) := by
      unfold slope room
      ring
    rw [z] at u
    exact u
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt h hi
  rw [unitB, one_mul] at r
  linarith

/-- This expression integrates the *kinetic* price. For a fixed
radius observer the proper rate is B√F, whereas the two ray rates
in radius are ±BF. The distinction is testable in the exterior. -/
def relativeRate (g : ℝ) (K : ℝ → ℝ) (b r : ℝ) : ℝ :=
  Real.exp (∫ s in b..r, -slope g s * K s)

theorem rate_realized {g a b : ℝ} (K : ℝ → ℝ)
    (h : Continuous (fun s => -slope g s * K s)) :
    RateCut g a b (relativeRate g K b) K ∧ relativeRate g K b b = 1 ∧
      ∀ r, 0 < relativeRate g K b r := by
  refine ⟨?_, by simp [relativeRate], fun r => Real.exp_pos _⟩
  intro r _
  have j := (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable b r)
    (h.stronglyMeasurable.stronglyMeasurableAtFilter) h.continuousAt).exp
  unfold relativeRate
  rw [mul_comm]
  exact j

end ExchangePhysics.ClockGravity
