import ExchangePhysics.ClockGravity.Compression

/-!
The open infinite-dimensional part of the persistence test.
Fixed charge and an aligned phase remove the two neutral directions.
Positive openings need no common lower bound in the proposed
weighted estimate. An ordinary estimate follows while a lower
bound persists.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology MeasureTheory

structure CutData where
  h : ℝ → Dial
  p : ℝ → Dial
  w : ℝ → Dial
  m : ℝ → ℝ

def fullNorm (h p w : Dial) := pairing h h + 2 * kinetic p w

def Initial (g q M : ℝ) (u : CutData) : Prop :=
  u.m 0 = 0 ∧ Continuous u.m ∧ Continuous u.h ∧ Continuous u.p ∧ Continuous u.w ∧
  Tendsto u.m atTop (𝓝 M) ∧
  (∀ r, 0 < r → HasDerivAt u.h (u.w r) r ∧ 0 < room g r (u.m r) ∧
    HasDerivAt u.m
      (sphere r * radialBill (room g r (u.m r)) (u.h r) (u.p r) (u.w r)) r) ∧
  IntegrableOn (fun r => sphere r * fullNorm (u.h r) (u.p r) (u.w r)) (Set.Ioi 0) ∧
  IntegrableOn (fun r => sphere r * spin (u.h r) (u.p r)) (Set.Ioi 0) ∧
  (∫ r in Set.Ioi (0:ℝ), sphere r * spin (u.h r) (u.p r)) = q

def separated (G : ℝ → ℝ) (b : Rotor) (u : CutData) :=
  ∫ r in Set.Ioi (0:ℝ), sphere r *
    (pairing (u.h r - (b.f r,0)) (u.h r - (b.f r,0)) +
      2 * G r * kinetic (u.p r - (0,b.z r)) (u.w r - (b.j r,0)))

def Aligned (b : Rotor) (u : CutData) : Prop :=
  (∫ r in Set.Ioi (0:ℝ), sphere r * b.f r * (u.h r).2) = 0 ∧
  0 < (∫ r in Set.Ioi (0:ℝ), sphere r * b.f r * (u.h r).1)

def GapNear (g q M c d : ℝ) (b : Rotor) : Prop :=
  ∀ (u : CutData) (N : ℝ), Initial g q N u → Aligned b u →
    separated (fun _ => 1) b u < d^2 →
    c * separated (fun r => room g r (u.m r)) b u ≤ N - M

def PersistentNeighborhood : Prop :=
  ∃ q₀ d c : ℝ, 0 < c ∧ 0 < d ∧ d < q₀ ∧
    ∀ g q : ℝ, 0 ≤ g → g < d → |q-q₀| < d →
      ∃ M : ℝ, ∃ b : Rotor, Localized g q M b ∧ GapNear g q M c d b

/-- The radius of any region of severe focusing can be
estimated by the weighted distance, even when the unweighted
norm is not estimated by it. Inputs include an upper estimate
on the enclosed price from comparison with the smooth body. -/
theorem core_bound {r g E M C : ℝ} (hr : 0 < r) (hg : 0 < g)
    (small : g*C*r^2 ≤ 1/4) (mass : M ≤ C*r^3+E)
    (dark : room g r M ≤ 1/2) : r ≤ 4*g*E := by
  have h : r/2 ≤ g*M := by
    have k : 1/2 ≤ g*M/r := by unfold room at dark; linarith
    linarith [(le_div_iff₀ hr).mp k]
  linarith [mul_le_mul_of_nonneg_left mass hg.le, mul_le_mul_of_nonneg_right small hr.le]

/-- On an annulus a positive lower bound on the opening promotes
the weighted control to ordinary energy control. -/
theorem local_bound {F b : ℝ} (h : b ≤ F) (k : b ≤ 1) (u v y : Dial) :
    b*fullNorm u v y ≤ pairing u u + 2*F*kinetic v y := by
  have a (x : Dial) : 0 ≤ pairing x x := by
    unfold pairing
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have p : 0 ≤ kinetic v y :=
    add_nonneg (div_nonneg (a v) (by norm_num)) (div_nonneg (a y) (by norm_num))
  unfold fullNorm
  linarith [mul_le_mul_of_nonneg_right k (a u),mul_le_mul_of_nonneg_right h p]

end ExchangePhysics.ClockGravity
