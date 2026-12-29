import ExchangePhysics.ClockGravity.NativePulse

/-!
The characteristic PDE and the statement of its local construction
are separate from the sign test on a finite receiving region.
Here x=(u,v). Only the two incoming histories are prescribed.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

abbrev Label := ℝ × ℝ
structure CrossingData where
  r : Label → ℝ
  h : Label → Dial
  l : Label → ℝ

def alongU {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Label → E) (x : Label) := deriv (fun t => f (t,x.2)) x.1
def alongV {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Label → E) (x : Label) := deriv (fun t => f (x.1,t)) x.2

def ThreeChanges (k : ℝ) (b : CrossingData) (x : Label) : Prop :=
  let r := b.r x
  let O := Real.exp (b.l x)
  let α := alongU b.r x
  let β := alongV b.r x
  let a := alongU b.h x
  let z := alongV b.h x
  0 < r ∧
  alongV (alongU b.r) x = areaStep r O k α β (b.h x) ∧
  alongV (alongU b.h) x = writeStep r O α β (b.h x) a z ∧
  alongV (alongU b.l) x = clockStep r O k α β a z

def sideU (k : ℝ) (b : CrossingData) (x : Label) :=
  sideError (b.r x) k (alongU b.r x) (alongU (alongU b.r) x)
    (alongU b.l x) (alongU b.h x)
def sideV (k : ℝ) (b : CrossingData) (x : Label) :=
  sideError (b.r x) k (alongV b.r x) (alongV (alongV b.r) x)
    (alongV b.l x) (alongV b.h x)

def rectangle (u v : ℝ) := Set.Icc (0:ℝ) u ×ˢ Set.Icc (0:ℝ) v
def WritesOn (b : CrossingData) (s : Set Label) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ 2 b.r x ∧ ContDiffAt ℝ 2 b.h x ∧ ContDiffAt ℝ 2 b.l x
def MatchAt (a b : CrossingData) (x : Label) :=
  a.r x = b.r x ∧ a.h x = b.h x ∧ a.l x = b.l x
def OnSides (a b : CrossingData) (u v : ℝ) :=
  (∀ x ∈ Set.Icc 0 u, MatchAt a b (x,0)) ∧ (∀ y ∈ Set.Icc 0 v, MatchAt a b (0,y))
def FlowsOn (k : ℝ) (b : CrossingData) (s : Set Label) :=
  WritesOn b s ∧ ∀ x ∈ s, ThreeChanges k b x

/-- The comparison field i supplies only the two traces of
smooth data with a common corner. Existence, transport of the
constraints, and uniqueness on every past subrectangle. -/
def LocalCone : Prop :=
  ∀ k : ℝ, ∀ i : CrossingData, WritesOn i (rectangle 1 1) → 0 < i.r (0,0) →
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ b : CrossingData,
      OnSides i b d d ∧ FlowsOn k b (rectangle d d) ∧
      (∀ x ∈ rectangle d d, b.r x * sideU k b x =
        i.r (x.1,0) * sideU k i (x.1,0) ∧ b.r x * sideV k b x =
        i.r (0,x.2) * sideV k i (0,x.2)) ∧
      (∀ u v : ℝ, 0 < u → u ≤ d → 0 < v → v ≤ d → ∀ c : CrossingData,
        OnSides i c u v → FlowsOn k c (rectangle u v) →
        ∀ x ∈ rectangle u v, MatchAt b c x)

/-- If the mass derivative per radius of the plus history is
smaller, then the plus mass is strictly greater on the inward
part of the received slice. An infinitesimal sign gives a genuine
nonzero signal on a whole one-sided interval. -/
theorem finite_readout {x p q : ℝ} {m n : ℝ → ℝ}
    (same : m x = n x) (hm : HasDerivAt m p x) (hn : HasDerivAt n q x)
    (order : p < q) :
    ∀ᶠ y in 𝓝[<] x, n y < m y := by
  have s := hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Set.Iio x by simp)
    |>.mp (hm.sub hn).hasDerivWithinAt
  filter_upwards [s.eventually (gt_mem_nhds (sub_neg.mpr order)), self_mem_nhdsWithin]
    with y hy hx
  rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, same, sub_self, sub_zero] at hy
  exact sub_pos.mp ((div_neg_iff.mp hy).resolve_right
    (fun w => (not_lt.mpr (sub_nonpos.mpr (le_of_lt (show y < x from hx)))) w.2)).1

/-- The sign of a finite mass difference is resolved by the actual
opening product. No zero-backreaction probe is presumed. -/
theorem finite_room {g r m n : ℝ} (hg : 0 < g) (hr : 0 < r) (k : n < m) :
    room g r m < room g r n := by
  unfold room
  exact sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left k hg) hr) _

end ExchangePhysics.ClockGravity
