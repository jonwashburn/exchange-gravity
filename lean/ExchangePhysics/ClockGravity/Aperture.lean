import ExchangePhysics.Spacetime

/-!
Given a round family of exchanges of area 4πr² let a,b be the two positive,
oppositely oriented rates of area change divided by 8π per unit affine
parameter. Their product is independent of the common null calibration.
u a b p is the new a after an oppositely travelling pulse of energy p
in that local frame. The other opening b is unchanged for that passage.
We classify transparent crossings, without assuming differentiability,
a metric field equation, a law for a massive probe or an inverse square.
The possibility of *lowering* either opening is a physical input.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

abbrev Update := ℝ → ℝ → ℝ → ℝ

/-- Conditions at one crossing. An observer can resolve any smaller
positive reading, and different nonnegative prices for the same positive
transition would be observable. No continuation beyond zero is used. -/
structure Passage (u : Update) : Prop where
  empty : ∀ a b : ℝ, 0 < a → 0 < b → u a b 0 = a
  reach : ∀ a b x : ℝ, 0 < a → 0 < b → 0 < x → x ≤ a →
    ∃ p : ℝ, 0 ≤ p ∧ u a b p = x
  resolve : ∀ a b p q : ℝ, 0 < a → 0 < b → 0 ≤ p → 0 ≤ q →
    0 < u a b p → u a b p = u a b q → p = q
  split : ∀ a b p q : ℝ, 0 < a → 0 < b → 0 ≤ p → 0 ≤ q → 0 < u a b p →
    u a b (p + q) = u (u a b p) b q
  boost : ∀ a b p k : ℝ, 0 < a → 0 < b → 0 ≤ p → 0 < k →
    u (k*a) (b/k) (k*p) = k * u a b p

/-- Holding both actual incident pulse energies fixed, it makes no
difference to a whether the update to b has already been read. Universal
quantification also gives the condition for the opposite direction. -/
def Transparent (u : Update) : Prop :=
  ∀ a b p q : ℝ, 0 < a → 0 < b → 0 ≤ p → 0 ≤ q →
    0 < u a b p → 0 < u b a q → u a (u b a q) p = u a b p

variable {u : Update}

theorem cannot_grow (h : Passage u) {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) : u a b p ≤ a := by
  by_contra! hgt
  have hx := ha.trans hgt
  obtain ⟨q, hq, he⟩ := h.reach _ _ _ hx hb ha hgt.le
  have heq : u a b (p+q) = a := (h.split _ _ _ _ ha hb hp hq hx).trans he
  have hz := h.resolve a b 0 (p+q) ha hb le_rfl (add_nonneg hp hq)
    (by rw [h.empty _ _ ha hb]; exact ha) ((h.empty _ _ ha hb).trans heq.symm)
  have : p = 0 := by linarith
  rw [this, h.empty _ _ ha hb] at hgt
  exact (lt_irrefl _ hgt)

/-- Move the idle opening, using no continuity or small-pulse limit. -/
theorem other_absent (h : Passage u) (hc : Transparent u) {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hx : 0 < u a b p)
    (c : ℝ) (hc' : 0 < c) : u a c p = u a b p := by
  rcases le_total c b with hcb | hbc
  · obtain ⟨q, hq, he⟩ := h.reach b a c hb ha hc' hcb
    have H := hc a b p q ha hb hp hq hx (he.symm ▸ hc')
    rwa [he] at H
  · obtain ⟨q, hq, he⟩ := h.reach c a b hc' ha hb hbc
    obtain ⟨s, hs, ht⟩ := h.reach a c _ ha hc' hx (cannot_grow h ha hb hp)
    have H := hc a c s q ha hc' hs hq (ht.symm ▸ hx) (he.symm ▸ hb)
    rw [he, ht] at H
    have := h.resolve _ _ _ _ ha hb hp hs hx H.symm
    exact this.symm ▸ ht

theorem scale_opening (h : Passage u) (hc : Transparent u)
    {p : ℝ} (hp : 0 ≤ p) (hx : 0 < u 1 1 p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : u a b (a*p) = a * u 1 1 p := by
  have H := h.boost 1 1 p a one_pos one_pos hp ha
  rw [mul_one] at H
  have hpos : 0 < u a (1 / a) (a * p) := H.symm ▸ (mul_pos ha hx)
  exact (other_absent h hc ha (by positivity) (mul_nonneg ha.le hp) hpos b hb).trans H

/-- The two ways of reaching the same PRODUCT of two surviving readings
must spend the same amount. This forces the linear response. -/
theorem product_price (h : Passage u) (hc : Transparent u) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < u 1 1 p) (hy : 0 < u 1 1 q) :
    p + u 1 1 p * q = q + u 1 1 q * p := by
  have H : u 1 1 (p + u 1 1 p * q) = u 1 1 p * u 1 1 q := by
    rw [h.split _ _ _ _ one_pos one_pos hp (mul_nonneg hx.le hq) hx]
    exact scale_opening h hc hq hy hx one_pos
  have K : u 1 1 (q + u 1 1 q * p) = u 1 1 q * u 1 1 p := by
    rw [h.split _ _ _ _ one_pos one_pos hq (mul_nonneg hy.le hp) hy]
    exact scale_opening h hc hp hx hy one_pos
  exact h.resolve _ _ _ _ one_pos one_pos (by positivity) (by positivity)
    (by rw [H]; positivity) (by rw [H, K, mul_comm])

theorem aperture_rigidity (h : Passage u) (hc : Transparent u) :
    ∃ g : ℝ, 0 < g ∧ ∀ a b p : ℝ, 0 < a → 0 < b → 0 ≤ p →
      0 < u a b p → u a b p = a - g*p := by
  obtain ⟨q, hq, hy⟩ := h.reach 1 1 (1/2) one_pos one_pos (by norm_num) (by norm_num)
  have hq' : 0 < q := lt_of_le_of_ne hq (by
    intro hz
    rw [← hz, h.empty _ _ one_pos one_pos] at hy
    norm_num at hy)
  refine ⟨1/(2*q), by positivity, ?_⟩
  intro a b p ha hb hp hx
  have hs := h.boost a b p a⁻¹ ha hb hp (by positivity)
  rw [inv_mul_cancel₀ ha.ne'] at hs
  have hx' : 0 < u 1 (b/a⁻¹) (a⁻¹*p) := by rw [hs]; positivity
  have H := other_absent h hc one_pos (by positivity) (show 0 ≤ a⁻¹*p by positivity)
    hx' 1 one_pos
  rw [hs] at H
  have E := product_price h hc (show 0 ≤ a⁻¹*p by positivity) hq
    (by rw [H]; positivity) (by rw [hy]; norm_num)
  rw [H, hy] at E
  field_simp at E ⊢
  linarith

def pulse (g : ℝ) : Update := fun a _ p => a - g*p

theorem pulse_realizes {g : ℝ} (hg : 0 < g) : Passage (pulse g) ∧ Transparent (pulse g) := by
  constructor
  · constructor
    · intros; simp [pulse]
    · intro a b x ha hb hx hxa
      refine ⟨(a-x)/g, div_nonneg (sub_nonneg.mpr hxa) hg.le, ?_⟩
      unfold pulse
      field_simp
      ring
    · intro a b p q ha hb hp hq hx he
      unfold pulse at he
      exact mul_left_cancel₀ hg.ne' (sub_right_injective he)
    · intros; unfold pulse; ring
    · intros; unfold pulse; ring
  · intros a b p q ha hb hp hq hx hy; rfl

/-- The covered area is a two-sided reading. Its determinant is ab. -/
def openings (a b : ℝ) : Exchange :=
  herm ((a+b)/2) 0 0 ((a-b)/2)

theorem area_det (a b : ℝ) : (openings a b).det = ((a*b : ℝ) : ℂ) := by
  unfold openings
  rw [det_herm_eq_minkowski]
  congr 1
  ring

/-- Candidate energy inside a round cut. g is twice the gravitational
coupling in units with limiting speed one. -/
def inside (g r a b : ℝ) : ℝ := (r^2 - a*b)/(g*r)

theorem one_book (g r a b p q : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    inside g r (pulse g a b p) (pulse g b a q) =
      inside g r a b + (b/r)*p + (a/r)*q - (g/r)*p*q := by
  unfold inside pulse
  field_simp
  ring

/-- The same balance and a flat empty cut determine the reading on a
round untrapped region with openings each at most the flat calibration. -/
theorem unique_inside (M : ℝ → ℝ → ℝ) (g r : ℝ) (hg : 0 < g) (hr : 0 < r)
    (h0 : M r r = 0)
    (hl : ∀ a b p : ℝ, 0 ≤ p → 0 < a-g*p → M (a-g*p) b = M a b + b/r*p)
    (hv : ∀ a b q : ℝ, 0 ≤ q → 0 < b-g*q → M a (b-g*q) = M a b + a/r*q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (har : a ≤ r) (hbr : b ≤ r) :
    M a b = inside g r a b := by
  have A : r - g*((r-a)/g) = a := by field_simp; ring
  have B : r - g*((r-b)/g) = b := by field_simp; ring
  have L := hl r r ((r-a)/g) (by exact div_nonneg (sub_nonneg.mpr har) hg.le)
    (by rw [A]; exact ha)
  have R := hv a r ((r-b)/g) (by exact div_nonneg (sub_nonneg.mpr hbr) hg.le)
    (by rw [B]; exact hb)
  rw [A, h0] at L
  rw [B, L] at R
  rw [R]
  unfold inside
  field_simp
  ring

end ExchangePhysics.ClockGravity
