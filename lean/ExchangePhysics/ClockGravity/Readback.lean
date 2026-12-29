import ExchangePhysics.ClockGravity.Crossing

/-!
Can equality of ONE scalar reading replace transparency of the entire
post-passage pair? Yes if observations are repeatable at every positive
pair and arbitrarily small fractions of affordable pulses are allowed.
Two crossings can hide a boost, but one follow-up reading detects it.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

def Divisible (u : Update) : Prop :=
  ∀ a b p s : ℝ, 0 < a → 0 < b → 0 ≤ s → s ≤ p →
    0 < u a b p → 0 < u a b s

/-- The two possible evaluations agree on the product of openings.
Only if one completed evaluation stays in the positive sector is any
claim made about the other. It suffices to require the displayed
orientation since the two directions can be interchanged. -/
def ScalarOrder (u : Update) : Prop :=
  ∀ a b p q : ℝ, 0 < a → 0 < b → 0 ≤ p → 0 ≤ q →
    0 < u a b p → 0 < u b a q → 0 < u a (u b a q) p →
    u a b p * u b (u a b p) q = u a (u b a q) p * u b a q

variable {u : Update}

theorem small_probe (h : Passage u) (dv : Divisible u)
    {x b z : ℝ} (hx : 0 < x) (hb : 0 < b) (hz : 0 < z) :
    ∃ t : ℝ, 0 < t ∧ 0 < u x b t ∧ 0 < u x z t := by
  have H : ∀ d : ℝ, 0 < d → ∃ t : ℝ, 0 < t ∧ 0 < u x d t := by
    intro d hd
    obtain ⟨t, ht, he⟩ := h.reach _ _ (x/2) hx hd (by positivity) (by linarith)
    refine ⟨t, lt_of_le_of_ne ht ?_, by rw [he]; positivity⟩
    intro e
    rw [← e, h.empty _ _ hx hd] at he
    linarith
  obtain ⟨t, ht, ht'⟩ := H b hb
  obtain ⟨s, hs, hs'⟩ := H z hz
  have m := lt_min ht hs
  exact ⟨min t s, m, dv _ _ _ _ hx hb m.le (min_le_left _ _) ht',
    dv _ _ _ _ hx hz m.le (min_le_right _ _) hs'⟩

/-- A single calibrated nonzero common price, after matching the
product, distinguishes the two residual null calibrations. -/
theorem probe_resolves (h : Passage u) {x z d c t : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hd : 0 < d) (hc : 0 < c) (ht : 0 < t)
    (hy : 0 < u x z t) (H : x*z = d*c)
    (K : u x z t * z = u d c t * c) : d = x := by
  have B := h.boost x z t (d/x) hx hz ht.le (by positivity)
  have h1 : d/x*x = d := div_mul_cancel₀ _ hx.ne'
  have h2 : z / (d/x) = c := by field_simp; nlinarith
  rw [h1, h2] at B
  have h3 : u d c (d/x*t) = u d c t := by
    rw [B]
    apply mul_right_cancel₀ hc.ne'
    rw [← K]
    field_simp
    nlinarith [congrArg (fun r : ℝ => r * u x z t) H]
  have he := h.resolve d c (d/x*t) t hd hc (by positivity) ht.le
    (by rw [B]; positivity) h3
  have h4 := mul_right_cancel₀ ht.ne' (he.trans (one_mul t).symm)
  exact (div_eq_one_iff_eq hx.ne').mp h4

theorem commute_when_live (h : Passage u) (dv : Divisible u) (ord : ScalarOrder u)
    {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 < u a b p) (hc : 0 < u b a q) (hd : 0 < u a (u b a q) p) :
    u a (u b a q) p = u a b p := by
  have H := ord _ _ _ _ ha hb hp hq hx hc hd
  have hz : 0 < u b (u a b p) q := pos_of_mul_pos_right
    (H.symm ▸ mul_pos hd hc) hx.le
  obtain ⟨t, ht, ht1, ht2⟩ := small_probe h dv hx hb hz
  have E := ord _ _ _ _ hx hb ht.le hq ht1 hz ht2
  have ht3 : 0 < u b (u (u a b p) b t) q := pos_of_mul_pos_right
    (E.symm ▸ mul_pos ht2 hz) ht1.le
  have hpt := h.split _ _ _ _ ha hb hp ht.le hx
  have P := ord b a q (p+t) hb ha hq (add_nonneg hp ht.le) hc
    (by rw [hpt]; exact ht1) (by rw [hpt]; exact ht3)
  rw [hpt, h.split _ _ _ _ ha hc hp ht.le hd] at P
  apply probe_resolves h hx hz hd hc ht ht2 H
  rw [← E, mul_comm, ← P, mul_comm]

/-- If the two evaluations gave different domains of passage, try
the smaller of the two payments for the *same* target opening. -/
theorem recover_transparent (h : Passage u) (dv : Divisible u)
    (ord : ScalarOrder u) : Transparent u := by
  intro a b p q ha hb hp hq hx hc
  obtain ⟨s, hs, he⟩ := h.reach _ _ _ ha hc hx (cannot_grow h ha hb hp)
  have hd : 0 < u a (u b a q) s := by rw [he]; exact hx
  rcases le_total p s with hps | hsp
  · exact commute_when_live h dv ord ha hb hp hq hx hc (dv _ _ _ _ ha hc hp hps hd)
  · have hxs := dv _ _ _ _ ha hb hs hsp hx
    have H := commute_when_live h dv ord ha hb hs hq hxs hc hd
    have H' := h.resolve _ _ _ _ ha hb hs hp hxs (H.symm.trans he)
    rwa [H'] at he

theorem scalar_rigidity (h : Passage u) (dv : Divisible u) (ord : ScalarOrder u) :
    ∃ g : ℝ, 0 < g ∧ ∀ a b p : ℝ, 0 < a → 0 < b → 0 ≤ p →
      0 < u a b p → u a b p = a - g*p :=
  aperture_rigidity h (recover_transparent h dv ord)

theorem pulse_scalar {g : ℝ} (hg : 0 < g) :
    Divisible (pulse g) ∧ ScalarOrder (pulse g) := by
  constructor
  · intro a b p s ha hb hs hsp hp
    unfold pulse at *
    nlinarith
  · intros a b p q ha hb hp hq hx hy hd; rfl

theorem rival_fails_scalar : Divisible rival ∧ ¬ScalarOrder rival := by
  constructor
  · intro a b p s ha hb hs hsp hp
    unfold rival
    positivity
  · intro h
    have H := h 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [rival]) (by norm_num [rival]) (by norm_num [rival])
    norm_num [rival] at H

end ExchangePhysics.ClockGravity
