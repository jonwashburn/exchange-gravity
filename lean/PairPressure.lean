import MatterProfile

/-! Two-atom pressure. Real scalar identities conditional on the electronic
Hamiltonian, regular solutions and the stated leading dilute pair law. -/
noncomputable section
namespace ExchangePhysics.ClockGravity.Projection.MatterProfile.PairPressure
set_option autoImplicit false

section Electronic
variable {ι ε : Type} [Fintype ε]

/-- The configuration can include zero sites. The charge term may be any
common function of the configuration probabilities, including a minimum
over admissible fluxes. Each hop is counted with its prescribed weight. -/
def bill (i j : ε → ι) (c : ε → ℝ) (W : (ι → ℝ) → ℝ) (f : ι → ℂ) :=
  W (fun x => ‖f x‖^2) + ∑ e, c e*‖f (i e)-f (j e)‖^2

def erasePhase (f : ι → ℂ) (x : ι) : ℂ := ↑‖f x‖

theorem erase_norm (f : ι → ℂ) (x : ι) : ‖erasePhase f x‖ = ‖f x‖ := by
  simp [erasePhase]

theorem hop_bound (a b : ℂ) :
    ‖(↑‖a‖ : ℂ)-↑‖b‖‖^2 ≤ ‖a-b‖^2 := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a b) 2

theorem erase_bill (i j : ε → ι) (c : ε → ℝ) (W : (ι → ℝ) → ℝ)
    (hc : ∀ e, 0 ≤ c e) (f : ι → ℂ) :
    bill i j c W (erasePhase f) ≤ bill i j c W f := by
  simp only [bill,erase_norm]
  exact add_le_add le_rfl (Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (hop_bound _ _) (hc e))

theorem opposite_phase (a b c : ℝ) (ha : 0 < a) (hb : b < 0) (hc : 0 < c) :
    c*(a-b)^2 - c*(|a|-|b|)^2 = 4*c*a*(-b) ∧ 0 < 4*c*a*(-b) := by
  rw [abs_of_pos ha,abs_of_neg hb]
  exact ⟨by ring, mul_pos (by positivity) (neg_pos.mpr hb)⟩

/-- Compare an attained odd state to the even-sector variational infimum.
The even sector is allowed to use the absolute value of the odd state. -/
theorem exchange_floor [Fintype ι] (i j : ε → ι) (c : ε → ℝ) (W : (ι → ℝ) → ℝ)
    (hc : ∀ e, 0 ≤ c e) (swap : ι → ι) (f : ι → ℂ)
    (unit : ∑ x, ‖f x‖^2 = 1) (odd : ∀ x, f (swap x) = -f x)
    (s : ℝ) (minimum : ∀ g : ι → ℂ, (∑ x, ‖g x‖^2) = 1 →
      (∀ x, g (swap x) = g x) → s ≤ bill i j c W g) :
    0 ≤ (bill i j c W f - bill i j c W (erasePhase f))/2 ∧
    (bill i j c W f - bill i j c W (erasePhase f))/2 ≤ (bill i j c W f - s)/2 := by
  have h := minimum (erasePhase f) (by simpa only [erase_norm] using unit)
    (fun x => by simp [erasePhase,odd])
  have hh := erase_bill i j c W hc f
  constructor <;> linarith
end Electronic

/-- Sign -1 for the spatial determinant of two parallel-spin electrons.
With swap invariance the four terms reduce to direct minus crossed. -/
theorem determinant (direct crossed : ℝ) :
    (direct - crossed - crossed + direct)/2 = direct - crossed := by ring

theorem coincident (a b : ℝ) : a*b - b*a = 0 := by ring

/-- The minus sign on the crossed matrix element alone cannot force
a positive interaction relative to two separated atoms. -/
theorem alone {crossed : ℝ} (hx : 0 ≤ crossed) : -crossed ≤ 0 := by linarith

/-- The resolved triplet includes the whole half-gap, with a plus sign. -/
theorem spin_split (t s : ℝ) :
    (t+s)/2 + (t-s)/2 = t ∧ (t+s)/2 - (t-s)/2 = s := by
  constructor <;> ring

def running (u v : ℝ → ℝ) (x : ℝ) := x - u x / v x

/-- v = u', b = M / ℏ², w = the total potential at r. -/
theorem running_rate {u v : ℝ → ℝ} {r b w : ℝ}
    (du : HasDerivAt u (v r) r) (dv : HasDerivAt v (b*w*u r) r)
    (nv : v r ≠ 0) :
    HasDerivAt (running u v) (b*w*(r-running u v r)^2) r := by
  unfold running
  convert (hasDerivAt_id' r).sub (du.div dv nv) using 1
  field_simp
  ring

def face (u v : ℝ → ℝ) (x : ℝ) := u x*v x - (u x)^2/x

/-- Energy of the normalized two-body wave, split into its radial
gradient, spin midpoint and half-gap. Units of length after integration. -/
def weight (b : ℝ) (u v m X : ℝ → ℝ) (x : ℝ) :=
  (v x - u x/x)^2 + b*m x*(u x)^2 + b*X x*(u x)^2

theorem flux_rate {u v m X : ℝ → ℝ} {r b : ℝ}
    (hr : r ≠ 0) (du : HasDerivAt u (v r) r)
    (dv : HasDerivAt v (b*(m r+X r)*u r) r) :
    HasDerivAt (face u v) (weight b u v m X r) r := by
  unfold face weight
  convert (du.mul dv).sub ((du.pow 2).div (hasDerivAt_id' r) hr) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem pair_integral {u v m X : ℝ → ℝ} {a R b : ℝ}
    (wall : u a = 0) (nonzero : ∀ r ∈ Set.uIcc a R, r ≠ 0)
    (du : ∀ r ∈ Set.uIcc a R, HasDerivAt u (v r) r)
    (dv : ∀ r ∈ Set.uIcc a R, HasDerivAt v (b*(m r+X r)*u r) r)
    (hi : IntervalIntegrable (weight b u v m X) MeasureTheory.volume a R) :
    (∫ x in a..R, weight b u v m X x) = face u v R := by
  have h (r) (hr : r ∈ Set.uIcc a R) :=
    flux_rate (nonzero r hr) (du r hr) (dv r hr)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi]
  simp [face,wall]

theorem outside {R a : ℝ} (h : R ≠ 0) :
    (R-a)*1 - (R-a)^2/R = a-a^2/R := by field_simp; ring

open Filter Topology in
theorem outside_limit (a : ℝ) :
    Tendsto (fun R : ℝ => a-a^2/R) atTop (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).sub
    ((tendsto_const_nhds (x := a^2)).div_atTop (tendsto_id (α := ℝ)))

/-- Variation z = ∂u/∂s, t = ∂v/∂s in potential m+sX.
At the normalized exterior, the Wronskian is the change in scattering length. -/
theorem exchange_rate {u v z t : ℝ → ℝ} {r b w X : ℝ}
    (du : HasDerivAt u (v r) r) (dv : HasDerivAt v (b*w*u r) r)
    (dz : HasDerivAt z (t r) r) (dt : HasDerivAt t (b*(w*z r+X*u r)) r) :
    HasDerivAt (fun x => u x*t x-v x*z x) (b*X*(u r)^2) r := by
  convert (du.mul dt).sub (dv.mul dz) using 1
  ring

theorem exchange_integral {u v z t w X : ℝ → ℝ} {a R b da : ℝ}
    (wall : u a = 0) (fixed : z a = 0)
    (slope : v R = 1) (norm : t R = 0) (shift : z R = -da)
    (du : ∀ r ∈ Set.uIcc a R, HasDerivAt u (v r) r)
    (dv : ∀ r ∈ Set.uIcc a R, HasDerivAt v (b*w r*u r) r)
    (dz : ∀ r ∈ Set.uIcc a R, HasDerivAt z (t r) r)
    (dt : ∀ r ∈ Set.uIcc a R, HasDerivAt t (b*(w r*z r+X r*u r)) r)
    (hi : IntervalIntegrable (fun x => b*X x*(u x)^2) MeasureTheory.volume a R) :
    (∫ x in a..R, b*X x*(u x)^2) = da := by
  have h (r) (hr : r ∈ Set.uIcc a R) :=
    exchange_rate (du r hr) (dv r hr) (dz r hr) (dt r hr)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi]
  simp [wall,fixed,slope,norm,shift]

theorem gap_sign {a R b : ℝ} {X u : ℝ → ℝ}
    (hR : a ≤ R) (hb : 0 < b) (hx : ∀ r ∈ Set.Icc a R, 0 ≤ X r) :
    0 ≤ ∫ x in a..R, b*X x*(u x)^2 := by
  apply intervalIntegral.integral_nonneg hR
  intro x hx'
  exact mul_nonneg (mul_nonneg hb.le (hx x hx')) (sq_nonneg _)

def coeff (h M a : ℝ) := 4*Real.pi*h^2*a/M

/-- The number of unordered pairs and the assumed leading per-pair
energy g / volume. k and v denote particle count and volume. -/
theorem work {k g V : ℝ} (hv : 0 < V) :
    HasDerivAt (fun x => (k*(k-1)/2)*(g/x))
      (-(g/2*((k/V)^2-(k/V)/V))) V := by
  convert ((hasDerivAt_const V g).div (hasDerivAt_id' V) hv.ne').const_mul
    (k*(k-1)/2) using 1
  field_simp
  ring

open Filter Topology in
theorem bulk_limit (g n : ℝ) :
    Tendsto (fun V : ℝ => g/2*(n^2-n/V)) atTop (𝓝 (g*n^2/2)) := by
  have h := (tendsto_const_nhds (x := g/2)).mul
    ((tendsto_const_nhds (x := n^2)).sub
      ((tendsto_const_nhds (x := n)).div_atTop (tendsto_id (α := ℝ))))
  simpa [div_mul_eq_mul_div] using h

theorem pressure {h M n a : ℝ} (hh : 0 < h) (hm : 0 < M) (hn : 0 < n) :
    0 < coeff h M a*n^2/2 ↔ 0 < a := by
  have p : 0 < 4*Real.pi*h^2/M*n^2/2 := by positivity
  rw [show coeff h M a*n^2/2 = 4*Real.pi*h^2/M*n^2/2*a by unfold coeff; ring]
  exact mul_pos_iff_of_pos_left p

theorem positive_balance {h M n a K mid gap : ℝ}
    (hh : 0 < h) (hm : 0 < M) (hn : 0 < n)
    (split : a = K+mid+gap) :
    0 < coeff h M a*n^2/2 ↔ -mid < K+gap := by
  rw [pressure hh hm hn,split]
  constructor <;> intro he <;> linarith

theorem sources (m h M a n : ℝ) :
    let c := gas m n (coeff h M a)
    D c = m*n/2 ∧ N c-2*D c = 2*c.radial ∧
    c.radial = 2*Real.pi*h^2*a/M*n^2 := by
  simp only [D,N,gas,coeff]
  refine ⟨?_,?_,?_⟩ <;> ring

/-- Energy above the dilute pair prediction at fixed phase charge q.
The square vanishes precisely at the equilibrium amplitude. -/
theorem excess {q l y : ℝ} (hy : 0 < y) (hd : 0 < 1-l*y) :
    q^2/(2*y) + potential l y - (q+l*q^2/2) =
      (q*(1-l*y)-y)^2/(2*y*(1-l*y)) ∧
    0 ≤ (q*(1-l*y)-y)^2/(2*y*(1-l*y)) := by
  constructor
  · unfold potential
    generalize hden : 1-l*y = d at hd ⊢
    field_simp
    rw [← hden]
    ring
  · exact div_nonneg (sq_nonneg _) (by positivity)

/-- Resolve the correction to the old potential into the noninteracting
atom correction and the additional positive pair term. -/
theorem store_shift {l y s : ℝ} (shape : y = s*(s+2)) (hl : 0 < l)
    (hy : 0 < y) (hd : 0 < 1-l*y) :
    potential l y - s = s^2/2 + l*y^2/(2*(1-l*y)) ∧
    0 < l*y^2/(2*(1-l*y)) := by
  constructor
  · unfold potential
    generalize hden : 1-l*y = d at hd ⊢
    field_simp
    rw [← hden,shape]
    ring
  · exact div_pos (by positivity) (by positivity)

/-- Open compatibility of an actual family of pair-derived cells with
the existing coupled law. Does not assert the single uniform field works. -/
def PairCompletion (prep : Type) (state : prep → CrossingData)
    (read : prep → Label → Cell) (region : prep → Set Label)
    (density : prep → Label → ℝ) (U m h M a : ℝ) : Prop :=
  0 < a ∧ PhysicalCompletion prep state read region U ∧
  ∀ p x, x ∈ region p → read p x = gas m (density p x) (coeff h M a)

end ExchangePhysics.ClockGravity.Projection.MatterProfile.PairPressure

