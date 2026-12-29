import Response

/-! A test of using the entire static gradient energy of a dilute gas to
calibrate the spherical exchange law. All laboratory identifications and
all approximations to the many-body theory are separate hypotheses. -/
open Filter Topology
noncomputable section
namespace ExchangePhysics.ClockGravity.Projection.GasScale
open Response
set_option autoImplicit false

/-- Energy is (A |grad n|² + C |grad theta|²)/2. f is the coefficient
relative to the free density gradient. k = hbar²/M, C = k n. -/
def read (k n f : ℝ) : ℝ := ratio (k/(4*n)*f) 0 (k*n) k

theorem static_ratio {k n f : ℝ} (hk : 0 < k) (hn : 0 < n) (hf : 0 < f) :
    read k n f = 1/f := by
  unfold read ratio
  field_simp
  ring

/-- The physical bridge to the actual two-component chart. -/
theorem native_line {k n f Z q : ℝ} (hk : 0 < k) (hn : 0 < n) (hf : 0 < f)
    (hz : 0 < Z) (ch : Chart Z q (k/(4*n)*f) 0 (k*n) k) :
    1/f = q^2 + k*n/Z := by
  rw [← static_ratio hk hn hf]
  apply chart_line hz ch
  rw [sq (0:ℝ), zero_mul, sub_zero]
  positivity

/-- A derivative statement about ratios with n = N u². Here u can be
sqrt(n a³) at fixed positive a. No value of the phase gain is prescribed. -/
def common (R : ℝ → ℝ) (p w : ℝ) : Prop :=
  ∀ᶠ u in 𝓝[>] (0:ℝ), R u = p + w*u^2

theorem leading {R : ℝ → ℝ} {p w b : ℝ}
    (base : Tendsto R (𝓝[>] 0) (𝓝 1))
    (slope : Tendsto (fun u => (R u - 1)/u) (𝓝[>] 0) (𝓝 b))
    (same : common R p w) : p = 1 ∧ b = 0 := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := p)).add ((hu.pow 2).const_mul w)
  have hh : Tendsto R (𝓝[>] 0) (𝓝 p) := by
    simpa using h.congr' (show ∀ᶠ u in 𝓝[>] (0:ℝ), p + w*u^2 = R u from
      same.mono fun _ e => e.symm)
  have hp := tendsto_nhds_unique hh base
  refine ⟨hp, tendsto_nhds_unique slope ?_⟩
  have lim : Tendsto (fun u : ℝ => w*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using hu.const_mul w
  apply lim.congr'
  filter_upwards [same, self_mem_nhdsWithin] with u he pos
  have ne : u ≠ 0 := ne_of_gt (show u > 0 from pos)
  rw [he,hp]
  field_simp
  ring

theorem invert_slope {f : ℝ → ℝ} {b : ℝ}
    (base : Tendsto f (𝓝[>] 0) (𝓝 1))
    (slope : Tendsto (fun u => (1-f u)/u) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun u => (1/f u-1)/u) (𝓝[>] 0) (𝓝 b) := by
  have lim := slope.div base (by norm_num)
  rw [div_one] at lim
  apply lim.congr'
  filter_upwards [base.eventually_ne (show (1:ℝ) ≠ 0 by norm_num)] with u hn
  change (1-f u)/u/f u = _
  rw [div_right_comm,sub_div,div_self hn]

theorem gas_obstruction {f : ℝ → ℝ} {b k N Z q : ℝ}
    (base : Tendsto f (𝓝[>] 0) (𝓝 1))
    (slope : Tendsto (fun u => (1-f u)/u) (𝓝[>] 0) (𝓝 b))
    (hb : b ≠ 0) (hk : 0 < k) (hN : 0 < N) (hz : 0 < Z)
    (realized : ∀ᶠ u in 𝓝[>] (0:ℝ),
      Chart Z q (k/(4*(N*u^2))*f u) 0 (k*(N*u^2)) k) : False := by
  have lim : Tendsto (fun u => 1/f u) (𝓝[>] 0) (𝓝 1) := by
    simpa only [one_div, inv_one] using base.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  apply hb
  apply (leading (p := q^2) (w := k*N/Z) lim (invert_slope base slope) ?_).2
  filter_upwards [realized,base.eventually (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin] with u ch hf pos
  have hp : 0 < u := pos
  rw [native_line hk (by positivity) hf hz ch]
  ring

/-- Independent of the unknown intercept and of any term linear in n. -/
def contrast (r s t : ℝ) := 8*s - 5*r - 3*t

theorem line_zero (p w : ℝ) :
    contrast (p+w) (p+4*w) (p+9*w) = 0 := by unfold contrast; ring

theorem root_signal (p w x : ℝ) :
    contrast (p+w+x) (p+4*w+2*x) (p+9*w+3*x) = 2*x := by
  unfold contrast
  ring

theorem robust {p w x r s t e : ℝ} (margin : 8*e < x)
    (a : |r-(p+w+x)| ≤ e) (b : |s-(p+4*w+2*x)| ≤ e)
    (c : |t-(p+9*w+3*x)| ≤ e) : 0 < contrast r s t := by
  unfold contrast
  linarith [(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp c).2]

/-- Even with an independently known square-root correction, the analytic
linear term in the ratio is degenerate with inverse stiffness. -/
theorem linear_rival (p k n Z W d known : ℝ) :
    p + known + k*n/Z + d*n =
    p + known + k*n/W + (d+k/Z-k/W)*n := by
  simp only [div_eq_mul_inv]
  ring

/-- A different, testable assumption: after other terms are removed the
unresolved part of the density gradient coefficient A is constant in n.
D is the deficit from k/(4n). -/
def deficitAt (k n Z d : ℝ) := d + k^2/(4*(Z+k*n))

theorem from_corrected {k n Z A d : ℝ}
    (hk : 0 < k) (hn : 0 < n) (hz : 0 < Z)
    (ch : Chart Z 1 (A+d) 0 (k*n) k) (rank : 0 < (A+d)*(k*n)-(0:ℝ)^2) :
    k/(4*n)-A = deficitAt k n Z d := by
  unfold deficitAt
  linarith [deficit hz hk hn ch rank]

theorem spread {k n m Z : ℝ} (d : ℝ) (hk : 0 < k) (hn : 0 < n)
    (hm : 0 < m) (hz : 0 < Z) :
    deficitAt k n Z d - deficitAt k m Z d =
      k^3*(m-n)/(4*((Z+k*n)*(Z+k*m))) := by
  unfold deficitAt
  field_simp
  ring

theorem recover {k n m Z d : ℝ} (hk : 0 < k) (hn : 0 < n) (hm : n < m)
    (hz : 0 < Z) :
    let diff := deficitAt k n Z d - deficitAt k m Z d
    0 < diff ∧
    (Real.sqrt ((k*(m-n))^2+k^3*(m-n)/diff) - k*(m+n))/2 = Z := by
  have mp := hn.trans hm
  have dp := sub_pos.mpr hm
  dsimp only
  rw [spread d hk hn mp hz]
  constructor
  · positivity
  · have eq : (k*(m-n))^2+k^3*(m-n)/(k^3*(m-n)/(4*((Z+k*n)*(Z+k*m)))) =
        (2*Z+k*(m+n))^2 := by
      field_simp
      ring
    rw [eq, Real.sqrt_sq (by positivity)]
    ring

theorem resolution {k n m Z : ℝ} (d : ℝ) (hk : 0 < k) (hn : 0 < n)
    (hm : n < m) (hz : 0 < Z) :
    deficitAt k n Z d - deficitAt k m Z d < k^3*(m-n)/(4*Z^2) := by
  have mp := hn.trans hm
  rw [spread d hk hn mp hz]
  apply div_lt_div_of_pos_left (by have := sub_pos.mpr hm; positivity) (by positivity)
  nlinarith [show 0 < Z*(k*n) by positivity, show 0 < Z*(k*m) by positivity,
    show 0 < (k*n)*(k*m) by positivity]

theorem drifting_rival (k n Z W d : ℝ) :
    deficitAt k n Z d = deficitAt k n W
      (d + k^2/(4*(Z+k*n)) - k^2/(4*(W+k*n))) := by
  unfold deficitAt
  ring

/-- A physical calibration requires the residual observations in independent
units and consistency with the dynamical null response. -/
def JointCalibration (k Z d : ℝ) (densities : Set ℝ) (observed : ℝ → ℝ)
    (T : Dial → Dial → ℝ) : Prop :=
  StressMap T Z ∧ 0 < k ∧
  ∀ n ∈ densities, 0 < n ∧ observed n = deficitAt k n Z d

/-- Direct calibration from independent differences. Neither the offset
nor the force is an argument to the estimator. -/
def force (k n m diff : ℝ) :=
  (Real.sqrt ((k*(m-n))^2+k^3*(m-n)/diff) - k*(m+n))/2

theorem absolute {k Z d G c n m : ℝ} {densities : Set ℝ} {D : ℝ → ℝ}
    {T : Dial → Dial → ℝ} (joint : JointCalibration k Z d densities D T)
    (hn : n ∈ densities) (hm : m ∈ densities) (order : n < m)
    {h v : Dial} (live : 0 < rateCost h v)
    (gr : 8 * Real.pi * G * T h v = c^4 * (2 * tangentPrice h v v)) :
    0 < D n - D m ∧ force k n m (D n-D m) = Z ∧
    G = c^4 / (4*Real.pi * force k n m (D n-D m)) := by
  obtain ⟨mat,hk,j⟩ := joint
  obtain ⟨pos,one⟩ := j n hn
  rw [one,(j m hm).2]
  obtain ⟨pd,hh⟩ := recover (d := d) hk pos order mat.1
  refine ⟨pd,hh,?_⟩
  unfold force
  rw [hh]
  have zz := mat.1
  apply (eq_div_iff (by positivity)).mpr
  linarith [normalization mat live gr]

/-- Diagnostic normalization for the unit-phase interpretation. -/
theorem apparent {k n x c Z G : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hx : 0 < x) (hz : 0 < Z) (r : 1+x = 1+k*n/Z)
    (matchG : 4*Real.pi*G*Z = c^4) :
    Z = k*n/x ∧ G = c^4*x/(4*Real.pi*k*n) := by
  have e : x*Z = k*n := (eq_div_iff hz.ne').mp (add_left_cancel r)
  constructor
  · exact (eq_div_iff hx.ne').mpr (by linarith)
  · apply (eq_div_iff (by positivity)).mpr
    rw [← matchG]
    linear_combination -4*Real.pi*G*e

/-- Comparing n and 9n cancels all SI factors in the leading test. -/
theorem leading_ratio (k n x c : ℝ) :
    c^4*x/(4*Real.pi*k*n) = 3*(c^4*(3*x)/(4*Real.pi*k*(9*n))) := by
  rw [show 4*Real.pi*k*(9*n) = 9*(4*Real.pi*k*n) by ring]
  rw [div_mul_eq_div_div]
  ring

end ExchangePhysics.ClockGravity.Projection.GasScale
