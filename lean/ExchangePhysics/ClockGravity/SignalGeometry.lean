import ExchangePhysics.ClockGravity.WholeCone

/-!
A running writing and two transverse slopes on one null trace.
No material labels, radius, lapse or source coefficient enter the data.
All comparisons use common null labels. This is an inverse problem.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity.SignalGeometry
open Filter Topology
set_option autoImplicit false

/-- h is the physical writing, b its v slope. a and d are two u slopes,
p and q their v derivatives. They can be two sides of a front. -/
structure Trace where
  h : Dial
  b : Dial
  a : Dial
  d : Dial
  p : Dial
  q : Dial

def Trace.regular (m : Trace) : Prop :=
  pairing (m.a - m.d) (m.a - m.d) ≠ 0 ∧ spin m.h m.b ≠ 0

def Trace.follows (m : Trace) (r O α β : ℝ) : Prop :=
  0 < r ∧ 0 < O ∧
  m.p = directStep r O α β m.h m.a m.b ∧
  m.q = directStep r O α β m.h m.d m.b

def reaction (h b a p : Dial) := tangentPrice h a b • h - p

def Trace.Y (m : Trace) :=
  pairing (m.a - m.d) (reaction m.h m.b m.a m.p - reaction m.h m.b m.d m.q) /
    pairing (m.a - m.d) (m.a - m.d)

def Trace.leftover (m : Trace) := reaction m.h m.b m.a m.p - m.Y • m.a
def Trace.X (m : Trace) := spin m.h m.leftover / spin m.h m.b
def Trace.lapse (m : Trace) := 4 * spin m.leftover m.b / (scaleOf m.h * spin m.h m.b)

theorem split (r O α β : ℝ) (h b a : Dial) :
    reaction h b a (directStep r O α β h a b) =
      (O * scaleOf h / 4) • h + (α / r) • b + (β / r) • a := by
  ext <;> simp [reaction, directStep, div_eq_mul_inv] <;> ring

/-- Direct writing dynamics alone fix both logarithmic radial slopes
and the null time factor, in retention units. -/
theorem read_front {m : Trace} {r O α β : ℝ} (hm : m.regular)
    (w : m.follows r O α β) :
    m.Y = β / r ∧ m.X = α / r ∧ m.lapse = O := by
  obtain ⟨hj, hs⟩ := hm
  obtain ⟨_, _, hp, hq⟩ := w
  have hy : m.Y = β / r := by
    rw [Trace.Y, hp, hq, split, split, add_sub_add_left_eq_sub, ← smul_sub]
    apply (div_eq_iff hj).mpr
    simp [pairing]
    ring
  have hl : m.leftover = (O * scaleOf m.h / 4) • m.h + (α / r) • m.b := by
    rw [Trace.leftover, hp, split, hy, add_sub_cancel_right]
  refine ⟨hy, ?_, ?_⟩
  · rw [Trace.X, hl]
    apply (div_eq_iff hs).mpr
    simp [spin]
    ring
  · rw [Trace.lapse, hl]
    apply (div_eq_iff (mul_ne_zero (positive_scale m.h).1.ne' hs)).mpr
    simp [spin]
    ring

/-- Strict positivity follows from rotation of this writing itself. -/
theorem running_cost {m : Trace} (hm : m.regular) : 0 < rateCost m.h m.b := by
  obtain ⟨_, e, s⟩ := priced_rows m.h m.b 0
  rw [← e]
  let z := shortRow m.h m.b
  have nz : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! h
    have a : spin m.h z = 0 := by rw [spin, h.1, h.2]; ring
    exact hm.2 (s.symm.trans a)
  change 0 < (z.1*z.1 + z.2*z.2)/2
  rcases nz with a | a
  · nlinarith [sq_pos_of_ne_zero a, sq_nonneg z.2]
  · nlinarith [sq_pos_of_ne_zero a, sq_nonneg z.1]

/-- At a point, scaling the entire radius jet cannot be detected from
the writing equation. No assertion about a neighborhood is made here. -/
theorem scale_rival {m : Trace} {r O α β t : ℝ} (w : m.follows r O α β)
    (ht : 0 < t) : m.follows (t*r) O (t*α) (t*β) := by
  obtain ⟨hr, ho, hp, hq⟩ := w
  have scale (a : Dial) : directStep (t*r) O (t*α) (t*β) m.h a m.b =
      directStep r O α β m.h a m.b := by
    ext <;> simp [directStep] <;> field_simp
  exact ⟨mul_pos ht hr, ho, hp.trans (scale _).symm, hq.trans (scale _).symm⟩

/-- Along a regular segment of the front, use derivatives of the recovered
quantities. The only slope used to normalize the source is b. -/
def strength (m : ℝ → Trace) (t : ℝ) :=
  ((deriv (fun s => (m s).lapse) t / (m t).lapse) * (m t).Y -
    deriv (fun s => (m s).Y) t - (m t).Y ^ 2) / rateCost (m t).h (m t).b

def inverseArea (m : ℝ → Trace) (t : ℝ) :=
  strength m t * stored (m t).h -
    4 * (deriv (fun s => (m s).X) t + 2 * (m t).X * (m t).Y) / (m t).lapse

/-- The trial law uses the historical source and side equations directly.
The values O, α, β denote the time factor, r_u and r_v respectively. -/
structure Focus (m : ℝ → Trace) (r O α β : ℝ → ℝ) (k t : ℝ) : Prop where
  near : ∀ᶠ v in 𝓝 t, (m v).regular ∧ (m v).follows (r v) (O v) (α v) (β v)
  radius : HasDerivAt r (β t) t
  time : DifferentiableAt ℝ O t
  side : DifferentiableAt ℝ β t
  focus : directSide (r t) k (β t) (deriv β t) (deriv O t / O t) (m t).h (m t).b = 0

structure Segment (m : ℝ → Trace) (r O α β : ℝ → ℝ) (k t : ℝ) : Prop
    extends Focus m r O α β k t where
  meet : HasDerivAt α (areaStep (r t) (O t) k (α t) (β t) (m t).h) t

theorem read_strength {m : ℝ → Trace} {r O α β : ℝ → ℝ} {k t : ℝ}
    (w : Focus m r O α β k t) : strength m t = k := by
  obtain ⟨hm, hw⟩ := w.near.self_of_nhds
  have hr := hw.1
  have ho := hw.2.1
  obtain ⟨y, _, l⟩ := read_front hm hw
  have ey : (fun v => (m v).Y) =ᶠ[𝓝 t] (fun v => β v / r v) :=
    w.near.mono fun _ h => (read_front h.1 h.2).1
  have el : (fun v => (m v).lapse) =ᶠ[𝓝 t] O :=
    w.near.mono fun _ h => (read_front h.1 h.2).2.2
  have dy := ((w.side.hasDerivAt.div w.radius hr.ne').congr_of_eventuallyEq ey).deriv
  have dl := (w.time.hasDerivAt.congr_of_eventuallyEq el).deriv
  rw [strength, dl, l, y, dy, div_eq_iff (running_cost hm).ne']
  have f := w.focus
  unfold directSide at f
  rw [show deriv β t = deriv O t / O t * β t - k * r t * rateCost (m t).h (m t).b by linarith]
  field_simp
  ring

theorem source_read {m : ℝ → Trace} {r O α β : ℝ → ℝ} {k t : ℝ}
    (w : Segment m r O α β k t) :
    strength m t = k ∧ inverseArea m t = 1 / (r t)^2 := by
  obtain ⟨hm, hw⟩ := w.near.self_of_nhds
  have hr := hw.1
  have ho := hw.2.1
  obtain ⟨y, x, l⟩ := read_front hm hw
  have ex : (fun v => (m v).X) =ᶠ[𝓝 t] (fun v => α v / r v) :=
    w.near.mono fun _ h => (read_front h.1 h.2).2.1
  have dx := ((w.meet.div w.radius hr.ne').congr_of_eventuallyEq ex).deriv
  have ans := read_strength w.toFocus
  refine ⟨ans, ?_⟩
  rw [inverseArea, ans, dx, x, y, l]
  unfold areaStep share
  field_simp
  ring

/-- Even different trial couplings and radii are identifiable from
the same material traces in the specified dynamics. -/
theorem unique_geometry {m : ℝ → Trace} {r O α β R P A B : ℝ → ℝ} {k K t : ℝ}
    (w : Segment m r O α β k t) (v : Segment m R P A B K t) :
    k = K ∧ r t = R t ∧ O t = P t ∧ α t = A t ∧ β t = B t := by
  obtain ⟨a, b⟩ := source_read w
  obtain ⟨c, d⟩ := source_read v
  obtain ⟨u, e⟩ := w.near.self_of_nhds
  have f := v.near.self_of_nhds.2
  have h := b.symm.trans d
  have hr := e.1
  have hR := f.1
  field_simp at h
  have same : r t = R t := by nlinarith
  obtain ⟨y, x, l⟩ := read_front u e
  obtain ⟨Y, X, L⟩ := read_front u f
  rw [← same] at X Y
  exact ⟨a.symm.trans c, same, l.symm.trans L,
    (div_left_inj' hr.ne').mp (x.symm.trans X), (div_left_inj' hr.ne').mp (y.symm.trans Y)⟩

/-- An arbitrary mixed radial response. W is just a parametrization of
r_uv when O r ≠ 0. No function of matter or locality is imposed here. -/
def meetStep (r O α β W : ℝ) := -α*β/r + O*r*W/4

theorem free_meet {r O : ℝ} (hr : 0 < r) (ho : 0 < O) (α β J : ℝ) :
    meetStep r O α β (4*(J + α*β/r)/(O*r)) = J := by
  unfold meetStep
  field_simp
  ring

/-- u derivative of the preceding expression. U denotes the u derivative
of W, lu that of log O. -/
def meetAlong (r O α β αu lu W U : ℝ) :=
  -(αu*β + α*meetStep r O α β W)/r + α^2*β/r^2 +
    O*((lu*r + α)*W + r*U)/4

/-- v derivative of r times the u focusing residual, leaving area
response and log clock mixed derivative L unspecified. -/
def transport (r O k α β αu lu L W U : ℝ) (h a b : Dial) :=
  β * directSide r k α αu lu h a +
    r*(meetAlong r O α β αu lu W U - L*α - lu*meetStep r O α β W +
      k*β*rateCost h a +
      k*r*tangentPrice h a (directStep r O α β h a b - tangentPrice h a b • h))

def gap (k U : ℝ) (h a : Dial) := U - k*pairing (gradCost h) a

theorem residual {r : ℝ} (hr : r ≠ 0)
    (O k α β αu lu L W U : ℝ) (h a b : Dial) :
    transport r O k α β αu lu L W U h a b =
      r*α*(2*α*β/r^2 - k*tangentPrice h a b - L) + r^2*O*gap k U h a/4 := by
  rw [transport, direct_change]
  unfold directSide meetAlong meetStep gap
  field_simp
  ring

/-- At an event, the variation of W along a surface of constant radius
is fixed by the variation of stored cost, even with arbitrary L.
This uses two directions of constraint propagation, no Ricci ansatz. -/
theorem along_shell {r O k α β αu βv lu lv L W U V : ℝ} {h a b : Dial}
    (hr : 0 < r) (ho : 0 < O)
    (p : transport r O k α β αu lu L W U h a b = 0)
    (q : transport r O k β α βv lv L W V h b a = 0) :
    β*gap k U h a = α*gap k V h b := by
  have symm : tangentPrice h b a = tangentPrice h a b := by
    unfold tangentPrice pairing
    ring
  rw [residual hr.ne'] at p
  rw [residual hr.ne', symm] at q
  apply mul_left_cancel₀ (show r^2*O/4 ≠ 0 by positivity)
  linear_combination β*p - α*q

/-- Even a radial nuisance term of arbitrary derivative z cancels.
A nonstationary store on one shell distinguishes two constant couplings. -/
theorem one_coefficient {r O k α β αu βv lu lv L W g z : ℝ} {h a b : Dial}
    (hr : 0 < r) (ho : 0 < O)
    (p : transport r O k α β αu lu L W
      (g*pairing (gradCost h) a + z*α) h a b = 0)
    (q : transport r O k β α βv lv L W
      (g*pairing (gradCost h) b + z*β) h b a = 0)
    (live : β*pairing (gradCost h) a ≠ α*pairing (gradCost h) b) : g = k := by
  have f := along_shell hr ho p q
  unfold gap at f
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (sub_ne_zero.mpr live)
  linear_combination f

/-- Trial laws W(r,S), K(r,S) with S = stored h. k, kr, ks are
the value and partials of K at the event. wr and ws are partials of W.
The product rule adds the derivative of K to the transported constraint. -/
structure Response where
  W : ℝ
  wr : ℝ
  ws : ℝ
  k : ℝ
  kr : ℝ
  ks : ℝ

def change (h a : Dial) := pairing (gradCost h) a

def Response.evolve (c : Response) (r O α β αu lu L : ℝ) (h a b : Dial) :=
  transport r O c.k α β αu lu L c.W (c.wr*α + c.ws*change h a) h a b +
    r^2 * (c.kr*β + c.ks*change h b) * rateCost h a

/-- Every preparation can have its own second derivatives and clock response. -/
def Response.allowed (c : Response) (r O α β : ℝ) (h a b : Dial) : Prop :=
  ∃ αu βv lu lv L : ℝ,
    c.evolve r O α β αu lu L h a b = 0 ∧
    c.evolve r O β α βv lv L h b a = 0

def testU (O α β F d s : ℝ) := O/4*d*β - α*s*F
def testV (O α β E d s : ℝ) := -O/4*d*α + β*s*E
def imbalance (α β E F : ℝ) := β^2*E - α^2*F

theorem probe {c : Response} {r O α β : ℝ} {h a b : Dial}
    (hr : 0 < r) (p : c.allowed r O α β h a b) :
    c.kr * imbalance α β (rateCost h a) (rateCost h b) +
      change h a * testU O α β (rateCost h b) (c.ws-c.k) c.ks +
      change h b * testV O α β (rateCost h a) (c.ws-c.k) c.ks = 0 := by
  obtain ⟨αu, βv, lu, lv, L, p, q⟩ := p
  have symm : tangentPrice h b a = tangentPrice h a b := by
    unfold tangentPrice pairing
    ring
  rw [Response.evolve, residual hr.ne'] at p
  rw [Response.evolve, residual hr.ne', symm] at q
  unfold testU testV imbalance
  unfold gap at p q
  unfold change at *
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  linear_combination β*p - α*q

theorem three_signs {O α β E F A B d s t : ℝ}
    (ho : 0 < O) (ha : A ≠ 0) (hb : B ≠ 0) (hf : imbalance α β E F ≠ 0)
    (p : t * imbalance α β E F + A * testU O α β F d s + B * testV O α β E d s = 0)
    (q : t * imbalance α β E F + -A * testU O α β F d s + B * testV O α β E d s = 0)
    (v : t * imbalance α β E F + A * testU O α β F d s + -B * testV O α β E d s = 0) :
    t = 0 ∧ s = 0 ∧ d = 0 := by
  have x : testU O α β F d s = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination (p-q)/2
  have y : testV O α β E d s = 0 := by
    apply mul_left_cancel₀ hb
    linear_combination (p-v)/2
  have z : t = 0 := by
    rw [x, y] at p
    apply mul_right_cancel₀ hf
    linarith
  unfold testU at x
  unfold testV at y
  unfold imbalance at hf
  refine ⟨z, ?_, ?_⟩
  · apply mul_left_cancel₀ hf
    linear_combination α*x + β*y
  · apply mul_left_cancel₀ (mul_ne_zero ho.ne' hf)
    linear_combination 4*β*E*x + 4*α*F*y

/-- Three choices of radial cost slopes at identical directional
energies force both derivatives of K to vanish and W_S to equal K. -/
theorem three_preparations {c : Response} {r O α β : ℝ} {h a b a' b' : Dial}
    (hr : 0 < r) (ho : 0 < O)
    (ha : change h a ≠ 0) (hb : change h b ≠ 0)
    (hf : imbalance α β (rateCost h a) (rateCost h b) ≠ 0)
    (ea : rateCost h a' = rateCost h a) (eb : rateCost h b' = rateCost h b)
    (sa : change h a' = -change h a) (sb : change h b' = -change h b)
    (p : c.allowed r O α β h a b)
    (q : c.allowed r O α β h a' b)
    (v : c.allowed r O α β h a b') :
    c.kr = 0 ∧ c.ks = 0 ∧ c.ws = c.k := by
  have q' := probe hr q
  have v' := probe hr v
  rw [ea, sa] at q'
  rw [eb, sb] at v'
  obtain ⟨u, w, e⟩ := three_signs ho ha hb hf (probe hr p) q' v'
  exact ⟨u, w, sub_eq_zero.mp e⟩

/-- Each loading keeps its spin and directional price on reflection in
the tangential axis. The extra cost of a radial slope scaleOf h is 1/2. -/
def hand (f : ℝ) : Dial := (f, 0)
def row (f j z : ℝ) : Dial := (scaleOf (hand f)*j, z)

theorem priced (f j z : ℝ) :
    spin (hand f) (row f j z) = f*z ∧
    change (hand f) (row f j z) = f*j ∧
    rateCost (hand f) (row f j z) = (j^2 + z^2)/2 := by
  have hs := (positive_scale (hand f)).1
  have e := (positive_scale (hand f)).2
  have d : (hand f).1 = f := rfl
  have n : (hand f).2 = 0 := rfl
  have u : gainSlope (hand f) (row f j z) = f*j := by
    simp only [gainSlope, pairing, row, d, n]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp [spin, row, d, n]
  · simp only [change, gradCost, pairing, row, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, d, n]
    field_simp
    ring
  · rw [rateCost, tangentPrice, u]
    simp only [pairing, row, d, n] at e ⊢
    linear_combination j^2/2*e

/-- Two transverse choices can meet the same live tangential slope. -/
def launch (r O α β f : ℝ) : Trace :=
  let h := hand f
  let a := row f 1 1
  let d := row f (-1) 1
  let b := row f 1 2
  ⟨h, b, a, d, directStep r O α β h a b, directStep r O α β h d b⟩

theorem live_launch {r O f : ℝ} (hr : 0 < r) (ho : 0 < O) (hf : 0 < f)
    (α β : ℝ) :
    (launch r O α β f).regular ∧ (launch r O α β f).follows r O α β := by
  refine ⟨⟨?_, ?_⟩, hr, ho, rfl, rfl⟩
  · have hs := (positive_scale (hand f)).1
    simp [launch, row, pairing]
    nlinarith [sq_pos_of_pos hs]
  · change spin (hand f) (row f 1 2) ≠ 0
    rw [(priced ..).1]
    positivity

/-- At fixed h and radius, the settings (±1,1), (±1,2) in priced
radial and tangential coordinates have energies 1 and 5/2. -/
def tested (c : Response) (r f : ℝ) : Prop :=
  ∃ O : ℝ, 0 < O ∧
    c.allowed r O (-1) 1 (hand f) (row f 1 1) (row f 1 2) ∧
    c.allowed r O (-1) 1 (hand f) (row f (-1) 1) (row f 1 2) ∧
    c.allowed r O (-1) 1 (hand f) (row f 1 1) (row f (-1) 2)

theorem tested_rule {c : Response} {r f : ℝ}
    (hr : 0 < r) (hf : 0 < f) (p : tested c r f) :
    c.kr = 0 ∧ c.ks = 0 ∧ c.ws = c.k := by
  obtain ⟨O, ho, p⟩ := p
  refine three_preparations hr ho
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ p.1 p.2.1 p.2.2
  all_goals norm_num [imbalance, (priced _ _ _).2.2, (priced _ _ _).2.1, hf.ne']

/-- At zero net flux the same three tests can miss a varying response.
This direction of the result is algebraic. -/
theorem balanced_blind (O α β E F A B t : ℝ) (hf : imbalance α β E F = 0) :
    t*imbalance α β E F + A*testU O α β F 0 0 + B*testV O α β E 0 0 = 0 := by
  simp [hf, testU, testV]

/-- Physical reach is a premise at every positive radius and storage.
Values at zero storage are needed only for the vacuum calibration. -/
structure Law (c : ℝ → ℝ → Response) : Prop where
  radial : ∀ r S, 0 < r → 0 < S →
    HasDerivAt (fun x => (c x S).k) (c r S).kr r
  material : ∀ r S, 0 < r → 0 < S →
    HasDerivAt (fun x => (c r x).k) (c r S).ks S
  area : ∀ r S, 0 < r → 0 < S →
    HasDerivAt (fun x => (c r x).W) (c r S).ws S
  radialArea : ∀ r S, 0 < r → 0 < S →
    HasDerivAt (fun x => (c x S).W) (c r S).wr r
  vacuum : ∀ r, 0 < r → ContinuousAt (fun x => (c r x).W) 0
  access : ∀ r f, 0 < r → 0 < f → tested (c r (stored (hand f))) r f

theorem all_loads {S : ℝ} (h : 0 < S) : ∃ f, 0 < f ∧ stored (hand f) = S := by
  let f := Real.sqrt (S*(S+2))
  have e : f^2 = S*(S+2) := Real.sq_sqrt (by positivity)
  obtain ⟨p, q⟩ := positive_scale (hand f)
  change scaleOf (hand f) ^ 2 = 1 + (f*f + 0*0) at q
  refine ⟨f, Real.sqrt_pos.mpr (by positivity), ?_⟩
  unfold stored
  nlinarith

theorem Law.partials {c : ℝ → ℝ → Response} (w : Law c) {r S : ℝ}
    (hr : 0 < r) (hs : 0 < S) :
    (c r S).kr = 0 ∧ (c r S).ks = 0 ∧ (c r S).ws = (c r S).k := by
  obtain ⟨f, hf, rfl⟩ := all_loads hs
  exact tested_rule hr hf (w.access r f hr hf)

theorem on_ray {f : ℝ → ℝ} (p : ∀ x, 0 < x → HasDerivAt f 0 x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y := by
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun t ht => (p t ht).differentiableAt.differentiableWithinAt)
    (fun {t} ht => (p t ht).deriv) hx hy

theorem Law.universal {c : ℝ → ℝ → Response} (w : Law c) {r S : ℝ}
    (hr : 0 < r) (hs : 0 < S) : (c r S).k = (c 1 1).k := by
  calc
    _ = (c 1 S).k := by
      apply on_ray (f := fun x => (c x S).k) _ hr one_pos
      intro x hx
      rw [← (w.partials hx hs).1]
      exact w.radial x S hx hs
    _ = _ := by
      apply on_ray (f := fun x => (c 1 x).k) _ hs one_pos
      intro x hx
      rw [← (w.partials one_pos hx).2.1]
      exact w.material 1 x one_pos hx

/-- The residual freedom is the entire law in empty space and one
common strength. Smoothness across empty storage fixes the intercept. -/
theorem Law.classify {c : ℝ → ℝ → Response} (w : Law c) {r S : ℝ}
    (hr : 0 < r) (hs : 0 < S) :
    (c r S).k = (c 1 1).k ∧ (c r S).W = (c 1 1).k * S + (c r 0).W := by
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt (fun z => (c r z).W) (c 1 1).k x := by
    rw [← w.universal hr hx, ← (w.partials hr hx).2.2]
    exact w.area r x hr hx
  have con : ContinuousOn (fun z => (c r z).W) (Set.Icc 0 S) := by
    intro x hx
    rcases hx.1.eq_or_lt with e | h
    · subst x
      exact (w.vacuum r hr).continuousWithinAt
    exact (d x h).continuousAt.continuousWithinAt
  obtain ⟨x, _, e⟩ := exists_hasDerivAt_eq_slope (fun z => (c r z).W)
    (fun _ => (c 1 1).k) hs con (fun z hz => d z hz.1)
  rw [sub_zero, eq_div_iff hs.ne'] at e
  exact ⟨w.universal hr hs, by linarith⟩

def family (k : ℝ) (B : ℝ → ℝ) (r S : ℝ) : Response :=
  ⟨k*S + B r, deriv B r, k, k, 0, 0⟩

def mixedTime (r O k α β z : ℝ) (h a b : Dial) :=
  2*α*β/r^2 - k*tangentPrice h a b + r*O*z/4

theorem trial_evolution {r : ℝ} (hr : 0 < r) (B : ℝ → ℝ)
    (k S O α β αu lu L : ℝ) (h a b : Dial) :
    (family k B r S).evolve r O α β αu lu L h a b =
      r*α*(mixedTime r O k α β (deriv B r) h a b - L) := by
  rw [Response.evolve, residual hr.ne']
  simp only [family, gap, change, mixedTime]
  ring

/-- Supply real second derivatives satisfying both constraints and the
two transport equations for any k and any differentiable vacuum profile.
This is an event construction, without a local existence assertion. -/
theorem jets {r : ℝ} (hr : 0 < r) (B : ℝ → ℝ)
    (k S O α β : ℝ) (h a b : Dial) :
    ∃ αu βv L : ℝ, directSide r k α αu 0 h a = 0 ∧
      directSide r k β βv 0 h b = 0 ∧
      (family k B r S).evolve r O α β αu 0 L h a b = 0 ∧
      (family k B r S).evolve r O β α βv 0 L h b a = 0 := by
  refine ⟨-(k*r*rateCost h a), -(k*r*rateCost h b),
    mixedTime r O k α β (deriv B r) h a b, ?_, ?_, ?_, ?_⟩
  · unfold directSide
    ring
  · unfold directSide
    ring
  · rw [trial_evolution hr]
    ring
  · rw [trial_evolution hr]
    unfold mixedTime tangentPrice pairing
    ring

theorem any_trial {r : ℝ} (hr : 0 < r) (B : ℝ → ℝ)
    (k S O α β : ℝ) (h a b : Dial) :
    (family k B r S).allowed r O α β h a b := by
  obtain ⟨u, v, L, _, _, p, q⟩ := jets hr B k S O α β h a b
  exact ⟨u, v, 0, 0, L, p, q⟩

/-- Sharpness of classification within the specified response tests. -/
theorem all_trials (k : ℝ) {B : ℝ → ℝ} (hB : ∀ r, 0 < r → DifferentiableAt ℝ B r) :
    Law (family k B) := by
  constructor
  · intro r S _ _
    exact hasDerivAt_const r k
  · intro r S _ _
    exact hasDerivAt_const S k
  · intro r S _ _
    simpa only [mul_one] using ((hasDerivAt_id' S).const_mul k).add_const (B r)
  · intro r S hr _
    exact (hB r hr).hasDerivAt.const_add (k*S)
  · intro r _
    change ContinuousAt (fun s => k*s+B r) 0
    fun_prop
  · intro r f hr _
    exact ⟨8, by norm_num, any_trial hr .., any_trial hr .., any_trial hr ..⟩

/-- In flat empty space r=(v-u), O=4, r_uv=0 in these labels. -/
theorem empty_calibration {r B : ℝ} (hr : 0 < r)
    (flat : meetStep r 4 (-1) 1 B = 0) : B = -1/r^2 := by
  unfold meetStep at flat
  field_simp at flat ⊢
  linarith

theorem selected_area {c : ℝ → ℝ → Response} (w : Law c) {r S : ℝ}
    (hr : 0 < r) (hs : 0 < S) (flat : meetStep r 4 (-1) 1 (c r 0).W = 0)
    (O α β : ℝ) (h : Dial) (hS : stored h = S) :
    meetStep r O α β (c r S).W = areaStep r O (c 1 1).k α β h := by
  rw [(w.classify hr hs).2, empty_calibration hr flat]
  unfold meetStep areaStep share
  rw [hS]
  field_simp
  ring

/-- A change of angular scale leaves the direct material step, both
focusing conditions, mixed radial evolution and mixed log time compatible.
Here C(r') = B(r'/t), hence C'(t r) = B'(r)/t. -/
theorem angular_rival {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (O α β αu βv lu lv W z k : ℝ) (h a b : Dial) :
    directStep (t*r) O (t*α) (t*β) h a b = directStep r O α β h a b ∧
    directSide (t*r) k (t*α) (t*αu) lu h a = t * directSide r k α αu lu h a ∧
    directSide (t*r) k (t*β) (t*βv) lv h b = t * directSide r k β βv lv h b ∧
    meetStep (t*r) O (t*α) (t*β) W = t * meetStep r O α β W ∧
    mixedTime (t*r) O k (t*α) (t*β) (z/t) h a b = mixedTime r O k α β z h a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [directStep] <;> field_simp
  · unfold directSide
    ring
  · unfold directSide
    ring
  · unfold meetStep
    field_simp
  · unfold mixedTime
    field_simp

/-- Dividing the u side by the known lapse is unnecessary at launch
when lu=0. The same matter slopes give different predicted acceleration. -/
theorem separated {r k K α αu : ℝ} {h a : Dial}
    (hr : 0 < r) (ha : 0 < rateCost h a)
    (p : directSide r k α αu 0 h a = 0)
    (q : directSide r K α αu 0 h a = 0) : k = K := by
  unfold directSide at p q
  apply mul_right_cancel₀ (mul_pos hr ha).ne'
  linear_combination p-q

/-! What if gravity can see the phase of the clock? At phase θ choose
axes along and perpendicular to h. The angular derivatives contribute
the same terms on reflection in either row. -/
structure Oriented extends Response where
  kt : ℝ
  wt : ℝ

def turning (h a : Dial) := spin h a / pairing h h

def Oriented.evolve (c : Oriented) (r O α β αu lu L : ℝ) (h a b : Dial) :=
  c.toResponse.evolve r O α β αu lu L h a b +
    r^2*(O/4*c.wt*turning h a + c.kt*turning h b*rateCost h a)

def Oriented.allowed (c : Oriented) (r O α β : ℝ) (h a b : Dial) : Prop :=
  ∃ αu βv lu lv L : ℝ,
    c.evolve r O α β αu lu L h a b = 0 ∧
    c.evolve r O β α βv lv L h b a = 0

def Oriented.tested (c : Oriented) (r f : ℝ) : Prop :=
  ∃ O : ℝ, 0 < O ∧
    c.allowed r O (-1) 1 (hand f) (row f 1 1) (row f 1 2) ∧
    c.allowed r O (-1) 1 (hand f) (row f (-1) 1) (row f 1 2) ∧
    c.allowed r O (-1) 1 (hand f) (row f 1 1) (row f (-1) 2)

def common (c : Oriented) (O E F A B : ℝ) :=
  c.kr*(E-F) + O/4*c.wt*(A+B) + c.kt*(B*E+A*F)

theorem oriented_probe {c : Oriented} {r O : ℝ} {h a b : Dial}
    (hr : 0 < r) (p : c.allowed r O (-1) 1 h a b) :
    common c O (rateCost h a) (rateCost h b) (turning h a) (turning h b) +
      change h a * testU O (-1) 1 (rateCost h b) (c.ws-c.k) c.ks +
      change h b * testV O (-1) 1 (rateCost h a) (c.ws-c.k) c.ks = 0 := by
  obtain ⟨αu, βv, lu, lv, L, p, q⟩ := p
  have symm : tangentPrice h b a = tangentPrice h a b := by
    unfold tangentPrice pairing
    ring
  rw [Oriented.evolve, Response.evolve, residual hr.ne'] at p
  rw [Oriented.evolve, Response.evolve, residual hr.ne', symm] at q
  unfold common testU testV
  unfold gap at p q
  unfold change at *
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  linear_combination p+q

theorem oriented_partials {c : Oriented} {r f : ℝ} (hr : 0 < r) (hf : 0 < f)
    (p : c.tested r f) : c.ks = 0 ∧ c.ws = c.k := by
  obtain ⟨O, ho, a, b, d⟩ := p
  have x := oriented_probe hr a
  have y := oriented_probe hr b
  have z := oriented_probe hr d
  simp only [turning, (priced _ _ _).1, (priced _ _ _).2.1, (priced _ _ _).2.2,
    neg_sq, mul_neg, mul_one] at x y z
  have u : testU O (-1) 1 ((1^2+2^2)/2) (c.ws-c.k) c.ks = 0 := by
    apply mul_left_cancel₀ hf.ne'
    linear_combination (x-y)/2
  have v : testV O (-1) 1 ((1^2+1^2)/2) (c.ws-c.k) c.ks = 0 := by
    apply mul_left_cancel₀ (ne_of_gt hf)
    linear_combination (x-z)/2
  unfold testU at u
  unfold testV at v
  have s : c.ks = 0 := by linarith
  rw [s] at u
  exact ⟨s, mul_left_cancel₀ ho.ne' (show O*c.ws = O*c.k by linarith)⟩

/-- θ indexes a radial ray in the material plane. At zero storage,
all phases are the same empty state. Neither K nor W is assumed
independent of phase at a nonempty state. -/
structure PhaseLaw (c : ℝ → ℝ → ℝ → Oriented) : Prop where
  radial : ∀ r S t, 0 < r → 0 < S →
    HasDerivAt (fun x => (c x S t).k) (c r S t).kr r
  loadK : ∀ r S t, 0 < r → 0 < S →
    HasDerivAt (fun x => (c r x t).k) (c r S t).ks S
  loadW : ∀ r S t, 0 < r → 0 < S →
    HasDerivAt (fun x => (c r x t).W) (c r S t).ws S
  radialArea : ∀ r S t, 0 < r → 0 < S →
    HasDerivAt (fun x => (c x S t).W) (c r S t).wr r
  phaseK : ∀ r S t, 0 < r → 0 < S →
    HasDerivAt (fun x => (c r S x).k) (c r S t).kt t
  phaseW : ∀ r S t, 0 < r → 0 < S →
    HasDerivAt (fun x => (c r S x).W) (c r S t).wt t
  emptyK : ∀ r t, 0 < r → ContinuousAt (fun x => (c r x t).k) 0 ∧ (c r 0 t).k = (c r 0 0).k
  emptyW : ∀ r t, 0 < r → ContinuousAt (fun x => (c r x t).W) 0 ∧ (c r 0 t).W = (c r 0 0).W
  access : ∀ r f t, 0 < r → 0 < f → (c r (stored (hand f)) t).tested r f

theorem integrate_ray {g : ℝ → ℝ} {v S : ℝ} (hs : 0 < S) (e : ContinuousAt g 0)
    (d : ∀ x, 0 < x → HasDerivAt g v x) : g S = v*S + g 0 := by
  have con : ContinuousOn g (Set.Icc 0 S) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      exact e.continuousWithinAt
    exact (d x h).continuousAt.continuousWithinAt
  obtain ⟨x, _, a⟩ := exists_hasDerivAt_eq_slope g (fun _ => v) hs con (fun z hz => d z hz.1)
  rw [sub_zero, eq_div_iff hs.ne'] at a
  linarith

variable {c : ℝ → ℝ → ℝ → Oriented}

theorem PhaseLaw.polar (w : PhaseLaw c) {r S : ℝ} (hr : 0 < r) (hs : 0 < S) (t : ℝ) :
    (c r S t).ks = 0 ∧ (c r S t).ws = (c r S t).k := by
  obtain ⟨f, hf, rfl⟩ := all_loads hs
  exact oriented_partials hr hf (w.access r f t hr hf)

theorem PhaseLaw.blindK (w : PhaseLaw c) {r S : ℝ} (hr : 0 < r) (hs : 0 < S) (t : ℝ) :
    (c r S t).k = (c r 0 0).k := by
  have a := w.emptyK r t hr
  have e := integrate_ray (v := 0) hs a.1 (fun x hx => by
    rw [← (w.polar hr hx t).1]
    exact w.loadK r x t hr hx)
  simpa only [zero_mul, zero_add, a.2] using e

theorem PhaseLaw.blindW (w : PhaseLaw c) {r S : ℝ} (hr : 0 < r) (hs : 0 < S) (t : ℝ) :
    (c r S t).W = (c r 0 0).k*S + (c r 0 0).W := by
  have a := w.emptyW r t hr
  rw [← a.2]
  apply integrate_ray hs a.1
  intro x hx
  rw [← w.blindK hr hx t, ← (w.polar hr hx t).2]
  exact w.loadW r x t hr hx

theorem PhaseLaw.remove_phase (w : PhaseLaw c) (t : ℝ) :
    Law (fun r S => (c r S t).toResponse) := by
  refine ⟨fun r S => w.radial r S t, fun r S => w.loadK r S t,
    fun r S => w.loadW r S t, fun r S => w.radialArea r S t,
    fun r hr => (w.emptyW r t hr).1, ?_⟩
  intro r f hr hf
  let S := stored (hand f)
  have hs : 0 < S := by
    obtain ⟨p, q⟩ := positive_scale (hand f)
    change scaleOf (hand f)^2 = 1 + (f*f + 0*0) at q
    unfold S stored
    nlinarith
  have hk := w.phaseK r S t hr hs
  have hw := w.phaseW r S t hr hs
  rw [show (fun x => (c r S x).k) = (fun _ : ℝ => (c r 0 0).k) from
    funext (w.blindK hr hs)] at hk
  rw [show (fun x => (c r S x).W) = (fun _ : ℝ => (c r 0 0).k*S + (c r 0 0).W) from
    funext (w.blindW hr hs)] at hw
  have k := hk.unique (hasDerivAt_const t _)
  have u := hw.unique (hasDerivAt_const t _)
  obtain ⟨O, ho, p, q, v⟩ := w.access r f t hr hf
  have reduce (a b : Dial) (e : (c r S t).allowed r O (-1) 1 (hand f) a b) :
      (c r S t).toResponse.allowed r O (-1) 1 (hand f) a b := by
    simpa only [Oriented.allowed, Oriented.evolve, k, u, mul_zero, zero_mul, add_zero,
      Response.allowed] using e
  exact ⟨O, ho, reduce _ _ p, reduce _ _ q, reduce _ _ v⟩

theorem PhaseLaw.classify (w : PhaseLaw c) {r S : ℝ} (hr : 0 < r) (hs : 0 < S) (t : ℝ) :
    (c r S t).k = (c 1 0 0).k ∧ (c r S t).W = (c 1 0 0).k*S + (c r 0 0).W := by
  have e : (c r S t).k = (c 1 1 t).k := (w.remove_phase t).universal hr hs
  rw [w.blindK one_pos one_pos t] at e
  rw [w.blindW hr hs t, ← w.blindK hr hs t, e]
  exact ⟨rfl, rfl⟩

/-- Phase independence is an allowed instance of the larger class.
Every constant k and differentiable B survives the oriented tests. -/
def neutral (c : Response) : Oriented := ⟨c, 0, 0⟩

theorem sharp (k : ℝ) {B : ℝ → ℝ} (hB : ∀ r, 0 < r → DifferentiableAt ℝ B r) :
    PhaseLaw (fun r S _ => neutral (family k B r S)) := by
  have w := all_trials k hB
  refine ⟨fun r S _ => w.radial r S, fun r S _ => w.material r S,
    fun r S _ => w.area r S, fun r S _ => w.radialArea r S,
    fun _ _ t _ _ => hasDerivAt_const t _, fun _ _ t _ _ => hasDerivAt_const t _,
    fun _ _ _ => ⟨continuousAt_const, rfl⟩, fun r _ h => ⟨w.vacuum r h, rfl⟩, ?_⟩
  intro r f _ hr hf
  simpa only [Oriented.tested, Oriented.allowed, Oriented.evolve, neutral, mul_zero,
    zero_mul, add_zero, tested, Response.allowed] using w.access r f hr hf

/-- A local pair of scalar readings. The first is the derivative of
the squared amplitude divided by two. The second is signed turn. -/
def marks (h a : Dial) : Dial := (pairing h a, spin h a)

def readRow (f : ℝ) (z : Dial) : Dial := (z.1/f, z.2/f)

theorem read_row {f : ℝ} (hf : 0 < f) (a : Dial) :
    readRow f (marks (hand f) a) = a := by
  ext <;> simp [readRow, marks, hand, pairing, spin, hf.ne']

/-- Product rule before aligning the instantaneous local axes. -/
theorem mark_derivative {h a : ℝ → Dial} {b p : Dial} {t : ℝ}
    (dh : HasDerivAt h b t) (da : HasDerivAt a p t) :
    HasDerivAt (fun s => marks (h s) (a s)) (marks b (a t) + marks (h t) p) t := by
  have h₁ : HasDerivAt (fun x => (h x).1) b.1 t := by
    simpa using dh.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun x => (h x).2) b.2 t := by
    simpa using dh.hasFDerivAt.snd.hasDerivAt
  have a₁ : HasDerivAt (fun x => (a x).1) p.1 t := by
    simpa using da.hasFDerivAt.fst.hasDerivAt
  have a₂ : HasDerivAt (fun x => (a x).2) p.2 t := by
    simpa using da.hasFDerivAt.snd.hasDerivAt
  convert ((h₁.mul a₁).add (h₂.mul a₂)).prodMk ((h₁.mul a₂).sub (h₂.mul a₁)) using 1
  ext <;> simp [marks, pairing, spin] <;> ring

structure Recordings where
  S : ℝ
  b : Dial
  a : Dial
  d : Dial
  da : Dial
  dd : Dial

def Trace.readings (m : Trace) : Recordings :=
  ⟨stored m.h, marks m.h m.b, marks m.h m.a, marks m.h m.d,
    marks m.b m.a + marks m.h m.p, marks m.b m.d + marks m.h m.q⟩

def Recordings.decode (z : Recordings) : Trace :=
  let f := Real.sqrt (z.S*(z.S+2))
  let b := readRow f z.b
  let a := readRow f z.a
  let d := readRow f z.d
  ⟨hand f, b, a, d, readRow f (z.da - marks b a), readRow f (z.dd - marks b d)⟩

theorem decode {m : Trace} {f : ℝ} (hf : 0 < f) (e : m.h = hand f) :
    m.readings.decode = m := by
  have h := (positive_scale (hand f)).2
  change scaleOf (hand f)^2 = 1 + (f*f+0*0) at h
  have w : Real.sqrt (stored (hand f)*(stored (hand f)+2)) = f := by
    rw [show stored (hand f)*(stored (hand f)+2) = f^2 by
      unfold stored
      nlinarith, Real.sqrt_sq hf.le]
  rcases m with ⟨h', b, a, d, p, q⟩
  change h' = hand f at e
  subst h'
  simp only [Recordings.decode, Trace.readings, w, read_row hf, add_sub_cancel_left]

end ExchangePhysics.ClockGravity.SignalGeometry
