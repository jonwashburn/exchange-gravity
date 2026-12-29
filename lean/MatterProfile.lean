import SourceClock

/-! Flux is positive outward. U is energy per volume and L is length per
native unit. All material data refer to an orthonormal radial frame. -/
noncomputable section
namespace ExchangePhysics.ClockGravity.Projection.MatterProfile
set_option autoImplicit false

structure Cell where
  rho : ℝ
  flux : ℝ
  radial : ℝ
  transverse : ℝ

def D (c : Cell) := (c.rho - c.radial)/2
def N (c : Cell) := c.rho + c.radial - 2*c.flux
def A (c : Cell) := c.rho + c.transverse
def B (c : Cell) := c.radial - c.transverse
def detM (c : Cell) := A c * B c - c.flux^2
def quad (c : Cell) (x y : ℝ) :=
  B c * x^2 + 2*c.flux*x*y + A c * y^2
def reading (c : Cell) (x y : ℝ) := quad c x y / (detM c * D c)

def faces (U : ℝ) (h t z : Dial) : Cell :=
  ⟨U * localPrice h t z, -U * pairing t z, U * normalPrice h t z,
    U * angularPrice h t z⟩

theorem face_origin {h t z : Dial} {q p y a b : ℝ}
    (agreement : PricedFaces h t z q p y a b) (U : ℝ) :
    faces U h t z = ⟨U * localPrice h t z, U*q, U*p, U*a⟩ := by
  obtain ⟨rfl,rfl,_,rfl,_⟩ := (faces_fixed ..).mp agreement
  simp [faces]

theorem split (U : ℝ) (h t z : Dial) :
    D (faces U h t z) = U * stored h ∧
    A (faces U h t z) = U * pairing t t ∧
    B (faces U h t z) = U * pairing z z ∧
    N (faces U h t z) = U * pairing (t+z) (t+z) := by
  simp only [D,A,B,N,faces,localPrice,planePrice,normalPrice,angularPrice,bill,
    pairing,Prod.fst_add,Prod.snd_add]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- b is the raw derivative per native area radius. -/
theorem projection {U F : ℝ} (hu : 0 < U) (hf : 0 < F)
    {h t z b : Dial} (ray : t+z = Real.sqrt F • shortRow h b) :
    stored h = D (faces U h t z) / U ∧
    rateCost h b = N (faces U h t z) / (2*U*F) ∧
    stored h + F * rateCost h b =
      ((faces U h t z).rho - (faces U h t z).flux)/U := by
  obtain ⟨d,_,_,n⟩ := split U h t z
  have q (k : ℝ) (w : Dial) : pairing (k • w) (k • w) = k^2 * pairing w w := by
    simp [pairing]; ring
  rw [ray,q,Real.sq_sqrt hf.le,(priced_rows h b b).1] at n
  rw [show tangentPrice h b b = 2 * rateCost h b by unfold rateCost; ring] at n
  refine ⟨by rw [d]; field_simp,by rw [n]; field_simp,?_⟩
  apply (eq_div_iff hu.ne').2
  unfold N at n
  unfold D at d
  linarith

theorem gradient {h : ℝ → Dial} {v : Dial} {s : ℝ}
    (dh : HasDerivAt h v s) (U : ℝ) :
    HasDerivAt (fun r => U * stored (h r)) (U * pairing (h s) (shortRow (h s) v)) s := by
  have f : HasDerivAt (fun r => (h r).1) v.1 s := by
    simpa using dh.hasFDerivAt.fst.hasDerivAt
  have g : HasDerivAt (fun r => (h r).2) v.2 s := by
    simpa using dh.hasFDerivAt.snd.hasDerivAt
  have pos : 0 < 1 + pairing (h s) (h s) := by
    rw [← (positive_scale _).2]
    exact pow_pos (positive_scale _).1 _
  have ds : HasDerivAt (fun r => 1 + pairing (h r) (h r))
      (2*pairing (h s) v) s := by
    convert (((f.mul f).add (g.mul g)).const_add 1) using 1
    simp only [pairing]
    ring
  rw [(short_dot ..).1]
  convert (((ds.sqrt pos.ne').sub_const 1).const_mul U) using 1
  unfold gainSlope scaleOf
  ring

theorem gram (h t z : Dial) :
    pairing z z * pairing h t ^ 2 - 2*pairing t z*pairing h t*pairing h z +
      pairing t t * pairing h z ^ 2 =
    (pairing t t * pairing z z - pairing t z ^ 2) * pairing h h := by
  unfold pairing
  ring

def dStored (U L : ℝ) (h w : Dial) := U * pairing h w / L

theorem calibration_identity {L : ℝ} (hl : 0 < L) (U : ℝ) (h t z : Dial) :
    let c := faces U h t z
    U*L^2 * quad c (dStored U L h t) (dStored U L h z) =
      detM c * D c * (2*U + D c) := by
  intro c
  have hh : pairing h h = stored h * (2 + stored h) := by
    unfold stored
    linarith [(positive_scale h).2]
  obtain ⟨d,a,b,_⟩ := split U h t z
  unfold quad detM
  dsimp only [c]
  rw [a,b,d]
  simp only [faces,dStored]
  field_simp
  have e := gram h t z
  rw [hh] at e
  linear_combination U^4 * e

theorem calibration_line {L U : ℝ} (hl : 0 < L) (hu : 0 < U) (h t z : Dial)
    (full : detM (faces U h t z) ≠ 0) (live : D (faces U h t z) ≠ 0) :
    reading (faces U h t z) (dStored U L h t) (dStored U L h z) =
      (2*U + D (faces U h t z))/(U*L^2) := by
  unfold reading
  apply (div_eq_div_iff (mul_ne_zero full live) (by positivity : U*L^2 ≠ 0)).mpr
  rw [mul_comm, mul_comm (2*U + _)]
  exact calibration_identity hl U h t z

theorem two_points {d₁ d₂ y₁ y₂ U Z : ℝ} (z : 0 < Z) (d : d₁ ≠ d₂)
    (a : y₁ = (2*U+d₁)/Z) (b : y₂ = (2*U+d₂)/Z) :
    Z = (d₂-d₁)/(y₂-y₁) ∧ U = (Z*y₁-d₁)/2 := by
  have x := (eq_div_iff z.ne').mp a
  have y := (eq_div_iff z.ne').mp b
  have hy : y₂-y₁ ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e] at y
    exact d (by linarith)
  exact ⟨(eq_div_iff hy).mpr (by linarith),by linarith⟩

theorem isotropic {U : ℝ} (hu : 0 < U) (h t z : Dial)
    (iso : B (faces U h t z) = 0) (L : ℝ) :
    z = 0 ∧ dStored U L h z = 0 := by
  rw [(split ..).2.2.1] at iso
  have e := (mul_eq_zero.mp iso).resolve_left hu.ne'
  unfold pairing at e
  have hz : z = 0 := Prod.ext (by change z.1 = 0; nlinarith [sq_nonneg z.2])
    (by change z.2 = 0; nlinarith [sq_nonneg z.1])
  exact ⟨hz,by simp [hz,dStored,pairing]⟩


theorem rows_out (h X Y : Dial) (u : ℝ) :
    shortRow h (timeRate u u Y X) + shortRow h (spaceRate u u Y X) =
      u • shortRow h Y := by
  ext <;> simp [timeRate, spaceRate, shortRow, gainSlope, pairing] <;> ring

/-- Pointwise consequence of the same two radial equations as SourceClock.
This computes the opening in order of increasing radius. -/
theorem ray_sources {k a R r U : ℝ} {O α C : ℝ → ℝ} {h b : ℝ → Dial}
    (law : Spectator k) (ray : RadiusRay k a R O α C h b)
    (hr : r ∈ Set.uIcc a R) (hu : 0 < U)
    (hf : 0 < openRun (O r) (α r) 1) {t z : Dial}
    (frame : t + z = Real.sqrt (openRun (O r) (α r) 1) • shortRow (h r) (b r)) :
    let c := faces U (h r) t z
    HasDerivAt (fun s => mLength s (O s) (α s) 1)
      (2*r^2*((c.rho-c.flux)/U)) r ∧
    C r / O r = r * N c / (U*openRun (O r) (α r) 1) := by
  intro c
  have m := ray.mixed r hr
  rw [(spectator_iff k).mp law] at m
  obtain ⟨_,e,p⟩ := projection hu hf frame
  have l := log_slope law ray hr
  change C r / O r = 2*r*rateCost (h r) (b r) at l
  have o := (ray.lapse r hr).ne'
  have rp := (ray.pos r hr).ne'
  have q := ray.slope r hr
  rw [(div_eq_iff o).mp l] at q
  constructor
  · dsimp only [c]
    rw [← p]
    convert (hasDerivAt_id' r).mul
      (((((m.const_mul (-4)).mul_const 1).div q o)).const_sub 1) using 1
    simp only [openRun,areaStep,share,Pi.div_apply]
    field_simp
    ring
  · rw [l,e]
    dsimp only [c]
    ring

/-- Signed radial speeds are in light-speed units. w is energy per volume
in the observer frame, including Lorentz factor and binding once. -/
def stream (w v : ℝ) : Cell := ⟨w,w*v,w*v^2,0⟩
def hydrogen (p e binding n γ : ℝ) := n*γ*(p+e-binding)

theorem packet (w v : ℝ) :
    D (stream w v) = w*(1-v^2)/2 ∧
    N (stream w v) = w*(1-v)^2 ∧
    (stream w v).rho - (stream w v).flux = w*(1-v) := by
  simp only [stream,D,N]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem opposite_light (w : ℝ) :
    D (stream w 1) = 0 ∧ D (stream w (-1)) = 0 ∧
    N (stream w 1) = 0 ∧ N (stream w (-1)) = 4*w := by
  simp only [stream,D,N]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem loss {p e binding n γ v : ℝ} :
    N (stream (hydrogen p e 0 n γ) v) -
    N (stream (hydrogen p e binding n γ) v) =
    n*γ*binding*(1-v)^2 := by
  rw [(packet ..).2.1,(packet ..).2.1]
  unfold hydrogen
  ring

/-- Same-cell rest decay, energies divided by the cell volume.
The daughter recoils inward with momentum magnitude q, the photon goes out. -/
theorem recoil {m w q : ℝ} (hw : 0 < w) (balance : m = w + q) :
    (stream w (-q/w)).flux + (stream q 1).flux = 0 ∧
    N (stream w (-q/w)) + N (stream q 1) - N (stream m 0) = q*m/w ∧
    D (stream w (-q/w)) + D (stream q 1) - D (stream m 0) = -(q*m/w)/2 := by
  subst m
  simp only [stream,N,D]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

/-- At a rest point with no temporal change of D and a running clock,
the entire spatial row is radial in the internal plane. -/
theorem tension {U L : ℝ} (hl : 0 < L) (h t z : Dial)
    (clock : 0 < pairing t t) (quiet : pairing h t = 0) (rest : pairing t z = 0) :
    let c := faces U h t z
    B c * D c * (D c + 2*U) = U*L^2 * dStored U L h z ^ 2 := by
  intro c
  have g := gram h t z
  rw [quiet,rest] at g
  have eq : pairing h z ^ 2 = pairing z z * pairing h h := by
    apply mul_left_cancel₀ clock.ne'
    linarith
  have hh : pairing h h = stored h * (2 + stored h) := by
    unfold stored
    linarith [(positive_scale h).2]
  dsimp only [c]
  rw [(split ..).2.2.1,(split ..).1]
  unfold dStored
  field_simp
  rw [eq,hh]
  ring

/-- Local realization of the required correction. s=D/U, g=L times the
proper spatial derivative of s. No claim of an entire solution. -/
theorem rest_jet {s g : ℝ} (hs : 0 < s)
    (slow : g^2 < 2*s*(s*(s+2))) (U : ℝ) :
    ∃ h t z : Dial, stored h = s ∧ pairing h z = g ∧
      pairing h t = 0 ∧ 0 < pairing t t ∧
      faces U h t z = ⟨2*U*s, 0, 0, -U*g^2/(s*(s+2))⟩ := by
  let f := Real.sqrt (s*(s+2))
  let b := g/f
  let w := Real.sqrt (2*s-b^2)
  have fp : 0 < f := by unfold f; positivity
  have ff : f^2 = s*(s+2) := Real.sq_sqrt (by positivity)
  have bb : b^2 = g^2/(s*(s+2)) := by unfold b; rw [div_pow,ff]
  have wp : 0 < 2*s-b^2 := by
    rw [bb]
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < s*(s+2))).2 slow)
  have ww : w^2 = 2*s-b^2 := Real.sq_sqrt wp.le
  have st : stored (f,0) = s := by
    have a : 1 + pairing (f,0) (f,0) = (s+1)^2 := by
      simp only [pairing]
      linarith
    rw [stored,scaleOf,a,Real.sqrt_sq (by positivity)]
    ring
  refine ⟨(f,0),(0,w),(b,0),st,?_,?_,?_,?_⟩
  · simp [pairing,b]
    field_simp
  · simp [pairing]
  · simp only [pairing]
    nlinarith
  · simp only [faces,localPrice,planePrice,normalPrice,angularPrice,st,bill,pairing,
      Cell.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination U/2*ww
    · ring
    · linear_combination U/2*ww
    · rw [show -U*g^2/(s*(s+2)) = -U*b^2 by rw [bb]; ring]
      linear_combination U/2*ww

theorem radial_budget (h b : Dial) :
    gainSlope h b ^ 2 ≤ 2*rateCost h b * stored h * (stored h + 2) := by
  have e : pairing h h = stored h * (stored h + 2) := by
    unfold stored
    linarith [(positive_scale h).2]
  have g (v : Dial) : pairing h v ^ 2 + spin h v ^ 2 = pairing v v * pairing h h := by
    unfold pairing spin
    ring
  have q := g (shortRow h b)
  rw [(short_dot ..).1,(priced_rows ..).1,e] at q
  unfold rateCost
  nlinarith [sq_nonneg (spin h (shortRow h b))]



/-- Squared minors against two opposite reference rows. One common
denominator may include other exchanges in the same preparation. -/
def chance (xs : List Pair) (p : Pair) (den : ℝ) :=
  (xs.map fun x => Complex.normSq (x 0*p 1 - x 1*p 0)).sum / den
def plus : Pair := ![1,0]
def minus : Pair := ![0,1]
def en (xs : List Pair) := (xs.map hopfT).sum
def mom (xs : List Pair) := (xs.map hopfZ).sum

theorem tags (xs : List Pair) {den : ℝ} (hd : 0 < den) :
    chance xs plus den / chance [plus] minus den = en xs - mom xs ∧
    chance xs minus den / chance [plus] minus den = en xs + mom xs := by
  have f : (xs.map fun x => Complex.normSq (x 1)).sum = en xs - mom xs ∧
      (xs.map fun x => Complex.normSq (x 0)).sum = en xs + mom xs := by
    induction xs with
    | nil => simp [en,mom]
    | cons x xs ih =>
      simp only [en,mom,List.map_cons,List.sum_cons,hopfT,hopfZ] at *
      constructor <;> linarith [ih.1,ih.2]
  simp [chance,plus,minus,div_mul_cancel₀ _ hd.ne', f.1, f.2]

/-- u is the outward-probe reading, v the inward-probe reading. -/
def packetD (u v : ℝ) := u*v/(u+v)
def packetN (u v : ℝ) := 2*u^2/(u+v)

theorem resolved {w : ℝ} (hw : 0 < w) (p : ℝ) :
    D (stream w (p/w)) = packetD (w-p) (w+p) ∧
    N (stream w (p/w)) = packetN (w-p) (w+p) := by
  have e : w-p+(w+p) = 2*w := by ring
  rw [(packet ..).1,(packet ..).2.1,packetD,packetN,e]
  constructor <;> field_simp
  ring

/-- The two tagged rates add across packets, but combining their velocities
before pricing loses a variance. -/
theorem grouping {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    N (stream a x) + N (stream b y) -
      N (stream (a+b) ((a*x+b*y)/(a+b))) = a*b*(x-y)^2/(a+b) := by
  simp only [N,stream]
  field_simp
  ring

/-- Even without the transverse pressure, a bounded ratio E/S and
bounded store forbid the edge of a finite smooth vacuum cavity. -/
theorem finite_edge {a R K : ℝ} {h b : ℝ → Dial} (ar : a ≤ R)
    (start : stored (h a) = 0) (hk : 0 ≤ K)
    (der : ∀ x ∈ Set.Icc a R, HasDerivAt h (b x) x)
    (bound : ∀ x ∈ Set.Icc a R,
      2*rateCost (h x) (b x)*(stored (h x)+2) ≤ K^2*stored (h x)) :
    stored (h R) = 0 := by
  have pos (u : Dial) : 0 ≤ stored u := by
    have m := (positive_scale u).2
    unfold pairing at m
    unfold stored
    nlinarith [(positive_scale u).1,sq_nonneg u.1,sq_nonneg u.2]
  let f := fun x => Real.exp (-K*x) * stored (h x)
  have g (x : ℝ) (hx : x ∈ Set.Icc a R) :
      HasDerivAt f (Real.exp (-K*x) * (gainSlope (h x) (b x) - K*stored (h x))) x := by
    have d := gradient (der x hx) 1
    simp only [one_mul,(short_dot ..).1] at d
    convert (((hasDerivAt_id' x).const_mul (-K)).exp.mul d) using 1
    ring
  have down : AntitoneOn f (Set.Icc a R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a R)
    · exact fun x hx => (g x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (g x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have xi := interior_subset hx
    rw [(g x xi).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have l := mul_le_mul_of_nonneg_right (bound x xi) (pos (h x))
    have u : 0 ≤ K * stored (h x) := mul_nonneg hk (pos _)
    nlinarith [radial_budget (h x) (b x)]
  have e := down (Set.left_mem_Icc.mpr ar) (Set.right_mem_Icc.mpr ar) ar
  simp only [f,start,mul_zero] at e
  exact le_antisymm (nonpos_of_mul_nonpos_right e (Real.exp_pos _)) (pos _)



/-- Tangent identity in terms of s=stored, its derivative and the spin.
The excess over the amplitude cost is an exact square. -/
theorem exact_budget (h b : Dial) :
    2 * rateCost h b * (stored h * (stored h+2)) =
      gainSlope h b ^ 2 + spin h b ^ 2 := by
  have e : pairing h h = stored h * (stored h + 2) := by
    unfold stored
    linarith [(positive_scale h).2]
  have g (v : Dial) : pairing h v ^ 2 + spin h v ^ 2 = pairing v v * pairing h h := by
    unfold pairing spin
    ring
  have q := g (shortRow h b)
  rw [(short_dot ..).1,(priced_rows h b b).1,(priced_rows h b b).2.2,e] at q
  rw [rateCost]
  linarith

def edge (s d : ℝ) := d^2 / (2*s*(s+2))

/-- At one event rotate the axes to h=(f,0). Insist that the phase
part of the outward cost alone equals the homogeneous cold value.
This is a choice of characteristic data, not a matter identification. -/
theorem prepared {s F : ℝ} (hs : 0 < s) (hf : 0 < F) (d : ℝ) :
    let f := Real.sqrt (s*(s+2))
    let h : Dial := (f,0)
    let b : Dial := ((1+s)*d/f, Real.sqrt (2*s/F))
    stored h = s ∧ gainSlope h b = d ∧
    rateCost h b = s/F + edge s d := by
  intro f h b
  have fp : 0 < f := by unfold f; positivity
  have ff : f^2 = s*(s+2) := Real.sq_sqrt (by positivity)
  have a : 1 + pairing h h = (1+s)^2 := by simp only [h,pairing]; linarith
  have scale : scaleOf h = 1+s := by rw [scaleOf,a,Real.sqrt_sq (by positivity)]
  have st : stored h = s := by rw [stored,scale]; ring
  have slope : gainSlope h b = d := by
    rw [gainSlope,scale]
    simp only [h,b,pairing]
    field_simp
    ring
  refine ⟨st,slope,?_⟩
  have q := exact_budget h b
  have w : spin h b ^ 2 = s*(s+2)*(2*s/F) := by
    simp only [spin,h,b,zero_mul,sub_zero,mul_pow,ff,Real.sq_sqrt (by positivity : 0 ≤ 2*s/F)]
  rw [st,slope,w] at q
  apply mul_right_cancel₀ (show 2*s*(s+2) ≠ 0 by positivity)
  rw [add_mul,edge,div_mul_cancel₀ _ (by positivity)]
  linear_combination q

/-- Possible local rest-frame prices for the preparation. -/
theorem edge_faces {U s g : ℝ} {h t z : Dial}
    (hs : 0 < s) (store : stored h = s) (time : pairing t t = 2*s)
    (space : pairing z z = g^2/(s*(s+2))) (rest : pairing t z = 0) :
    faces U h t z =
      ⟨2*U*s + U*edge s g, 0, U*edge s g, -U*edge s g⟩ := by
  have e : g^2/(s*(s+2)) = 2*edge s g := by unfold edge; field_simp
  simp only [faces,localPrice,planePrice,normalPrice,angularPrice,bill,store,time,
    space,rest,e,Cell.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- r and m in native length units. The mass equation is linear once
the density is supplied. Effective E still depends on the predicted F. -/
theorem edge_system {r m s d E F : ℝ} (hr : 0 < r) (hf : 0 < F)
    (room : F = 1-m/r) (prep : E = s/F + edge s d) :
    2*r^2*(s+F*E) + 2*r*edge s d*m = 2*r^2*(2*s+edge s d) ∧
    2*r*E = 2*r*s/F + 2*r*edge s d := by
  rw [prep]
  constructor
  · rw [mul_add F, mul_div_cancel₀ _ hf.ne', room]
    field_simp
    ring
  · ring

/-- Weighted primitive for m' + P m = Q. -/
theorem solve {a R : ℝ} {P Q m I : ℝ → ℝ}
    (zero : m a = 0)
    (p : ∀ r ∈ Set.uIcc a R, HasDerivAt I (P r) r)
    (q : ∀ r ∈ Set.uIcc a R, HasDerivAt m (Q r - P r*m r) r)
    (hi : IntervalIntegrable (fun r => Real.exp (I r)*Q r) MeasureTheory.volume a R) :
    m R = (∫ r in a..R, Real.exp (I r)*Q r) / Real.exp (I R) := by
  have eq (r) (hr : r ∈ Set.uIcc a R) :
      HasDerivAt (fun x => Real.exp (I x)*m x) (Real.exp (I r)*Q r) r := by
    convert (p r hr).exp.mul (q r hr) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt eq hi,zero,mul_zero,sub_zero]
  exact (eq_div_iff (Real.exp_pos _).ne').mpr (mul_comm ..)

/-- The profile also has to be produced from a complete preparation by
the same matter evolution. Price matching on one cone is insufficient. -/
def PhysicalCompletion (prep : Type) (state : prep → CrossingData)
    (read : prep → Label → Cell) (region : prep → Set Label)
    (U : ℝ) : Prop :=
  0 < U ∧ ∀ p x, x ∈ region p →
    let d := state p
    let u := alongU d.r x
    let v := alongV d.r x
    let w := Real.sqrt (openRun (Real.exp (d.l x)) u v)
    let X := u⁻¹ • alongU d.h x
    let Y := v⁻¹ • alongV d.h x
    u < 0 ∧ 0 < v ∧ Candidate d x ∧
      read p x = faces U (d.h x) (shortRow (d.h x) (timeRate w w Y X))
        (shortRow (d.h x) (spaceRate w w Y X))



/-- Locally uniform circular solution of the matter equation in a flat
prescribed frame. In the wave equation, h_tt=-w²h and |h_t|²=f²w².
This test omits metric evolution and any trap. -/
theorem native_circle {s w : ℝ} (hs : 0 < s)
    (motion : -w^2 = s*(s+2)*w^2 - (s+1)) :
    (s+1)*w^2 = 1 ∧
    s*(s+2)*w^2/2 - s = -s^2/(2*(s+1)) ∧
    s*(s+2)*w^2/2 - s < 0 := by
  have e : (s+1)*w^2 = 1 := by
    apply mul_left_cancel₀ (show s+1 ≠ 0 by positivity)
    linear_combination -motion
  have p : s*(s+2)*w^2/2 - s = -s^2/(2*(s+1)) := by
    apply (eq_div_iff (by positivity : 2*(s+1) ≠ 0)).mpr
    linear_combination s*(s+2)*e
  refine ⟨e,p,?_⟩
  rw [p]
  exact div_neg_of_neg_of_pos (by linarith [sq_pos_of_pos hs]) (by positivity)

/-- Dilute local condensate, rest energy m, number density n, coupling g.
The two radial combinations follow from a separately supplied equation of state. -/
def gas (m n g : ℝ) : Cell :=
  ⟨m*n + g*n^2/2,0,g*n^2/2,g*n^2/2⟩

theorem gas_sources (m n g : ℝ) :
    D (gas m n g) = m*n/2 ∧ N (gas m n g) = n*(m+g*n) ∧
      (gas m n g).rho - (gas m n g).flux = m*n + g*n^2/2 := by
  simp only [D,N,gas]
  refine ⟨?_,?_,?_⟩ <;> ring

/-- q=m n/U and l=g U/m². Fix the normalization of the phase charge,
q=y*w where y=|h|². Use the uniform gas equation of state in native units.
The potential is then forced on the sampled range. -/
theorem recover_potential {q l y w V : ℝ} (hq : 0 < q)
    (charge : y*w = q)
    (rho : y*w^2/2 + V = q + l*q^2/2)
    (pressure : y*w^2/2 - V = l*q^2/2) :
    w = 1+l*q ∧ V = q/2 ∧ 1-l*y ≠ 0 ∧ V = y/(2*(1-l*y)) := by
  have rate : w = 1+l*q := by
    apply mul_left_cancel₀ hq.ne'
    linear_combination rho + pressure - w*charge
  have d : (1-l*y)*w = 1 := by linear_combination rate - l*charge
  have hn : 1-l*y ≠ 0 := left_ne_zero_of_mul (show (1-l*y)*w ≠ 0 by rw [d]; norm_num)
  have v : V = q/2 := by linarith
  refine ⟨rate,v,hn,?_⟩
  apply (eq_div_iff (mul_ne_zero two_ne_zero hn)).mpr
  rw [v,← charge]
  linear_combination y*d

def potential (l y : ℝ) := y/(2*(1-l*y))

/-- Converse. Also check the homogeneous radial force 2 V'(y) = w². -/
theorem modified_circle {q l : ℝ} (hp : 0 < 1+l*q) :
    let w := 1+l*q
    let y := q/w
    0 < 1-l*y ∧ y*w = q ∧
    y*w^2/2 + potential l y = q + l*q^2/2 ∧
    y*w^2/2 - potential l y = l*q^2/2 ∧
    HasDerivAt (potential l) (w^2/2) y := by
  intro w y
  have hw : 0 < w := hp
  have e : 1-l*y = 1/w := by unfold y w; field_simp; ring
  have he : 0 < 1-l*y := by rw [e]; positivity
  have p : potential l y = q/2 := by rw [potential,e]; unfold y; field_simp
  refine ⟨he,div_mul_cancel₀ _ hw.ne',?_,?_,?_⟩
  · rw [p]
    unfold y w
    field_simp
    ring
  · rw [p]
    unfold y w
    field_simp
    ring
  · have u := (hasDerivAt_id' y).div
      ((((hasDerivAt_id' y).const_mul l).const_sub 1).const_mul 2)
      (by exact mul_ne_zero two_ne_zero he.ne')
    convert u using 1
    rw [e]
    field_simp
    unfold y w
    field_simp
    ring

/-- No positive rescaling matches the native homogeneous pressure to a
repulsive condensate. -/
theorem wrong_sign {s w U n g : ℝ} (hs : 0 < s) (hu : 0 < U)
    (hn : 0 < n) (hg : 0 < g) (motion : -w^2 = s*(s+2)*w^2 - (s+1)) :
    U*(s*(s+2)*w^2/2 - s) ≠ (gas 1 n g).radial := by
  exact ne_of_lt (lt_trans (mul_neg_of_pos_of_neg hu (native_circle hs motion).2.2)
    (by change 0 < g*n^2/2; positivity))



/-- Rest energy density ρ(n) including binding and interactions. Differentiate
the energy of a fixed number k of atoms with respect to the volume v. -/
theorem compression {ρ : ℝ → ℝ} {k v μ : ℝ} (hv : 0 < v)
    (cost : HasDerivAt ρ μ (k/v)) :
    HasDerivAt (fun x => x * ρ (k/x)) (ρ (k/v) - k/v * μ) v := by
  have kv := (hasDerivAt_const v k).div (hasDerivAt_id' v) hv.ne'
  have f := (hasDerivAt_id' v).mul (cost.comp v kv)
  convert f using 1
  simp only [Function.comp_apply]
  field_simp
  ring

theorem addition (ρ n μ : ℝ) :
    let c : Cell := ⟨ρ, 0, n*μ-ρ, n*μ-ρ⟩
    D c = ρ - n*μ/2 ∧ N c = n*μ := by
  simp only [D,N]
  constructor <;> ring

theorem add_gas (m n g : ℝ) :
    HasDerivAt (fun u => (gas m u g).rho) (m+g*n) n ∧
    n*(m+g*n)-(gas m n g).rho = (gas m n g).radial := by
  constructor
  · convert ((hasDerivAt_id' n).const_mul m).add
      ((((hasDerivAt_id' n).pow 2).const_mul g).div_const 2) using 1
    ring
  · simp only [gas]
    ring

/-- V is the local trap energy above its minimum. Use the interior
equilibrium condition, then truncate the density at zero outside. -/
theorem trap_profile {n n₀ m g V : ℝ} (hg : 0 < g)
    (eq : m + g*n + V = m + g*n₀) :
    n = n₀ - V/g ∧ D (gas m n g) = m*(n₀-V/g)/2 ∧
      N (gas m n g) = (n₀-V/g)*(m+g*n₀-V) := by
  have d : n = n₀ - V/g := by field_simp; linarith
  rw [(gas_sources ..).1,(gas_sources ..).2.1,show m+g*n = m+g*n₀-V by linarith,d]
  exact ⟨rfl,rfl,rfl⟩

/-- For any homogeneous trajectory in the native equation,
σ σ'' + (σ')² = |h'|² + h·h'' and P=|h'|²-(σ')².
Constant store already suffices to force the pressure sign. -/
theorem homogeneous {s d dd v P : ℝ} (hs : 0 < s) (kin : P = v - d^2)
    (acc : (1+s)*dd + d^2 = v + s*(s+2)*(P-(1+s))) :
    dd = 2*(1+s)*(P/2-s) + s^2 ∧ (dd = 0 → P/2-s < 0) := by
  have a : dd = 2*(1+s)*(P/2-s) + s^2 := by
    apply mul_left_cancel₀ (show 1+s ≠ 0 by positivity)
    linear_combination acc - kin
  refine ⟨a,fun e => ?_⟩
  by_contra! p
  nlinarith [mul_nonneg (show 0 ≤ 1+s by positivity) p,sq_pos_of_pos hs]

theorem smooth_edge {u v : ℝ} (hu : u ≠ 0) :
    edge (u^2) (2*u*v) = 2*v^2/(u^2+2) := by
  unfold edge
  field_simp


end ExchangePhysics.ClockGravity.Projection.MatterProfile
