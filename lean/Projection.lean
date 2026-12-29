import ExchangePhysics.ClockGravity.SignalGeometry

/-! Local candidate in the spherical two-component sector. No existence,
operational identification or independent physical normalization is assumed proved. -/
open Filter Topology
noncomputable section
namespace ExchangePhysics.ClockGravity.Projection
open SignalGeometry
set_option autoImplicit false

/-- A closed comparison transports r times the unit material vector.
The central material projects this onto its own time direction. -/
def readWidth (x y : Dial) (r : ℝ) : ℝ :=
  scaleOf x * (r * scaleOf y) - pairing x (r • y)

theorem width_price (x y : Dial) (r : ℝ) :
    readWidth x y r = r * (1 + price (wholeStep x y)) := by
  rw [(direct_move ..).2.1]
  simp only [readWidth, comparePrice, pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- An additive readout of scaled material in the central rest frame.
Reversing the relative transverse components cannot affect the reading.
This is a substantive premise about what can be pooled. -/
theorem rest_read (F : ℝ → Dial → ℝ)
    (pair : ∀ s v, F s v + F s (-v) = F (s+s) 0)
    (unit : ∀ s, F s 0 = s) (even : ∀ s v, F s v = F s (-v))
    (s : ℝ) (v : Dial) : F s v = s := by
  linarith [pair s v, unit (s+s), even s v]

/-- η = 1 reads the entire transported vector. Other values mix in
an independent reading of unweighted radius. -/
def readAt (η : ℝ) (x y : Dial) (r : ℝ) :=
  (1-η)*r + η*readWidth x y r

/-- A local test on two sides of a common affine cut. The second
difference has a separate limit A, in the same parameter. -/
def Balance (η : ℝ) (h : Dial) (r : ℝ) (p m : ℝ → Dial) (u v : ℝ → ℝ) : Prop :=
  Tendsto (fun e => (readAt η h (h + e • p e) (u e) +
      readAt η h (h + e • m e) (v e) - 2*r) / e^2) (𝓝[≠] 0) (𝓝 0)

theorem cost_limit (h a : Dial) (p : ℝ → Dial)
    (hp : Tendsto p (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun e => (e^2)⁻¹ * price (wholeStep h (h+e • p e)))
      (𝓝[≠] 0) (𝓝 (rateCost h a)) := by
  apply limit_account h a p (fun e => (e^2)⁻¹) hp
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (inv_mul_cancel₀ (pow_ne_zero 2 (show e ≠ 0 from he))).symm

/-- Conditional implication in both directions. Changing the instrument
changes the inferred strength, with identical material prices. -/
theorem balance_iff {η r A : ℝ} {h a : Dial} {p m : ℝ → Dial} {u v : ℝ → ℝ}
    (hp : Tendsto p (𝓝[≠] 0) (𝓝 a)) (hm : Tendsto m (𝓝[≠] 0) (𝓝 (-a)))
    (hu : Tendsto u (𝓝[≠] 0) (𝓝 r)) (hv : Tendsto v (𝓝[≠] 0) (𝓝 r))
    (ha : Tendsto (fun e => (u e + v e - 2*r) / e^2) (𝓝[≠] 0) (𝓝 A)) :
    Balance η h r p m u v ↔ directSide r (2*η) 0 A 0 h a = 0 := by
  have neg : rateCost h (-a) = rateCost h a := by
    simp only [rateCost, tangentPrice, gainSlope, pairing, Prod.fst_neg, Prod.snd_neg]
    ring
  have t := ha.add (((hu.mul (cost_limit h a p hp)).add
    (hv.mul (cost_limit h (-a) m hm))).const_mul η)
  rw [neg, show A + η*(r*rateCost h a+r*rateCost h a) =
    directSide r (2*η) 0 A 0 h a by unfold directSide; ring] at t
  have f : Tendsto (fun e => (readAt η h (h+e • p e) (u e) +
      readAt η h (h+e • m e) (v e) - 2*r) / e^2) (𝓝[≠] 0)
      (𝓝 (directSide r (2*η) 0 A 0 h a)) := by
    apply t.congr'
    filter_upwards with e
    simp only [readAt, width_price, div_eq_mul_inv]
    ring
  refine ⟨fun b => tendsto_nhds_unique f b, ?_⟩
  intro eq
  rw [eq] at f
  exact f

/-- One nonempty affine probe suffices *given* local projected balance,
the inherited classification and the indicated empty calibration. -/
theorem select {c : ℝ → ℝ → ℝ → Oriented} (w : PhaseLaw c)
    {r S : ℝ} (hr : 0 < r) (hs : 0 < S) (t : ℝ)
    (flat : meetStep r 4 (-1) 1 (c r 0 0).W = 0)
    {R A : ℝ} (hR : 0 < R) {h a : Dial} (live : 0 < rateCost h a)
    {p m : ℝ → Dial} {u v : ℝ → ℝ}
    (hp : Tendsto p (𝓝[≠] 0) (𝓝 a)) (hm : Tendsto m (𝓝[≠] 0) (𝓝 (-a)))
    (hu : Tendsto u (𝓝[≠] 0) (𝓝 R)) (hv : Tendsto v (𝓝[≠] 0) (𝓝 R))
    (ha : Tendsto (fun e => (u e + v e - 2*R) / e^2) (𝓝[≠] 0) (𝓝 A))
    (b : Balance 1 h R p m u v)
    (side : directSide R (c 1 0 0).k 0 A 0 h a = 0) :
    (c r S t).k = 2 ∧ (c r S t).W = 2*S - 1/r^2 := by
  have e := SignalGeometry.separated hR live side ((balance_iff hp hm hu hv ha).mp b)
  rw [mul_one] at e
  obtain ⟨x,y⟩ := w.classify hr hs t
  rw [x,y,e,empty_calibration hr flat]
  constructor
  · rfl
  · ring

/-- Two positive prices already available in the three-probe family. -/
theorem reads (r f : ℝ) :
    directSide r 2 0 (-2*r) 0 (SignalGeometry.hand f) (row f 1 1) = 0 ∧
    directSide r 2 0 (-5*r) 0 (SignalGeometry.hand f) (row f 1 2) = 0 := by
  unfold directSide
  rw [(priced f 1 1).2.2,(priced f 1 2).2.2]
  constructor <;> ring

/-- Exact finite projection does not commute with decimation.
One-step relative gain c, two-step gain 2c²-1, centered radius 1.
The zero-slope symmetric stencil gives c*x=1 and c*(y+1)=2*x. -/
theorem no_exact_block {c x y : ℝ} (h : 1 < c)
    (one : c*x = 1) (two : c*(y+1) = 2*x) :
    (2*c^2-1)*y ≠ 1 := by
  intro coarse
  have eq : 2*(c^2-1)^2 = 0 := by
    linear_combination 2*(2*c^2-1)*one + c*(2*c^2-1)*two - c^2*coarse
  have pos : 0 < c^2-1 := by nlinarith
  exact (show 0 < 2*(c^2-1)^2 by positivity).ne' eq

/-- An independent material calibration would have to supply Z.
This condition is an open physical input under a chosen unit convention. -/
def StressMap (T : Dial → Dial → ℝ) (Z : ℝ) : Prop :=
  0 < Z ∧ ∀ h a, T h a = Z * tangentPrice h a a

theorem normalization {T : Dial → Dial → ℝ} {Z G c : ℝ}
    (mat : StressMap T Z) {h a : Dial} (live : 0 < rateCost h a)
    (gr : 8 * Real.pi * G * T h a = c^4 * (2 * tangentPrice h a a)) :
    4 * Real.pi * G * Z = c^4 := by
  rw [mat.2] at gr
  unfold rateCost at live
  apply mul_right_cancel₀ (show tangentPrice h a a ≠ 0 by linarith)
  linear_combination gr / 2

/-- Equal log rates in the signed link. No site potential here. -/
def link (k r s : ℝ) (x y : Dial) :=
  k*r*s*price (wholeStep x y) - (r-s)^2

def loaded (r : ℝ) (x : Dial) : ℝ × Dial := (r*scaleOf x, r • x)
def interval (X : ℝ × Dial) := pairing X.2 X.2 - X.1^2

theorem chord (r s : ℝ) (x y : Dial) :
    link 2 r s x y = interval (loaded s y - loaded r x) := by
  rw [link, (direct_move ..).2.1]
  have hx := (positive_scale x).2
  have hy := (positive_scale y).2
  simp only [comparePrice, interval, loaded, Prod.fst_sub, Prod.snd_sub,
    pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  linear_combination r^2 * hx + s^2 * hy

/-- A common unchanged future null addition affects neither end's
difference. Only the equal-rate kinetic term is compared. -/
def Spectator (k : ℝ) : Prop :=
  ∀ (r s R S : ℝ) (x y X Y : Dial) (n : ℝ × Dial),
    0 < r → 0 < s → 0 < R → 0 < S → 0 < n.1 → interval n = 0 →
    loaded R X = loaded r x + n → loaded S Y = loaded s y + n →
    link k R S X Y = link k r s x y

theorem spectator_iff (k : ℝ) : Spectator k ↔ k = 2 := by
  constructor
  · intro law
    have a : scaleOf (0 : Dial) = 1 := by simp [scaleOf,pairing]
    have b : scaleOf ((12/5,0) : Dial) = 13/5 := by
      obtain ⟨u,v⟩ := positive_scale ((12/5,0) : Dial)
      norm_num [pairing] at v
      nlinarith
    have c : scaleOf ((4/3,0) : Dial) = 5/3 := by
      obtain ⟨u,v⟩ := positive_scale ((4/3,0) : Dial)
      norm_num [pairing] at v
      nlinarith
    have d := law 1 3 5 9 0 0 (12/5,0) (4/3,0) (12,(12,0))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [interval,pairing])
      (by ext <;> norm_num [loaded,a,b])
      (by ext <;> norm_num [loaded,a,c])
    unfold link at d
    rw [(direct_move ..).2.1,(direct_move ..).2.1] at d
    norm_num [comparePrice,a,b,c,pairing] at d
    linarith
  · rintro rfl r s R S x y X Y n _ _ _ _ _ _ e f
    rw [chord,chord,e,f,add_sub_add_right_eq_sub]

/-- The proposed local system uses the same coupling in both constraints
and in the inherited round material, area and clock equations. -/
def Candidate (d : CrossingData) (x : Label) : Prop :=
  fullRegion 2 d x ∧
  directSide (d.r x) 2 (alongU d.r x) (alongU (alongU d.r) x) (alongU d.l x)
    (d.h x) (alongU d.h x) = 0 ∧
  directSide (d.r x) 2 (alongV d.r x) (alongV (alongV d.r) x) (alongV d.l x)
    (d.h x) (alongV d.h x) = 0

end ExchangePhysics.ClockGravity.Projection
