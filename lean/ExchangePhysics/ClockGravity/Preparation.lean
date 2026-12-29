import ExchangePhysics.ClockGravity.Region

/-!
A localized twist in a common rotating body, specified entirely
on the polar time cut. The signed spatial turn can reverse while
every initial price, pressure, energy current and turn density
stays fixed at each radius. The two null constraints determine
the initial velocities of the area and comparison fields.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

def bend (f j θ t : ℝ) : Dial :=
  atHand j θ + acrossHand (f*t) θ

theorem bend_derivative {f θ : ℝ → ℝ} {x j t : ℝ}
    (df : HasDerivAt f j x) (dt : HasDerivAt θ t x) :
    HasDerivAt (fun r => atHand (f r) (θ r)) (bend (f x) j (θ x) t) x := by
  convert (df.mul dt.cos).prodMk (df.mul dt.sin) using 1
  ext <;> simp [bend, atHand, acrossHand, quarter, hand] <;> ring

/-- a and b are h_u and h_v in the initial emission labels
u=-r, v=r on the cut. -/
def cu (p w : Dial) := (2:ℝ)⁻¹ • (p - w)
def cv (p w : Dial) := (2:ℝ)⁻¹ • (p + w)
def prices (h p w : Dial) :=
  (stored h, bill p, bill w, pairing p w, spin h p, bill (cu p w), bill (cv p w))

theorem opposite_prices (f j z θ t : ℝ) (off : z*t = 0) :
    prices (atHand f θ) (acrossHand z θ) (bend f j θ t) =
    (stored (f,0),z^2/2,(j^2+(f*t)^2)/2,0,f*z,
      (z^2+j^2+(f*t)^2)/8,(z^2+j^2+(f*t)^2)/8) ∧
    spin (atHand f θ) (bend f j θ t) = f^2*t := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [prices,Prod.mk.injEq,stored,hand_price]
  simp only [bill, pairing, spin, cu, cv, bend, acrossHand, atHand, quarter,
    hand, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, true_and]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · linear_combination z^2/2 * h
  · linear_combination (j^2+(f*t)^2)/2 * h
  · linear_combination z*f*t * h + f * off
  · linear_combination f*z * h
  · linear_combination (z^2+j^2+(f*t)^2-2*f*t*z)/8 * h - f/4 * off
  · linear_combination (z^2+j^2+(f*t)^2+2*f*t*z)/8 * h + f/4 * off
  · linear_combination f^2*t * h

/-- No separate light or geometry rows can encode this bit on
the initial slice. The signed turn current (excluded from prices)
is one way of seeing which preparation was made. -/
theorem same_launch (f j z θ t : ℝ) (off : z*t = 0) :
    prices (atHand f θ) (acrossHand z θ) (bend f j θ t) =
      prices (atHand f (-θ)) (acrossHand z (-θ)) (bend f j (-θ) (-t)) ∧
    spin (atHand f θ) (bend f j θ t) -
      spin (atHand f (-θ)) (bend f j (-θ) (-t)) = 2*f^2*t := by
  obtain ⟨a,b⟩ := opposite_prices f j z θ t off
  obtain ⟨c,d⟩ := opposite_prices f j z (-θ) (-t) (by simp [off])
  rw [a,b,c,d]
  simp only [mul_neg,neg_sq,true_and]
  ring

def initialArea (r k F : ℝ) (h : Dial) :=
  areaStep r F⁻¹ k (-1/2) (1/2) h
def initialLu (r k F : ℝ) (h p w : Dial) :=
  -2*(initialArea r k F h + k*r*bill (cu p w))
def initialLv (r k F : ℝ) (h p w : Dial) :=
  2*(initialArea r k F h + k*r*bill (cv p w))

/-- Along the initial cut dl/dr = -F'/F, F=1-gm/r.
The two second derivatives r_uu and r_vv equal r_uv here.
k=4πg. No independent choice of l_t is needed. -/
theorem initial_constraints {r F : ℝ} (hr : 0 < r) (hF : 0 < F)
    (k : ℝ) (h p w : Dial) :
    let L := initialArea r k F h
    let u := initialLu r k F h p w
    let v := initialLv r k F h p w
    sideError r k (-1/2) L u (cu p w) = 0 ∧
    sideError r k (1/2) L v (cv p w) = 0 ∧
    v - u = -((1-F)/r-k*r*radialBill F h p w)/F ∧
    openRun F⁻¹ (-1/2) (1/2) = F := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold sideError initialLu
    ring
  · unfold sideError initialLv
    ring
  · simp only [initialLv, initialLu, initialArea, areaStep, share, radialBill,
      kinetic, bill, pairing, cu, cv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    field_simp
    ring
  · unfold openRun
    field_simp
    ring

/-- For an exact area label r, p and w recovered from ±1/2
as the initial radial derivatives are precisely the prepared ones. -/
theorem launch_rows (p w : Dial) :
    cu p w + cv p w = p ∧ cv p w - cu p w = w := by
  constructor <;> ext <;> simp [cu,cv] <;> ring


/-- Equality of spatially resolved initial readings, with exactly
the same mass function. The last two entries of prices are the
two one-way bills, before redshift. -/
def InitialTwins (u v : CutData) : Prop :=
  u.m = v.m ∧ ∀ r, prices (u.h r) (u.p r) (u.w r) =
    prices (v.h r) (v.p r) (v.w r)

def turnCut (b : Rotor) (m z θ t : ℝ → ℝ) : CutData where
  h r := atHand (b.f r) (θ r)
  p r := acrossHand (z r) (θ r)
  w r := bend (b.f r) (b.j r) (θ r) (t r)
  m := m

theorem reflected_cuts (b : Rotor) (m z θ t : ℝ → ℝ) (off : ∀ r, z r * t r = 0) :
    InitialTwins (turnCut b m z θ t) (turnCut b m z (-θ) (-t)) :=
  ⟨rfl, fun r => (same_launch _ _ _ _ _ (off r)).1⟩

/-- Both the kinetic density that fixes B and the full initial
source are identical. Equality of the two constraints for the
metric time data is also pointwise. -/
theorem equal_cauchy_cost {u v : CutData} (e : InitialTwins u v) (r F k : ℝ) :
    let a := u.h r
    let p := u.p r
    let w := u.w r
    let b := v.h r
    let q := v.p r
    let x := v.w r
    radialBill F a p w = radialBill F b q x ∧
    kinetic p w = kinetic q x ∧ spin a p = spin b q ∧
    pairing p w = pairing q x ∧ initialLu r k F a p w = initialLu r k F b q x ∧
    initialLv r k F a p w = initialLv r k F b q x ∧ fullNorm a p w = fullNorm b q x := by
  have h := e.2 r
  simp only [prices,Prod.mk.injEq] at h
  rcases h with ⟨s,d,j,m,n,l,t⟩
  have hlen : pairing (u.h r) (u.h r) = pairing (v.h r) (v.h r) := by
    have a := (positive_scale (u.h r)).2
    have b := (positive_scale (v.h r)).2
    unfold stored at s
    rw [sub_left_inj.mp s] at a
    linarith
  simp only [radialBill,kinetic,fullNorm,initialLu,initialLv,initialArea,
    areaStep,s,d,j,m,n,l,t,hlen,and_self]

theorem equal_totals {u v : CutData} {g q M : ℝ} (e : InitialTwins u v)
    (i : Initial g q M u) (hv : Continuous v.h) (p : Continuous v.p)
    (w : Continuous v.w) (d : ∀ r, 0 < r → HasDerivAt v.h (v.w r) r) :
    Initial g q M v := by
  rcases i with ⟨a,b,_,_,_,l,t,f,j,k⟩
  have n : ∀ r, fullNorm (u.h r) (u.p r) (u.w r) =
      fullNorm (v.h r) (v.p r) (v.w r) :=
    fun r => (equal_cauchy_cost e r 0 0).2.2.2.2.2.2
  have s : ∀ r, spin (u.h r) (u.p r) = spin (v.h r) (v.p r) :=
    fun r => (equal_cauchy_cost e r 0 0).2.2.1
  simp only [Initial, ← e.1, ← n, ← s]
  refine ⟨a,b,hv,p,w,l,?_,f,j,k⟩
  intro r hr
  rw [← (equal_cauchy_cost e r _ 0).1]
  exact ⟨d r hr,(t r hr).2⟩

end ExchangePhysics.ClockGravity
