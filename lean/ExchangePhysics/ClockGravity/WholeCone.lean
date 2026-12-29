import ExchangePhysics.ClockGravity.Restoring

/-!
Smooth exchange on each pair of intersecting characteristics.
All directional energies now use the full price. Only the
direction of the internal turn distinguishes the preparations.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def directStep (r O α β : ℝ) (h a b : Dial) :=
  (tangentPrice h a b - O*scaleOf h/4) • h - r⁻¹ • (α • b + β • a)
def directClock (r O k α β : ℝ) (h a b : Dial) :=
  2*share O α β/r^2 - k*tangentPrice h a b
def directSide (r k α αu lu : ℝ) (h a : Dial) :=
  αu - lu*α + k*r*rateCost h a

theorem direct_coordinates (O : ℝ) {α β : ℝ} (ha : α ≠ 0) (hb : β ≠ 0)
    (r : ℝ) (h a b : Dial) :
    (α*β) • directResponse r (openRun O α β) h (α⁻¹ • a) (β⁻¹ • b) =
      directStep r O α β h a b := by
  have t : tangentPrice h (α⁻¹ • a) (β⁻¹ • b) = tangentPrice h a b/(α*β) := by
    unfold tangentPrice gainSlope pairing
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
  unfold directResponse openRun directStep
  rw [t]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add] <;> field_simp <;> ring

/-- Change of the price of a along b by metric compatibility. -/
theorem direct_change (r O α β : ℝ) (h a b : Dial) :
    tangentPrice h a (directStep r O α β h a b - tangentPrice h a b • h) =
    -O/4*pairing (gradCost h) a -
      r⁻¹*(α*tangentPrice h a b + β*2*rateCost h a) := by
  have hs := (positive_scale h).1
  have hq := (positive_scale h).2
  have e : directStep r O α β h a b - tangentPrice h a b • h =
      -(O*scaleOf h/4) • h - r⁻¹ • (α • b + β • a) := by
    rw [directStep,sub_smul,neg_smul]
    abel
  have u (l m n : ℝ) :
      tangentPrice h a (l • h - n • (α • b + m • a)) =
        l*tangentPrice h a h - n*(α*tangentPrice h a b + m*tangentPrice h a a) := by
    simp [tangentPrice,gainSlope,pairing,div_eq_mul_inv]
    ring
  have v : tangentPrice h a h * scaleOf h = pairing (gradCost h) a := by
    have p : pairing a h = pairing h a := by unfold pairing; ring
    have q : pairing h h = scaleOf h^2-1 := by linarith
    have w : pairing (gradCost h) a = pairing h a / scaleOf h := by
      simp [gradCost,pairing,div_eq_mul_inv]
      ring
    rw [w,tangentPrice,p,gainSlope,gainSlope,q]
    field_simp
    ring
  rw [e,u,rateCost]
  linear_combination -O/4*v

def directSideChange (r O k α β αu lu L : ℝ) (h a b : Dial) :=
  β * directSide r k α αu lu h a +
    r*(areaAlong r O k α β αu lu h a - L*α - lu*areaStep r O k α β h +
      k*β*rateCost h a +
      k*r*tangentPrice h a (directStep r O α β h a b - tangentPrice h a b • h))

theorem direct_transport {r : ℝ} (hr : r ≠ 0) (O k α β αu lu L : ℝ) (h a b : Dial) :
    directSideChange r O k α β αu lu L h a b =
      r*α*(directClock r O k α β h a b - L) := by
  rw [directSideChange,direct_change]
  unfold directSide areaAlong areaStep directClock share
  field_simp
  ring

def fullRegion (k : ℝ) (d : CrossingData) (x : Label) :=
  let r := d.r x
  let O := Real.exp (d.l x)
  let α := alongU d.r x
  let β := alongV d.r x
  let h := d.h x
  let a := alongU d.h x
  let b := alongV d.h x
  0 < r ∧
  alongV (alongU d.r) x = areaStep r O k α β h ∧
  alongV (alongU d.h) x = directStep r O α β h a b ∧
  alongV (alongU d.l) x = directClock r O k α β h a b

def WholeCone : Prop :=
  ∀ k : ℝ, ∀ i : CrossingData, WritesOn i (rectangle 1 1) → 0 < i.r (0,0) →
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ b : CrossingData,
      OnSides i b d d ∧ WritesOn b (rectangle d d) ∧
      (∀ x ∈ rectangle d d, fullRegion k b x) ∧
      (∀ u v : ℝ, 0 < u → u ≤ d → 0 < v → v ≤ d → ∀ c : CrossingData,
        OnSides i c u v → WritesOn c (rectangle u v) →
        (∀ x ∈ rectangle u v, fullRegion k c x) →
        ∀ x ∈ rectangle u v, MatchAt b c x)

theorem linear_short (h a b : Dial) :
    shortRow h (a+b) = shortRow h a + shortRow h b ∧
    shortRow h (a-b) = shortRow h a - shortRow h b := by
  constructor <;> ext <;> simp [shortRow,gainSlope,pairing,div_eq_mul_inv] <;> ring

def directP (L f z θ t : ℝ) := acrossHand z θ - atHand (scaleOf (f,0)*(L*f*t)) θ
def directW (f j θ t : ℝ) := bend f (scaleOf (f,0)*j) θ t
def directPrices (L f j z θ t : ℝ) :=
  let h := atHand f θ
  prices h (shortRow h (directP L f z θ t)) (shortRow h (directW f j θ t))

theorem prepared_rows (L f j z θ t : ℝ) :
    let h := atHand f θ
    shortRow h (directP L f z θ t) = turningTime L f z θ t ∧
    shortRow h (directW f j θ t) = bend f j θ t := by
  intro h
  obtain ⟨a,b,_⟩ := turn_rows f z (L*f*t) θ
  unfold directP directW turningTime bend h
  rw [(linear_short ..).2,a,b,(linear_short ..).1,(turn_rows f z j θ).2.1,
    (turn_rows f (f*t) j θ).1]
  exact ⟨rfl,rfl⟩

theorem equal_direct {f j z θ t : ℝ} (hf : 0 < f) (hj : j ≠ 0) (small : |f*t| < z) :
    directPrices (z/j) f j z θ t = directPrices (z/j) f j z (-θ) (-t) ∧
    0 < spin (atHand f θ) (cu (directP (z/j) f z θ t) (directW f j θ t)) ∧
    0 < spin (atHand f θ) (cv (directP (z/j) f z θ t) (directW f j θ t)) := by
  have off : (z-z/j*j)*t = 0 := by rw [div_mul_cancel₀ _ hj,sub_self,zero_mul]
  obtain ⟨a,b⟩ := prepared_rows (z/j) f j z θ t
  obtain ⟨c,d⟩ := prepared_rows (z/j) f j z (-θ) (-t)
  obtain ⟨e,q,w⟩ := moving_twins (θ := θ) hf off small
  have cuq (h p v : Dial) : spin h (cu p v) = (spin h p-spin h v)/2 := by
    simp [spin,cu]; ring
  have cvq (h p v : Dial) : spin h (cv p v) = (spin h p+spin h v)/2 := by
    simp [spin,cv]; ring
  have i := (priced_rows (atHand f θ) (directP (z/j) f z θ t) 0).2.2
  have l := (priced_rows (atHand f θ) (directW f j θ t) 0).2.2
  rw [a] at i
  rw [b] at l
  unfold directPrices
  dsimp only
  rw [a,b,c,d,cuq,cvq,← i,← l]
  rw [cuq] at q
  rw [cvq] at w
  exact ⟨e,q,w⟩

theorem extra_direct (A L j f z t : ℝ) :
    A*((z^2+(L*f*t)^2)/2+(j^2+(f*t)^2)/2)-A*((z^2+j^2)/2) =
    A*(1+L^2)*f^2*t^2/2 := by ring

end ExchangePhysics.ClockGravity
