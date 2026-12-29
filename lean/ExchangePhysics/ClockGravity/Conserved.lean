import ExchangePhysics.ClockGravity.ShellWork

/-!
Gravity and writing from common impulse accounting. This version
does not assume either the charged affine equation, insensitivity
to the stored direction, or a conserved internal turn. It tests a
continuous law on all proper time and spatial derivative pairs.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

/-- alpha beta H = h_uv. The two identities are purely
kinematic. In a proper frame they express the commutator
and the trace of the Hessian in the radial two-plane. -/
def InFrame (u A B : ℝ) (t z H : Dial) (v : FrameRows) :=
  v.z₀ = v.t₁ + A • t - B • z ∧
  v.t₀ = v.z₁ + A • z - B • t - u^2 • H

/-- u=√F, p=t/u, w=z/u. u T and u Z are the proper derivatives.
Pr, Wr are Zp, Zw. K=F_r, J=T F. T w = Z p + D p and
T p = Z w + D w − H by direct differentiation of the two rows. -/
theorem to_proper_frame {u : ℝ} (hu : 0 < u) (R N D e j : ℝ) (p w Pr Wr H : Dial) :
    let K := R+N*e
    let J := N*j
    let a : FrameRows := {
      t₀ := u^2 • (Wr + D • w - H) + (J/2) • p
      t₁ := u^2 • Pr + (K/2) • p
      z₀ := u^2 • (Pr + D • p) + (J/2) • w
      z₁ := u^2 • Wr + (K/2) • w }
    InFrame u (normalBoost u R N D e) (lengthBoost u N j) (u • p) (u • w) H a := by
  constructor <;> ext <;> simp [normalBoost,lengthBoost] <;> field_simp <;> ring

def workChange (u r : ℝ) (h z H : Dial) :=
  gradCost h - u^2 • H - (2*(u/r)) • z

theorem same_change {u A B : ℝ} {t z H : Dial} {v : FrameRows}
    (k : InFrame u A B t z H v) (r : ℝ) (h : Dial) :
    properChange A B (u/r) h t z v = workChange u r h z H := by
  unfold properChange workChange
  rw [k.2]
  module

/-- Formulate the actual two face tests, enclosing mass balance,
and ordinary kinematics at the same point. No conclusion on the
mixed steps is included in the specification. -/
def ShellTest (u r R N D : ℝ) (h t z H : Dial) : Prop :=
  let A := normalBoost u R N D (localPrice h t z)
  let B := lengthBoost u N (pairing t z)
  let C := u/r
  ∃ v : FrameRows, ∃ q P y p b : ℝ,
    PricedFaces h t z q P y p b ∧ InFrame u A B t z H v ∧
    timeEnergy h t z v - spaceCurrent t z v - 2*C*pairing t z = u*D*pairing t z ∧
    onShell A B C P p h t z v = 0

theorem shell_consequences {u r R N D : ℝ} (hu : 0 < u) {h t z H : Dial}
    (test : ShellTest u r R N D h t z H) :
    pairing t z * (R+N*stored h-u^2*D) = 0 ∧
    pairing t (workChange u r h z H) = 0 ∧ pairing z (workChange u r h z H) = 0 := by
  obtain ⟨v,q,P,y,p,b,faces,rows,cost,work⟩ := test
  obtain ⟨_,rfl,_,rfl,_⟩ := (faces_fixed ..).mp faces
  let A := normalBoost u R N D (localPrice h t z)
  let B := lengthBoost u N (pairing t z)
  change balanceFaces A B (u/r) h t z v = 0 at work
  have e : u*(balanceFaces A B (u/r) h t z v).1 = _ := local_work hu R N D _ _ _ _ _ cost
  rw [work] at e
  rw [face_reduction _ _ _ _ _ _ _ rows.1,same_change rows] at work
  have w : _ = ((0:ℝ), (0:ℝ)) := work
  simp only [Prod.mk.injEq,neg_eq_zero] at w
  exact ⟨by simp [← e],w⟩

/-- A single material state leaves gaps at zero flux or linearly
dependent rows. Hold its store and geometry fixed, testing neighbors
only in the two actual proper derivative rows. -/
theorem conserved_exchange {u : ℝ} (hu : 0 < u) (r R N : ℝ) (h : Dial)
    (D : Dial → Dial → ℝ) (H : Dial → Dial → Dial)
    (d₁ : ∀ z, Continuous (fun t => D t z)) (d₂ : ∀ t, Continuous (D t))
    (c₁ : ∀ z, Continuous (fun t => H t z)) (c₂ : ∀ t, Continuous (H t))
    (test : ∀ t z, ShellTest u r R N (D t z) h t z (H t z)) :
    ∀ t z, D t z = curvature (u^2) R N h ∧ workChange u r h z (H t z) = 0 := by
  have chk := fun t z => shell_consequences hu (test t z)
  have e := off_rotation 0
    (fun t z => (R+N*stored h-u^2*D t z,0))
    (fun z => (continuous_const.sub (continuous_const.mul (d₁ z))).prodMk continuous_const)
    (fun t => (continuous_const.sub (continuous_const.mul (d₂ t))).prodMk continuous_const)
    (by
      intro t z key
      rw [sub_zero] at key
      exact Prod.ext ((mul_eq_zero.mp (chk t z).1).resolve_left key) rfl)
  have w := off_rotation 0 (fun t y => workChange u r h (quarter y) (H t (quarter y)))
    (by
      intro y
      have a := c₁ (quarter y)
      unfold workChange
      exact (continuous_const.sub (continuous_const.smul a)).sub continuous_const)
    (by
      intro t
      have a : Continuous quarter := by unfold quarter; fun_prop
      unfold workChange
      exact (continuous_const.sub (continuous_const.smul ((c₂ t).comp a))).sub
        (continuous_const.smul a))
    (by
      intro t y key
      rw [sub_zero] at key
      apply two_tests (h := y) (w := t)
      · simpa [pairing, mul_comm, add_comm] using key
      · exact (chk t (quarter y)).2.1
      · have k := (chk t (quarter y)).2.2
        simp only [quarter, pairing, spin] at k ⊢
        linarith)
  intro t z
  constructor
  · unfold curvature
    apply (eq_div_iff (by positivity : u^2 ≠ 0)).mpr
    have f : R+N*stored h-u^2*D t z = 0 := congrArg Prod.fst (e t z)
    linarith
  · have a : quarter (-(quarter z)) = z := by ext <;> simp [quarter]
    simpa only [a] using w t (-(quarter z))

/-- The two balances force precisely the old rule on the original
directional data. In particular the turn balance and the affine
opening equation follow even on a steady rotating profile. -/
theorem recover_both {u r R N D : ℝ} (hu : 0 < u) {h X Y H : Dial}
    (energy : D = curvature (u^2) R N h)
    (flow : workChange u r h (spaceRate u u Y X) H = 0) :
    H = response r (u^2) h X Y ∧
    BothBooks r (u^2) R N D h X Y H ∧ lossResidual (u^2) R N D h X = 0 := by
  have un : u^2 ≠ 0 := by positivity
  have j : (u^2) • (H-response r (u^2) h X Y) = -workChange u r h (spaceRate u u Y X) H := by
    rw [smul_sub,response,smul_sub,smul_inv_smul₀ un]
    ext <;> simp [spaceRate,workChange,div_eq_mul_inv] <;> ring
  rw [flow,neg_zero] at j
  have k := sub_eq_zero.mp ((smul_eq_zero.mp j).resolve_left un)
  rw [k,energy]
  exact ⟨rfl,response_live un _ _ _ _ _ _⟩

end ExchangePhysics.ClockGravity
