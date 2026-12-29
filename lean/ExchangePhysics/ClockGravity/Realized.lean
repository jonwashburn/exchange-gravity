import ExchangePhysics.ClockGravity.Conserved

/-!
Sufficiency as well as necessity. Arbitrary radial second data
are allowed at each regular point. A local representative is
different from a solution on an open space-time region.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

/-- Once the two mixed steps are set there is no second local
choice of pressure, price or extra force to be made. The two
remaining rows are free. -/
theorem solution_shell {u : ℝ} (hu : 0 < u) (r R N : ℝ) (h t z H a b : Dial)
    (flow : workChange u r h z H = 0) :
    let D := curvature (u^2) R N h
    let A := normalBoost u R N D (localPrice h t z)
    let B := lengthBoost u N (pairing t z)
    ∃ v : FrameRows, v.t₁ = a ∧ v.z₁ = b ∧ InFrame u A B t z H v ∧
      timeEnergy h t z v - spaceCurrent t z v - 2*(u/r)*pairing t z =
        u*D*pairing t z ∧ balanceFaces A B (u/r) h t z v = 0 := by
  intro D A B
  let v : FrameRows := ⟨b+A • z-B • t-u^2 • H, a, a+A • t-B • z,b⟩
  have hfr : InFrame u A B t z H v := ⟨rfl,rfl⟩
  have e : balanceFaces A B (u/r) h t z v = 0 := by
    rw [face_reduction _ _ _ _ _ _ _ hfr.1,same_change hfr,flow]
    ext <;> simp [pairing]
  refine ⟨v,rfl,rfl,hfr,?_,e⟩
  have obs := shell_obstruction hu R N D (localPrice h t z) (pairing t z) (normalPrice h t z)
  have dv : R+N*(localPrice h t z-normalPrice h t z)/2-u^2*D = 0 := by
    unfold D curvature localPrice planePrice normalPrice
    field_simp
    ring
  rw [dv,mul_zero] at obs
  have s : u*D*pairing t z+B*(localPrice h t z+normalPrice h t z)-2*A*pairing t z = 0 :=
    (mul_eq_zero.mp obs).resolve_left hu.ne'
  have w : (balanceFaces A B (u/r) h t z v).1 = 0 := congrArg Prod.fst e
  simp only [balanceFaces,onShell,timeFaces,radialFaces,Prod.fst_add] at w
  linear_combination w-s

theorem realizes_test {u : ℝ} (hu : 0 < u) (r R N : ℝ) (h X Y : Dial) :
    ShellTest u r R N (curvature (u^2) R N h) h (timeRate u u Y X) (spaceRate u u Y X)
      (response r (u^2) h X Y) := by
  let t := timeRate u u Y X
  let z := spaceRate u u Y X
  have flow : workChange u r h z (response r (u^2) h X Y) = 0 := by
    rw [workChange,response,smul_sub,smul_inv_smul₀ (by positivity : u^2 ≠ 0)]
    ext <;> simp [z,spaceRate,div_eq_mul_inv] <;> ring
  obtain ⟨v,_,_,k,outer,w⟩ := solution_shell hu r R N h t z _ 0 0 flow
  exact ⟨v,-pairing t z,normalPrice h t z,0,angularPrice h t z,0,
    (faces_fixed ..).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,k,outer,w⟩

/-- The mass on the two fronts, mixed change of opening, mixed
writing, both balances and the additional affine debit all follow
together. No turn equation or extra null equation is an input. -/
theorem same_resource {u : ℝ} (hu : 0 < u) (r A R N : ℝ) (h : Dial)
    (D : Dial → Dial → ℝ) (H : Dial → Dial → Dial)
    (d₁ : ∀ z, Continuous (fun t => D t z)) (d₂ : ∀ t, Continuous (D t))
    (c₁ : ∀ z, Continuous (fun t => H t z)) (c₂ : ∀ t, Continuous (H t))
    (test : ∀ t z, ShellTest u r R N (D t z) h t z (H t z))
    (aM bM : ℝ) (X Y : Dial) (cut : PaidLayer u u A aM bM h X Y) :
    let t := timeRate u u Y X
    let z := spaceRate u u Y X
    aM = A*u*density (u^2) h Y ∧ bM = A*u*density (u^2) h X ∧
      D t z = curvature (u^2) R N h ∧ H t z = response r (u^2) h X Y ∧
      BothBooks r (u^2) R N (D t z) h X Y (H t z) ∧
      lossResidual (u^2) R N (D t z) h X = 0 := by
  intro t z
  obtain ⟨f,w⟩ := conserved_exchange hu r R N h D H d₁ d₂ c₁ c₂ test t z
  have a := two_observers u u A aM bM h X Y cut.1 cut.2
  rw [← pow_two] at a
  exact ⟨a.1,a.2,f,recover_both hu f w⟩

/-- Even granting the rival a different writing response cannot
repair its imbalance when the stored amplitude changes during flow. -/
theorem rival_rejected {u k : ℝ} (hu : 0 < u) (hk : k ≠ 0) (r R N : ℝ)
    (h X Y H : Dial) (moving : bias h X Y ≠ 0)
    (flow : pairing (timeRate u u Y X) (spaceRate u u Y X) ≠ 0) :
    ¬ ShellTest u r R N (otherD (u^2) R N k h X Y) h
      (timeRate u u Y X) (spaceRate u u Y X) H := by
  intro test
  have j := (mul_eq_zero.mp (shell_consequences hu test).1).resolve_left flow
  have z := (same_books (show u^2 ≠ 0 by positivity) r R N k h X Y).2
  rw [loss_residual,j] at z
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity : u^2 ≠ 0)) hk)
    (pow_ne_zero 2 moving)) z.symm

end ExchangePhysics.ClockGravity
