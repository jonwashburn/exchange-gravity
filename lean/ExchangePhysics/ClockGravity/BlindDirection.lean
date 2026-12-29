import ExchangePhysics.ClockGravity.Realized

/-!
What a null comparison does not see. A change of scalar pressure
proportional to the metric is invisible on every light ray. Test
the same local law on two admissible second derivative arrays with
the same value and first derivatives. Only one row of their
difference is needed, along a spatial direction of zero first change.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity

abbrev SpaceRows := Fin 3 → ℝ
abbrev Directions := ℝ × SpaceRows
abbrev FirstRows := Directions →ₗ[ℝ] Dial

def spatialSq (v : SpaceRows) : ℝ := ∑ i, v i ^ 2

/-- A symmetric contraction evaluated on (t,x) has the form
a t²+2t b(x)+d(x) with b linear, d quadratic. Use just the two
null tests at every x and b(0)=0 for this conclusion. -/
theorem null_remainder (a : ℝ) (b d : SpaceRows → ℝ) (z : b 0 = 0)
    (ray : ∀ t x, t^2 = spatialSq x → a*t^2 + 2*t*b x + d x = 0) (t : ℝ) (x : SpaceRows) :
    a*t^2 + 2*t*b x + d x = a*(t^2-spatialSq x) := by
  have e : 0 ≤ spatialSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s := Real.sq_sqrt e
  have p := ray _ x s
  have n := ray (-Real.sqrt (spatialSq x)) x (by rwa [neg_sq])
  rw [neg_sq,s] at n
  rw [s] at p
  have r : Real.sqrt (spatialSq x)*b x = 0 := by linarith
  have hb : b x = 0 := by
    rcases mul_eq_zero.mp r with h|h
    · have vv : spatialSq x = 0 := by rw [← s,h]; norm_num
      have q : x = 0 := by
        funext i
        have u : x i ^ 2 ≤ spatialSq x :=
          Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
        rw [vv] at u
        change x i = 0
        nlinarith
      rwa [q]
    exact h
  rw [hb] at p ⊢
  linarith

/-- A nonzero direction with zero writing derivative always exists
in the spatial slice. The clock needs two components and space has
three. No direction of nonzero flux has been assumed. -/
theorem silent_spatial (L : FirstRows) : ∃ v : SpaceRows, v ≠ 0 ∧ L (0,v) = 0 := by
  let M : SpaceRows →ₗ[ℝ] Dial := L.comp (LinearMap.inr ℝ ℝ SpaceRows)
  by_contra! q
  have h : Function.Injective M := by
    intro x y e
    by_contra r
    exact q (x-y) (sub_ne_zero.mpr r) (show M (x-y) = 0 by rw [map_sub,e,sub_self])
  have b := LinearMap.finrank_le_finrank_of_injective h
  simp [SpaceRows,Dial,Module.finrank_prod] at b

/-- A spatial functional that reads one unit on v. -/
theorem extract_spatial {v : SpaceRows} (hv : v ≠ 0) :
    ∃ l : Directions →ₗ[ℝ] ℝ, l (0,v) = 1 ∧ l (1,0) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! e
    exact hv (funext e)
  let l : Directions →ₗ[ℝ] ℝ := {
    toFun := fun x => x.2 i / v i
    map_add' := by intros; simp [add_div]
    map_smul' := by intros; simp [mul_div_assoc] }
  exact ⟨l,div_self hi,by simp [l]⟩

/-- A symmetric change in the freely prescribed Cauchy rows. The
normal acceleration a is completely arbitrary and drops out. -/
def slopeTest (l : Directions →ₗ[ℝ] ℝ) (L : FirstRows) (a : Dial) (x y : Directions) :=
  (l x) • L y + (l y) • L x + (x.1*y.1) • a

theorem test_row (L : FirstRows) :
    ∃ v : SpaceRows, ∃ l : Directions →ₗ[ℝ] ℝ,
      v ≠ 0 ∧ L (0,v) = 0 ∧ l (1,0) = 0 ∧
      ∀ a : Dial, (∀ x y, slopeTest l L a x y = slopeTest l L a y x) ∧
        slopeTest l L a (1,0) (1,0) = a ∧ slopeTest l L a (0,v) = L := by
  obtain ⟨v,hv,h⟩ := silent_spatial L
  obtain ⟨l,s,t⟩ := extract_spatial hv
  refine ⟨v,l,hv,h,t,?_⟩
  intro a
  refine ⟨?_,by simp [slopeTest,t],?_⟩
  · intro x y
    rw [slopeTest,slopeTest,add_comm ((l x) • L y),mul_comm x.1]
  · funext y
    simp [slopeTest,h,s]

/-- The two observed divergences in direction v consist of the
field acceleration paired with L v, the common change of the
scalar remainder, and in the second preparation its differential
against the additional row. At first derivative t L that last
term is d/dt of the same remainder f(t). -/
def NeighborPair (L : FirstRows) (v : SpaceRows) (t slope : ℝ) :=
  ∃ A B : Dial, ∃ d : ℝ,
    pairing A (t • L (0,v)) + d = 0 ∧ pairing B (t • L (0,v)) + d + slope = 0

theorem trace_from_neighbors (L : FirstRows) (f : ℝ → ℝ) (V : ℝ)
    (static : f 0 = V)
    (pairs : ∀ (v : SpaceRows) (l : Directions →ₗ[ℝ] ℝ),
      v ≠ 0 → L (0,v) = 0 → l (1,0) = 0 →
      (∀ a : Dial, slopeTest l L a (0,v) = L) →
      ∀ t : ℝ, ∃ slope, HasDerivAt f slope t ∧ NeighborPair L v t slope) :
    f 1 = V := by
  obtain ⟨v,l,n,k,s,q⟩ := test_row L
  have d : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    obtain ⟨w,p,A,B,z,e,g⟩ := pairs v l n k s (fun a => (q a).2.2) t
    simp [k,pairing] at e g
    rwa [show w = 0 by linarith] at p
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
    (f' := fun _ => 0) (a := 0) (b := 1) (fun t _ => d t) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, static] at i
  linarith

/-- Two independent projections suffice, including the degenerate
rows by continuity. This is the local equation after the scalar
remainder has been determined. -/
theorem force_from_rows (f : Dial → Dial → Dial)
    (a : ∀ y, Continuous (fun x => f x y)) (b : ∀ x, Continuous (f x))
    (e : ∀ x y, pairing (f x y) x = 0 ∧ pairing (f x y) y = 0) :
    ∀ x y, f x y = 0 := by
  have h := off_rotation 0 (fun x y => f x (quarter y))
    (fun y => a (quarter y)) (fun x => (b x).comp (show Continuous quarter by unfold quarter; fun_prop))
    (by
      intro x y t
      rw [sub_zero] at t
      apply two_tests (h := y) (w := x)
      · simpa [pairing,mul_comm,add_comm] using t
      · have p := (e x (quarter y)).1
        simpa [pairing,mul_comm] using p
      · have p := (e x (quarter y)).2
        simp only [quarter,pairing,spin] at p ⊢
        linarith)
  intro x y
  have p : quarter (-(quarter y)) = y := by ext <;> simp [quarter]
  simpa only [p] using h x (-(quarter y))

end ExchangePhysics.ClockGravity
