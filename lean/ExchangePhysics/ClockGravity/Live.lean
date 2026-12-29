import ExchangePhysics.ClockGravity.Balance

/-!
A running clock can have constant modulus forever. The two balance tests
alone are then singular. Test a continuous local response on neighboring
admissible data, varying the two actual written components and one incident
derivative. The argument never divides by the clock amplitude at zero.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

theorem along_zero {f : ℝ → Dial} (hc : Continuous f)
    (hz : ∀ t : ℝ, 0 < t → f t = 0) : f 0 = 0 := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : f =ᶠ[𝓝[>] 0] fun _ => 0 := eventually_mem_nhdsWithin.mono hz
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

/-- Density of the nonsingular two-test situation. -/
theorem off_rotation (X : Dial) (f : Dial → Dial → Dial)
    (ch : ∀ Y, Continuous (fun h => f h Y))
    (cy : ∀ h, Continuous (f h))
    (off : ∀ h Y, pairing h (Y-X) ≠ 0 → f h Y = 0) :
    ∀ h Y, f h Y = 0 := by
  have live : ∀ h : Dial, 0 < pairing h h → ∀ Y, f h Y = 0 := by
    intro h hh Y
    by_cases e : pairing h (Y-X) = 0
    · have g : Continuous (fun t : ℝ => f h (Y + t • h)) := (cy h).comp (by fun_prop)
      have G : ∀ t : ℝ, 0 < t → f h (Y + t • h) = 0 := by
        intro t ht
        apply off
        have a : pairing h (Y + t • h - X) = pairing h (Y-X) + t * pairing h h := by
          simp [pairing]
          ring
        rw [a, e, zero_add]
        exact (mul_pos ht hh).ne'
      simpa using along_zero g G
    exact off _ _ e
  intro h Y
  by_cases h0 : h = 0
  · subst h
    have c : Continuous (fun t : ℝ => f (t, 0) Y) := (ch Y).comp (by fun_prop)
    exact along_zero c (fun t ht => live (t,0) (by simpa [pairing] using mul_pos ht ht) Y)
  apply live
  rcases h with ⟨x,y⟩
  by_cases h1 : x = 0
  · have h2 : y ≠ 0 := by intro hy; exact h0 (Prod.ext h1 hy)
    simpa [pairing, h1] using mul_self_pos.mpr h2
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h1) (mul_self_nonneg y)

theorem continuous_response (r F : ℝ) (X : Dial) :
    (∀ Y, Continuous (fun h => response r F h X Y)) ∧
    (∀ h, Continuous (response r F h X)) := by
  constructor
  · intro Y
    have c : Continuous scaleOf := by unfold scaleOf pairing; fun_prop
    have d : ∀ x, scaleOf x ≠ 0 := fun x => (positive_scale x).1.ne'
    unfold response gradCost
    exact (continuous_const.smul ((c.inv₀ d).smul continuous_id)).sub continuous_const
  · intro h
    unfold response
    fun_prop

/-- The balances and the linear passage read in either affine family
force a single coupled rule, including all steady clocks. No regularity
of D as a function of the inputs is needed. The full first-jet domain
and the separate continuity of the mixed response are assumptions. -/
theorem through_rotation {r F R N : ℝ} (hf : F ≠ 0)
    (X : Dial) (D : Dial → Dial → ℝ) (H : Dial → Dial → Dial)
    (ch : ∀ Y, Continuous (fun h => H h Y)) (cy : ∀ h, Continuous (H h))
    (book : ∀ h Y, BothBooks r F R N (D h Y) h X Y (H h Y))
    (loss : ∀ h Y, lossResidual F R N (D h Y) h X = 0) :
    ∀ h Y, D h Y = curvature F R N h ∧ H h Y = response r F h X Y := by
  obtain ⟨c,d⟩ := continuous_response r F X
  have g := off_rotation X (fun h Y => H h Y - response r F h X Y)
    (fun Y => (ch Y).sub (c Y)) (fun h => (cy h).sub (d h))
    (fun h Y key => sub_eq_zero.mpr (joint_response hf key (book h Y) (loss h Y)).2)
  intro h Y
  refine ⟨?_,sub_eq_zero.mp (g h Y)⟩
  have a := loss h Y
  rw [loss_residual] at a
  unfold curvature
  apply (eq_div_iff hf).mpr
  nlinarith

end ExchangePhysics.ClockGravity
