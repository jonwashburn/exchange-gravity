import ExchangePhysics.ClockGravity.Generator

/-!
Can the affine focusing equation itself be removed as an input?
Try a different restriction on what a change of opening can see.
At fixed pair of actual derivative rows, vary only the stored direction
among equal-cost preparations. It is a physical hypothesis that this
does not affect the *mixed area* response. The writing response is
free to distinguish them. We do not assume any dependence on radius,
mass, pressure or either derivative when varying those other inputs.
-/

noncomputable section
namespace ExchangePhysics.ClockGravity
open Filter Topology

def quarter (x : Dial) : Dial := (-x.2,x.1)

/-- Preserve the entire local price and change the comparison
against the passing rows. This transformation needs a preparation. -/
theorem oriented_store (h z : Dial) (hh : 0 < pairing h h) (hz : z ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ stored (t • quarter z) = stored h := by
  have hzz : 0 < pairing z z := by
    by_contra! hle
    unfold pairing at hle
    exact hz (Prod.ext
      (show z.1 = 0 by nlinarith [sq_nonneg z.2])
      (show z.2 = 0 by nlinarith [sq_nonneg z.1]))
  let t := Real.sqrt (pairing h h / pairing z z)
  have ht : t^2 * pairing z z = pairing h h := by
    rw [show t^2 = _ from Real.sq_sqrt (div_pos hh hzz).le, div_mul_cancel₀ _ hzz.ne']
  refine ⟨t, Real.sqrt_pos.2 (div_pos hh hzz), ?_⟩
  have e : pairing (t • quarter z) (t • quarter z) = pairing h h := by
    rw [← ht]
    simp [pairing, quarter]
    ring
  simp only [stored, scaleOf, e]

theorem from_perpendicular {r F R N D t : ℝ} {X Y H : Dial} (ht : 0 < t)
    (b : BothBooks r F R N D (t • quarter (Y-X)) X Y H)
    (k : bill Y ≠ bill X) :
    R + N * stored (t • quarter (Y-X)) - F * D = 0 := by
  obtain ⟨e,s⟩ := balance_identity r F R N D (t • quarter (Y-X)) X Y H
  rw [b.1, sub_self] at e
  let C := radialMix r X Y H
  have hspin : spin (t • quarter (Y-X)) C = 0 := by
    change spin _ (radialMix r X Y H) = 0
    linarith [b.2]
  have q : pairing (Y-X) C = 0 := by
    apply mul_left_cancel₀ ht.ne'
    simp [spin, quarter] at hspin
    simp only [pairing, Prod.fst_sub, Prod.snd_sub, mul_zero]
    linear_combination -hspin
  have j : pairing (Y-X) (F • C - gradCost (t • quarter (Y-X))) = 0 := by
    simp [pairing, gradCost, quarter]
    simp [pairing] at q
    linear_combination F * q
  rw [show pairing (Y-X) (F • radialMix r X Y H -
      gradCost (t • quarter (Y-X))) = 0 from j, zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr k)

/-- At a nonzero stored price, unequal incoming bills suffice.
The other law that agrees on all steady bodies fails here. -/
theorem price_only_generic {r F R N : ℝ} (D : Dial → ℝ) (H : Dial → Dial)
    (X Y : Dial) (book : ∀ h, BothBooks r F R N (D h) h X Y (H h))
    (priceOnly : ∀ h h', stored h = stored h' → D h = D h')
    (h : Dial) (hh : 0 < pairing h h) (k : bill Y ≠ bill X) :
    R + N * stored h - F * D h = 0 := by
  obtain ⟨t,ht,hcost⟩ := oriented_store h (Y-X) hh
    (sub_ne_zero.mpr (fun he => k (congrArg bill he)))
  have e := from_perpendicular ht (book _) k
  rwa [priceOnly _ _ hcost,hcost] at e

theorem across_real {f : ℝ → ℝ} (hc : Continuous f)
    (hz : ∀ t : ℝ, 0 < t → f t = 0) : f 0 = 0 := by
  have a := along_zero (f := fun t => (f t,0)) (hc.prodMk continuous_const)
    (fun t ht => Prod.ext (hz t ht) rfl)
  exact congrArg Prod.fst a

/-- Unequal bills are dense, including the case of two empty rows. -/
theorem unequal_dense (X : Dial) (f : Dial → ℝ) (hc : Continuous f)
    (hz : ∀ Y, bill Y ≠ bill X → f Y = 0) : ∀ Y, f Y = 0 := by
  intro Y
  by_cases e : bill Y = bill X
  · let s : ℝ := if 0 ≤ Y.1 then 1 else -1
    have hs : 0 ≤ s * Y.1 ∧ s^2 = 1 := by
      unfold s
      split <;> constructor <;> nlinarith
    have g : Continuous (fun t : ℝ => f (Y.1+s*t,Y.2)) := hc.comp (by fun_prop)
    have d : ∀ t : ℝ, 0 < t → f (Y.1+s*t,Y.2) = 0 := by
      intro t ht
      apply hz
      rw [← e]
      have p : 0 < t^2 + 2 * (s*Y.1)*t :=
        add_pos_of_pos_of_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (by norm_num) hs.1) ht.le)
      have hq : bill (Y.1+s*t,Y.2) - bill Y = (t^2 + 2*(s*Y.1)*t)/2 := by
        simp [bill, pairing]
        linear_combination t^2/2 * hs.2
      exact sub_ne_zero.mp (hq.symm ▸ (div_pos p (by norm_num : (0:ℝ) < 2)).ne')
    simpa using across_real g d
  exact hz _ e

/-- Alternative to imposing an affine debit. Local response
depends on the stored comparison only through its price when the
two derivative rows are held fixed. Together with the two balances
this FORCES the affine debit, and the entire local law above. -/
theorem price_only_flow {r F R N : ℝ} (hf : F ≠ 0) (X : Dial)
    (D : Dial → Dial → ℝ) (H : Dial → Dial → Dial)
    (dh : ∀ Y, Continuous (fun h => D h Y)) (dy : ∀ h, Continuous (D h))
    (ch : ∀ Y, Continuous (fun h => H h Y)) (cy : ∀ h, Continuous (H h))
    (book : ∀ h Y, BothBooks r F R N (D h Y) h X Y (H h Y))
    (priceOnly : ∀ h h' Y, stored h = stored h' → D h Y = D h' Y) :
    ∀ h Y, D h Y = curvature F R N h ∧ H h Y = response r F h X Y := by
  apply through_rotation hf X D H ch cy book
  intro h Y
  rw [loss_residual]
  have w : Continuous stored := by unfold stored scaleOf pairing; fun_prop
  refine unequal_dense X (fun z => R + N * stored h - F * D h z)
    (continuous_const.sub (continuous_const.mul (dy h))) ?_ Y
  intro z k
  have a : ∀ x, 0 < pairing x x → R + N * stored x - F * D x z = 0 :=
    fun x hx => price_only_generic (fun b => D b z) (fun b => H b z) X z
      (fun b => book b z) (fun b c => priceOnly b c z) x hx k
  by_cases hh : 0 < pairing h h
  · exact a h hh
  have h0 : h = 0 := by
    unfold pairing at hh
    exact Prod.ext (show h.1 = 0 by nlinarith [sq_nonneg h.2])
      (show h.2 = 0 by nlinarith [sq_nonneg h.1])
  rw [h0]
  have cc : Continuous (fun b => R + N * stored b - F * D b z) :=
    (continuous_const.add (continuous_const.mul w)).sub (continuous_const.mul (dh z))
  exact across_real (f := fun t => R + N * stored (t,0) - F * D (t,0) z)
    (cc.comp (by fun_prop)) (fun t ht => a _ (by simpa [pairing] using mul_pos ht ht))

end ExchangePhysics.ClockGravity
