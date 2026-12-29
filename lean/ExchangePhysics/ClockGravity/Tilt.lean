import ExchangePhysics.ClockGravity.Live

/-!
Local observers use future directions ℓ and n with ℓ·n=2. Put L=ℓr,
U=-nr, Y=(ℓh)/L, X=-(nh)/U. Then F=L U. Timelike and spatial
derivatives of h in their frame are (LY-UX)/2 and (LY+UX)/2.
This file derives BOTH first derivatives of the energy from bills
on spacelike cuts in two calibrations. The limit of the same bill
on a single light run fixes the affine loss in Balance.
-/
open Filter Topology
noncomputable section
namespace ExchangePhysics.ClockGravity

def firstShare (h t z : Dial) := (stored h + bill t + bill z + pairing t z) / 2
def secondShare (h t z : Dial) := (stored h + bill t + bill z - pairing t z) / 2
def timeRate (L U : ℝ) (Y X : Dial) : Dial := (2:ℝ)⁻¹ • (L • Y - U • X)
def spaceRate (L U : ℝ) (Y X : Dial) : Dial := (2:ℝ)⁻¹ • (L • Y + U • X)

theorem local_shares (L U : ℝ) (h Y X : Dial) :
    firstShare h (timeRate L U Y X) (spaceRate L U Y X) =
      (stored h + L^2 * bill Y) / 2 ∧
    secondShare h (timeRate L U Y X) (spaceRate L U Y X) =
      (stored h + U^2 * bill X) / 2 := by
  constructor <;> simp [firstShare, secondShare, timeRate, spaceRate, bill, pairing] <;> ring

/-- On one thin layer, thicken by e with area A. This is the
EXACT difference quotient with its binding correction retained. -/
theorem thin_cut {g r e : ℝ} (hg : g ≠ 0) (hr : r ≠ 0) (he : e ≠ 0)
    (L U A p q : ℝ) :
    (inside g r (pulse g (r*L) (r*U) (e*A*p)) (pulse g (r*U) (r*L) (e*A*q))
     - inside g r (r*L) (r*U)) / e =
     A * (U*p + L*q) - e*g/r * A^2 * p*q := by
  rw [one_book _ _ _ _ _ _ hg hr]
  field_simp
  ring

def layer (L U A : ℝ) (h X Y : Dial) :=
  let t := timeRate L U Y X
  let z := spaceRate L U Y X
  A * (U * firstShare h t z + L * secondShare h t z)

/-- aM = ℓm and bM = -nm. Require the layer reading in two
different observers. The actual proper thickness is used in each. -/
theorem two_observers (L U A aM bM : ℝ) (h X Y : Dial)
    (p : (aM+bM)/2 = layer L U A h X Y)
    (q : (2*aM+bM/2)/2 = layer (2*L) (U/2) A h X Y) :
    aM = A*L*density (L*U) h Y ∧ bM = A*U*density (L*U) h X := by
  simp only [layer, (local_shares _ _ _ _ _).1, (local_shares _ _ _ _ _).2] at p q
  unfold density
  constructor <;> linarith

/-- The area loss along a light run sees precisely the passing
part. Take a slice of thickness 2t with ℓ rescaled by 1/t.
This is the local derivative per unit affine displacement, not
an exchange of the thin-layer and finite-width limits. -/
theorem approach_light (L U A : ℝ) (h X Y : Dial) :
    Tendsto (fun t : ℝ => t * (2*t) * A *
        firstShare h (timeRate (L/t) (t*U) Y X) (spaceRate (L/t) (t*U) Y X))
      (𝓝[>] 0) (𝓝 (A * L^2 * bill Y)) := by
  have hc : Continuous (fun t : ℝ => A * L^2 * bill Y + t^2 * A * stored h) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h0 : t ≠ 0 := (show 0 < t from ht).ne'
  rw [(local_shares ..).1]
  field_simp
  ring

/-- The same pulse price p per unit affine displacement sets
the difference in the derivative of r times its slope. The empty
flight contribution to the derivative is the slope squared.
Written in a non-affine label, with B = (log Ω²)_u/alpha,
G = r_uu/alpha² and Ω² = -4 alpha beta/F. -/
theorem from_affine_read {r F a g A R D B G : ℝ} (h X : Dial)
    (hr : r ≠ 0) (ha : a ≠ 0) (hf : F ≠ 0)
    (cal : B = G + D - changeF F R (-g*A/r) h X / F)
    (charge : a^2 + r * a^2 * (G - B) = a^2 - g * (A*a^2*bill X)) :
    lossResidual F R (-g*A/r) D h X = 0 := by
  have k : G - B = -g*A/r * bill X := by
    field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linarith
  unfold lossResidual
  rw [cal] at k
  field_simp at k ⊢
  linarith

/-- An oriented patch need not know the radius of the host cut.
If equal incident amounts per area cost the same area-rate loss
per area on any two hosts, then their response coefficients agree. -/
theorem one_scale {g k a b c d A B p : ℝ} (ha : A ≠ 0) (hb : B ≠ 0)
    (hp : p ≠ 0)
    (patch : (a - pulse g a b (A*p))/A = (c - pulse k c d (B*p))/B) :
    g = k := by
  unfold pulse at patch
  field_simp at patch
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hp)
  linarith

end ExchangePhysics.ClockGravity
