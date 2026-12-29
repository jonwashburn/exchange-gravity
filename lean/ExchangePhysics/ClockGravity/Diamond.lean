import ExchangePhysics.ClockGravity.Neighborhood

/-!
Characteristic form. l is the log of the two-way normalization.
O=exp l. k=4πg. Put T=O/4+αβ. The three equations use no
exterior integral and have no denominator that vanishes at a
stopped opening. Their physical selection was inside F>0.
-/
noncomputable section
namespace ExchangePhysics.ClockGravity

def share (O α β : ℝ) := O/4+α*β
def openRun (O α β : ℝ) := -4*α*β/O
def mLength (r O α β : ℝ) := r*(1-openRun O α β)
def areaStep (r O k α β : ℝ) (h : Dial) :=
  -share O α β/r + k*O*r*stored h/4
def writeStep (r O α β : ℝ) (h a b : Dial) :=
  (-O/4) • gradCost h - r⁻¹ • (α • b + β • a)
def tailPrice (r O k α β : ℝ) (h : Dial) :=
  O/(4*scaleOf h) - areaStep r O k α β h/r
def clockStep (r O k α β : ℝ) (a b : Dial) :=
  2*share O α β/r^2 - k * pairing a b
def sideError (r k α αu lu : ℝ) (a : Dial) := αu - lu*α + k*r*bill a

/-- Algebraic conversion from the selected positive-opening rule.
a and b are actual h_u,h_v. mLength = g m. -/
theorem from_live {r O α β : ℝ} (hr : 0 < r) (ho : 0 < O)
    (ha : α ≠ 0) (hb : β ≠ 0) (k : ℝ) (h a b : Dial) :
    α*β*curvature (openRun O α β) (mLength r O α β/r^2) (-k*r) h =
      areaStep r O k α β h ∧
    (α*β) • response r (openRun O α β) h (α⁻¹ • a) (β⁻¹ • b) =
      writeStep r O α β h a b := by
  constructor
  · unfold curvature openRun mLength areaStep share openRun
    field_simp
    ring
  · unfold response openRun writeStep
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> field_simp <;> ring

/-- The whole source of (r h)_uv is a real scalar multiplying
that same writing, even while the signs of the two inputs change. -/
theorem tail_wave {r : ℝ} (hr : r ≠ 0) (O k α β : ℝ) (h a b : Dial) :
    areaStep r O k α β h • h + α • b + β • a + r • writeStep r O α β h a b =
      (-tailPrice r O k α β h) • (r • h) := by
  have hs := (positive_scale h).1
  unfold writeStep tailPrice gradCost
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> field_simp <;> ring

/-- Derivative of r_uv along u by the chain rule. -/
def areaAlong (r O k α β αu lu : ℝ) (h a : Dial) :=
  -(O*lu/4+αu*β+α*areaStep r O k α β h)/r +
  share O α β*α/r^2 +
  k*(O*lu*r*stored h + O*α*stored h + O*r*pairing (gradCost h) a)/4

/-- Actual v derivative of r times the u constraint. L is the
as yet unknown l_uv. The other side follows by exchanging labels. -/
def sideAlong (r O k α β αu lu L : ℝ) (h a b : Dial) :=
  β * sideError r k α αu lu a +
  r * (areaAlong r O k α β αu lu h a - L*α - lu*areaStep r O k α β h +
    k*β*bill a + k*r*pairing a (writeStep r O α β h a b))

theorem mixed_clock {r : ℝ} (hr : r ≠ 0) (O k α β αu lu L : ℝ) (h a b : Dial) :
    sideAlong r O k α β αu lu L h a b = r*α*(clockStep r O k α β a b - L) := by
  unfold sideAlong areaAlong sideError areaStep clockStep share writeStep bill
  simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

/-- Keeping the side equation true forces the clock law. Setting
that law transports the constraints, even at a stopped opening. -/
theorem transport_rule {r α : ℝ} (hr : r ≠ 0) (ha : α ≠ 0)
    (O k β αu lu L : ℝ) (h a b : Dial) :
    sideAlong r O k α β αu lu L h a b = 0 ↔ L = clockStep r O k α β a b := by
  rw [mixed_clock hr]
  simp [hr,ha,sub_eq_zero]
  exact eq_comm

/-- The energy is determined from the same solution. The expression
on the left is the derivative of r(1+4αβ/O), with no division
by α. No additional evolution of an outside potential is supplied. -/
theorem length_change {r O : ℝ} (hr : r ≠ 0) (ho : O ≠ 0) (k α β αu lu : ℝ)
    (h a : Dial) (side : sideError r k α αu lu a = 0) :
    α*(1+4*α*β/O) + 4*r*(αu*β+α*areaStep r O k α β h-α*β*lu)/O =
      k*r^2 * (α*stored h-4*β/O*bill a) := by
  unfold sideError at side
  unfold areaStep share
  linear_combination (norm := (field_simp; ring)) (4*r*β/O)*side

/-- Common reparametrizations of each light label cancel in this
four-corner relative rate comparison. -/
def timeLoop (a b c d : ℝ) := d-b-c+a

theorem loop_invariant (a b c d X Y V W : ℝ) :
    timeLoop (a+X+V) (b+Y+V) (c+X+W) (d+Y+W) = timeLoop a b c d := by
  unfold timeLoop
  ring

end ExchangePhysics.ClockGravity
