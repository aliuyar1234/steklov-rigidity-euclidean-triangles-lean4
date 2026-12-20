module

public import TriangleTrace.Line

/-! Average the boundary integral in one real chart. The phase jump is
computed before solving the resulting complex linear equations. -/

@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set Filter
open scoped ComplexConjugate

namespace TriangleTrace

def halfI : ℂ := ((π / 2 : ℝ) : ℂ) * Complex.I

/-- The upper boundary value of arg(x−y), in units of π/2. -/
def jump (p : ℝ × ℝ) : ℝ := if p.1 < p.2 then 2 else 0

def bracket (w : ℝ → ℝ) (d : ℝ) (p : ℝ × ℝ) : ℂ :=
  lineKernel w p + halfI * (↑(jump p + d) : ℂ)

/-- The upper boundary integral for a single `y`, split at 0 and 1.
The measures include `|F'|`; the unit factors restore the phases of `F'`. -/
def BoundaryZero (a b : ℝ) (w : ℝ → ℝ) (μ : Measure ℝ) : Prop := ∀ᵐ y ∂μ,
  ray a * (∫ x, bracket w (a - 1) (x,y) ∂onB μ) + (∫ x, bracket w 0 (x,y) ∂onC μ) +
    conj (ray b) * (∫ x, bracket w (1 - b) (x,y) ∂onA μ) = 0

variable {a b c r s t : ℝ} {μ ν : Measure ℝ} {w : ℝ → ℝ}

private def JumpMean (μ ν : Measure ℝ) (r : ℝ) :=
  (∫ p, jump p ∂μ.prod ν) = μ.real univ * ν.real univ * r

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma jump_int (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable jump (μ.prod ν) :=
  (integrable_const (2 : ℝ)).indicator (measurableSet_lt measurable_fst measurable_snd)

private lemma jump_between {X Y : Set ℝ} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, jump (x,y) = r) : JumpMean (μ.restrict X) (μ.restrict Y) r := by
  have he : jump =ᵐ[(μ.restrict X).prod (μ.restrict Y)] fun _ => r := by
    filter_upwards [quasiMeasurePreserving_fst.ae (ae_restrict_mem hX),
      quasiMeasurePreserving_snd.ae (ae_restrict_mem hY)] with p hx hy using hr p.1 hx p.2 hy
  rw [JumpMean, integral_congr_ae he, integral_const, prod_mass, smul_eq_mul]

private lemma jump_self (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    JumpMean μ μ 1 := by
  have he : (fun p => jump p + jump p.swap) =ᵐ[μ.prod μ] fun _ => 2 := by
    filter_upwards [off_diagonal] with p hp
    rcases lt_or_gt_of_ne hp with hl | hl <;> simp [jump, hl, hl.not_gt]
  have hi := integral_congr_ae he
  rw [integral_add (g := fun p : ℝ × ℝ => jump p.swap) (jump_int μ μ) (jump_int μ μ).swap,
    integral_prod_swap jump, integral_const, prod_mass, smul_eq_mul] at hi
  unfold JumpMean
  linarith

lemma bracket_int (d : ℝ) (hk : Integrable (lineKernel w) (μ.prod ν)) :
    Integrable (bracket w d) (μ.prod ν) :=
  hk.ofReal.add (((jump_int μ ν).add (integrable_const d)).ofReal.const_mul halfI)

private lemma bracket_mean (d : ℝ) (hk : Integrable (lineKernel w) (μ.prod ν))
    (hμ : 0 < μ.real univ) (hν : 0 < ν.real univ) (hr : JumpMean μ ν r) :
    (∫ y, ∫ x, bracket w d (x,y) ∂μ ∂ν) =
      (μ.real univ : ℂ) * ν.real univ * (sideMean w μ ν + halfI * (r + (d : ℂ))) := by
  rw [← integral_prod_symm _ (bracket_int d hk)]
  unfold bracket
  have hi : Integrable (fun p => (lineKernel w p : ℂ)) (μ.prod ν) := hk.ofReal
  have hj : Integrable (fun p => halfI * (↑(jump p + d) : ℂ)) (μ.prod ν) :=
    ((jump_int μ ν).add (integrable_const d)).ofReal.const_mul halfI
  rw [integral_add hi hj, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_add (jump_int μ ν) (integrable_const d), integral_const, prod_mass, smul_eq_mul,
    show (∫ p, jump p ∂μ.prod ν) = _ from hr,
    show (∫ p, lineKernel w p ∂μ.prod ν) = _ from (mean_mul w hμ hν).symm]
  push_cast
  ring

private def column (a b c u v z r s t : ℝ) : ℂ :=
  edge a b * (u + halfI * ((r : ℂ) + (a - 1))) +
    (sin (π * c) : ℂ) * (v + halfI * s) + conj (edge b a) * (z + halfI * (t + (1 - b)))

private lemma average (h : Angles a b c) (m : Masses a b c μ) (hz : BoundaryZero a b w μ)
    (hk : Integrable (lineKernel w) (μ.prod μ)) (hν : 0 < ν.real univ) (hle : ν ≤ μ)
    (hr : JumpMean (onB μ) ν r) (hs : JumpMean (onC μ) ν s) (ht : JumpMean (onA μ) ν t) :
    column a b c (sideMean w (onB μ) ν) (sideMean w (onC μ) ν) (sideMean w (onA μ) ν) r s t = 0 := by
  obtain ⟨ha, hb, hc⟩ := m.pos h
  have hA : Integrable (lineKernel w) ((onA μ).prod ν) := hk.mono_measure (prod_mono restrict_le_self hle)
  have hB : Integrable (lineKernel w) ((onB μ).prod ν) := hk.mono_measure (prod_mono restrict_le_self hle)
  have hC : Integrable (lineKernel w) ((onC μ).prod ν) := hk.mono_measure (prod_mono restrict_le_self hle)
  have e := integral_congr_ae (μ := ν) (ae_mono hle hz)
  have iB := (bracket_int (a - 1) hB).integral_prod_right.const_mul (ray a)
  have iC := (bracket_int 0 hC).integral_prod_right
  have iA := (bracket_int (1 - b) hA).integral_prod_right.const_mul (conj (ray b))
  rw [integral_add (iB.fun_add iC) iA, integral_add iB iC, integral_const_mul, integral_const_mul,
    integral_zero, bracket_mean _ hB hb hν hr, bracket_mean _ hC hc hν hs,
    bracket_mean _ hA ha hν ht, m.ma, m.mb, m.mc, side, side, side,
    show sineSum b a c = sineSum a b c by unfold sineSum; ring,
    show sineSum c a b = sineSum a b c by unfold sineSum; ring] at e
  apply mul_left_cancel₀ (div_ne_zero (Complex.ofReal_ne_zero.mpr hν.ne')
    (Complex.ofReal_ne_zero.mpr h.sum_pos.ne'))
  simp only [column, edge, map_mul, Complex.conj_ofReal, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero] at e ⊢
  linear_combination e

private lemma ray_norm (a : ℝ) : ray a * conj (ray a) = 1 := by
  apply Complex.ext <;> simp [ray, -Complex.ofReal_sin, -Complex.ofReal_cos]
  · linear_combination sin_sq_add_cos_sq (π * a)
  · ring

private lemma ray_prod (h : Angles a b c) : ray a * ray b = conj (ray c) := by
  apply Complex.ext <;>
    simp [ray, sin_last h, cos_last h, -Complex.ofReal_sin, -Complex.ofReal_cos]
  ring

/- Rotate the directed edges to put the side containing y in the middle.
The change of all three phases by the same constant vanishes by closure. -/
private lemma on_right (h : Angles a b c) {aa ab ca : ℝ}
    (he : column a b c ab ca aa 2 2 1 = 0) : balance b c a aa ca ab = 0 := by
  have e := congrArg (ray b * ·) he
  have h₁ : ray b * edge a b = conj (edge c b) := by
    rw [edge, edge, mul_left_comm, ray_prod h.swap, map_mul, Complex.conj_ofReal]
  have h₂ : ray b * (sin (π * c) : ℂ) = edge b c := mul_comm ..
  have h₃ : ray b * conj (edge b a) = sin (π * a) := by
    rw [edge, map_mul, Complex.conj_ofReal, mul_left_comm, ray_norm, mul_one]
  have hs : (a : ℂ) + b + c = 1 := by exact_mod_cast h.sum
  rw [column, mul_add, mul_add, ← mul_assoc, ← mul_assoc (ray b) (sin (π * c) : ℂ),
    ← mul_assoc (ray b) (conj (edge b a)), h₁, h₂, h₃, mul_zero] at e
  simp only [Complex.ofReal_ofNat, Complex.ofReal_one] at e
  unfold balance
  unfold halfI at e
  let p := ((π / 2 : ℝ) : ℂ) * Complex.I
  linear_combination e - p * (1 - (b : ℂ)) * closure h.swap.flip - p * conj (edge c b) * hs

private lemma on_left (h : Angles a b c) {bb ab bc : ℝ}
    (he : column a b c bb bc ab 1 0 0 = 0) : balance c a b bb ab bc = 0 := by
  have e := congrArg (conj (ray a) * ·) he
  have h₁ : conj (ray a) * edge a b = sin (π * b) := by
    rw [edge, mul_left_comm, mul_comm (conj (ray a)), ray_norm, mul_one]
  have h₂ : conj (ray a) * (sin (π * c) : ℂ) = conj (edge a c) := by
    rw [edge, map_mul, Complex.conj_ofReal, mul_comm]
  have h₃ : conj (ray a) * conj (edge b a) = edge c a := by
    rw [edge, edge, map_mul, Complex.conj_ofReal, mul_left_comm, ← map_mul, ray_prod h,
      starRingEnd_self_apply]
  have hs : (a : ℂ) + b + c = 1 := by exact_mod_cast h.sum
  rw [column, mul_add, mul_add, ← mul_assoc, ← mul_assoc (conj (ray a)) (sin (π * c) : ℂ),
    ← mul_assoc (conj (ray a)) (conj (edge b a)), h₁, h₂, h₃, mul_zero] at e
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at e
  unfold balance
  unfold halfI at e
  let p := ((π / 2 : ℝ) : ℂ) * Complex.I
  linear_combination e + p * (1 - (a : ℂ)) * closure h.flip.swap + p * edge c a * hs

variable [NullSingletonClass μ]

/-- A single unaveraged boundary identity suffices for all three columns. -/
theorem contour_evaluation (h : Angles a b c) (m : Masses a b c μ) (hz : BoundaryZero a b w μ)
    (hk : Integrable (lineKernel w) (μ.prod μ))
    (hcc : sideMean w (onC μ) (onC μ) = base a b c + π * (c - 1 / 2) * ct c) :
    log (2 * π) + (∫ p, lineKernel w p ∂μ.prod μ) = log (2 * π ^ 2) + psi 1 / 2 + score a b c := by
  obtain ⟨ha, hb, hc⟩ := m.pos h
  rw [partition_energy h m hk]
  apply moment_evaluation h hcc
  · apply on_right h
    rw [mean_symm w (onA μ) (onB μ)]
    refine average h m hz hk ha restrict_le_self ?_ ?_ (jump_self _)
    · exact jump_between measurableSet_Iio measurableSet_Ioi fun x hx y hy =>
        ite_eq_left ((mem_Iio.mp hx).trans (zero_lt_one.trans hy))
    · exact jump_between measurableSet_Ioo measurableSet_Ioi fun x hx y hy => ite_eq_left (hx.2.trans hy)
  · apply on_left h
    rw [mean_symm w (onB μ) (onC μ)]
    refine average h m hz hk hb restrict_le_self (jump_self _) ?_ ?_
    · exact jump_between measurableSet_Ioo measurableSet_Iio fun x hx y hy =>
        ite_eq_right (lt_trans hy hx.1).not_gt
    · exact jump_between measurableSet_Ioi measurableSet_Iio fun x hx y hy =>
        ite_eq_right (lt_trans hy (zero_lt_one.trans hx)).not_gt
  · have e := average h m hz hk hc restrict_le_self
      (jump_between (r := 2) measurableSet_Iio measurableSet_Ioo fun x hx y hy =>
        ite_eq_left (lt_trans hx hy.1)) (jump_self _)
      (jump_between (r := 0) measurableSet_Ioi measurableSet_Ioo fun x hx y hy =>
        ite_eq_right (hy.2.trans hx).not_gt)
    rw [mean_symm w (onA μ) (onC μ)] at e
    simp only [column, halfI, Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_one] at e
    unfold balance
    linear_combination e

end TriangleTrace
