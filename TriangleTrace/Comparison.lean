module

public import TriangleTrace.Abel
public import TriangleTrace.Row

/-! Relative Green form. Damping contracts the difference between two log
chords. Thus we can remove the damping using only the integrability already
needed to take the trace of the difference. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Real Set
open scoped RealInnerProductSpace ComplexConjugate Topology

namespace TriangleTrace

private lemma damped_sq {z : ℂ} (hz : ‖z‖ = 1) (r : ℝ) :
    ‖1 - (r : ℂ) * z‖ ^ 2 = (1 - r) ^ 2 + r * ‖1 - z‖ ^ 2 := by
  rw [← Complex.real_smul, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, hz, norm_one, Real.norm_eq_abs, mul_one, sq_abs]
  ring

private lemma ordered {r a b s t : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (ha : 0 < a) (hab : a ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (es : s ^ 2 = (1 - r) ^ 2 + r * a ^ 2)
    (et : t ^ 2 = (1 - r) ^ 2 + r * b ^ 2) : |log t - log s| ≤ |log b - log a| := by
  have hd := (sq_le_sq₀ ha.le (ha.le.trans hab)).mpr hab
  have hst : s ≤ t := by
    rw [← sq_le_sq₀ hs ht, es, et]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hd hr.1) _
  have hs' : 0 < s := by
    have hp : 0 < s ^ 2 := es.symm ▸ add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr.2))
      (mul_nonneg hr.1 (sq_nonneg _))
    exact lt_of_le_of_ne hs (by rintro rfl; simp at hp)
  have ht' := hs'.trans_le hst
  have hb := ha.trans_le hab
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hs' hst)),
    abs_of_nonneg (sub_nonneg.mpr (log_le_log ha hab)),
    ← log_div ht'.ne' hs'.ne', ← log_div hb.ne' ha.ne']
  apply log_le_log (div_pos ht' hs')
  rw [div_le_div_iff₀ hs' ha, ← sq_le_sq₀ (mul_nonneg ht ha.le) (mul_nonneg hb.le hs),
    mul_pow, mul_pow, es, et]
  linear_combination (1 - r) ^ 2 * hd

private lemma contract {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (ha : 0 < ‖1 - z‖) (hb : 0 < ‖1 - w‖) :
    |log ‖1 - (r : ℂ) * w‖ - log ‖1 - (r : ℂ) * z‖| ≤ |log ‖1 - w‖ - log ‖1 - z‖| := by
  rcases le_total ‖1 - z‖ ‖1 - w‖ with h | h
  · exact ordered hr ha h (norm_nonneg _) (norm_nonneg _) (damped_sq hz r) (damped_sq hw r)
  rw [abs_sub_comm, abs_sub_comm (log ‖1 - w‖)]
  exact ordered hr hb h (norm_nonneg _) (norm_nonneg _) (damped_sq hw r) (damped_sq hz r)

namespace Angles

variable {a b c : ℝ} (h : Angles a b c)

/-- Inverse boundary chart: arclength measured from the third vertex. -/
def circlePoint (s : ℝ) : ℂ := cayley (h.point s)

lemma circle_meas : Measurable h.circlePoint := by
  have := h.point_meas
  unfold circlePoint cayley
  fun_prop

lemma circle_norm (s : ℝ) : ‖h.circlePoint s‖ = 1 := cayley_norm _

private lemma chord_eq (p : ℝ × ℝ) : ‖1 - chordPhase h.circlePoint p‖ =
    ‖cayley (h.point p.1) - cayley (h.point p.2)‖ := by
  have he : 1 - chordPhase h.circlePoint p =
      (h.circlePoint p.1 - h.circlePoint p.2) * conj (h.circlePoint p.1) := by
    rw [sub_mul, Complex.mul_conj', h.circle_norm, Complex.ofReal_one, one_pow, chordPhase]
  rw [he, norm_mul, Complex.norm_conj, h.circle_norm, mul_one]
  rfl

private lemma chord_pos : ∀ᵐ p ∂ds.prod ds, 0 < ‖1 - chordPhase h.circlePoint p‖ := by
  have hi : ∀ᵐ s ∂ds, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [quasiMeasurePreserving_fst.ae hi, quasiMeasurePreserving_snd.ae hi,
    off_diagonal] with p hs ht hst
  rw [h.chord_eq]
  exact cayley_dist_pos (h.point_ne hs ht hst)

private lemma radial : ∀ᵐ p ∂ds.prod ds, Tendsto (fun r => abelKernel h.circlePoint r p)
    (𝓝[<] 1) (𝓝 (-h.triangleChord p)) := by
  filter_upwards [h.chord_pos] with p hp
  have ht : Tendsto (fun r : ℝ => 1 - (r : ℂ) * chordPhase h.circlePoint p) (𝓝[<] 1)
      (𝓝 (1 - chordPhase h.circlePoint p)) := by
    have hc : Continuous (fun r : ℝ => 1 - (r : ℂ) * chordPhase h.circlePoint p) := by fun_prop
    simpa using hc.continuousWithinAt (x := 1) (s := Iio 1) |>.tendsto
  rw [triangleChord, ← h.chord_eq]
  exact (ht.norm.log hp.ne').neg

end Angles

variable {a b c d e f : ℝ} {T U : Harmonics →L[ℝ] BoundarySpace}

/-- The inverse forms differ by the log-chord difference on mean-zero inputs.
We use the two separate disk comparisons solely as integrable majorants. -/
theorem gram_difference (h : Angles a b c) (k : Angles d e f)
    (ht : IsBoundaryTrace h.circlePoint T) (hu : IsBoundaryTrace k.circlePoint U)
    (x : BoundarySpace) (hx : (∫ s, x s ∂ds) = 0)
    (hi : Integrable (fun p => h.compared p * x p.1 * x p.2) (ds.prod ds))
    (hk : Integrable (fun p => k.compared p * x p.1 * x p.2) (ds.prod ds)) :
    ⟪x, gram T x⟫ - ⟪x, gram U x⟫ = quadratic h.compared x - quadratic k.compared x := by
  let F (r : ℝ) (p : ℝ × ℝ) := abelKernel h.circlePoint r p * x p.1 * x p.2 -
    abelKernel k.circlePoint r p * x p.1 * x p.2
  let V (p : ℝ × ℝ) := h.compared p * x p.1 * x p.2 - k.compared p * x p.1 * x p.2
  have i₁ := fun {r} hr => (abel_series ht h.circle_meas h.circle_norm x hx (r := r) hr).1
  have i₂ := fun {r} hr => (abel_series hu k.circle_meas k.circle_norm x hx (r := r) hr).1
  have hb : ∀ᶠ r in 𝓝[<] 1, ∀ᵐ p ∂ds.prod ds, ‖F r p‖ ≤ ‖V p‖ := by
    filter_upwards [eventually_radius] with r hr
    filter_upwards [h.chord_pos, k.chord_pos] with p hp kp
    have hc := contract hr (phase_norm h.circle_norm p) (phase_norm k.circle_norm p) hp kp
    rw [h.chord_eq, k.chord_eq] at hc
    unfold F V
    simp only [← sub_mul, norm_mul, abelKernel, neg_sub_neg, Angles.compared,
      sub_sub_sub_cancel_left, Angles.triangleChord, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (abs_nonneg _)
  have hl : ∀ᵐ p ∂ds.prod ds, Tendsto (fun r => F r p) (𝓝[<] 1) (𝓝 (V p)) := by
    filter_upwards [h.radial, k.radial] with p hp kp
    have he : V p = -h.triangleChord p * x p.1 * x p.2 - -k.triangleChord p * x p.1 * x p.2 := by
      unfold V Angles.compared; ring
    rw [he]
    exact ((hp.mul_const _).mul_const _).sub ((kp.mul_const _).mul_const _)
  have ha := tendsto_integral_filter_of_dominated_convergence (F := F) (f := V) (fun p => ‖V p‖)
    (eventually_radius.mono fun _ hr => ((i₁ hr).sub (i₂ hr)).aestronglyMeasurable)
    hb (hi.sub hk).norm hl
  unfold V at ha
  rw [integral_sub hi hk] at ha
  refine tendsto_nhds_unique ((abel_limit ht h.circle_meas h.circle_norm x hx).sub
    (abel_limit hu k.circle_meas k.circle_norm x hx)) (ha.congr' ?_)
  filter_upwards [eventually_radius] with r hr
  exact integral_sub (i₁ hr) (i₂ hr)

end TriangleTrace
