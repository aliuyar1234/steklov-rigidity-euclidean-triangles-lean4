module

public import TriangleTrace.Cancellation

/-! Arclength coordinates for the log-chord difference. On its diagonal the
value is given by taking two divided differences, not by assigning log 0. -/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology

namespace TriangleTrace

private lemma cayley_speed (x : ℝ) : ‖deriv cayley x‖ = 2 / (1 + x ^ 2) := by
  have he : ‖(x : ℂ) + Complex.I‖ ^ 2 = 1 + x ^ 2 := by
    rw [Complex.sq_norm]
    simpa [add_comm] using Complex.normSq_add_mul_I x 1
  rw [cayley_deriv, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, norm_pow, he]

private lemma circle_distance (s t : ℝ) :
    ‖circleMap 0 1 (angleAt t) - circleMap 0 1 (angleAt s)‖ = 2 * |sin (π * (s - t))| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_circleMap_sub_circleMap_sq,
    show angleAt t - angleAt s = -(2 * (π * (s - t))) by unfold angleAt; ring,
    cos_neg, cos_two_mul', mul_pow, sq_abs]
  linarith [sin_sq_add_cos_sq (π * (s - t))]

variable {a b c s t : ℝ}

private lemma chord_ne (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≠ t) :
    sin (π * (s - t)) ≠ 0 := by
  apply sin_ne (sub_ne_zero.mpr hst)
  rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

namespace Angles

variable (h : Angles a b c)

def row (s t : ℝ) :=
  (if s = t then log π + log (scWeight a b c (h.point s))
   else log (sin (π * (s - t))) - log (h.point s - h.point t)) +
     log (1 + h.point s ^ 2) / 2 + log (1 + h.point t ^ 2) / 2

def diagonal (s : ℝ) := logDiagonal (scWeight a b c) (h.point s)

def triangleChord (p : ℝ × ℝ) := log ‖cayley (h.point p.1) - cayley (h.point p.2)‖

def compared (p : ℝ × ℝ) := diskChord angleAt p - h.triangleChord p

lemma row_diag (s : ℝ) : h.row s s = h.diagonal s := by
  have hw := weight_pos a b c (h.point s)
  simp only [row, ↓reduceIte, diagonal, logDiagonal, cayley_speed]
  rw [log_mul two_ne_zero pi_pos.ne', log_div (by positivity) hw.ne',
    log_div two_ne_zero (by positivity)]
  ring

lemma row_kernel (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≠ t) :
    h.row s t = h.compared (s, t) := by
  have hxy := sub_ne_zero.mpr (h.point_ne hs ht hst)
  have hn := chord_ne hs ht hst
  simp only [row, ite_eq_right hst, compared, triangleChord, diskChord, circle_distance,
    cayley_chord, cayley_speed]
  rw [log_mul two_ne_zero (abs_ne_zero.mpr hn), log_mul (abs_ne_zero.mpr hxy) (by positivity),
    log_sqrt (by positivity), log_mul (by positivity) (by positivity),
    log_div two_ne_zero (by positivity), log_div two_ne_zero (by positivity), log_abs, log_abs]
  ring

lemma row_symm (s t : ℝ) : h.row s t = h.row t s := by
  by_cases he : s = t
  · rw [he]
  rw [row, row, ite_eq_right he, ite_eq_right (Ne.symm he), ← neg_sub s t, ← neg_sub (h.point s),
    mul_neg, sin_neg, log_neg_eq_log, log_neg_eq_log]
  ring

lemma row_meas : Measurable (uncurry h.row) := by
  have := h.point_meas
  unfold uncurry row scWeight logFactors
  refine ((Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) ?_ ?_).add
    ?_).add ?_ <;> fun_prop

lemma rowDeriv_meas : Measurable (uncurry h.rowDeriv) := by
  have := h.point_meas
  unfold uncurry rowDeriv scWeight logFactors
  fun_prop

lemma row_deriv (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≠ t)
    (hx : h.point s ≠ 0) (hx' : h.point s ≠ 1) :
    HasDerivAt (fun u => h.row u t) (h.rowDeriv s t) s := by
  have hd := h.point_deriv hs hx hx'
  have h₁ := ((((hasDerivAt_id' s).sub_const t).const_mul π).sin).log (chord_ne hs ht hst)
  have h₂ := (hd.sub_const (h.point t)).log (sub_ne_zero.mpr (h.point_ne hs ht hst))
  have h₃ := (((hd.pow 2).const_add 1).log (by dsimp; positivity)).div_const 2
  have he := (((h₁.sub h₂).add h₃).add_const (log (1 + h.point t ^ 2) / 2))
  convert! he.congr_of_eventuallyEq (f₁ := fun u => h.row u t) ?_ using 1
  · unfold rowDeriv
    norm_num
    ring
  · filter_upwards [eventually_ne_nhds hst] with u hu
    simp only [row, ite_eq_right hu, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]

/-- Continuity at the regular diagonal follows from differentiability of the
inverse arclength coordinate there. Either variable may be a vertex elsewhere. -/
lemma row_cont (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hreg : s = t → h.point s ≠ 0 ∧ h.point s ≠ 1) :
    ContinuousAt (fun u => h.row u t) s := by
  have hp := h.point_cont hs
  have hc : ContinuousAt (fun u => if u = t then log π + log (scWeight a b c (h.point u))
      else log (sin (π * (u - t))) - log (h.point u - h.point t)) s := by
    by_cases he : s = t
    · subst t
      let f (u : ℝ) := sin (π * (u - s))
      have hf : HasDerivAt f π s := by
        simpa using (((hasDerivAt_id' s).sub_const s).const_mul π).sin
      have hd := h.point_deriv hs (hreg rfl).1 (hreg rfl).2
      have hw := weight_pos a b c (h.point s)
      have h₁ := (continuousAt_dslope_same.mpr hf.differentiableAt).log
        (by rw [dslope_same, hf.deriv]; exact pi_ne_zero)
      have h₂ := (continuousAt_dslope_same.mpr hd.differentiableAt).log
        (by rw [dslope_same, hd.deriv]; exact (inv_pos.mpr hw).ne')
      apply (h₁.sub h₂).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      by_cases hn : u = s
      · subst u
        simp [hf.deriv, hd.deriv, log_inv]
      rw [ite_eq_right hn, Pi.sub_apply, dslope_of_ne _ hn, dslope_of_ne _ hn,
        slope_def_field, slope_def_field]
      simp only [f, sub_self, mul_zero, sin_zero, sub_zero]
      rw [log_div (chord_ne hu hs hn) (sub_ne_zero.mpr hn),
        log_div (sub_ne_zero.mpr (h.point_ne hu hs hn)) (sub_ne_zero.mpr hn)]
      ring
    · have h₁ : ContinuousAt (fun u => sin (π * (u - t))) s := by fun_prop
      apply ((h₁.log (chord_ne hs ht he)).sub ((hp.sub continuousAt_const).log
        (sub_ne_zero.mpr (h.point_ne hs ht he)))).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds he] with u hu using ite_eq_right hu
  exact (hc.add (((continuousAt_const.add (hp.pow 2)).log (by dsimp; positivity)).div_const 2)).add
    continuousAt_const

private lemma row_limit {L : Filter ℝ} {d : ℝ}
    (hd : Tendsto (position a b c) L (𝓝 d)) (hinv : Tendsto (fun x : ℝ => x⁻¹) L (𝓝 0))
    (hx : ∀ᶠ x in L, x ≠ 0 ∧ x ≠ h.point t)
    (hn : sin (π * (d - t)) ≠ 0) :
    Tendsto (fun x => h.row (position a b c x) t) L
      (𝓝 (log (sin (π * (d - t))) + log (1 + h.point t ^ 2) / 2)) := by
  have h₁ := ((hinv.pow 2).const_add 1).log (by norm_num)
  have h₂ := ((hinv.const_mul (h.point t)).const_sub 1).log (by norm_num)
  have h₃ := (continuous_sin.continuousAt.tendsto.comp ((hd.sub_const t).const_mul π)).log hn
  have hh := ((h₃.sub h₂).add (h₁.div_const 2)).add_const (log (1 + h.point t ^ 2) / 2)
  simp at hh
  apply hh.congr'
  filter_upwards [hx] with x hxt
  have he : position a b c x ≠ t := fun he => hxt.2 (by rw [← he, h.point_pos])
  obtain ⟨hx₀, hxy⟩ := hxt
  rw [row, ite_eq_right he, h.point_pos, show 1 - h.point t * x⁻¹ = (x - h.point t) / x by field_simp,
    show 1 + (x ^ 2)⁻¹ = (1 + x ^ 2) / x ^ 2 by field_simp; ring,
    log_div (sub_ne_zero.mpr hxy) hx₀, log_div (by positivity) (pow_ne_zero _ hx₀), log_pow]
  push_cast
  ring

lemma row_bounded (ht : t ∈ Ioo (0 : ℝ) 1) (ht₀ : h.point t ≠ 0) (ht₁ : h.point t ≠ 1) :
    ∃ C, ∀ s ∈ Ioo (0 : ℝ) 1, ‖h.row t s‖ ≤ C := by
  have hbot := h.row_limit (t := t) (pos_bot ..) tendsto_inv_atBot_zero
    ((eventually_lt_atBot 0).and (eventually_lt_atBot (h.point t)) |>.mono
      fun _ h => ⟨h.1.ne, h.2.ne⟩)
    (sin_ne (sub_ne_zero.mpr ht.1.ne) (by rw [zero_sub, abs_neg, abs_of_pos ht.1]; exact ht.2))
  have htop := h.row_limit (t := t) h.pos_top tendsto_inv_atTop_zero
    ((eventually_gt_atTop 0).and (eventually_gt_atTop (h.point t)) |>.mono
      fun _ h => ⟨h.1.ne', h.2.ne'⟩)
    (sin_ne (sub_ne_zero.mpr ht.2.ne') (by rw [abs_of_pos (sub_pos.mpr ht.2)]; linarith [ht.1]))
  obtain ⟨C₁, h₁⟩ := hbot.norm.isBoundedUnder_le
  obtain ⟨C₂, h₂⟩ := htop.norm.isBoundedUnder_le
  obtain ⟨l, hl⟩ := eventually_atBot.1 h₁
  obtain ⟨u, hu⟩ := eventually_atTop.1 h₂
  have hc : Continuous (fun x => h.row (position a b c x) t) := by
    refine continuous_iff_continuousAt.mpr fun x => ContinuousAt.comp
      (h.row_cont (h.pos_mem x) ht ?_) h.pos_cont.continuousAt
    rintro he; rw [he]; exact ⟨ht₀, ht₁⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := l) (b := u)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max (max C₁ C₂) C, fun s hs => ?_⟩
  rw [row_symm, ← h.pos_point hs]
  rcases le_total (h.point s) l with h₃ | h₃
  · exact le_max_of_le_left (le_max_of_le_left (hl _ h₃))
  rcases le_total u (h.point s) with h₄ | h₄
  · exact le_max_of_le_left (le_max_of_le_right (hu _ h₄))
  exact le_max_of_le_right (hC _ ⟨h₃, h₄⟩)

end Angles
end TriangleTrace
