module

public import TriangleTrace.Interlacing

/-! The Dixon–Anderson argument for two variables. Evaluate the integral
over `0 < x < t < y < 1` in two orders. All parameters here are positive. -/

@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Real

namespace TriangleTrace.Interlacing

def beta (a b : ℝ) := Gamma a * Gamma b / Gamma (a + b)

variable {a b z x y t : ℝ}

lemma beta_pos (ha : 0 < a) (hb : 0 < b) : 0 < beta a b :=
  div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb)) (Gamma_pos_of_pos (add_pos ha hb))

private lemma power {x : ℝ} (hx : 0 < x) (s : ℝ) :
    (↑(exp (s * log x)) : ℂ) = (x : ℂ) ^ (s : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_exp,
    mul_comm s, Complex.ofReal_mul, Complex.ofReal_log hx.le]

private lemma beta_interval (ha : 0 < a) (hb : 0 < b) (hxy : x < y) :
    (∫ t in Ioo x y, exp ((a - 1) * log (t - x) + (b - 1) * log (y - t))) =
      exp ((a + b - 1) * log (y - x)) * beta a b := by
  let f (t : ℝ) := exp ((a - 1) * log (t - x) + (b - 1) * log (y - t))
  have hp := sub_pos.mpr hxy
  have hi := intervalIntegral.integral_comp_add_right (a := 0) (b := y - x) f x
  rw [zero_add, sub_add_cancel, intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo] at hi
  apply Complex.ofReal_injective
  rw [← hi, ← intervalIntegral.integral_ofReal, beta, Complex.ofReal_mul, power hp,
    Complex.ofReal_sub (a + b) 1, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div a b ha hb, ← Complex.betaIntegral_scaled _ _ hp]
  simp only [intervalIntegral.integral_of_le hp.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only [f]
  rw [add_sub_cancel_right, show y - (u + x) = y - x - u by ring, exp_add,
    Complex.ofReal_mul, power hu.1, power (sub_pos.mpr hu.2)]
  push_cast
  rfl

lemma beta_eval (ha : 0 < a) (hb : 0 < b) : (∫ x in Ioo (0 : ℝ) 1, exp (logFactors a b x)) =
    beta a b := by simpa [logFactors] using beta_interval ha hb zero_lt_one

/-- Nonzero values of the inner and outer Bochner integrals certify
integrability for the two nonnegative densities used below. -/
private lemma integrate {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {F : α × β → ℝ} {g : α → ℝ} {v : ℝ}
    (hf : Measurable F) (hp : ∀ p, 0 ≤ F p)
    (hi : ∀ᵐ x ∂μ, (∫ y, F (x,y) ∂ν) = g x ∧ 0 < g x)
    (ho : (∫ x, g x ∂μ) = v) (hv : 0 < v) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) = v := by
  have he : (fun x => ∫ y, F (x,y) ∂ν) =ᵐ[μ] g := hi.mono fun _ hx => hx.1
  have h : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨hi.mono fun _ hx => Integrable.of_integral_ne_zero (hx.1.trans_ne hx.2.ne'), ?_⟩
    simp only [norm_of_nonneg (hp _)]
    exact (Integrable.of_integral_ne_zero (ho.trans_ne hv.ne')).congr he.symm
  exact ⟨h, (integral_prod _ h).trans ((integral_congr_ae he).trans ho)⟩

private def density (a b z : ℝ) (p : ℝ × ℝ) :=
  exp ((a - 1) * log p.1 + ((b - 1) * log p.2 + (z - 1) * log (1 - p.1 - p.2)))

private lemma simplex_eval (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (∫ p in simplex, density a b z p) = beta a (b + z) * beta b z := by
  let s := {p : ℝ × ℝ | p.2 ∈ Ioo 0 (1 - p.1)}
  let F := s.indicator (density a b z)
  let g (x : ℝ) := exp (logFactors a (b + z) x) * beta b z
  have hs : MeasurableSet s := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))
  have hm : Measurable F := Measurable.indicator (by unfold density; fun_prop) hs
  have hn : ∀ p, 0 ≤ F p := indicator_nonneg (fun _ _ => (exp_pos _).le)
  have hp := beta_pos hb hz
  have hi : ∀ᵐ x ∂onC volume, (∫ y, F (x,y)) = g x ∧ 0 < g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine ⟨?_, mul_pos (exp_pos _) hp⟩
    change (∫ y, (Ioo 0 (1 - x)).indicator (fun u => density a b z (x,u)) y) = _
    rw [integral_indicator measurableSet_Ioo]
    simp only [density, exp_add ((a - 1) * log x), integral_const_mul]
    have ht := beta_interval hb hz (sub_pos.mpr hx.2)
    simp only [sub_zero] at ht
    simp only [ht, ← mul_assoc, ← exp_add, g, logFactors, log_abs]
  have ho : (∫ x, g x ∂onC volume) = beta a (b + z) * beta b z := by
    unfold g onC
    rw [integral_mul_const, beta_eval ha (add_pos hb hz)]
  have e := (integrate hm hn hi ho (mul_pos (beta_pos ha (add_pos hb hz)) hp)).2
  have hset : (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩ s = simplex := by
    ext p
    simp only [s, simplex, mem_inter_iff, mem_prod, mem_Ioo, mem_univ, and_true, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, _⟩, hy, h⟩; exact ⟨hx, hy, by linarith⟩
    · rintro ⟨hx, hy, h⟩; exact ⟨⟨hx, by linarith⟩, hy, by linarith⟩
  have he : (onC volume).prod volume = (volume : Measure (ℝ × ℝ)).restrict
      (Ioo 0 1 ×ˢ (univ : Set ℝ)) := by rw [volume_eq_prod, ← prod_restrict, restrict_univ]
  rwa [he, show F = s.indicator (density a b z) from rfl, setIntegral_indicator hs, hset] at e

private def ordered := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

private lemma meas_ordered : MeasurableSet ordered :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

private def joint (a b z t : ℝ) (p : ℝ × ℝ) := (p.2 - p.1) *
  exp (logFactors a b p.1 + logFactors a b p.2) *
  exp ((z - 1) * log (t - p.1) + (z - 1) * log (p.2 - t))

private def triple (a b z : ℝ) :=
  {q : ℝ × ℝ × ℝ | q.2.1 < q.1 ∧ q.1 < q.2.2}.indicator (fun q => joint a b z q.1 q.2)

def pair (a b z : ℝ) (p : ℝ × ℝ) :=
  exp (logFactors a b p.1 + logFactors a b p.2 + 2 * z * log |p.1 - p.2|)

private lemma pullback (a b z : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (p : ℝ × ℝ) (hp : p ∈ box t) :
    joint a b z t p = exp (logFactors (a + z) (b + z) t) *
      ((p.2 - p.1) / (t * (1 - t)) * density a b z (coord t p)) := by
  have ht₀ := ht.1
  have ht₁ := sub_pos.mpr ht.2
  have hx := hp.1.1
  have hy := ht₀.trans hp.2.1
  have hx₁ := sub_pos.mpr (hp.1.2.trans ht.2)
  have hy₁ := sub_pos.mpr hp.2.2
  have xt := sub_pos.mpr hp.1.2
  have ty := sub_pos.mpr hp.2.1
  have xy := sub_pos.mpr (hp.1.2.trans hp.2.1)
  rw [joint, density, residual ht]
  apply log_injOn_pos (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity)
  simp (disch := positivity) only [coord, logFactors, log_abs, log_div, log_mul, log_exp]
  ring

private lemma inner_pair (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ p in ordered, triple a b z (t,p)) =
      exp (logFactors (a + z) (b + z) t) * (beta a (b + z) * beta b z) := by
  let s := {p : ℝ × ℝ | p.1 < t ∧ t < p.2}
  have hs : MeasurableSet s := (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd)
  have he : ordered ∩ s = box t := by
    ext p
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.2.2, h.1.2.2⟩,
      fun h => ⟨⟨h.1.1, h.1.2.trans h.2.1, h.2.2⟩, h.1.2, h.2.1⟩⟩
  change (∫ p in ordered, s.indicator (joint a b z t) p) = _
  rw [setIntegral_indicator hs, he, ← simplex_eval ha hb hz, change_variables ht, ← integral_const_mul]
  exact setIntegral_congr_fun (measurable_box t) (pullback a b z ht)

private lemma inner_middle (a b : ℝ) (hz : 0 < z) {p : ℝ × ℝ} (hp : p ∈ ordered) :
    (∫ t in Ioo (0 : ℝ) 1, triple a b z (t,p)) = pair a b z p * beta z z := by
  have hs : Ioo p.1 p.2 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hp.1.le hp.2.2.le
  change (∫ t in Ioo (0 : ℝ) 1, (Ioo p.1 p.2).indicator (fun u => joint a b z u p) t) = _
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hs]
  unfold joint pair
  rw [integral_const_mul, beta_interval hz hz hp.2.1, ← mul_assoc, mul_assoc (p.2 - p.1),
    ← exp_add, abs_sub_comm, abs_of_pos (sub_pos.mpr hp.2.1)]
  conv_lhs => lhs; lhs; rw [← exp_log (sub_pos.mpr hp.2.1)]
  rw [← exp_add]
  congr 2
  ring

private lemma ordered_eval (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (∫ p in ordered, pair a b z p) =
      beta (a + z) (b + z) * (beta a (b + z) * beta b z) / beta z z := by
  have hm : Measurable (triple a b z) := by
    refine Measurable.indicator (by unfold joint logFactors; fun_prop) ?_
    exact (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
  have hn (q : ℝ × ℝ × ℝ) : 0 ≤ triple a b z q := by
    apply indicator_nonneg
    intro p hp
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hp.1.trans hp.2).le)
      (exp_pos _).le) (exp_pos _).le
  let g (t : ℝ) := exp (logFactors (a + z) (b + z) t) * (beta a (b + z) * beta b z)
  have hp := mul_pos (beta_pos ha (add_pos hb hz)) (beta_pos hb hz)
  have hi : ∀ᵐ t ∂onC volume, (∫ p in ordered, triple a b z (t,p)) = g t ∧ 0 < g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨inner_pair ha hb hz ht, mul_pos (exp_pos _) hp⟩
  have ho : (∫ t, g t ∂onC volume) = beta (a + z) (b + z) * (beta a (b + z) * beta b z) := by
    unfold g onC
    rw [integral_mul_const, beta_eval (add_pos ha hz) (add_pos hb hz)]
  obtain ⟨h, e⟩ := integrate hm hn hi ho (mul_pos (beta_pos (add_pos ha hz) (add_pos hb hz)) hp)
  rw [eq_div_iff (beta_pos hz hz).ne', ← e, integral_prod_symm _ h, ← integral_mul_const]
  exact setIntegral_congr_fun meas_ordered fun p hp => (inner_middle a b hz hp).symm

/-- Recover the square from its two open triangles, ignoring a null diagonal. -/
theorem square (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (∫ p, pair a b z p ∂(onC volume).prod (onC volume)) =
      2 * (beta (a + z) (b + z) * (beta a (b + z) * beta b z) / beta z z) := by
  let F := ordered.indicator (pair a b z)
  let μ := onC volume
  have he : (∫ p, F p ∂μ.prod μ) =
      beta (a + z) (b + z) * (beta a (b + z) * beta b z) / beta z z := by
    have hs : ordered ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
      fun _ h => ⟨⟨h.1, h.2.1.trans h.2.2⟩, h.1.trans h.2.1, h.2.2⟩
    unfold F μ onC
    rw [prod_restrict, ← volume_eq_prod, setIntegral_indicator meas_ordered,
      inter_eq_self_of_subset_right hs, ordered_eval ha hb hz]
  have hi := Integrable.of_integral_ne_zero (he.trans_ne (div_pos (mul_pos
    (beta_pos (add_pos ha hz) (add_pos hb hz)) (mul_pos (beta_pos ha (add_pos hb hz))
      (beta_pos hb hz))) (beta_pos hz hz)).ne')
  have h : pair a b z =ᵐ[μ.prod μ] fun p => F p + F p.swap := by
    have hu : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [off_diagonal, quasiMeasurePreserving_fst.ae hu, quasiMeasurePreserving_snd.ae hu]
      with p hxy hx hy
    rcases lt_or_gt_of_ne hxy with hl | hl
    · simp [F, ordered, hl, hl.not_gt, hx.1, hy.2]
    · simp [F, ordered, hl, hl.not_gt, hy.1, hx.2, pair, abs_sub_comm p.2,
        add_comm (logFactors a b p.2)]
  rw [integral_congr_ae h, integral_add (g := fun p : ℝ × ℝ => F p.swap) hi hi.swap,
    integral_prod_swap F, he, two_mul]

end TriangleTrace.Interlacing
