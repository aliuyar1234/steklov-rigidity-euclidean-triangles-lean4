module

public import TriangleTrace.Mesh

/-! Limits of the moving Fourier samples. Shift the grid off resonance
so that division by the limiting distance to the pole is legitimate. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ComplexConjugate

namespace TriangleTrace
open Strip

variable {T : Triangle} {u : Ultrafilter ℕ} {R r : ℕ → ℝ} {δ : ℝ}

lemma packet_limits {F : ℕ → Ray → ℂ → ℂ} (hp : ∀ n, Packet T (R n) (F n))
    (hr : Tendsto R (u : Filter ℕ) atTop) :
    ∃ H : Ray → ℂ → ℂ, ∀ i, Limit (u : Filter ℕ) (fun n => zoom (F n i) 0 1) (H i) := by
  obtain ⟨b,hb,h⟩ := envelope T
  apply Classical.axiomOfChoice
  intro i
  apply compact u (C := b * 2) (by positivity)
  · intro n
    have := (hp n).entire i
    unfold zoom; fun_prop
  filter_upwards [hr.eventually (eventually_ge_atTop b)] with n hn
  intro z hz
  simpa [zoom,height,mul_assoc] using (h _ _ hn (hp n) i z hz).trans
    (mul_le_mul_of_nonneg_left (weight_base (η := 0) zero_le_one z.re) hb.le)

lemma component_limit {e : ℕ → BoundarySpace} {H : Ray → ℂ → ℂ}
    (hp : ∀ n, Packet T (R n) (T.transform (e n) (R n)))
    (hr : Tendsto R (u : Filter ℕ) atTop)
    (ht : ∀ i, Limit (u : Filter ℕ) (fun n => zoom (T.transform (e n) (R n) i) 0 1) (H i))
    (i) (hd : Tendsto (fun n => r n - R n) (u : Filter ℕ) (𝓝 δ)) (hne : δ ≠ 0) {d : ℂ}
    (hh : Tendsto (fun n => cis (r n * T.len i)) (u : Filter ℕ) (𝓝 d)) :
    Tendsto (fun n => T.component (e n) i (r n)) (u : Filter ℕ)
      (𝓝 ((amplitude T H i + d * conj (amplitude T H (back i))) / δ)) := by
  have hw : Tendsto (fun n => r n / R n) (u : Filter ℕ) (𝓝 1) := by
    have h := (hd.div_atTop hr).add_const 1
    rw [zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    rw [sub_div, div_self (hp n).pos.ne',sub_add_cancel]
  have hw' := Complex.continuous_ofReal.continuousAt.tendsto.comp hw
  rw [Complex.ofReal_one] at hw'
  have h := response hp ht i hw' (d := d) (hh.congr' (Eventually.of_forall fun n => by
    have h₁ := Complex.ofReal_ne_zero.mpr (hp n).pos.ne'
    simp only [Function.comp_apply,travel,cis]; push_cast; congr 1; field_simp))
  refine (h.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hd)
    (Complex.ofReal_ne_zero.mpr hne)).congr' ?_
  filter_upwards [hd.eventually_ne hne] with n hn
  have h₁ := Complex.ofReal_ne_zero.mpr (hp n).pos.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr hn
  simp only [Pi.div_apply,Function.comp_apply,T.transform_at _ _ _ (hp n).pos,
    Complex.ofReal_one,div_one]
  rw [div_eq_iff h₂]; push_cast; field_simp

variable {J : Type} [Fintype J] {R : J → ℕ → ℝ} {e : J → ℕ → BoundarySpace}
  {H : J → Ray → ℂ → ℂ} {c : J → ℝ}

lemma moving_sample (hp : ∀ j n, Packet T (R j n) (T.transform (e j n) (R j n)))
    (hr : ∀ j, Tendsto (R j) (u : Filter ℕ) atTop)
    (ht : ∀ j i, Limit (u : Filter ℕ) (fun n => zoom (T.transform (e j n) (R j n) i) 0 1) (H j i))
    (hc : ∀ i, ∑ j, (c j:ℂ) * amplitude T (H j) i = 0)
    (hd : ∀ j, Tendsto (fun n => r n - R j n) (u : Filter ℕ) (𝓝 δ)) (hne : δ ≠ 0) :
    Tendsto (fun n => sample (∑ j, c j • e j n) (r n)) (u : Filter ℕ) (𝓝 0) := by
  have h (i : Ray) : Tendsto (fun n => ∑ j,
      (c j:ℂ) * (cis (r n * T.lo i) * T.component (e j n) i (r n))) (u : Filter ℕ) (𝓝 0) := by
    obtain ⟨p,-,hp'⟩ := cis_limit u (fun n => r n * T.lo i)
    obtain ⟨d,-,hd'⟩ := cis_limit u (fun n => r n * T.len i)
    have h₁ := tendsto_finsetSum Finset.univ fun j _ =>
      (hp'.mul (component_limit (hp j) (hr j) (ht j) i (hd j) hne hd')).const_mul (c j:ℂ)
    have h₂ := congrArg (starRingEnd ℂ) (hc (back i))
    simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at h₂
    convert h₁ using 2
    simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
    simp only [mul_left_comm (c _ : ℂ),← Finset.mul_sum,hc,h₂,mul_zero,add_zero,zero_div]
  simp only [sample_sum]
  simp only [T.decomposition,mul_add,Finset.sum_add_distrib]
  simpa only [add_zero] using ((h 0).add (h 2)).add (h 4)

end TriangleTrace
