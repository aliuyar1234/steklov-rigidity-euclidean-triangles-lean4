module

public import TriangleTrace.Boundary
public import TriangleTrace.Selberg
public import TriangleTrace.Chart
public import TriangleTrace.Comparison
public import TriangleTrace.Inverse
public import TriangleTrace.Clusters
public import TriangleTrace.Identification
public import TriangleTrace.WeakGradient

/-! The dimensions of the H¹ Steklov eigenspaces determine the entire weak
spectrum. The relative trace, perimeter and characteristic polynomial then
determine the open triangle up to a Euclidean isometry, including reflections. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Real Set
open scoped RealInnerProductSpace Topology

namespace TriangleTrace

variable {a b c a' b' c' : ℝ} {L M : ℝ} {σ σ' : ℕ → ℝ}

/-- The trace of the log-chord difference in any basis starting with 1.
Both the corner estimate and the evaluation of the integral are internal. -/
theorem kernel_score (h : Angles a b c) (e : HilbertBasis ℕ ℝ (Lp ℝ 2 ds))
    (hone : ∀ᵐ s ∂ds, e 0 s = 1) :
    (∀ x : Lp ℝ 2 ds, Integrable (fun p => h.compared p * x p.1 * x p.2) (ds.prod ds)) ∧
    Tendsto (fun N => ∑ j ∈ Finset.range N, quadratic h.compared (e (j + 1))) atTop
      (𝓝 (log (2 * π ^ 2) + psi 1 / 2 + score a b c)) := by
  have := ds_probability
  have := sc_probability h
  obtain ⟨rows⟩ := h.chart
  obtain ⟨r⟩ := rows.split
  obtain ⟨hd, hk, hq, ht⟩ := kernel_trace e hone r
  have hm := h.pos_transport
  have hm₂ := hm.prod hm
  have hd' := (hm.integrable_comp_emb h.pos_embed).mpr hd
  have hk' := (hm₂.integrable_comp_emb (h.pos_embed.prodMap h.pos_embed)).mpr hk
  have he : h.diagonal ∘ position a b c = logDiagonal (scWeight a b c) := by
    funext x; simp only [Function.comp_apply, Angles.diagonal, h.point_pos]
  have he' : h.compared ∘ Prod.map (position a b c) (position a b c) =
      difference (angleAt ∘ position a b c) := by
    funext p; simp [Angles.compared, Angles.triangleChord, difference, diskChord, h.point_pos]
  rw [he] at hd'
  rw [he'] at hk'
  obtain ⟨hi, eq⟩ := line_energy (disk_transport.comp hm) (Eventually.of_forall (weight_pos a b c))
    hd' hk'
  rw [← he, ← he', Function.comp_def, Function.comp_def h.compared,
    hm.integral_comp h.pos_embed, hm₂.integral_comp (h.pos_embed.prodMap h.pos_embed),
    contour_evaluation h (sc_masses h) (sc_boundary h hi) hi (same_mean h hi)] at eq
  rw [eq] at ht
  exact ⟨hq, ht⟩

/-- Two-triangle relative trace with each spectrum normalized to perimeter one. -/
theorem trace_formula (h : Angles a b c) (h' : Angles a' b' c')
    (hL : 0 < L) (hM : 0 < M)
    (spec : SteklovSpectrum h.circlePoint L σ) (spec' : SteklovSpectrum h'.circlePoint M σ') :
    Tendsto (fun N => ∑ j ∈ Finset.range N, (inverted L σ j - inverted M σ' j)) atTop
      (𝓝 (score a b c - score a' b' c')) := by
  obtain ⟨T, e, hT, hone, he, ha⟩ := spec.invert hL
  obtain ⟨U, f, hU, hone', hf, hb⟩ := spec'.invert hM
  have h₀ : e 0 = f 0 := by
    apply Lp.ext
    filter_upwards [hone, hone'] with x hx hy using hx.trans hy.symm
  apply relative_trace e f h₀ (gram_symmetric T) (gram_symmetric U) he ha hf hb
  intro g hg
  have h₁ : ∀ᵐ s ∂ds, g 0 s = 1 := by rwa [hg]
  obtain ⟨i, l⟩ := kernel_score h g h₁
  obtain ⟨i', l'⟩ := kernel_score h' g h₁
  have ht := l.sub l'
  rw [add_sub_add_left_eq_sub] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let v := g (j + 1)
  have hv : (∫ s, v s ∂ds) = 0 := by
    rw [← inner_one h₁]
    simp [v, orthonormal_iff_ite.mp g.orthonormal]
  exact (gram_difference h h' hT hU v hv (i v) (i' v)).symm

variable {T U : Triangle}

/-- Ordered relative inverse trace in the original Euclidean weak problem. -/
theorem Triangle.Spectrum.trace (spec : T.Spectrum σ) (spec' : U.Spectrum σ') :
    Tendsto (fun N => ∑ j ∈ Finset.range N, (inverted T.L σ j - inverted U.L σ' j)) atTop
      (𝓝 (score T.a T.b T.c - score U.a U.b U.c)) :=
  trace_formula T.angles U.angles T.pos U.pos spec.harmonic spec'.harmonic

private lemma perimeter_le (spec : T.Spectrum σ) (spec' : U.Spectrum σ) : U.L ≤ T.L := by
  by_contra! h
  have hg := spec'.divergent.const_mul_atTop (div_pos (sub_pos.mpr h) T.pos)
  apply not_tendsto_atTop_of_tendsto_nhds (spec.trace spec')
  apply hg.congr'
  refine Eventually.of_forall fun N => ?_
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hT := T.pos
  have hU := U.pos
  have hj : 0 < σ (j+1) := spec.2.1.trans_le (spec.2.2.1 (by omega))
  unfold inverted
  field_simp

/-- Perimeter is spectral without a polynomial or Weyl law. -/
theorem Triangle.Spectrum.perimeter_eq (spec : T.Spectrum σ) (spec' : U.Spectrum σ) : T.L = U.L :=
  (perimeter_le spec' spec).antisymm (perimeter_le spec spec')

/-- The normalized polynomial is spectral, even at exceptional angles. -/
theorem Triangle.Spectrum.characteristic_eq (spec : T.Spectrum σ) (spec' : U.Spectrum σ) :
    characteristic T.a T.b T.c = characteristic U.a U.b U.c :=
  WaveSum.inverse spec (spec.perimeter_eq spec') spec.clusters spec'.clusters

/-- Two nondegenerate triangles with the same full unweighted Steklov
spectrum, counting multiplicities, are congruent. -/
theorem spectral_rigidity (spec : T.Spectrum σ) (spec' : U.Spectrum σ) :
    ∃ F : Plane ≃ᵃⁱ[ℝ] Plane, F '' T.domain = U.domain := by
  have hL := spec.perimeter_eq spec'
  have ht := spec.trace spec'
  simp only [hL, sub_self, Finset.sum_const_zero] at ht
  exact triangle_rigidity T.nondeg U.nondeg hL (spec.characteristic_eq spec')
    (sub_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds))

/-- Steklov rigidity in the variational formulation. The sole hypothesis
compares the dimensions of the two H¹ solution spaces at every real value. -/
theorem variational_rigidity (h : ∀ r : ℝ, T.multiplicity r = U.multiplicity r) :
    ∃ F : Plane ≃ᵃⁱ[ℝ] Plane, F '' T.domain = U.domain := by
  obtain ⟨_,hT,hU⟩ := Triangle.common_spectrum h
  exact spectral_rigidity hT hU

end TriangleTrace
