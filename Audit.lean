import TriangleTrace

open Real TriangleTrace

/- Dryden et al., Example 3.3 at n = 5. Neither the polynomial equality nor
the strict inequality between the scores uses the analytic hypotheses. -/
theorem dryden_pair :
    characteristic (1 / 5) (1 / 5) (3 / 5) = (fun t => cos t - 1 / 2) ∧
    characteristic (1 / 3) (1 / 15) (3 / 5) = (fun t => cos t - 1 / 2) ∧
    score (1 / 5) (1 / 5) (3 / 5) < score (1 / 3) (1 / 15) (3 / 5) := by
  have h₃ : π / (2 * (1 / 3)) = 2 * π - π / 2 := by ring
  have h₅ : π / (2 * (1 / 5)) = π / 2 + 2 * π := by ring
  have h₁₅ : π / (2 * (1 / 15)) = (4 : ℕ) * (2 * π) - π / 2 := by norm_num; ring
  have h : π / (2 * (3 / 5)) = π - π / 6 := by ring
  refine ⟨?_, ?_, score_spread ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ le_rfl (by norm_num)⟩
  · funext t
    simp only [characteristic, C, S, h₅, h, cos_add_two_pi, sin_add_two_pi, sin_pi_sub,
      cos_pi_div_two, sin_pi_div_two, sin_pi_div_six, zero_mul, add_zero, one_mul]
  · funext t
    simp only [characteristic, C, S, h₃, h₁₅, h, cos_two_pi_sub, sin_two_pi_sub, sin_pi_sub,
      cos_nat_mul_two_pi_sub, sin_nat_mul_two_pi_sub, cos_pi_div_two, sin_pi_div_two,
      sin_pi_div_six, zero_mul, add_zero, neg_mul_neg, one_mul]

set_option pp.funBinderTypes true

#print Plane
#print TriangleTrace.det
#print Triangle
#check orient
#print Triangle.hull
#print Triangle.domain
#print perimeter
#print Triangle.L
#print onC
#print TriangleTrace.ds
#print BoundarySpace
#print Triangle.mA
#print Triangle.mB
#print Triangle.mC
#print Triangle.vA
#print Triangle.vB
#print Triangle.vC
#print Triangle.path
#print Triangle.tangent
#print Triangle.normal

#print Triangle.area
#print Triangle.Regular
#print Triangle.grad
#print Triangle.Fields
#print Triangle.smooth
#print Triangle.H1
#print Triangle.gradient
#print Triangle.tr
#print Triangle.HasWeakGradient
#check Triangle.sobolev_iff
#check Triangle.value_injective
#print Triangle.variational
#print Triangle.multiplicity
#check Triangle.finite_variational
#check Triangle.zero_simple
#check variational_rigidity

#print Triangle.dx
#print Triangle.dy
#print Triangle.WeakMode
#print Triangle.modes
#check Triangle.weak_iff_mem
#print Entries
#print Enumerates
#print Triangle.Spectrum
#check Triangle.eigenbasis
#check Triangle.exists_spectrum
#check Triangle.spectrum_iff
#check Triangle.common_spectrum
#check spectral_rigidity

#print fraction
#print inverted
#print score
#print characteristic
#check Triangle.Spectrum.trace
#check Triangle.Spectrum.perimeter_eq
#check Triangle.Spectrum.characteristic_eq
#check recovery
#check dryden_pair

#print axioms dryden_pair
#print axioms triangle_rigidity
#print axioms recovery
#print axioms TriangleTrace.normalize
#print axioms score_spread
#print axioms Interlacing.square
#print axioms selberg_two
#print axioms same_mean
#print axioms sc_boundary
#print axioms contour_evaluation
#print axioms Angles.chart
#print axioms Rows.split
#print axioms kernel_trace
#print axioms kernel_score
#print axioms orient
#print axioms Triangle.chart_inj
#print axioms Triangle.chart_image
#print axioms Triangle.gauss
#print axioms Triangle.ibp
#print axioms Triangle.estimates
#print axioms Triangle.mollify_limit
#print axioms Triangle.sobolev_iff
#print axioms Triangle.value_injective
#print axioms Triangle.variational_weak
#print axioms Triangle.tr_total
#print axioms Triangle.cell_estimate
#print axioms Triangle.compact_trace
#print axioms Triangle.robin
#print axioms Triangle.traceEquiv
#print axioms Triangle.finite_variational
#print axioms Triangle.modes_total
#print axioms Triangle.zero_simple
#print axioms Triangle.finite_sublevel
#print axioms Triangle.eigenbasis
#print axioms Triangle.exists_spectrum
#print axioms Triangle.weak_iff_mem
#print axioms Triangle.spectrum_iff
#print axioms Triangle.common_spectrum
#print axioms Triangle.WeakMode.moment
#print axioms Triangle.Y_total
#print axioms Triangle.Spectrum.harmonic
#print axioms SteklovSpectrum.invert
#print axioms abel_limit
#print axioms gram_difference
#print axioms relative_trace
#print axioms trace_formula
#print axioms Triangle.Spectrum.trace
#print axioms Triangle.Spectrum.perimeter_eq
#print axioms Triangle.Spectrum.blocks
#print axioms Triangle.WeakMode.packet
#print axioms physical
#print axioms envelope
#print axioms amplitude_real
#print axioms amplitude_independent
#print axioms Triangle.characteristic_det
#print axioms weighted_det_zero
#print axioms Triangle.Spectrum.clusters
#print axioms WaveSum.inverse
#print axioms Triangle.Spectrum.characteristic_eq
#print axioms spectral_rigidity
#print axioms variational_rigidity
