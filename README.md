# The Steklov spectrum determines a Euclidean triangle (`v2.0.0`)

**Preprint:** [PAPER.pdf](PAPER.pdf) ([PAPER.tex](PAPER.tex), [direct.tex](direct.tex)) · **DOI (v2.0.0):** [10.5281/zenodo.25440414](https://doi.org/10.5281/zenodo.25440414) ([v1.0.0](https://doi.org/10.5281/zenodo.25438628)) · **Web:** [aliuyar.dev](https://aliuyar.dev/math/steklov-rigidity-euclidean-triangles/)

**The full unweighted Steklov spectrum determines every nondegenerate Euclidean triangle up to congruence.** The spectrum counts multiplicities and uses the entire boundary. The isometry may reverse orientation. [Paper](PAPER.pdf) · [LaTeX source](PAPER.tex) · [Appendix](direct.tex) · [Lean theorem](TriangleTrace.lean#L127-L134)

The characteristic polynomial can agree for arbitrarily many different triangles. After normalizing the perimeter, a relative trace of the inverse Steklov operator strictly increases when two angles spread apart at fixed sum. If any side length is visible in the polynomial, its smallest visible length and the trace determine the angles. Otherwise the constant term determines a common angle and the trace fixes the other two. Sections 4 and 5 cover both cases, including repeated angles.

[Dryden et al., Example 3.3 and Remark 3.6](https://research.chalmers.se/publication/553901/file/553901_Fulltext.pdf) give an isosceles and a scalene triangle with angles in units of π equal to `(1/5, 1/5, 3/5)` and `(1/3, 1/15, 3/5)`. [Audit.lean](Audit.lean) checks exactly that both polynomials equal `cos t − 1/2` and that the second trace score is strictly larger. This is a polynomial collision, not an isospectral pair.

## The formal statement and its scope

For `T U : Triangle`, [TriangleTrace.variational_rigidity](TriangleTrace.lean#L127-L134) proves:

```lean
(∀ r : ℝ, T.multiplicity r = U.multiplicity r) →
  ∃ F : Plane ≃ᵃⁱ[ℝ] Plane, F '' T.domain = U.domain
```

`Plane` is the complex plane with its Euclidean metric. A [Triangle](TriangleTrace/SCSides.lean) is a counterclockwise noncollinear triple. The theorem `orient` shows that every noncollinear triple admits this labeling. The domain is the interior of the convex hull. The conclusion gives a real affine isometry of the entire plane, so it allows reflections and fixes scale.

[Multiplicity](TriangleTrace/Sobolev.lean#L97-L108) is the real dimension of the solution space of

```math
\int_T \nabla u\cdot\nabla v\,dx = r\int_{\partial T} (\gamma u)(\gamma v)\,ds
\qquad\text{for every }v\in H^1(T),\quad u\in H^1(T).
```

Lean proves finite dimensionality at every real `r`, including simplicity of zero. The boundary parameter runs from 0 to 1 at speed `L`, the perimeter. Thus `L` times the boundary inner product in `variational` uses ordinary arclength on all three sides. The area measure is Lebesgue measure. The space `H1` is the closure in three L² spaces of the value, gradient and boundary restriction of functions of class C¹ near the closed triangle. [sobolev_iff and value_injective](TriangleTrace/WeakGradient.lean#L163-L185) identify this space with exactly the L² functions whose distributional gradient lies in L². The value determines the gradient and trace uniquely.

**The eigenbasis is a consequence of the forward problem.** The intermediate predicate [Spectrum](TriangleTrace/Weak.lean#L24-L39) asks for an ordered sequence starting at zero and a complete orthonormal basis of real traces satisfying the Cartesian weak equations. For each triangle, Lean constructs such a basis and proves:

```lean
T.Spectrum σ ↔ Enumerates T.multiplicity σ
```

[Enumerates](TriangleTrace/Enumeration.lean#L15-L21) means a nondecreasing list in bijection with all pairs `(r, j)` for `0 ≤ j < T.multiplicity r`, matching the first coordinate. [exists_spectrum](TriangleTrace/Enumeration.lean#L115-L116) proves existence for every triangle. [spectrum_iff](TriangleTrace/Identification.lean#L62-L75) proves the equivalence in both directions. Only the list is common; the basis choices are independent. Neither the list nor the bases are additional hypotheses of `variational_rigidity`.

Lean proves equality of the perimeters and the characteristic polynomials from the spectra. It follows [Appendix A](direct.tex) without assuming any high-frequency theorem. For a shorter written proof one may instead cite [Krymski et al., Theorem 1.16](https://arxiv.org/abs/2004.03881v2); see also [Dryden et al., Theorem 2.4 and Eq. (3)](https://research.chalmers.se/publication/553901/file/553901_Fulltext.pdf).

## What Lean proves

| Result | Where to start |
| --- | --- |
| Integration by parts on the triangle and two trace estimates identify the Sobolev norm. Inward mollification gives the converse from distributional derivatives. | [Gauss](TriangleTrace/Gauss.lean), [Sobolev](TriangleTrace/Sobolev.lean), [Lift](TriangleTrace/Lift.lean), [Estimates](TriangleTrace/Estimates.lean), [Mollify](TriangleTrace/Mollify.lean), [WeakGradient](TriangleTrace/WeakGradient.lean) |
| Midpoint estimates on convex cells yield compactness of the trace. The Robin operator gives completeness and finite multiplicities. | [Poincare](TriangleTrace/Poincare.lean), [Rellich](TriangleTrace/Rellich.lean), [Robin](TriangleTrace/Robin.lean), [Modes](TriangleTrace/Modes.lean) |
| The variational and Cartesian spectra agree including every multiplicity. | [Enumeration](TriangleTrace/Enumeration.lean), [Identification](TriangleTrace/Identification.lean) |
| The Schwarz–Christoffel primitive maps the upper half-plane bijectively to the actual triangle, with the prescribed boundary correspondence and inverse normal derivative. | [SCPrimitive](TriangleTrace/SCPrimitive.lean), [SCStrip](TriangleTrace/SCStrip.lean), [SCSides](TriangleTrace/SCSides.lean), [SCImage](TriangleTrace/SCImage.lean), [SCInverse](TriangleTrace/SCInverse.lean) |
| Testing the Cartesian eigenproblem with inward dilates gives the harmonic moment equations. The trace operator and its eigenvectors follow by duality. | `Triangle.Spectrum.harmonic` in [Bridge](TriangleTrace/Bridge.lean), [Tests](TriangleTrace/Tests.lean), [Angular](TriangleTrace/Angular.lean), [Complete](TriangleTrace/Complete.lean), [Dual](TriangleTrace/Dual.lean) |
| The two-triangle ordered reciprocal sum converges to the difference of explicit scores, with no polynomial hypothesis. | `Triangle.Spectrum.trace` in [TriangleTrace.lean](TriangleTrace.lean), [Harmonics](TriangleTrace/Harmonics.lean), [Abel](TriangleTrace/Abel.lean), [Comparison](TriangleTrace/Comparison.lean), [Trace](TriangleTrace/Trace.lean) |
| A rank-one integral handles the corners. The diagonal sum off the constant mode equals the integrated diagonal minus the double mean. | [Chart](TriangleTrace/Chart.lean), [Corner](TriangleTrace/Corner.lean), [Kernel](TriangleTrace/Kernel.lean) |
| The real-line integrals give the score, using interlacing for points on one side and a contour identity for different sides. | `kernel_score` in [TriangleTrace.lean](TriangleTrace.lean), [Cayley](TriangleTrace/Cayley.lean), [Selberg](TriangleTrace/Selberg.lean), [Boundary](TriangleTrace/Boundary.lean), [Contour](TriangleTrace/Contour.lean) |
| Individual reciprocal sums diverge. Their relative limit forces the same perimeter. Long blocks give a lower bound on spectral density. | `Triangle.Spectrum.perimeter_eq` in [TriangleTrace.lean](TriangleTrace.lean), [Slots](TriangleTrace/Slots.lean), [Density](TriangleTrace/Density.lean) |
| Boundary tests give six ray equations. The scalar strip equation fixes the vertex phases, and rescaling bounds the transforms uniformly. | [Green](TriangleTrace/Green.lean), [Scalar](TriangleTrace/Scalar.lean), [Phase](TriangleTrace/Phase.lean), [Propagation](TriangleTrace/Propagation.lean), [Envelope](TriangleTrace/Envelope.lean) |
| Shifted Fourier samples preserve the dimension of each limiting cluster. The determinant vanishes to at least that order. | [Samples](TriangleTrace/Samples.lean), [Mesh](TriangleTrace/Mesh.lean), [Resonance](TriangleTrace/Resonance.lean), [Independence](TriangleTrace/Independence.lean), [Scattering](TriangleTrace/Scattering.lean), [Vanishing](TriangleTrace/Vanishing.lean), [Clusters](TriangleTrace/Clusters.lean) |
| Repeated Rolle and zero spacing rule out a nonzero polynomial difference. | `Triangle.Spectrum.characteristic_eq` in [TriangleTrace.lean](TriangleTrace.lean), [Rolle](TriangleTrace/Rolle.lean), [Spacing](TriangleTrace/Spacing.lean), [Inverse](TriangleTrace/Inverse.lean) |
| The score increases strictly under spreading. The two invariants recover the angle multiset, and the common perimeter then gives congruence. | [Score](TriangleTrace/Score.lean), [Geometry](TriangleTrace/Geometry.lean), [Polynomial](TriangleTrace/Polynomial.lean), [Recovery](TriangleTrace/Recovery.lean), [Plane](TriangleTrace/Plane.lean) |

Lean proves the two-triangle trace formula (5) directly. The disk comparison and the general Lipschitz-domain argument in the paper are alternative derivations. The formal route in Section 6 needs neither a disk eigenproblem nor an assumed trace formula.

## Reproduce the checks

Run from the repository root with [Elan](https://github.com/leanprover/elan) on the path. Lean and mathlib are pinned to v4.37.0. The cache command fetches the compiled dependencies. For a fresh build of this library, start without `.lake/build`.

```sh
export LEAN_NUM_THREADS=2
lake exe cache get TriangleTrace
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v TriangleTrace
```

The clean build succeeded and `leanchecker` replayed all 87 library modules. [Audit.lean](Audit.lean) prints the geometry, measures, Sobolev space, weak gradient, multiplicities, spectral predicates and theorem statements. All 61 calls to `#print axioms` returned the same three standard axioms. In particular:

```text
'TriangleTrace.Triangle.sobolev_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TriangleTrace.Triangle.value_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'TriangleTrace.Triangle.exists_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'TriangleTrace.Triangle.spectrum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TriangleTrace.variational_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To recheck the proof terms, export the rigidity theorem and the separate existence and identification results with their transitive dependencies (about 479 MiB). Use the following tools from the Linux Lean distribution. The path in [nanoda.json](nanoda.json) matches `out` below; its axiom allowlist contains exactly the three names above.

```sh
bin="$(lean --print-prefix)/bin"
out=.lake/build/spectral_rigidity.ndjson
lake env leanexport TriangleTrace -- \
  TriangleTrace.variational_rigidity \
  TriangleTrace.Triangle.exists_spectrum TriangleTrace.Triangle.spectrum_iff \
  TriangleTrace.Triangle.sobolev_iff TriangleTrace.Triangle.value_injective > "$out"
"$bin/leanchecker-paranoid" --from-export "$out"
"$bin/nanoda_bin" nanoda.json
LEAN_NUM_THREADS=1 "$bin/lean4lean" --import "$out"
```

All three export checks succeeded. `lean4lean` checked 62,375 declarations including dependencies. To rebuild the paper with references resolved, run `pdflatex -halt-on-error PAPER.tex` twice.

## Provenance

Version 2.0.0 eliminates the forward Sobolev eigenbasis assumption from v1.0.0, verifying `variational_rigidity` directly from equality of $H^1$ Steklov eigenspace dimensions (88 Lean files, 12,373 lines, Lean 4.37.0, standard axioms only; replayed by `leanchecker-paranoid`, `nanoda_bin`, and `lean4lean` on 62,375 declarations). An AI coding agent operated by Ali Uyar assisted with mathematical development, Lean formalization, and exposition. Independent human peer review is pending.
