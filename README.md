# The Steklov spectrum determines a Euclidean triangle

**Preprint:** [PAPER.pdf](PAPER.pdf) ([PAPER.tex](PAPER.tex), [direct.tex](direct.tex)) · **DOI:** [10.5281/zenodo.25438628](https://doi.org/10.5281/zenodo.25438628) · **Web:** [aliuyar.dev](https://aliuyar.dev/math/steklov-rigidity-euclidean-triangles/)

The paper gives an affirmative proof for nondegenerate Euclidean triangles with unweighted arclength on the entire boundary. It counts eigenvalues with multiplicity and allows reflections. Independent human review is pending.

The characteristic polynomial can agree for arbitrarily many different triangles. After normalizing the perimeter, a relative trace of the inverse Steklov operator strictly increases when two angles spread apart at fixed sum. Sections 4 and 5 show why this separates **every** ambiguity of the polynomial. [Audit.lean](Audit.lean) checks the exact polynomial collision and strict trace-score inequality in Dryden et al., Example 3.3 with `n = 5`.

## The formal statement and its scope

Start with `TriangleTrace.spectral_rigidity` in [TriangleTrace.lean](TriangleTrace.lean). For `T U : Triangle` and `σ : ℕ → ℝ` it proves:

```lean
T.Spectrum σ → U.Spectrum σ → ∃ F : Plane ≃ᵃⁱ[ℝ] Plane, F '' T.domain = U.domain
```

`Plane` is the complex plane with its Euclidean metric. A [Triangle](TriangleTrace/SCSides.lean) is a counterclockwise noncollinear triple. The theorem `orient` shows that every noncollinear triple admits this labeling. The domain is the interior of the convex hull. The conclusion gives a real affine isometry of the entire plane, so it allows reflections and fixes scale.

[Triangle.Spectrum](TriangleTrace/Weak.lean#L24-L39) requires the ordered list with a complete orthonormal basis of real traces of weak Steklov modes, starting with the constant 1. **Only the list is common.** The two integral identities in `WeakMode` specify the weak gradient and trace by integration by parts, then the Steklov equation. They use Cartesian coordinates, ordinary area, and arclength on all three sides. The parameter measure `ds` has mass one; the boundary path has speed `L`, and both right sides include that factor.

**Why the basis supplies no extra inverse data.** For each triangle separately the compact trace theorem and the spectral theorem give such a basis. The trace maps each positive eigenspace bijectively onto the corresponding boundary eigenspace. Each occurrence in the list thus accounts for one basis vector, with no choice shared across triangles. This step uses a theorem about the forward problem: completeness would not follow from listing eigenvalues of an arbitrary operator. Sections 2.1 and 6 prove the identification with the usual Sobolev spectrum using classical results. The Lean implication starts at `Spectrum`; it does not itself prove existence for every triangle or that identification.

Lean proves equality of the perimeters and the characteristic polynomials from the spectra. It follows [Appendix A](direct.tex) without assuming any high-frequency theorem. For a shorter written proof one may instead cite [Krymski et al., Theorem 1.16](https://arxiv.org/abs/2004.03881v2); see also [Dryden et al., Theorem 2.4 and Eq. (3)](https://research.chalmers.se/publication/553901/file/553901_Fulltext.pdf).

## What Lean proves

| Result | Where to start |
| --- | --- |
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

The formal proof subtracts two triangles directly. The paper also gives the equivalent normalization relative to a disk. No trace formula or value of the score is a hypothesis.

## Reproduce the checks

Run from this directory with [Elan](https://github.com/leanprover/elan) on the path. Lean and mathlib are pinned to v4.37.0. The cache command fetches the compiled dependencies.

```sh
export LEAN_NUM_THREADS=2
lake exe cache get TriangleTrace
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v TriangleTrace
```

The audit prints the domain, measure, boundary path, spectral predicate, theorem statements and axiom lists. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The last command replays all 75 library modules. To check the main theorem and its transitive dependencies from an export (about 446 MiB), use the following tools from the Linux Lean distribution:

```sh
bin="$(lean --print-prefix)/bin"
out=.lake/build/spectral_rigidity.ndjson
lake env leanexport TriangleTrace -- TriangleTrace.spectral_rigidity > "$out"
"$bin/leanchecker-paranoid" --from-export "$out"
"$bin/nanoda_bin" nanoda.json
LEAN_NUM_THREADS=1 "$bin/lean4lean" --import "$out"
```

All three export checks succeeded locally. `lean4lean` checked 59,941 declarations including dependencies. The kernel checks cover the formal statements as written. To build the paper with references resolved, run `pdflatex -halt-on-error PAPER.tex` twice.

## Provenance & Verification Notes

All Lean builds and export replays (`leanchecker`, `nanoda_bin`, `lean4lean` on 59,941 declarations) were executed on Linux under Lean 4.37.0 (76 Lean files, 10,337 lines, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). An AI coding agent operated by Ali Uyar assisted with the mathematical development, Lean formalization, and exposition. Independent human peer review is pending.
