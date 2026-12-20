module

public import TriangleTrace.SCSides
public import TriangleTrace.Harmonics

/-! The ordinary weak problem in Cartesian coordinates. The first integral
identity defines the weak gradient and the trace together. The second one
is the Steklov equation. Complex tests package two real test functions. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open Complex (I)

namespace TriangleTrace.Triangle

def dx (f : Plane → ℂ) (z : Plane) := fderiv ℝ f z 1
def dy (f : Plane → ℂ) (z : Plane) := fderiv ℝ f z I

variable (T : Triangle)

/-- `u` is real and `v` represents ∂ₓu + i∂ᵧu. `e` is the trace at normalized
arclength. The measure on the actual sides is `L ds`. -/
def WeakMode (σ : ℝ) (e : BoundarySpace) : Prop :=
  ∃ (u : Plane → ℝ) (v : Plane → ℂ),
    MemLp u 2 (volume.restrict T.domain) ∧ MemLp v 2 (volume.restrict T.domain) ∧
    (∀ f : Plane → ℂ, (∀ z ∈ T.hull, ContDiffAt ℝ 1 f z) →
      (∫ z in T.domain, v z * f z + u z * (dx f z + I * dy f z)) =
        T.L * ∫ s, (e s : ℂ) * (f (T.path s) * T.normal s) ∂ds) ∧
    ∀ f : Plane → ℂ, (∀ z ∈ T.hull, ContDiffAt ℝ 1 f z) →
      (∫ z in T.domain, (v z).re * dx f z + (v z).im * dy f z) =
        T.L * (σ : ℂ) * ∫ s, (e s : ℂ) * f (T.path s) ∂ds

/-- Ordered eigenvalues with an orthonormal basis of traces in unweighted
boundary L². No conformal coordinate or high-frequency condition occurs. -/
def Spectrum (σ : ℕ → ℝ) : Prop :=
  σ 0 = 0 ∧ 0 < σ 1 ∧ Monotone σ ∧
  ∃ e : HilbertBasis ℕ ℝ BoundarySpace, (∀ᵐ s ∂ds, e 0 s = 1) ∧
    ∀ j : ℕ, T.WeakMode (σ (j + 1)) (e (j + 1))

private lemma partials {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    dx f z = deriv f z ∧ dy f z = I * deriv f z := by
  rw [dx, dy, (hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact ⟨one_mul _, rfl⟩

variable {T} {σ : ℝ} {e : BoundarySpace}

theorem WeakMode.green (he : T.WeakMode σ e) {f : Plane → ℂ}
    (hf : ∀ z ∈ T.hull, AnalyticAt ℂ f z) :
    (∫ s, (e s : ℂ) * (deriv f (T.path s) * T.normal s) ∂ds) =
      σ * ∫ s, (e s : ℂ) * f (T.path s) ∂ds := by
  obtain ⟨u, v, -, -, h₁, h₂⟩ := he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr T.pos.ne')
  rw [← mul_assoc, ← h₁ (deriv f) (fun z hz => (hf z hz).deriv.contDiffAt.restrict_scalars ℝ),
    ← h₂ f (fun z hz => (hf z hz).contDiffAt.restrict_scalars ℝ)]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro z hz
  have h := hf z (interior_subset hz)
  dsimp only
  rw [(partials h).1, (partials h).2, (partials h.deriv).1, (partials h.deriv).2,
    ← mul_assoc I I, Complex.I_mul_I, neg_one_mul, add_neg_cancel, mul_zero, add_zero,
    ← mul_assoc _ I, ← add_mul, Complex.re_add_im]

end TriangleTrace.Triangle
