module

public import TriangleTrace.Transform

/-! Test the weak equation on the triangle against all holomorphic
exponentials. The same test, conjugated, gives the other orientation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
open Complex (I)

namespace TriangleTrace.Triangle

variable (T : Triangle) (e : BoundarySpace)

lemma split_integral {f : ℝ → ℂ} (i) (hf : Integrable f ds) :
    (∫ s, f s ∂ds) = (∫ s in T.arc i, f s) + (∫ s in T.arc (other i), f s) +
      ∫ s in T.arc (other (back i)), f s := by
  have h j := hf.mono_measure (T.arc_le j)
  rw [T.arc_decomposition i,integral_add_measure ((h i).add_measure (h _)) (h _),
    integral_add_measure (h _) (h _)]

lemma feed_int {g : ℂ → ℂ → ℂ} (hg : Continuous (Function.uncurry g)) :
    Integrable (fun s => (e s:ℂ) * g (T.path s) (T.tangent s)) ds := by
  have h (j) : Integrable (fun s => (e s:ℂ) * g (T.path s) (T.tangent s))
      (volume.restrict (T.arc j)) := by
    have hc : Continuous (fun s => g (T.vertexAt j + T.alongRay j s * T.velocityAt j)
        (sense j * T.velocityAt j)) := by
      have := T.along_cont j
      exact hg.comp (f := fun s => (T.vertexAt j + T.alongRay j s * T.velocityAt j,
        sense j * T.velocityAt j)) (by fun_prop)
    apply ((continuous_weight e hc).mono_measure (T.arc_le j)).congr
    filter_upwards [ae_restrict_mem (show MeasurableSet (T.arc j) from measurableSet_Ioo)] with s hs
    rw [(T.arc_path _ hs).1,(T.arc_path _ hs).2]
  conv => rhs; rw [T.arc_decomposition 0]
  exact ((h _).add_measure (h _)).add_measure (h _)

def probe (R : ℝ) (d a z : ℂ) := Complex.exp (I * R * d * (z-a))

def flux (R : ℝ) (d a : ℂ) (s : ℝ) :=
  (e s:ℂ) * (d * T.tangent s - 1) * probe R d a (T.path s)

lemma flux_on (R : ℝ) (d a : ℂ) (j) :
    (R:ℂ) * (∫ s in T.arc j, T.flux e R d a s) =
      (sense j * (d*T.velocityAt j) - 1) * probe R d a (T.vertexAt j) *
        T.transform e R j (d * T.velocityAt j) := by
  rw [transform, mul_left_comm _ (R:ℂ)]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  obtain ⟨h₁,h₂⟩ := T.arc_path j hs
  have hp : probe R d a (T.path s) =
      probe R d a (T.vertexAt j) * travel R (T.alongRay j s) (d*T.velocityAt j) := by
    rw [probe,h₁,probe,travel,← Complex.exp_add]; congr 1; ring
  rw [flux,hp,h₂]; ring

variable {T e} {σ : ℝ}

lemma WeakMode.balance_test (he : T.WeakMode σ e) (d a : ℂ) :
    ((T.L*σ:ℝ):ℂ) * (∫ s, T.flux e (T.L*σ) d a s ∂ds) = 0 := by
  let R := T.L*σ
  let f := probe R d a
  have hf : ∀ z ∈ T.hull, AnalyticAt ℂ f z := by intros; unfold f probe; fun_prop
  have hd (z) : deriv f z = f z * (I * R * d) := by
    unfold f probe
    simpa using (((hasDerivAt_id' z).sub_const a).const_mul (I*R*d)).cexp.deriv
  have hi := T.feed_int e (g := fun z v => d * v * f z) (by unfold Function.uncurry f probe; fun_prop)
  have hj := T.feed_int e (g := fun z _ => f z) (by unfold Function.uncurry f probe; fun_prop)
  have h : T.flux e R d a = fun s => (e s:ℂ) * (d * T.tangent s * f (T.path s)) -
      (e s:ℂ) * f (T.path s) := by funext s; unfold flux f; ring
  have hg := he.green hf
  have heq (s) : (e s:ℂ) * (deriv f (T.path s) * T.normal s) =
      (σ:ℂ) * ((e s:ℂ) * (d * T.tangent s * f (T.path s))) := by
    have hL := Complex.ofReal_ne_zero.mpr T.pos.ne'
    rw [hd,normal,show (R:ℂ) = T.L*(σ:ℂ) by simp [R]]
    field_simp; linear_combination -(e s:ℂ) * f (T.path s) * σ * d * T.tangent s * Complex.I_sq
  simp only [heq,integral_const_mul] at hg
  rw [h,integral_sub hi hj,Complex.ofReal_mul,mul_assoc,mul_sub,hg,sub_self,mul_zero]

lemma WeakMode.three (he : T.WeakMode σ e) (i : Ray) (u : ℂ) :
    let R := T.L*σ
    let F := T.transform e R
    let v := (if forward i then T.turnQ i else conj (T.turnQ i)) * u
    let w := (if forward i then T.farQ i else conj (T.farQ i)) * u
    (sense i * u - 1) * F i u + (-sense i * v - 1) * F (other i) v +
      (sense i * w - 1) * travel R (T.len i) u * F (other (back i)) w = 0 := by
  let R := T.L*σ
  let a := T.vertexAt i
  let d := u / T.velocityAt i
  have hd : d * T.velocityAt i = u := div_mul_cancel₀ _ (T.velocity_ne i)
  have hf : Integrable (T.flux e R d a) ds := by
    unfold flux; simp only [mul_assoc]
    exact T.feed_int e (g := fun z v => (d * v - 1) * probe R d a z)
      (by unfold Function.uncurry probe; fun_prop)
  have h₁ : probe R d a (T.vertexAt i) = 1 := by simp [probe,a]
  have h₂ : probe R d a (T.vertexAt (back i)) = travel R (T.len i) u := by
    rw [T.vertex_back, probe, travel, ← hd]
    unfold a; congr 1; ring
  have h : (R:ℂ) * (∫ s, T.flux e R d a s ∂ds) = 0 := he.balance_test d a
  rw [T.split_integral i hf,mul_add,mul_add,T.flux_on,T.flux_on,T.flux_on] at h
  simp only [T.vertex_other,h₁,h₂,T.velocity_other i,T.velocity_far i,← mul_assoc d,hd,
    sense_other,sense_back,neg_neg,mul_one,mul_comm u] at h
  exact h

theorem WeakMode.packet (he : T.WeakMode σ e) (he' : ‖e‖ = 1) (hR : 0 < T.L*σ) :
    Packet T (T.L*σ) (T.transform e (T.L*σ)) := by
  refine ⟨hR,T.transform_entire e _,T.transform_real e _,T.transform_bound e _ he' hR,
    T.transform_decay e _ he' hR,fun i w => ?_⟩
  unfold mismatch leg
  cases h : forward i
  · have hf := he.three i (-conj w)
    simp only [h, sense, Bool.false_eq_true, ite_false, neg_neg, neg_mul, one_mul, mul_neg,
      ← map_mul, T.transform_real,travel_conj] at hf
    have hg := congrArg (starRingEnd ℂ) hf
    simp only [map_add,map_sub,map_mul,map_one,map_zero,map_neg,starRingEnd_self_apply] at hg
    linear_combination hg
  · have hf := he.three i w
    simp only [h,sense,ite_true,one_mul] at hf
    linear_combination hf

end TriangleTrace.Triangle
