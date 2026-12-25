module

public import B0127.Ultraproduct.Null

@[expose] public section

namespace B0127

open Statements B0060.Statements Filter Topology
open scoped ComplexOrder

universe u v

structure UltraproductHom (𝒜 : Type u) [CStarAlgebra 𝒜] where
  ι : Type v
  U : Ultrafilter ι
  d : ι → ℕ
  f : 𝒜 → (i : ι) → Mat (d i)
  pos : ∀ i, 0 < d i
  bdd : ∀ a, IsBoundedFamily (f a)
  map_one : IsNullAlong U d (f 1 - 1)
  map_add : ∀ a b, IsNullAlong U d (f (a + b) - (f a + f b))
  map_smul : ∀ (c : ℂ) a, IsNullAlong U d (f (c • a) - c • f a)
  map_mul : ∀ a b, IsNullAlong U d (f (a * b) - f a * f b)
  map_star : ∀ a, IsNullAlong U d (f (star a) - star (f a))

variable {𝒜 : Type u} [CStarAlgebra 𝒜]

theorem qaModel_iff : qaModel 𝒜 ↔ Nontrivial 𝒜 ∧
    ∃ φ : UltraproductHom.{u, u} 𝒜, ∀ a, IsNullAlong φ.U φ.d (φ.f a) → a = 0 := by
  constructor
  · rintro ⟨hnt, ι, U, d, f, hd, hb, h1, hadd, hsmul, hmul, hstar, hf⟩
    exact ⟨hnt, ⟨ι, U, d, f, hd, hb, h1, hadd, hsmul, hmul, hstar⟩, hf⟩
  · rintro ⟨hnt, ⟨ι, U, d, f, hd, hb, h1, hadd, hsmul, hmul, hstar⟩, hf⟩
    exact ⟨hnt, ι, U, d, f, hd, hb, h1, hadd, hsmul, hmul, hstar, hf⟩

namespace UltraproductHom

variable (φ : UltraproductHom 𝒜)

theorem tendsto_limUnder (a : 𝒜) :
    Tendsto (fun i => ntrace (φ.f a i)) (φ.U : Filter φ.ι)
      (𝓝 (limUnder (φ.U : Filter φ.ι) fun i => ntrace (φ.f a i))) :=
  tendsto_nhds_limUnder ((φ.bdd a).exists_tendsto_ntrace φ.U)

theorem limUnder_eq {a : 𝒜} {z : ℂ}
    (h : Tendsto (fun i => ntrace (φ.f a i)) (φ.U : Filter φ.ι) (𝓝 z)) :
    (limUnder (φ.U : Filter φ.ι) fun i => ntrace (φ.f a i)) = z :=
  tendsto_nhds_unique (φ.tendsto_limUnder a) h

noncomputable def trace : 𝒜 →ₗ[ℂ] ℂ where
  toFun a := limUnder (φ.U : Filter φ.ι) fun i => ntrace (φ.f a i)
  map_add' a b := by
    refine φ.limUnder_eq (tendsto_ntrace_of_null_sub (φ.map_add a b) ?_)
    refine ((φ.tendsto_limUnder a).add (φ.tendsto_limUnder b)).congr fun i => ?_
    rw [Pi.add_apply, ntrace_add]
  map_smul' c a := by
    refine φ.limUnder_eq (tendsto_ntrace_of_null_sub (φ.map_smul c a) ?_)
    refine ((φ.tendsto_limUnder a).const_mul c).congr fun i => ?_
    rw [Pi.smul_apply, ntrace_smul]

theorem tendsto_trace (a : 𝒜) :
    Tendsto (fun i => ntrace (φ.f a i)) (φ.U : Filter φ.ι) (𝓝 (φ.trace a)) :=
  φ.tendsto_limUnder a

theorem trace_eq {a : 𝒜} {z : ℂ}
    (h : Tendsto (fun i => ntrace (φ.f a i)) (φ.U : Filter φ.ι) (𝓝 z)) : φ.trace a = z :=
  φ.limUnder_eq h

theorem null_mul_sub (a b : 𝒜) : IsNullAlong φ.U φ.d (φ.f (a * b) - φ.f a * φ.f b) :=
  φ.map_mul a b

theorem null_star_mul_self (a : 𝒜) :
    IsNullAlong φ.U φ.d (φ.f (star a * a) - star (φ.f a) * φ.f a) := by
  have h2 : IsNullAlong φ.U φ.d (φ.f (star a) * φ.f a - star (φ.f a) * φ.f a) :=
    IsNullAlong.mul_sub_mul (φ.map_star a) (by simpa using isNullAlong_zero)
      (φ.bdd a).star (φ.bdd a)
  have h := (φ.map_mul (star a) a).add h2
  rwa [sub_add_sub_cancel] at h

theorem tendsto_hsNormSq (a : 𝒜) :
    Tendsto (fun i => hsNormSq (φ.f a i)) (φ.U : Filter φ.ι)
      (𝓝 (φ.trace (star a * a)).re) := by
  have h : Tendsto (fun i => ntrace ((star (φ.f a) * φ.f a) i)) (φ.U : Filter φ.ι)
      (𝓝 (φ.trace (star a * a))) := by
    have h1 := tendsto_ntrace_of_null_sub
      (by simpa using (φ.null_star_mul_self a).neg) (φ.tendsto_trace (star a * a))
    exact h1
  have h2 := (Complex.continuous_re.tendsto _).comp h
  refine h2.congr fun i => ?_
  simp only [Function.comp_apply, Pi.mul_apply, Pi.star_apply, ntrace_star_mul_self,
    Complex.ofReal_re]

theorem im_trace_star_mul_self (a : 𝒜) : (φ.trace (star a * a)).im = 0 := by
  have h : Tendsto (fun i => ntrace ((star (φ.f a) * φ.f a) i)) (φ.U : Filter φ.ι)
      (𝓝 (φ.trace (star a * a))) :=
    tendsto_ntrace_of_null_sub (by simpa using (φ.null_star_mul_self a).neg)
      (φ.tendsto_trace (star a * a))
  have h2 := (Complex.continuous_im.tendsto _).comp h
  have h3 : Tendsto (fun _ : φ.ι => (0 : ℝ)) (φ.U : Filter φ.ι)
      (𝓝 (φ.trace (star a * a)).im) := by
    refine h2.congr fun i => ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.star_apply, ntrace_star_mul_self,
      Complex.ofReal_im]
  exact (tendsto_nhds_unique h3 tendsto_const_nhds)

theorem isTracialState : IsTracialState φ.trace := by
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · refine φ.trace_eq (tendsto_ntrace_of_null_sub φ.map_one ?_)
    exact tendsto_const_nhds.congr fun i => (ntrace_one (φ.pos i).ne').symm
  · rw [Complex.nonneg_iff]
    refine ⟨ge_of_tendsto (φ.tendsto_hsNormSq a)
      (Eventually.of_forall fun i => hsNormSq_nonneg _), (φ.im_trace_star_mul_self a).symm⟩
  · have hab : Tendsto (fun i => ntrace (φ.f (a * b) i)) (φ.U : Filter φ.ι)
        (𝓝 (φ.trace (b * a))) := by
      refine tendsto_ntrace_of_null_sub (φ.map_mul a b) ?_
      have h := tendsto_ntrace_of_null_sub (by simpa using (φ.map_mul b a).neg)
        (φ.tendsto_trace (b * a))
      refine h.congr fun i => ?_
      simp only [Pi.mul_apply]
      exact ntrace_mul_comm _ _
    exact φ.trace_eq hab

theorem null_of_trace_eq_zero {a : 𝒜} (h : φ.trace (star a * a) = 0) :
    IsNullAlong φ.U φ.d (φ.f a) := by
  have h1 := φ.tendsto_hsNormSq a
  rwa [h, Complex.zero_re] at h1

end UltraproductHom

theorem qaModel.faithfulTraceModel {𝒜 : Type u} [CStarAlgebra 𝒜] (h : qaModel 𝒜) :
    faithfulTraceModel 𝒜 := by
  obtain ⟨hnt, φ, hφ⟩ := qaModel_iff.mp h
  exact ⟨hnt, φ.trace, φ.isTracialState, fun a ha => hφ a (φ.null_of_trace_eq_zero ha)⟩

end B0127
