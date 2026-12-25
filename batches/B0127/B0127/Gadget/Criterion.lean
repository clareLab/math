module

public import B0060.Gadget.Criterion
public import B0127.Gadget.QaModel

@[expose] public section

namespace B0127

open Statements B0060.Statements B0060 Filter Topology
open scoped ComplexOrder

universe u

theorem tendsto_of_comp_snd {ι κ : Type u} {U : Ultrafilter ι} {V : Ultrafilter κ} {g : κ → ℝ}
    {l : Filter ℝ}
    (hg : Tendsto (fun p : ι × κ => g p.2) (prodUltrafilter U V : Filter (ι × κ)) l) :
    Tendsto g (V : Filter κ) l := by
  have hle : (((prodUltrafilter U V).map Prod.snd : Ultrafilter κ) : Filter κ) ≤ V := by
    rw [Ultrafilter.coe_map]
    exact le_of_le_of_eq (Filter.map_mono (Ultrafilter.of_le _))
      (Filter.map_snd_prod (U : Filter ι) (V : Filter κ))
  have heq : (prodUltrafilter U V).map Prod.snd = V := Ultrafilter.coe_le_coe.mp hle
  rw [← heq, Ultrafilter.coe_map, tendsto_map'_iff]
  exact hg

theorem qaModel.exists_commCopies_ne {ℬ 𝒟 : Type u} [CStarAlgebra ℬ] [CStarAlgebra 𝒟]
    (hℬ : qaModel ℬ) (h𝒟 : qaModel 𝒟) (X : 𝒟) (hX : X ≠ 0) :
    ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞) (ι : ℬ →⋆ₐ[ℂ] 𝒞) (ι' : 𝒟 →⋆ₐ[ℂ] 𝒞),
      qaModel 𝒞 ∧ (∀ b d, Commute (ι b) (ι' d)) ∧ ι' X ≠ 0 := by
  obtain ⟨-, φ, -⟩ := qaModel_iff.mp hℬ
  obtain ⟨-, ψ, hψ⟩ := qaModel_iff.mp h𝒟
  let φ' := φ.kronLeftHom ψ
  let ψ' := φ.kronRightHom ψ
  let κ := linftyCoordinateMap φ'.d
  let F : ℬ →⋆ₐ[ℂ] κ.Ultraproduct φ'.U := φ'.toUltraproduct κ
  let G : 𝒟 →⋆ₐ[ℂ] κ.Ultraproduct φ'.U := ψ'.toUltraproduct κ
  refine ⟨κ.Ultraproduct φ'.U, inferInstance, F, G, κ.ultraproduct_qaModel φ'.U,
    fun a b => ?_, fun h0 => hX (hψ X ?_)⟩
  · change κ.proj φ'.U (φ'.preimage κ a) * κ.proj φ'.U (ψ'.preimage κ b) =
      κ.proj φ'.U (ψ'.preimage κ b) * κ.proj φ'.U (φ'.preimage κ a)
    rw [← map_mul, ← map_mul, κ.proj_eq_iff, map_mul, map_mul, φ'.hom_preimage κ]
    have hb : κ.hom (ψ'.preimage κ b) = ψ'.f b := ψ'.hom_preimage κ b
    rw [hb]
    refine isNullAlong_of_eq_zero fun p => ?_
    exact sub_eq_zero.mpr (kronLeft_commute _ _ (φ.f a p.1) (ψ.f b p.2))
  · change κ.proj φ'.U (ψ'.preimage κ X) = 0 at h0
    rw [κ.proj_eq_zero_iff] at h0
    have hb : κ.hom (ψ'.preimage κ X) = ψ'.f X := ψ'.hom_preimage κ X
    rw [hb] at h0
    have h1 : Tendsto (fun p : φ.ι × ψ.ι => hsNormSq (kronRight (φ.d p.1) (ψ.d p.2) (ψ.f X p.2)))
        (prodUltrafilter φ.U ψ.U : Filter (φ.ι × ψ.ι)) (𝓝 0) := h0
    show Tendsto (fun j => hsNormSq (ψ.f X j)) (ψ.U : Filter ψ.ι) (𝓝 0)
    refine tendsto_of_comp_snd (U := φ.U) (h1.congr fun p => ?_)
    exact hsNormSq_kronRight _ _ (φ.pos p.1).ne' (ψ.f X p.2)

variable {σ : Signature} {A G : Struct σ} {orac : Bool}

theorem realize_of_isGadget_qa {x y : G.Dom} (hG : IsGadget qaModel.{u} orac A G x y) :
    ∀ (J : Type) [Fintype J], ∀ [DecidableEq J] (a b : (A.pow J).Dom),
      ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞), qaModel 𝒞 ∧
        ∃ φ : G.Dom → (A.pow J).Dom → 𝒞, IsQHom orac G (A.pow J) φ ∧ φ x a = 1 ∧ φ y b = 1 := by
  intro J _
  refine Fintype.induction_empty_option (P := fun J _ => ∀ [DecidableEq J] (a b : (A.pow J).Dom),
      ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞), qaModel 𝒞 ∧
        ∃ φ : G.Dom → (A.pow J).Dom → 𝒞, IsQHom orac G (A.pow J) φ ∧ φ x a = 1 ∧ φ y b = 1)
    ?_ ?_ ?_ J
  · intro α β _ e ih _ a b
    classical
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨𝒞, _, h𝒞, φ, hφ, hx, hy⟩ := ih (a ∘ e) (b ∘ e)
    refine ⟨𝒞, inferInstance, h𝒞, fun g c => φ g (c ∘ e), ?_, hx, hy⟩
    exact hφ.transport_target (A' := A.pow β) (Equiv.arrowCongr e (Equiv.refl A.Dom))
      (pow_equiv_rel A e)
  · intro _ a b
    exact ⟨PointAlg.{u}, inferInstance, qaModel_pointAlg, fun _ _ => 1, pow_empty_isQHom A, rfl,
      rfl⟩
  · intro α _ ih _ a b
    classical
    obtain ⟨𝒞₁, _, h𝒞₁, φ, hφ, hx, hy⟩ := ih (fun j => a (some j)) (fun j => b (some j))
    obtain ⟨ℬ, _, hℬ, π, hπ, hπx, hπy⟩ := hG.1 (a none) (b none)
    obtain ⟨𝒞, _, ι, ι', h𝒞, hc⟩ := qaModel.exists_commCopies h𝒞₁ hℬ
    refine ⟨𝒞, inferInstance, h𝒞, fun g c => ι (φ g fun j => c (some j)) * ι' (π g (c none)),
      ⟨fun g c => ?_, fun g => ?_, fun R t ht s hs => ?_, fun ho R t ht i k c c' => ?_⟩, ?_, ?_⟩
    · exact ((hφ.proj g _).map ι).mul ((hπ.proj g _).map ι') (hc _ _)
    · show ∑ c : (Option α → A.Dom), ι (φ g fun j => c (some j)) * ι' (π g (c none)) = 1
      refine (Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ => A.Dom)) _
        (fun q : A.Dom × (α → A.Dom) => ι (φ g q.2) * ι' (π g q.1)) fun c => rfl).trans ?_
      rw [Fintype.sum_prod_type]
      have h1 : ∑ c : (α → A.Dom), ι (φ g c) = 1 := by
        have h2 := congrArg ι (hφ.sum_eq_one g)
        rw [map_sum, map_one] at h2
        exact h2
      simp only [← Finset.sum_mul, h1, one_mul]
      rw [← map_sum, hπ.sum_eq_one, map_one]
    · rw [prod_ofFn_mul_of_commute (fun k => ι (φ (t k) fun j => s k (some j)))
        (fun k => ι' (π (t k) (s k none))) fun k l => hc _ _]
      have hs' : ¬ ∀ j : Option α, (fun i => s i j) ∈ A.rel R := hs
      push Not at hs'
      obtain ⟨j, hj⟩ := hs'
      cases j with
      | none =>
        rw [list_prod_ofFn_map ι', hπ.forbid ht hj, map_zero, mul_zero]
      | some j =>
        have hj' : (fun i j' => s i (some j')) ∉ (A.pow α).rel R := fun h => hj (h j)
        rw [list_prod_ofFn_map ι, hφ.forbid ht hj', map_zero, zero_mul]
    · have h1 := (hφ.2.2.2 ho R t ht i k (fun j => c (some j)) (fun j => c' (some j))).map ι
      have h2 := (hπ.2.2.2 ho R t ht i k (c none) (c' none)).map ι'
      exact (h1.mul_right (hc _ _)).mul_left ((hc _ _).symm.mul_right h2)
    · show ι (φ x fun j => a (some j)) * ι' (π x (a none)) = 1
      rw [hx, hπx, map_one, map_one, one_mul]
    · show ι (φ y fun j => b (some j)) * ι' (π y (b none)) = 1
      rw [hy, hπy, map_one, map_one, one_mul]

theorem classical_of_hasGadget_qa (h : HasGadget qaModel.{u} orac A) (J : Type)
    [Fintype J] [DecidableEq J] (𝒟 : Type u) [CStarAlgebra 𝒟] (h𝒟 : qaModel 𝒟)
    (p : (A.pow J).Dom → A.Dom → 𝒟) (hp : IsQHom orac (A.pow J) A p) : IsClassical p := by
  classical
  obtain ⟨G, x, y, hG⟩ := h
  intro w a w' b
  by_contra hne
  have hX : p w a * p w' b - p w' b * p w a ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  obtain ⟨𝒞₁, _, h𝒞₁, φ, hφ, hx, hy⟩ := realize_of_isGadget_qa hG J w w'
  obtain ⟨𝒞, _, ι, ι', h𝒞, hc, hX'⟩ := qaModel.exists_commCopies_ne h𝒞₁ h𝒟 _ hX
  have hΦ := IsQHom.comp (hφ.map ι) (hp.map ι') fun _ _ _ _ => hc _ _
  have hcomm := hG.2 𝒞 h𝒞 _ hΦ a b
  have hxa : QComp (fun g c => ι (φ g c)) (fun c d => ι' (p c d)) x a = ι' (p w a) :=
    sum_mul_of_eq_one (fun c => (hφ.proj x c).map ι) (by rw [← map_sum, hφ.sum_eq_one, map_one])
      (by rw [hx, map_one]) _
  have hyb : QComp (fun g c => ι (φ g c)) (fun c d => ι' (p c d)) y b = ι' (p w' b) :=
    sum_mul_of_eq_one (fun c => (hφ.proj y c).map ι) (by rw [← map_sum, hφ.sum_eq_one, map_one])
      (by rw [hy, map_one]) _
  apply hX'
  rw [map_sub, map_mul, map_mul, ← hxa, ← hyb, hcomm.eq, sub_self]

end B0127
