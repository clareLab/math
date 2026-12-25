module

public import B0060.Gadget.Criterion

@[expose] public section

namespace B0127

open B0060 B0060.Statements
open scoped ComplexOrder

universe u v

theorem exists_commCopies_ne_faithful (ℬ : Type u) (𝒟 : Type v) [CStarAlgebra ℬ]
    [CStarAlgebra 𝒟] (hℬ : faithfulTraceModel ℬ) (h𝒟 : faithfulTraceModel 𝒟) (X : 𝒟)
    (hX : X ≠ 0) :
    ∃ (𝒞 : Type (max u v)) (_ : CStarAlgebra 𝒞) (ι : ℬ →⋆ₐ[ℂ] 𝒞) (ι' : 𝒟 →⋆ₐ[ℂ] 𝒞),
      faithfulTraceModel 𝒞 ∧ (∀ b d, Commute (ι b) (ι' d)) ∧ ι' X ≠ 0 := by
  let _ := CStarAlgebra.spectralOrder ℬ
  let _ := CStarAlgebra.spectralOrderedRing ℬ
  let _ := CStarAlgebra.spectralOrder 𝒟
  let _ := CStarAlgebra.spectralOrderedRing 𝒟
  obtain ⟨_, τ, hτ, -⟩ := hℬ
  obtain ⟨_, ρ, hρ, hρf⟩ := h𝒟
  obtain ⟨f, hf⟩ := exists_posMap_of_tracialState τ hτ
  obtain ⟨g, hg⟩ := exists_posMap_of_tracialState ρ hρ
  have hf1 : f 1 = 1 := by rw [hf]; exact hτ.1
  have hg1 : g 1 = 1 := by rw [hg]; exact hρ.1
  have htf : ∀ a b, f (a * b) = f (b * a) := fun a b => by rw [hf, hf]; exact hτ.2.2 a b
  have htg : ∀ a b, g (a * b) = g (b * a) := fun a b => by rw [hg, hg]; exact hρ.2.2 a b
  have hgX : g (star X * X) ≠ 0 := by
    rw [hg]
    exact fun h => hX (hρf X h)
  exact ⟨copiesAlg f g, inferInstance, leftHom f g, rightHom f g,
    ⟨copiesAlg_nontrivial hf1 hg1, productState f g, productState_faithful_tracial hf1 hg1 htf htg⟩,
    leftHom_commute, rightHom_ne_zero hf1 X hgX⟩

variable {σ : Signature} {A G : Struct σ} {orac : Bool}

theorem realize_of_isGadget_faithful {x y : G.Dom}
    (hG : IsGadget faithfulTraceModel.{u} orac A G x y) :
    ∀ (J : Type) [Fintype J], ∀ [DecidableEq J] (a b : (A.pow J).Dom),
      ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞), faithfulTraceModel 𝒞 ∧
        ∃ φ : G.Dom → (A.pow J).Dom → 𝒞, IsQHom orac G (A.pow J) φ ∧ φ x a = 1 ∧ φ y b = 1 := by
  intro J _
  refine Fintype.induction_empty_option (P := fun J _ => ∀ [DecidableEq J] (a b : (A.pow J).Dom),
      ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞), faithfulTraceModel 𝒞 ∧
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
    exact ⟨PointAlg.{u}, inferInstance, pointAlg_mem.2.1, fun _ _ => 1, pow_empty_isQHom A, rfl,
      rfl⟩
  · intro α _ ih _ a b
    classical
    obtain ⟨𝒞₁, _, h𝒞₁, φ, hφ, hx, hy⟩ := ih (fun j => a (some j)) (fun j => b (some j))
    obtain ⟨ℬ, _, hℬ, π, hπ, hπx, hπy⟩ := hG.1 (a none) (b none)
    obtain ⟨𝒞, _, ι, ι', h𝒞, hc⟩ := exists_commCopies ModelClass.faithfulTrace 𝒞₁ ℬ h𝒞₁ hℬ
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

theorem classical_of_hasGadget_faithful (h : HasGadget faithfulTraceModel.{u} orac A) (J : Type)
    [Fintype J] [DecidableEq J] (𝒟 : Type u) [CStarAlgebra 𝒟] (h𝒟 : faithfulTraceModel 𝒟)
    (p : (A.pow J).Dom → A.Dom → 𝒟) (hp : IsQHom orac (A.pow J) A p) : IsClassical p := by
  classical
  obtain ⟨G, x, y, hG⟩ := h
  intro w a w' b
  by_contra hne
  have hX : p w a * p w' b - p w' b * p w a ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  obtain ⟨𝒞₁, _, h𝒞₁, φ, hφ, hx, hy⟩ := realize_of_isGadget_faithful hG J w w'
  obtain ⟨𝒞, _, ι, ι', h𝒞, hc, hX'⟩ := exists_commCopies_ne_faithful 𝒞₁ 𝒟 h𝒞₁ h𝒟 _ hX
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
