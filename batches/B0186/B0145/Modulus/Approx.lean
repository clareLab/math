module

public import B0038.Blocks.Free

@[expose] public section

namespace B0145.Modulus

open Module B0038

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

def Approx (α β : Prop) (A B : Module.End k V) (a b : ℕ) : Prop :=
  ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ (α → IsUnit A') ∧ (β → IsUnit B') ∧
    rk (A - A') ≤ a ∧ rk (B - B') ≤ b

variable {α β : Prop}

theorem Approx.mono {A B : Module.End k V} {a b a' b' : ℕ} (h : Approx α β A B a b)
    (ha : a ≤ a') (hb : b ≤ b') : Approx α β A B a' b' := by
  obtain ⟨A', B', c, uA, uB, hA, hB⟩ := h
  exact ⟨A', B', c, uA, uB, hA.trans ha, hB.trans hb⟩

theorem rk_sub_le_add [FiniteDimensional k V] (A A₀ A' : Module.End k V) :
    rk (A₀ - A') ≤ rk (A₀ - A) + rk (A - A') := by
  rw [← sub_add_sub_cancel A₀ A A']
  exact rk_add_le _ _

theorem Approx.perturb [FiniteDimensional k V] {A B : Module.End k V} {a b : ℕ}
    (h : Approx α β A B a b) (A₀ B₀ : Module.End k V) :
    Approx α β A₀ B₀ (rk (A₀ - A) + a) (rk (B₀ - B) + b) := by
  obtain ⟨A', B', c, uA, uB, hA, hB⟩ := h
  exact ⟨A', B', c, uA, uB, (rk_sub_le_add A A₀ A').trans (Nat.add_le_add_left hA _),
    (rk_sub_le_add B B₀ B').trans (Nat.add_le_add_left hB _)⟩

theorem approx_one [FiniteDimensional k V] (A B : Module.End k V) :
    Approx α β A B (finrank k V) (finrank k V) :=
  ⟨1, 1, rfl, fun _ => isUnit_one, fun _ => isUnit_one, rk_le_finrank_dom _,
    rk_le_finrank_dom _⟩

theorem approx_of_commute [FiniteDimensional k V] {A B : Module.End k V} (h : A * B = B * A)
    (hα : α → IsUnit A) (hβ : β → IsUnit B) : Approx α β A B 0 0 :=
  ⟨A, B, h, hα, hβ, by rw [sub_self, rk_zero], by rw [sub_self, rk_zero]⟩

theorem rk_comp_sub_le [FiniteDimensional k V] {Z W : Submodule k V} (h : IsCompl Z W)
    (A : Module.End k V) (A₁ : Module.End k Z) :
    rk (A ∘ₗ Z.subtype - Z.subtype ∘ₗ A₁) ≤ defect A Z + rk (compress h A - A₁) := by
  have e : A ∘ₗ Z.subtype - Z.subtype ∘ₗ A₁ =
      (A ∘ₗ Z.subtype - Z.subtype ∘ₗ compress h A) + Z.subtype ∘ₗ (compress h A - A₁) := by
    rw [LinearMap.comp_sub]
    abel
  rw [e]
  exact (rk_add_le _ _).trans (add_le_add (rk_sub_compress h A).le (rk_comp_le_right _ _))

theorem approx_two [FiniteDimensional k V] {Z₁ Z₂ C W₁ W₂ : Submodule k V}
    (h12 : Disjoint Z₁ Z₂) (hC : IsCompl (Z₁ ⊔ Z₂) C) (h₁ : IsCompl Z₁ W₁)
    (h₂ : IsCompl Z₂ W₂) {A B : Module.End k V} {a₁ b₁ a₂ b₂ : ℕ}
    (H₁ : Approx α β (compress h₁ A) (compress h₁ B) a₁ b₁)
    (H₂ : Approx α β (compress h₂ A) (compress h₂ B) a₂ b₂) :
    Approx α β A B (defect A Z₁ + a₁ + (defect A Z₂ + a₂) + finrank k C)
      (defect B Z₁ + b₁ + (defect B Z₂ + b₂) + finrank k C) := by
  obtain ⟨g₁, g₂, gC⟩ := isCompl_three h12 hC
  obtain ⟨A₁, B₁, c₁, uA₁, uB₁, hA₁, hB₁⟩ := H₁
  obtain ⟨A₂, B₂, c₂, uA₂, uB₂, hA₂, hB₂⟩ := H₂
  refine ⟨dsum g₁ g₂ gC A₁ A₂, dsum g₁ g₂ gC B₁ B₂, dsum_mul_comm g₁ g₂ gC c₁ c₂,
    fun h => isUnit_dsum g₁ g₂ gC (uA₁ h) (uA₂ h),
    fun h => isUnit_dsum g₁ g₂ gC (uB₁ h) (uB₂ h), ?_, ?_⟩
  · have e₁ := rk_comp_sub_le h₁ A A₁
    have e₂ := rk_comp_sub_le h₂ A A₂
    have e := rk_sub_dsum_le_comp g₁ g₂ gC A A₁ A₂
    omega
  · have e₁ := rk_comp_sub_le h₁ B B₁
    have e₂ := rk_comp_sub_le h₂ B B₂
    have e := rk_sub_dsum_le_comp g₁ g₂ gC B B₁ B₂
    omega

section Family

variable {ι : Type*} (Y : ι → Submodule k V) (C : Submodule k V)

def blockMap (F : ∀ i, Module.End k (Y i)) : Module.End k (((i : ι) → Y i) × C) :=
  (LinearMap.pi fun i => F i ∘ₗ LinearMap.proj i).prodMap LinearMap.id

theorem blockMap_apply (F : ∀ i, Module.End k (Y i)) (x : ((i : ι) → Y i) × C) :
    blockMap Y C F x = (fun i => F i (x.1 i), x.2) := rfl

theorem blockMap_mul (F G : ∀ i, Module.End k (Y i)) :
    blockMap Y C F * blockMap Y C G = blockMap Y C fun i => F i * G i :=
  LinearMap.ext fun _ => rfl

theorem blockMap_one : blockMap Y C (fun i => (1 : Module.End k (Y i))) = 1 :=
  LinearMap.ext fun _ => rfl

theorem isUnit_blockMap {F : ∀ i, Module.End k (Y i)} (hF : ∀ i, IsUnit (F i)) :
    IsUnit (blockMap Y C F) := by
  refine ⟨⟨blockMap Y C F, blockMap Y C fun i => ((hF i).unit⁻¹ : (Module.End k (Y i))ˣ),
    ?_, ?_⟩, rfl⟩
  · rw [blockMap_mul, ← blockMap_one Y C]
    congr 1
    funext i
    exact (hF i).mul_val_inv
  · rw [blockMap_mul, ← blockMap_one Y C]
    congr 1
    funext i
    exact (hF i).val_inv_mul

variable [Fintype ι]

def sumMap : ((i : ι) → Y i) × C →ₗ[k] V :=
  LinearMap.coprod (∑ i, (Y i).subtype ∘ₗ LinearMap.proj i) C.subtype

theorem sumMap_apply (x : ((i : ι) → Y i) × C) : sumMap Y C x = ∑ i, (x.1 i : V) + x.2 := by
  simp [sumMap, LinearMap.coprod_apply]

theorem sumMap_surjective (hC : IsCompl (⨆ i, Y i) C) : Function.Surjective (sumMap Y C) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hC.sup_eq_top]
  refine sup_le (iSup_le fun i y hy => ⟨(Pi.single i ⟨y, hy⟩, 0), ?_⟩)
    fun c hc => ⟨(0, ⟨c, hc⟩), ?_⟩
  · rw [sumMap_apply]
    change ∑ j, ((Pi.single i (⟨y, hy⟩ : Y i) : (j : ι) → Y j) j : V) + ((0 : C) : V) = y
    rw [Submodule.coe_zero, add_zero,
      Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  · simp [sumMap_apply]

variable [FiniteDimensional k V]

theorem sumMap_bijective (hdir : finrank k ↥(⨆ i, Y i) = ∑ i, finrank k (Y i))
    (hC : IsCompl (⨆ i, Y i) C) : Function.Bijective (sumMap Y C) := by
  have hdim : finrank k (((i : ι) → Y i) × C) = finrank k V := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, ← hdir,
      Submodule.finrank_add_eq_of_isCompl hC]
  have hs := sumMap_surjective Y C hC
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hs, hs⟩

theorem approx_family (W : ι → Submodule k V)
    (hdir : finrank k ↥(⨆ i, Y i) = ∑ i, finrank k (Y i)) (hC : IsCompl (⨆ i, Y i) C)
    (h : ∀ i, IsCompl (Y i) (W i)) {A B : Module.End k V} (a b : ι → ℕ)
    (H : ∀ i, Approx α β (compress (h i) A) (compress (h i) B) (a i) (b i)) :
    Approx α β A B (∑ i, (defect A (Y i) + a i) + finrank k C)
      (∑ i, (defect B (Y i) + b i) + finrank k C) := by
  choose A₁ B₁ c uA uB hA hB using H
  set e := LinearEquiv.ofBijective (sumMap Y C) (sumMap_bijective Y C hdir hC)
  have he : ∀ x, e x = sumMap Y C x := fun _ => rfl
  have key : ∀ (F : Module.End k V) (F₁ : ∀ i, Module.End k (Y i)),
      rk (F - e.conjAlgEquiv k (blockMap Y C F₁)) ≤
        ∑ i, rk (F ∘ₗ (Y i).subtype - (Y i).subtype ∘ₗ F₁ i) + finrank k C := by
    intro F F₁
    have eq : (F - e.conjAlgEquiv k (blockMap Y C F₁)) ∘ₗ sumMap Y C =
        ∑ i, (F ∘ₗ (Y i).subtype - (Y i).subtype ∘ₗ F₁ i) ∘ₗ
          (LinearMap.proj i ∘ₗ LinearMap.fst k ((i : ι) → Y i) C) +
        (F ∘ₗ C.subtype - C.subtype) ∘ₗ LinearMap.snd k ((i : ι) → Y i) C := by
      refine LinearMap.ext fun x => ?_
      have hx : e.conjAlgEquiv k (blockMap Y C F₁) (sumMap Y C x) =
          sumMap Y C (blockMap Y C F₁ x) := by
        rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← he,
          LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]
        rfl
      rw [LinearMap.comp_apply, LinearMap.sub_apply, hx, sumMap_apply, sumMap_apply,
        blockMap_apply, LinearMap.add_apply, LinearMap.sum_apply]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Submodule.subtype_apply,
        LinearMap.coe_proj, Function.eval, LinearMap.fst_apply, LinearMap.snd_apply, map_add,
        map_sum, Finset.sum_sub_distrib]
      abel
    rw [← rk_comp_of_surjective (sumMap Y C) _ (sumMap_surjective Y C hC), eq]
    refine (rk_add_le _ _).trans (add_le_add ((rk_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => rk_comp_le_left _ _))
      ((rk_comp_le_left _ _).trans (rk_le_finrank_dom _)))
  refine ⟨e.conjAlgEquiv k (blockMap Y C A₁), e.conjAlgEquiv k (blockMap Y C B₁), ?_,
    fun hα => (isUnit_blockMap Y C fun i => uA i hα).map _,
    fun hβ => (isUnit_blockMap Y C fun i => uB i hβ).map _, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, blockMap_mul, blockMap_mul]
    congr 2
    funext i
    exact c i
  · refine (key A A₁).trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _)
    exact (rk_comp_sub_le (h i) A (A₁ i)).trans (Nat.add_le_add_left (hA i) _)
  · refine (key B B₁).trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _)
    exact (rk_comp_sub_le (h i) B (B₁ i)).trans (Nat.add_le_add_left (hB i) _)

end Family

end

end B0145.Modulus
