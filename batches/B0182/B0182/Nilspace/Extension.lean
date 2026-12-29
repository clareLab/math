module

public import B0058.Structure.Bundle
public import B0058.Nilspace.Criterion
public import B0063.Extension.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace Function

theorem isDiscreteCubeMorphism_insertNth {n : ℕ} (i : Fin (n + 1)) :
    IsDiscreteCubeMorphism
      (fun w : Fin n → Fin 2 => Fin.insertNth (α := fun _ => Fin 2) i 0 w) := by
  refine IsDiscreteCubeMorphism.of_forall fun x => ?_
  by_cases hx : x = i
  · subst hx
    exact Or.inl ⟨0, fun w => by simp⟩
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hx
    exact Or.inr ⟨j, fun y => y, fun w => by simp [← hj]⟩

theorem insertNth_zero_ne_one {n : ℕ} (i : Fin (n + 1)) (w : Fin n → Fin 2) :
    Fin.insertNth (α := fun _ => Fin 2) i 0 w ≠ 1 := by
  intro h
  have := congrFun h i
  simp at this

theorem exists_isDegreeLT_lift {ι A : Type*} [Fintype ι] [AddCommGroup A] {B : AddSubgroup A}
    {r : ℕ} {d : (ι → Fin 2) → A ⧸ B} (hd : IsDegreeLT ι r d) :
    ∃ d' : (ι → Fin 2) → A, IsDegreeLT ι r d' ∧ ∀ v, (d' v : A ⧸ B) = d v := by
  classical
  obtain ⟨a, ha, hda⟩ := hd
  choose a' ha' using fun S => QuotientAddGroup.mk_surjective (a S)
  let b : Finset ι → A := fun S => if r ≤ S.card then 0 else a' S
  have hb : ∀ S, ((b S : A) : A ⧸ B) = a S := by
    intro S
    by_cases hS : r ≤ S.card
    · simp [b, hS, ha S hS]
    · simp [b, hS, ha' S]
  refine ⟨monomialSum b, ⟨b, fun S hS => by simp [b, hS], fun v => rfl⟩, fun v => ?_⟩
  rw [hda v]
  change QuotientAddGroup.mk' B (monomialSum b v) = monomialSum a v
  simp only [monomialSum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · rw [QuotientAddGroup.mk'_apply, hb S]
  · exact map_zero _

section Extension

variable {X F : Type*} {N : Nilspace X} {m : ℕ} {hk : N.IsStep (m + 1)}
  {B : AddSubgroup (N.StructureGroup m hk)} {M : Nilspace F} {φ : X → F}
  {δ : X → N.StructureGroup m hk ⧸ B}

theorem exists_eq_extension (hM : ∀ n, M.cube n = (fun c => φ ∘ c) '' N.cube n)
    (hφ : ∀ (τ : N.StructureGroup m hk) x, φ (τ +ᵥ x) = φ x)
    (hδ : ∀ (τ : N.StructureGroup m hk) x, δ (τ +ᵥ x) = (τ : N.StructureGroup m hk ⧸ B) + δ x)
    (y : F × (N.StructureGroup m hk ⧸ B)) : ∃ x, (φ x, δ x) = y := by
  have h0 : (fun _ : Fin 0 → Fin 2 => y.1) ∈ M.cube 0 := M.cube_zero _
  rw [hM] at h0
  obtain ⟨c, -, hc⟩ := h0
  obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective (y.2 - δ (c Fin.elim0))
  refine ⟨τ +ᵥ c Fin.elim0, Prod.ext ?_ ?_⟩
  · change φ (τ +ᵥ c Fin.elim0) = y.1
    rw [hφ]
    exact congrFun hc Fin.elim0
  · change δ (τ +ᵥ c Fin.elim0) = y.2
    rw [hδ, hτ, sub_add_cancel]

variable (N m hk B φ δ) in
def extensionCubeStructure : CubeStructure (F × (N.StructureGroup m hk ⧸ B)) where
  cube n := (fun c v => (φ (c v), δ (c v))) '' N.cube n

theorem extension_corner_completion (hM : ∀ n, M.cube n = (fun c => φ ∘ c) '' N.cube n)
    (hφ : ∀ (τ : N.StructureGroup m hk) x, φ (τ +ᵥ x) = φ x)
    (hδ : ∀ (τ : N.StructureGroup m hk) x, δ (τ +ᵥ x) = (τ : N.StructureGroup m hk ⧸ B) + δ x)
    (hH : ∀ n, ∀ c₁ ∈ N.cube n, ∀ c₂ ∈ N.cube n, φ ∘ c₁ = φ ∘ c₂ →
      IsDegreeLT (Fin n) (m + 2) fun v => δ (c₁ v) - δ (c₂ v))
    (n : ℕ) (c : (Fin (n + 1) → Fin 2) → F × (N.StructureGroup m hk ⧸ B))
    (hc : ∀ i : Fin (n + 1), (fun w => c (Fin.insertNth i 0 w)) ∈
      (extensionCubeStructure N m hk B φ δ).cube n) :
    ∃ c' ∈ (extensionCubeStructure N m hk B φ δ).cube (n + 1), ∀ v, v ≠ 1 → c' v = c v := by
  choose d hd hdc using hc
  have hface : ∀ i : Fin (n + 1), (fun w => (c (Fin.insertNth i 0 w)).1) ∈ M.cube n := by
    intro i
    rw [hM]
    refine ⟨d i, hd i, funext fun w => ?_⟩
    have := congrFun (hdc i) w
    simp only at this
    simp [← this]
  obtain ⟨e, he, heL⟩ := M.corner_completion n (fun v => (c v).1) hface
  rw [hM] at he
  obtain ⟨c₀, hc₀, rfl⟩ := he
  have ht : 1 ≤ m + 1 := by omega
  let a : (Fin (n + 1) → Fin 2) → N.StructureGroup m hk ⧸ B := fun v => (c v).2 - δ (c₀ v)
  have haface : ∀ i : Fin (n + 1), (fun w => a (Fin.insertNth i 0 w)) ∈
      (B0063.degreeNilspace (N.StructureGroup m hk ⧸ B) (m + 1) ht).cube n := by
    intro i
    rw [B0063.mem_degreeNilspace_cube_iff]
    have hc₀i : (fun w => c₀ (Fin.insertNth i 0 w)) ∈ N.cube n :=
      N.comp_mem _ (isDiscreteCubeMorphism_insertNth i) c₀ hc₀
    have hφi : φ ∘ d i = φ ∘ fun w => c₀ (Fin.insertNth i 0 w) := by
      funext w
      have h1 := congrFun (hdc i) w
      have h2 := heL _ (insertNth_zero_ne_one i w)
      simp only [Function.comp_apply] at h1 h2 ⊢
      rw [h2, ← h1]
    have h := hH n (d i) (hd i) _ hc₀i hφi
    convert h using 1
    funext w
    have h1 := congrFun (hdc i) w
    simp only at h1
    simp only [a, ← h1]
  obtain ⟨a', ha', ha'a⟩ := Nilspace.corner_completion
    (B0063.degreeNilspace (N.StructureGroup m hk ⧸ B) (m + 1) ht) n a haface
  rw [B0063.mem_degreeNilspace_cube_iff] at ha'
  obtain ⟨b, hb, hba⟩ := exists_isDegreeLT_lift ha'
  have hc₁ : (fun v => b v +ᵥ c₀ v) ∈ N.cube (n + 1) := by
    classical
    exact mem_cubeOn_fin.1 (vadd_mem_of_isDegreeLT (mem_cubeOn_fin.2 hc₀) hb)
  refine ⟨_, ⟨_, hc₁, rfl⟩, fun v hv => Prod.ext ?_ ?_⟩
  · change φ (b v +ᵥ c₀ v) = (c v).1
    rw [hφ]
    exact heL v hv
  · change δ (b v +ᵥ c₀ v) = (c v).2
    rw [hδ, hba, ha'a v hv, sub_add_cancel]

variable (N m hk B φ δ M) in
def extensionNilspace (hM : ∀ n, M.cube n = (fun c => φ ∘ c) '' N.cube n)
    (hφ : ∀ (τ : N.StructureGroup m hk) x, φ (τ +ᵥ x) = φ x)
    (hδ : ∀ (τ : N.StructureGroup m hk) x, δ (τ +ᵥ x) = (τ : N.StructureGroup m hk ⧸ B) + δ x)
    (hH : ∀ n, ∀ c₁ ∈ N.cube n, ∀ c₂ ∈ N.cube n, φ ∘ c₁ = φ ∘ c₂ →
      IsDegreeLT (Fin n) (m + 2) fun v => δ (c₁ v) - δ (c₂ v)) :
    Nilspace (F × (N.StructureGroup m hk ⧸ B)) where
  toCubeStructure := extensionCubeStructure N m hk B φ δ
  comp_mem := by
    rintro p q f hf _ ⟨c, hc, rfl⟩
    exact ⟨c ∘ f, N.comp_mem f hf c hc, rfl⟩
  ergodic := by
    intro c
    choose x hx using fun v => exists_eq_extension hM hφ hδ (c v)
    exact ⟨x, N.ergodic x, funext fun v => hx v⟩
  corner_completion := extension_corner_completion hM hφ hδ hH

theorem extensionNilspace_isStep (hM : ∀ n, M.cube n = (fun c => φ ∘ c) '' N.cube n)
    (hMk : M.IsStep m)
    (hφ : ∀ (τ : N.StructureGroup m hk) x, φ (τ +ᵥ x) = φ x)
    (hδ : ∀ (τ : N.StructureGroup m hk) x, δ (τ +ᵥ x) = (τ : N.StructureGroup m hk ⧸ B) + δ x)
    (hH : ∀ n, ∀ c₁ ∈ N.cube n, ∀ c₂ ∈ N.cube n, φ ∘ c₁ = φ ∘ c₂ →
      IsDegreeLT (Fin n) (m + 2) fun v => δ (c₁ v) - δ (c₂ v)) :
    (extensionNilspace N m hk B M φ δ hM hφ hδ hH).IsStep (m + 1) := by
  rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ h
  have hm₁ : φ ∘ c₁ ∈ M.cube (m + 2) := by rw [hM]; exact ⟨c₁, hc₁, rfl⟩
  have hm₂ : φ ∘ c₂ ∈ M.cube (m + 2) := by rw [hM]; exact ⟨c₂, hc₂, rfl⟩
  have hφe : φ ∘ c₁ = φ ∘ c₂ := hMk.eq (by simp) (mem_cubeOn_fin.2 hm₁) (mem_cubeOn_fin.2 hm₂)
    fun v hv => congrArg Prod.fst (h v hv)
  have ht : 1 ≤ m + 1 := by omega
  have hD := hH _ c₁ hc₁ c₂ hc₂ hφe
  rw [← B0063.mem_degreeNilspace_cube_iff (ht := ht)] at hD
  have h0 : (fun _ : Fin (m + 2) → Fin 2 => (0 : N.StructureGroup m hk ⧸ B)) ∈
      (B0063.degreeNilspace (N.StructureGroup m hk ⧸ B) (m + 1) ht).cube (m + 2) :=
    mem_cubeOn_fin.1 (const_mem_cubeOn 0)
  have hD0 := B0063.isStep_degreeNilspace ht _ hD _ h0 fun v hv => by
    have := congrArg Prod.snd (h v hv)
    simp only at this
    simp [this]
  funext v
  by_cases hv : v = 1
  · subst hv
    refine Prod.ext (congrFun hφe 1) ?_
    have := congrFun hD0 1
    exact sub_eq_zero.1 this
  · exact h v hv

end Extension

end B0182
