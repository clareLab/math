module

public import B0055.Decomposition
public import B0055.Projection
public import B0169.FixedLength

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements B0169.FixedLength

open scoped Classical

section

variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem isMultilinearOn_comp_linearMap {d : ℕ} {B : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn B f) (φ : V' →ₗ[K] V) :
    IsMultilinearOn B (fun h => f fun i => φ (h i)) := by
  have e : ∀ (h : Fin d → V') (i : Fin d) (v : V'),
      (fun j => φ (update h i v j)) = update (fun j => φ (h j)) i (φ v) := by
    intro h i v
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  exact ⟨fun h h' hh => hf.eq_of_eqOn _ _ fun i hi => by rw [hh i hi],
    fun h i hi a b => by rw [e h i, e h i, e h i, _root_.map_add, hf.map_add _ i hi],
    fun h i hi c a => by rw [e h i, e h i, _root_.map_smul, hf.map_smul _ i hi]⟩

noncomputable def extendByZero {d : ℕ} (A : Finset (Fin d)) (y : A → V) : Fin d → V :=
  fun i => if h : i ∈ A then y ⟨i, h⟩ else 0

omit [Field K] [Module K V] in
theorem extendByZero_update {d : ℕ} (A : Finset (Fin d)) [DecidableEq A] (y : A → V) (i : A)
    (v : V) : extendByZero A (update y i v) = update (extendByZero A y) i.1 v := by
  funext j
  by_cases hj : j = i.1
  · subst hj
    simp [extendByZero, i.2]
  · rw [update_of_ne hj]
    by_cases hA : j ∈ A
    · have hne : (⟨j, hA⟩ : A) ≠ i := fun h => hj (by rw [← h])
      simp only [extendByZero, hA, ↓reduceDIte, update_of_ne hne]
    · simp only [extendByZero, hA, ↓reduceDIte]

omit [Field K] [Module K V] in
theorem extendByZero_eq {d : ℕ} (A : Finset (Fin d)) (h : Fin d → V) (i : Fin d) (hi : i ∈ A) :
    extendByZero A (fun j : A => h j) i = h i := by
  simp [extendByZero, hi]

noncomputable def multilinearMapOn {d : ℕ} {A : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn A f) : (A → V) →ₘₗ[K] K where
  toFun y := f (extendByZero A y)
  map_update_add' y i a b := by
    rw [extendByZero_update, extendByZero_update, extendByZero_update]
    exact hf.map_add _ i.1 i.2 a b
  map_update_smul' y i c a := by
    rw [extendByZero_update, extendByZero_update, smul_eq_mul]
    exact hf.map_smul _ i.1 i.2 c a

theorem multilinearMapOn_apply {d : ℕ} {A : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn A f) (h : Fin d → V) :
    multilinearMapOn hf (fun i => h i) = f h :=
  hf.eq_of_eqOn _ _ fun i hi => extendByZero_eq A h i hi

theorem partitionRankLE_of_decompOn {d : ℕ} {T : (Fin d → V) → K} {N : ℕ}
    (hT : DecompOn (Set.univ : Set V) univ T N) : ∃ r ≤ N, PartitionRankLE T r := by
  obtain ⟨ι, _, t, hc, ht, hT⟩ := hT
  let e := Fintype.equivFin ι
  have hB : ∀ a, ∃ B, B ∈ (t a).P := fun a =>
    card_pos.1 (by have := (ht a).2; omega : 0 < (t a).P.card)
  choose B hBP using hB
  have hBne : ∀ a, (B a).Nonempty := fun a => (ht a).1.part.nonempty _ (hBP a)
  have hBc : ∀ a, (B a)ᶜ.Nonempty := fun a => by
    obtain ⟨i, hi⟩ := exists_of_ssubset ((ht a).1.part.ssubset_of_two_le (ht a).2 (hBP a))
    exact ⟨i, mem_compl.2 hi.2⟩
  have hrest : ∀ a, IsMultilinearOn (B a)ᶜ
      (fun h => (t a).c * ∏ B' ∈ (t a).P.erase (B a), (t a).f B' h) := fun a => by
    have hP := ((ht a).1.part.erase (hBP a))
    rw [← compl_eq_univ_sdiff] at hP
    exact (IsMultilinearOn.prod hP fun B' hB' =>
      (ht a).1.form B' (mem_of_mem_erase hB')).const_mul _
  refine ⟨Fintype.card ι, hc, fun j => B (e.symm j),
    fun j => multilinearMapOn ((ht (e.symm j)).1.form _ (hBP (e.symm j))),
    fun j => multilinearMapOn (hrest (e.symm j)), fun j => ⟨hBne _, hBc _⟩, fun h => ?_⟩
  rw [hT h fun _ => Set.mem_univ _, ← Equiv.sum_comp e.symm]
  refine sum_congr rfl fun j _ => ?_
  rw [multilinearMapOn_apply, multilinearMapOn_apply, Term.eval_eq_mul_prod_erase _ (hBP _)]
  ring

end

def kernelSubmodule {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (L : Finset (Module.Dual K V)) : Submodule K V where
  carrier := kernel L
  add_mem' {a b} ha hb ℓ hℓ := by
    show ℓ (a + b) = 0
    rw [map_add, ha ℓ hℓ, hb ℓ hℓ, add_zero]
  zero_mem' ℓ _ := map_zero ℓ
  smul_mem' c {x} hx ℓ hℓ := by
    show ℓ (c • x) = 0
    rw [map_smul, hx ℓ hℓ, smul_zero]

theorem exists_decomposition_of_bound {e : ℕ} {bound : ℕ → ℕ}
    (hH : SymmetrisedProductsBound e bound) (hb : Monotone bound) {p : ℕ} [hp : Fact p.Prime]
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (o : Option ℕ) (ho : ∀ q ∈ o, q = p) (T : (Fin e → V) → ZMod p)
    (L : Finset (Module.Dual (ZMod p) V)) (N : ℕ) (hTm : IsMultilinearOn univ T)
    (hTs : IsSymmetricOn univ T)
    (hTc : ∀ q ∈ o, ∀ h : Fin e → V, (∀ i, h i ∈ kernel L) → ∀ A : Finset (Fin e),
      A.card = q → (∀ i ∈ A, ∀ j ∈ A, h i = h j) → T h = 0)
    (hT : DecompOn (kernel L) univ T N) :
    ∃ (L' : Finset (Module.Dual (ZMod p) V)) (Λ : Type) (_ : Fintype Λ)
      (g : Λ → Form (ZMod p) V) (c : (Λ → ℕ) → ZMod p),
      L ⊆ L' ∧ L'.card + Fintype.card Λ ≤ L.card + bound N ∧
      (∀ x, 2 ≤ (g x).1 ∧ (g x).1 < e ∧ IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn univ (g x).2 ∧ InClass o univ (g x).2) ∧
      ∀ h, (∀ i, h i ∈ kernel L') →
        T h = ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (e + 1)),
          c μ * symmetrisedProduct g μ h := by
  let W := kernelSubmodule L
  let TW : (Fin e → W) → ZMod p := fun h => T fun i => (h i : V)
  have hTWm : IsMultilinearOn univ TW := isMultilinearOn_comp_linearMap hTm W.subtype
  let TWm := toMultilinearMap TW hTWm
  have hsym : ∀ (σ : Equiv.Perm (Fin e)) (h : Fin e → W), TWm (h ∘ σ) = TWm h := fun σ h =>
    hTs σ (fun i hi => absurd (mem_univ i) hi) (fun i => (h i : V))
  have hTWd : DecompOn (Set.univ : Set W) univ TW N := by
    obtain ⟨ι, _, t, hc, ht, hT⟩ := hT
    refine ⟨ι, inferInstance, fun a => ⟨(t a).P, fun B h => (t a).f B fun i => (h i : V),
      (t a).c⟩, hc, fun a => ⟨⟨(ht a).1.part, fun B hB =>
        isMultilinearOn_comp_linearMap ((ht a).1.form B hB) W.subtype⟩, (ht a).2⟩,
      fun h _ => ?_⟩
    exact hT _ fun i => (h i).2
  obtain ⟨r, hrN, hPR⟩ := partitionRankLE_of_decompOn hTWd
  have hcl : ∀ q ∈ o, IsClassical p TWm := by
    intro q hq A h hA hconst
    exact hTc q hq (fun i => (h i : V)) (fun i => (h i).2) A (hA.trans (ho q hq).symm)
      fun i hi j hj => by rw [hconst i hi j hj]
  obtain ⟨m, M, ℓ, k, S, c, hcount, hS, hScl, heq⟩ := hH p W TWm r hsym hPR
  obtain ⟨π, -, hπ0, hπid, -⟩ := exists_projection (K := ZMod p) L
  let πW : V →ₗ[ZMod p] W := LinearMap.codRestrict W π fun x ℓ hℓ => hπ0 ℓ hℓ x
  have hπW : ∀ x ∈ kernel L, (πW x : V) = x := fun x hx => hπid x hx
  let L' : Finset (Module.Dual (ZMod p) V) := L ∪ univ.image fun t => (ℓ t).comp πW
  let g : Fin M → Form (ZMod p) V := fun i => ⟨k i, fun y => S i fun j => πW (y j)⟩
  refine ⟨L', Fin M, inferInstance, g, c, subset_union_left, ?_, fun i => ⟨(hS i).1, (hS i).2.1,
    isMultilinearOn_comp_linearMap (isMultilinearOn_of_multilinearMap (S i)) πW,
    fun σ _ y => (hS i).2.2 σ fun j => πW (y j), ?_⟩, fun h hh => ?_⟩
  · have h2 : (univ.image fun t => (ℓ t).comp πW).card ≤ m :=
      card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    have h1 : L'.card ≤ L.card + m := (card_union_le _ _).trans (by omega)
    have h3 := hb hrN
    rw [Fintype.card_fin]
    omega
  · intro q hq A _ hA y hconst
    exact hScl (hcl q hq) i A (fun j => πW (y j)) (hA.trans (ho q hq)) fun a ha b hb => by
      rw [hconst a ha b hb]
  · have hhL : ∀ i, h i ∈ kernel L := fun i => kernel_anti subset_union_left (hh i)
    have hT1 : T h = TWm fun i => πW (h i) := by
      show T h = T fun i => (πW (h i) : V)
      congr 1
      funext i
      exact (hπW _ (hhL i)).symm
    have hker : ∀ j t, ℓ t (πW (h j)) = 0 := fun j t =>
      hh j _ (mem_union_right _ (mem_image.2 ⟨t, mem_univ _, rfl⟩))
    rw [hT1, heq _ hker]
    refine sum_congr (by ext μ; simp only [Fintype.mem_piFinset]) fun μ _ => ?_
    rw [symProd_eq]
    rfl

end B0169
