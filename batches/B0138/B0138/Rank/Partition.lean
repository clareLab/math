module

public import B0055.Terms

@[expose] public section

namespace B0138

open Finset Function B0055

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

noncomputable def extendSubset (A : Finset (Fin d)) (z : A → V) : Fin d → V :=
  fun i => if h : i ∈ A then z ⟨i, h⟩ else 0

theorem extendSubset_update (A : Finset (Fin d)) [DecidableEq A] (z : A → V) (i : A) (x : V) :
    extendSubset A (update z i x) = update (extendSubset A z) i x := by
  funext j
  by_cases hj : j ∈ A
  · by_cases hji : (⟨j, hj⟩ : A) = i
    · subst hji
      simp [extendSubset, hj]
    · have hji' : j ≠ i := fun h => hji (Subtype.ext h)
      rw [Function.update_of_ne hji']
      simp only [extendSubset, hj, ↓reduceDIte]
      rw [Function.update_of_ne hji]
  · have hji : j ≠ i := fun h => hj (h ▸ i.2)
    rw [Function.update_of_ne hji]
    simp [extendSubset, hj]

theorem isMultilinearOn_univ {s : ℕ} (g : (Fin s → V) →ₘₗ[K] K) : IsMultilinearOn univ ⇑g where
  eq_of_eqOn h h' hh := by rw [funext fun i => hh i (mem_univ i)]
  map_add h i _ a b := g.map_update_add h i a b
  map_smul h i _ c a := by rw [g.map_update_smul, smul_eq_mul, RingHom.id_apply]

noncomputable def IsMultilinearOn.toMultilinearMap {A : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn A f) : (A → V) →ₘₗ[K] K where
  toFun z := f (extendSubset A z)
  map_update_add' z i x y := by
    simp only [extendSubset_update]
    exact hf.map_add _ i i.2 x y
  map_update_smul' z i c x := by
    simp only [extendSubset_update, smul_eq_mul]
    exact hf.map_smul _ i i.2 c x

theorem IsMultilinearOn.toMultilinearMap_apply {A : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn A f) (h : Fin d → V) :
    IsMultilinearOn.toMultilinearMap hf (fun i => h i) = f h := by
  show f (extendSubset A fun i => h i) = f h
  refine hf.eq_of_eqOn _ _ fun i hi => ?_
  simp [extendSubset, hi]

theorem partitionRankLE_of_split {T : (Fin d → V) → K} {r : ℕ} (A : Fin r → Finset (Fin d))
    (fa fb : Fin r → (Fin d → V) → K) (hA : ∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty)
    (ha : ∀ j, IsMultilinearOn (A j) (fa j)) (hb : ∀ j, IsMultilinearOn (A j)ᶜ (fb j))
    (hT : ∀ h, T h = ∑ j, fa j h * fb j h) : Statements.PartitionRankLE T r := by
  refine ⟨A, fun j => IsMultilinearOn.toMultilinearMap (ha j),
    fun j => IsMultilinearOn.toMultilinearMap (hb j), hA,
    fun h => ?_⟩
  rw [hT]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsMultilinearOn.toMultilinearMap_apply (ha j),
    IsMultilinearOn.toMultilinearMap_apply (hb j)]

theorem Term.exists_split {t : Term K V d} (ht : t.IsValid univ)
    (h2 : 2 ≤ t.P.card) : ∃ (A : Finset (Fin d)) (fa fb : (Fin d → V) → K),
      (A.Nonempty ∧ Aᶜ.Nonempty) ∧ IsMultilinearOn A fa ∧ IsMultilinearOn Aᶜ fb ∧
      ∀ h, t.eval h = fa h * fb h := by
  obtain ⟨A, hA⟩ : t.P.Nonempty := card_pos.1 (by omega)
  obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne h2 A
  have hAc : Aᶜ.Nonempty := by
    obtain ⟨i, hi⟩ := ht.part.nonempty B hB
    exact ⟨i, mem_compl.2 fun hiA => hBA (ht.part.eq_of_mem hB hA hi hiA)⟩
  have hpart : IsPartition Aᶜ (t.P.erase A) := by
    have := ht.part.erase hA
    rwa [← compl_eq_univ_sdiff] at this
  refine ⟨A, fun h => t.c * t.f A h, fun h => ∏ B ∈ t.P.erase A, t.f B h,
    ⟨ht.part.nonempty A hA, hAc⟩, (ht.form A hA).const_mul t.c,
    IsMultilinearOn.prod hpart fun B hB => ht.form B (mem_of_mem_erase hB), fun h => ?_⟩
  rw [t.eval_eq_mul_prod_erase hA]

theorem partitionRankLE_of_decompOn (hd : 2 ≤ d) {T : (Fin d → V) → K} {N : ℕ}
    (hT : DecompOn Set.univ univ T N) : Statements.PartitionRankLE T N := by
  obtain ⟨ι, _, t, hc, ht, hT⟩ := hT
  choose A fa fb hA ha hb he using fun a => Term.exists_split (ht a).1 (ht a).2
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let A' : Fin N → Finset (Fin d) := fun j => if hj : (j : ℕ) < n then A (e.symm ⟨j, hj⟩) else {i0}
  let fa' : Fin N → (Fin d → V) → K := fun j =>
    if hj : (j : ℕ) < n then fa (e.symm ⟨j, hj⟩) else 0
  let fb' : Fin N → (Fin d → V) → K := fun j =>
    if hj : (j : ℕ) < n then fb (e.symm ⟨j, hj⟩) else 0
  refine partitionRankLE_of_split A' fa' fb' (fun j => ?_) (fun j => ?_) (fun j => ?_)
    (fun h => ?_)
  · by_cases hj : (j : ℕ) < n
    · simp only [A', hj, ↓reduceDIte]; exact hA _
    · simp only [A', hj, ↓reduceDIte]
      exact ⟨singleton_nonempty _, ⟨i1, by simp [hi01.symm]⟩⟩
  · by_cases hj : (j : ℕ) < n
    · simp only [A', fa', hj, ↓reduceDIte]; exact ha _
    · simp only [A', fa', hj, ↓reduceDIte]; exact IsMultilinearOn.zero
  · by_cases hj : (j : ℕ) < n
    · simp only [A', fb', hj, ↓reduceDIte]; exact hb _
    · simp only [A', fb', hj, ↓reduceDIte]; exact IsMultilinearOn.zero
  · rw [hT h (fun _ => Set.mem_univ _)]
    let F' : ℕ → K := fun j => if hj : j < n then (t (e.symm ⟨j, hj⟩)).eval h else 0
    have hG : ∀ j : Fin N, fa' j h * fb' j h = F' j := by
      intro j
      by_cases hj : (j : ℕ) < n
      · simp only [fa', fb', F', hj, ↓reduceDIte]
        rw [he]
      · simp only [fa', fb', F', hj, ↓reduceDIte, Pi.zero_apply, zero_mul]
    have hF' : ∀ i : Fin n, F' i = (t (e.symm i)).eval h := by
      intro i
      simp only [F', i.isLt, ↓reduceDIte, Fin.eta]
    simp only [hG]
    rw [Fin.sum_univ_eq_sum_range F' N, ← Finset.sum_subset (Finset.range_mono hc)
      fun j _ hj => by simp only [F', show ¬j < n from fun h' => hj (mem_range.2 h'),
        ↓reduceDIte], ← Fin.sum_univ_eq_sum_range F' n]
    simp only [hF']
    exact (e.symm.sum_comp fun a => (t a).eval h).symm

theorem partitionRankLE_congr {T T' : (Fin d → V) → K} {r : ℕ}
    (hT : Statements.PartitionRankLE T r) (h : ∀ x, T x = T' x) :
    Statements.PartitionRankLE T' r := by
  have : T = T' := funext h
  exact this ▸ hT

theorem partitionRankLE_mono (hd : 2 ≤ d) {T : (Fin d → V) → K} {r r' : ℕ}
    (hT : Statements.PartitionRankLE T r) (hr : r ≤ r') : Statements.PartitionRankLE T r' :=
  partitionRankLE_of_decompOn hd ((decompOn_of_partitionRankLE hT Set.univ).mono hr)

theorem decompOn_of_sum_mul {ι : Type} [Fintype ι] {T : (Fin d → V) → K}
    (A : ι → Finset (Fin d)) (fa fb : ι → (Fin d → V) → K)
    (hA : ∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty) (ha : ∀ j, IsMultilinearOn (A j) (fa j))
    (hb : ∀ j, IsMultilinearOn (A j)ᶜ (fb j)) (hT : ∀ h, T h = ∑ j, fa j h * fb j h) :
    DecompOn Set.univ univ T (Fintype.card ι) := by
  let t : ι → Term K V d := fun j =>
    ⟨{A j, (A j)ᶜ}, fun B => if B = A j then fa j else fb j, 1⟩
  refine ⟨ι, inferInstance, t, le_rfl, fun j => ⟨⟨isPartition_pair (hA j).1 (hA j).2,
    fun B hB => ?_⟩, ?_⟩, fun h _ => ?_⟩
  · rcases mem_insert.1 hB with rfl | hB
    · simp only [t, ↓reduceIte]
      exact ha j
    · rw [mem_singleton.1 hB]
      simp only [t, (ne_compl_of_nonempty (hA j).1).symm, ↓reduceIte]
      exact hb j
  · simp only [t]
    rw [card_pair (ne_compl_of_nonempty (hA j).1)]
  · rw [hT h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Term.eval, t, one_mul]
    rw [prod_pair (ne_compl_of_nonempty (hA j).1)]
    simp only [(ne_compl_of_nonempty (hA j).1).symm, ↓reduceIte]

theorem partitionRankLE_of_sum_mul (hd : 2 ≤ d) {ι : Type} [Fintype ι] {T : (Fin d → V) → K}
    (A : ι → Finset (Fin d)) (fa fb : ι → (Fin d → V) → K)
    (hA : ∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty) (ha : ∀ j, IsMultilinearOn (A j) (fa j))
    (hb : ∀ j, IsMultilinearOn (A j)ᶜ (fb j)) (hT : ∀ h, T h = ∑ j, fa j h * fb j h) :
    Statements.PartitionRankLE T (Fintype.card ι) :=
  partitionRankLE_of_decompOn hd (decompOn_of_sum_mul A fa fb hA ha hb hT)

end B0138
