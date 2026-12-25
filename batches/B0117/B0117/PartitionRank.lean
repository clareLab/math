module

public import B0117.Basic

@[expose] public section

namespace B0117

open B0055

open Finset Function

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

noncomputable def _root_.B0055.IsMultilinearOn.toMultilinearMap {A : Finset (Fin d)} {f :
    (Fin d → V) → K}
    (hf : IsMultilinearOn A f) : (A → V) →ₘₗ[K] K where
  toFun z := f (extendSubset A z)
  map_update_add' z i x y := by
    simp only [extendSubset_update]
    exact hf.map_add _ i i.2 x y
  map_update_smul' z i c x := by
    simp only [extendSubset_update, smul_eq_mul]
    exact hf.map_smul _ i i.2 c x

theorem _root_.B0055.IsMultilinearOn.toMultilinearMap_apply {A : Finset (Fin d)} {f :
    (Fin d → V) → K}
    (hf : IsMultilinearOn A f) (h : Fin d → V) :
    hf.toMultilinearMap (fun i => h i) = f h := by
  show f (extendSubset A fun i => h i) = f h
  refine hf.eq_of_eqOn _ _ fun i hi => ?_
  simp [extendSubset, hi]

theorem partitionRankLE_of_split {T : (Fin d → V) → K} {r : ℕ} (A : Fin r → Finset (Fin d))
    (fa fb : Fin r → (Fin d → V) → K) (hA : ∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty)
    (ha : ∀ j, IsMultilinearOn (A j) (fa j)) (hb : ∀ j, IsMultilinearOn (A j)ᶜ (fb j))
    (hT : ∀ h, T h = ∑ j, fa j h * fb j h) : Statements.PartitionRankLE T r := by
  refine ⟨A, fun j => (ha j).toMultilinearMap, fun j => (hb j).toMultilinearMap, hA,
    fun h => ?_⟩
  rw [hT]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(ha j).toMultilinearMap_apply, (hb j).toMultilinearMap_apply]

theorem _root_.B0055.Term.exists_split {t : Term K V d} (ht : t.IsValid univ)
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

theorem isMultilinearOn_comp_extend {s : ℕ} (e : Fin s ↪ Fin d) {C : Finset (Fin s)}
    {f : (Fin d → V) → K} (hf : IsMultilinearOn (C.map e) f) :
    IsMultilinearOn C (fun z => f (Function.extend e z 0)) where
  eq_of_eqOn z z' hz := hf.eq_of_eqOn _ _ fun i hi => by
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    rw [e.injective.extend_apply, e.injective.extend_apply]
    exact hz j hj
  map_add z j hj a b := by
    simp only [extend_update e.injective]
    exact hf.map_add _ _ (mem_map_of_mem e hj) a b
  map_smul z j hj c a := by
    simp only [extend_update e.injective]
    exact hf.map_smul _ _ (mem_map_of_mem e hj) c a

theorem _root_.B0055.DecompOn.transport_univ {B : Finset (Fin d)} {s : ℕ} (hB : B.card = s)
    {u : (Fin d → V) → K} {N : ℕ} (hu : DecompOn Set.univ B u N) :
    DecompOn (d := s) Set.univ univ (transport (B.orderEmbOfFin hB) u) N := by
  obtain ⟨ι, _, t, hc, ht, hu⟩ := hu
  let e : Fin s ↪ Fin d := (B.orderEmbOfFin hB).toEmbedding
  have hrange : ∀ i, i ∈ B ↔ ∃ j, e j = i := mem_iff_orderEmbOfFin hB
  let pre : Finset (Fin d) → Finset (Fin s) := fun C => univ.filter fun j => e j ∈ C
  have hpre : ∀ C, C ⊆ B → (pre C).map e = C := by
    intro C hC
    ext i
    simp only [mem_map, pre, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hi
      obtain ⟨j, rfl⟩ := (hrange i).1 (hC hi)
      exact ⟨j, hi, rfl⟩
  have hinj : ∀ a, ∀ C ∈ (t a).P, ∀ C' ∈ (t a).P, pre C = pre C' → C = C' := by
    intro a C hC C' hC' h
    rw [← hpre C ((ht a).1.part.subset hC), ← hpre C' ((ht a).1.part.subset hC'), h]
  let t' : ι → Term K V s := fun a =>
    ⟨(t a).P.image pre, fun C' z => (t a).f (C'.map e) (Function.extend e z 0), (t a).c⟩
  refine ⟨ι, inferInstance, t', hc, fun a => ⟨⟨⟨fun C' hC' => ?_, fun C' hC' C'' hC'' hne => ?_,
    fun j => ?_⟩, fun C' hC' => ?_⟩, ?_⟩, fun z _ => ?_⟩
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
    obtain ⟨i, hi⟩ := (ht a).1.part.nonempty C hC
    obtain ⟨j, rfl⟩ := (hrange i).1 ((ht a).1.part.subset hC hi)
    exact ⟨j, by simp [pre, hi]⟩
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
    obtain ⟨C₁, hC₁, rfl⟩ := mem_image.1 hC''
    have hne' : C ≠ C₁ := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [pre, mem_filter, mem_univ, true_and] at hj hj'
    exact Finset.disjoint_left.1 ((ht a).1.part.disjoint C hC C₁ hC₁ hne') hj hj'
  · show j ∈ univ ↔ ∃ C' ∈ (t a).P.image pre, j ∈ C'
    simp only [mem_univ, true_iff, mem_image, exists_exists_and_eq_and]
    obtain ⟨C, hC, hjC⟩ := ((ht a).1.part.mem_iff (e j)).1
      ((hrange (e j)).2 ⟨j, rfl⟩)
    exact ⟨C, hC, by simp [pre, hjC]⟩
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
    show IsMultilinearOn (pre C) fun z => (t a).f ((pre C).map e) (Function.extend e z 0)
    refine isMultilinearOn_comp_extend e ?_
    rw [hpre C ((ht a).1.part.subset hC)]
    exact (ht a).1.form C hC
  · show 2 ≤ ((t a).P.image pre).card
    rw [card_image_of_injOn fun C hC C' hC' h => hinj a C hC C' hC' h]
    exact (ht a).2
  · show transport e u z = _
    simp only [transport]
    rw [hu _ fun _ => Set.mem_univ _]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Term.eval, t']
    rw [Finset.prod_image fun C hC C' hC' h => hinj a C hC C' hC' h]
    congr 1
    refine Finset.prod_congr rfl fun C hC => ?_
    rw [hpre C ((ht a).1.part.subset hC)]

end B0117
