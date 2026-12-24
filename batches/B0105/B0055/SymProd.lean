module

public import B0055.Terms

@[expose] public section

namespace B0055

open Finset Function

open scoped Classical

abbrev Form (K V : Type) := Σ s : ℕ, (Fin s → V) → K

abbrev Labelling (Λ : Type) (d : ℕ) := Finset (Fin d) → Option Λ

namespace Labelling

variable {Λ : Type} {d : ℕ}

def supp (L : Labelling Λ d) : Finset (Finset (Fin d)) := univ.filter fun B => (L B).isSome

noncomputable def count (L : Labelling Λ d) (x : Λ) : ℕ := (univ.filter fun B => L B = some x).card

def permLabel (σ : Equiv.Perm (Fin d)) (L : Labelling Λ d) : Labelling Λ d :=
  fun B => L (B.map σ.symm.toEmbedding)

theorem mem_supp {L : Labelling Λ d} {B : Finset (Fin d)} : B ∈ L.supp ↔ (L B).isSome := by
  simp [supp]

theorem eq_none_of_notMem_supp {L : Labelling Λ d} {B : Finset (Fin d)} (hB : B ∉ L.supp) :
    L B = none := by
  rw [mem_supp, Option.not_isSome_iff_eq_none] at hB; exact hB

noncomputable def ofFun (P : Finset (Finset (Fin d))) (α : P → Λ) : Labelling Λ d :=
  fun B => if h : B ∈ P then some (α ⟨B, h⟩) else none

theorem supp_ofFun (P : Finset (Finset (Fin d))) (α : P → Λ) : (ofFun P α).supp = P := by
  ext B; by_cases hB : B ∈ P <;> simp [supp, ofFun, hB]

theorem sum_ofFun {M : Type*} [AddCommMonoid M] [Fintype Λ] (P : Finset (Finset (Fin d)))
    (F : Labelling Λ d → M) :
    ∑ α : P → Λ, F (ofFun P α) =
      ∑ L ∈ univ.filter (fun L : Labelling Λ d => L.supp = P), F L := by
  have hget : ∀ L ∈ univ.filter (fun L : Labelling Λ d => L.supp = P), ∀ B : P,
      (L B.1).isSome := fun L hL B => mem_supp.1 (by rw [(mem_filter.1 hL).2]; exact B.2)
  refine Finset.sum_bij' (fun α _ => ofFun P α) (fun L hL B => (L B.1).get (hget L hL B))
    (fun α _ => mem_filter.2 ⟨mem_univ _, supp_ofFun P α⟩) (fun _ _ => mem_univ _)
    (fun α _ => ?_) (fun L hL => ?_) (fun _ _ => rfl)
  · funext B; simp [ofFun, B.2]
  · funext B
    by_cases hB : B ∈ P
    · simp [ofFun, hB]
    · have : B ∉ L.supp := by rw [(mem_filter.1 hL).2]; exact hB
      simp only [ofFun, hB, ↓reduceDIte]
      exact (eq_none_of_notMem_supp this).symm

theorem count_ofFun (P : Finset (Finset (Fin d))) (α : P → Λ) (x : Λ) :
    (ofFun P α).count x = (univ.filter fun B : P => α B = x).card := by
  unfold count
  have hP : ∀ B ∈ univ.filter (fun B => ofFun P α B = some x), B ∈ P := fun B hB => by
    have := (mem_filter.1 hB).2
    by_contra h
    simp [ofFun, h] at this
  refine Finset.card_bij' (fun B hB => ⟨B, hP B hB⟩) (fun B _ => B.1) ?_ ?_ ?_ ?_
  · intro B hB
    have := (mem_filter.1 hB).2
    simp only [ofFun, hP B hB, ↓reduceDIte, Option.some.injEq] at this
    exact mem_filter.2 ⟨mem_univ _, this⟩
  · intro B hB
    exact mem_filter.2 ⟨mem_univ _, by simp [ofFun, B.2, (mem_filter.1 hB).2]⟩
  · intro B _; rfl
  · intro B _; rfl

theorem count_permLabel (σ : Equiv.Perm (Fin d)) (L : Labelling Λ d) :
    (L.permLabel σ).count = L.count := by
  funext x
  unfold count permLabel
  refine Finset.card_bij' (fun B _ => B.map σ.symm.toEmbedding) (fun B _ => B.map σ.toEmbedding)
    ?_ ?_ ?_ ?_
  · intro B hB; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hB).2⟩
  · intro B hB
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [Term.map_map_symm]; exact (mem_filter.1 hB).2
  · intro B _; rw [Finset.map_map]; ext i; simp
  · intro B _; exact Term.map_map_symm B σ

theorem supp_permLabel (σ : Equiv.Perm (Fin d)) (L : Labelling Λ d) :
    (L.permLabel σ).supp = L.supp.image fun B => B.map σ.toEmbedding := by
  ext B
  rw [mem_image]
  constructor
  · intro h
    have h' : ((L.permLabel σ) B).isSome := mem_supp.1 h
    exact ⟨B.map σ.symm.toEmbedding, mem_supp.2 h', by
      rw [Finset.map_map]; ext i; simp⟩
  · rintro ⟨B₀, hB₀, rfl⟩
    refine mem_supp.2 ?_
    show (L ((B₀.map σ.toEmbedding).map σ.symm.toEmbedding)).isSome
    rw [Term.map_map_symm]
    exact mem_supp.1 hB₀

theorem isPartition_permLabel {L : Labelling Λ d} (hL : IsPartition univ L.supp)
    (σ : Equiv.Perm (Fin d)) : IsPartition univ (L.permLabel σ).supp := by
  rw [supp_permLabel]
  have := hL.image_map σ
  rwa [Finset.map_univ_equiv] at this

theorem permLabel_symm (σ : Equiv.Perm (Fin d)) (L : Labelling Λ d) :
    (L.permLabel σ).permLabel σ.symm = L := by
  funext B
  simp only [permLabel, Equiv.symm_symm]
  rw [Term.map_map_symm]

end Labelling

open Labelling

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ} {Λ : Type} [Fintype Λ]

noncomputable def labelEval (g : Λ → Form K V) (L : Labelling Λ d) (h : Fin d → V) : K :=
  ∏ B, (L B).elim 1 fun x => blockEval (g x).2 B h

omit [AddCommGroup V] [Module K V] [Fintype Λ] in
theorem labelEval_eq (g : Λ → Form K V) (L : Labelling Λ d) (h : Fin d → V) :
    labelEval g L h = ∏ B ∈ L.supp, (L B).elim 1 fun x => blockEval (g x).2 B h := by
  refine (Finset.prod_subset (subset_univ _) fun B _ hB => ?_).symm
  rw [eq_none_of_notMem_supp hB]; rfl

noncomputable def symmetrisedProduct (g : Λ → Form K V) (μ : Λ → ℕ) (h : Fin d → V) : K :=
  ∑ L ∈ univ.filter (fun L : Labelling Λ d => IsPartition univ L.supp ∧ L.count = μ),
    labelEval g L h

omit [Fintype Λ] in
theorem labelEval_isMultilinearOn {g : Λ → Form K V} (hg : ∀ x, IsMultilinearOn univ (g x).2)
    {L : Labelling Λ d} (hL : IsPartition univ L.supp) :
    IsMultilinearOn univ (labelEval g L) := by
  refine (IsMultilinearOn.prod hL (F := fun B h => (L B).elim 1 fun x => blockEval (g x).2 B h)
    fun B hB => ?_).congr fun h => (labelEval_eq g L h).symm
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
  simp only [hx, Option.elim]
  exact blockEval_isMultilinearOn (hg x) B

theorem symmetrisedProduct_isMultilinearOn {g : Λ → Form K V}
    (hg : ∀ x, IsMultilinearOn univ (g x).2) (μ : Λ → ℕ) :
    IsMultilinearOn univ (symmetrisedProduct (d := d) g μ) :=
  (IsMultilinearOn.sum _ fun _ hL => labelEval_isMultilinearOn hg (mem_filter.1 hL).2.1).congr
    fun _ => rfl


omit [AddCommGroup V] [Module K V] [Fintype Λ] in
theorem labelEval_permLabel {g : Λ → Form K V} (hg : ∀ x, IsSymmetricOn univ (g x).2)
    (L : Labelling Λ d) (σ : Equiv.Perm (Fin d)) (h : Fin d → V) :
    labelEval g (L.permLabel σ) h = labelEval g L (h ∘ σ) := by
  unfold labelEval
  refine (Fintype.prod_equiv (Equiv.finsetCongr σ)
    (fun B => (L B).elim 1 fun x => blockEval (g x).2 B (h ∘ σ)) _ fun B => ?_).symm
  simp only [Equiv.finsetCongr_apply, permLabel, Term.map_map_symm]
  cases L B with
  | none => rfl
  | some x => exact (blockEval_map_perm (hg x) B σ h).symm

omit [AddCommGroup V] [Module K V] in
theorem symmetrisedProduct_comp_perm {g : Λ → Form K V} (hg : ∀ x, IsSymmetricOn univ (g x).2)
    (μ : Λ → ℕ) (σ : Equiv.Perm (Fin d)) (h : Fin d → V) :
    symmetrisedProduct g μ (h ∘ σ) = symmetrisedProduct g μ h := by
  unfold symmetrisedProduct
  refine Finset.sum_nbij' (fun L => L.permLabel σ) (fun L => L.permLabel σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro L hL
    obtain ⟨hP, hc⟩ := (mem_filter.1 hL).2
    exact mem_filter.2 ⟨mem_univ _, isPartition_permLabel hP σ, by rw [count_permLabel, hc]⟩
  · intro L hL
    obtain ⟨hP, hc⟩ := (mem_filter.1 hL).2
    exact mem_filter.2 ⟨mem_univ _, isPartition_permLabel hP σ.symm, by rw [count_permLabel, hc]⟩
  · intro L _; exact permLabel_symm σ L
  · intro L _
    have := permLabel_symm σ.symm L
    rwa [Equiv.symm_symm] at this
  · intro L _; exact (labelEval_permLabel hg L σ h).symm

omit [AddCommGroup V] [Module K V] in
theorem prod_sum_eq_sum_labelling (P : Finset (Finset (Fin d))) (a : Finset (Fin d) → Λ → K) :
    ∏ B ∈ P, ∑ x, a B x =
      ∑ L ∈ univ.filter (fun L : Labelling Λ d => L.supp = P), ∏ B ∈ P, (L B).elim 0 (a B) := by
  rw [← Finset.prod_coe_sort, Finset.prod_univ_sum]
  rw [← sum_ofFun P (fun L => ∏ B ∈ P, (L B).elim 0 (a B))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.prod_coe_sort P]
  refine Finset.prod_congr rfl fun B _ => ?_
  simp [ofFun, B.2]

theorem isPartition_of_finpartition (P : Finpartition (univ : Finset (Fin d))) :
    IsPartition univ P.parts where
  nonempty B hB := P.nonempty_of_mem_parts hB
  disjoint B hB B' hB' hne := P.disjoint hB hB' hne
  mem_iff i := by
    simp only [mem_univ, true_iff]
    obtain ⟨B, hB, hiB⟩ := P.exists_mem (mem_univ i)
    exact ⟨B, hB, hiB⟩

def IsPartition.toFinpartition {J : Finset (Fin d)} {Q : Finset (Finset (Fin d))}
    (hQ : IsPartition J Q) : Finpartition J where
  parts := Q
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B hB B' hB' hne
    exact hQ.disjoint B hB B' hB' hne
  sup_parts := by
    ext i
    simp only [Finset.mem_sup, id]
    rw [hQ.mem_iff]
  bot_notMem := hQ.empty_notMem


omit [AddCommGroup V] [Module K V] [Fintype Λ] in
theorem labelEval_ofFun (g : Λ → Form K V) (P : Finset (Finset (Fin d))) (α : P → Λ)
    (h : Fin d → V) : labelEval g (ofFun P α) h = ∏ B : P, blockEval (g (α B)).2 B.1 h := by
  rw [labelEval_eq, supp_ofFun, ← Finset.prod_coe_sort P]
  refine Finset.prod_congr rfl fun B _ => ?_
  simp [ofFun, B.2]

theorem symProd_eq {M : ℕ} {k : Fin M → ℕ} (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K)
    (μ : Fin M → ℕ) (h : Fin d → V) :
    Statements.symProd S μ h = symmetrisedProduct (fun i => ⟨k i, ⇑(S i)⟩) μ h := by
  let G : Labelling (Fin M) d → K := fun L =>
    if L.count = μ then labelEval (fun i => (⟨k i, ⇑(S i)⟩ : Form K V)) L h else 0
  have step1 : ∀ P : Finpartition (univ : Finset (Fin d)),
      (∑ l : P.parts → Fin M, if ∀ i, (univ.filter fun B => l B = i).card = μ i then
        ∏ B, Statements.blockVal (S (l B)) B.1 h else 0) =
      ∑ L ∈ univ.filter (fun L : Labelling (Fin M) d => L.supp = P.parts), G L := by
    intro P
    rw [← sum_ofFun P.parts G]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [G, labelEval_ofFun]
    have hc : (∀ i, (univ.filter fun B => l B = i).card = μ i) ↔ (ofFun P.parts l).count = μ := by
      rw [funext_iff]
      refine forall_congr' fun i => ?_
      rw [count_ofFun]
      constructor <;> intro h' <;> convert h'
    by_cases hcl : ∀ i, (univ.filter fun B => l B = i).card = μ i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl),
        ite_eq_left_of_eq_true _ _ (eq_true (hc.1 hcl))]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => hcl (hc.2 h'))]
  unfold Statements.symProd symmetrisedProduct
  simp_rw [step1]
  rw [← Finset.sum_biUnion]
  · have hset : (univ : Finset (Finpartition (univ : Finset (Fin d)))).biUnion
        (fun P => univ.filter (fun L : Labelling (Fin M) d => L.supp = P.parts)) =
        univ.filter (fun L : Labelling (Fin M) d => IsPartition univ L.supp) := by
      ext L
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      constructor
      · rintro ⟨P, hP⟩; rw [hP]; exact isPartition_of_finpartition P
      · intro hL; exact ⟨hL.toFinpartition, rfl⟩
    rw [hset, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp only [G]
    by_cases h1 : IsPartition univ L.supp <;> by_cases h2 : L.count = μ <;> simp [h1, h2]
  · intro P _ P' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro L hL hL'
    exact hne (Finpartition.ext ((mem_filter.1 hL).2.symm.trans (mem_filter.1 hL').2))

omit [AddCommGroup V] [Module K V] in
theorem symmetrisedProduct_embedding {Λ' : Type} [Fintype Λ'] (e : Λ ↪ Λ')
    (g' : Λ' → Form K V) (μ' : Λ' → ℕ) (hμ : ∀ y, (∀ x, e x ≠ y) → μ' y = 0) :
    symmetrisedProduct (d := d) g' μ' = symmetrisedProduct (g' ∘ e) (μ' ∘ e) := by
  funext h
  unfold symmetrisedProduct
  let inv : Λ' → Option Λ := fun y => if hy : ∃ x, e x = y then some hy.choose else none
  have inv_e : ∀ x, inv (e x) = some x := fun x => by
    have hx : ∃ x', e x' = e x := ⟨x, rfl⟩
    simp only [inv, hx, ↓reduceDIte, Option.some.injEq]
    exact e.injective hx.choose_spec
  let fwd : Labelling Λ d → Labelling Λ' d := fun L B => (L B).map e
  let bwd : Labelling Λ' d → Labelling Λ d := fun L B => (L B).bind inv
  have bwd_fwd : ∀ L, bwd (fwd L) = L := by
    intro L; funext B
    show ((L B).map e).bind inv = L B
    cases L B with
    | none => rfl
    | some x => simp [inv_e]
  have range : ∀ L' : Labelling Λ' d, L'.count = μ' → ∀ B y, L' B = some y → ∃ x, e x = y := by
    intro L' hc B y hy
    by_contra hn
    have h0 := hμ y fun x hx => hn ⟨x, hx⟩
    rw [← hc] at h0
    have hmem : B ∈ univ.filter fun B => L' B = some y := mem_filter.2 ⟨mem_univ _, hy⟩
    rw [Labelling.count, card_eq_zero] at h0
    rw [h0] at hmem
    exact notMem_empty B hmem
  have fwd_bwd : ∀ L' : Labelling Λ' d, L'.count = μ' → fwd (bwd L') = L' := by
    intro L' hc; funext B
    show ((L' B).bind inv).map e = L' B
    cases hB : L' B with
    | none => rfl
    | some y =>
      obtain ⟨x, rfl⟩ := range L' hc B y hB
      simp [inv_e]
  have supp_fwd : ∀ L, (fwd L).supp = L.supp := by
    intro L; ext B; simp [Labelling.supp, fwd]
  have count_fwd : ∀ L x, (fwd L).count (e x) = L.count x := by
    intro L x
    unfold Labelling.count
    have hs : (univ.filter fun B => fwd L B = some (e x)) = univ.filter fun B => L B = some x := by
      ext B
      simp only [mem_filter, mem_univ, true_and, fwd]
      cases L B with
      | none => simp
      | some z => simp [e.injective.eq_iff]
    rw [hs]
  have count_fwd' : ∀ L y, (∀ x, e x ≠ y) → (fwd L).count y = 0 := by
    intro L y hy
    unfold Labelling.count
    rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro B hB
    have hb := (mem_filter.1 hB).2
    simp only [fwd] at hb
    cases hLB : L B with
    | none => simp [hLB] at hb
    | some z =>
      simp only [hLB, Option.map_some, Option.some.injEq] at hb
      exact hy z hb
  have eval_fwd : ∀ L, labelEval g' (fwd L) h = labelEval (g' ∘ e) L h := by
    intro L; unfold labelEval
    refine Finset.prod_congr rfl fun B _ => ?_
    show ((L B).map e).elim 1 _ = (L B).elim 1 _
    cases L B with
    | none => rfl
    | some x => rfl
  refine Finset.sum_nbij' bwd fwd ?_ ?_ ?_ ?_ ?_
  · intro L' hL'
    obtain ⟨hP, hc⟩ := (mem_filter.1 hL').2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [← supp_fwd, fwd_bwd L' hc]; exact hP
    · funext x
      show (bwd L').count x = μ' (e x)
      rw [← count_fwd, fwd_bwd L' hc, hc]
  · intro L hL
    obtain ⟨hP, hc⟩ := (mem_filter.1 hL).2
    refine mem_filter.2 ⟨mem_univ _, by rw [supp_fwd]; exact hP, ?_⟩
    funext y
    by_cases hy : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [count_fwd, hc]; rfl
    · rw [count_fwd' L y fun x hx => hy ⟨x, hx⟩, hμ y fun x hx => hy ⟨x, hx⟩]
  · intro L' hL'; exact fwd_bwd L' (mem_filter.1 hL').2.2
  · intro L _; exact bwd_fwd L
  · intro L' hL'
    rw [← eval_fwd, fwd_bwd L' (mem_filter.1 hL').2.2]

omit [AddCommGroup V] [Module K V] in
theorem symmetrisedProduct_inl {Λ' : Type} [Fintype Λ'] (g : Λ → Form K V)
    (g' : Λ' → Form K V) (μ : Λ → ℕ) :
    symmetrisedProduct (d := d) (Sum.elim g g') (Sum.elim μ 0) = symmetrisedProduct g μ := by
  rw [symmetrisedProduct_embedding Embedding.inl]
  · rfl
  · intro y hy
    cases y with
    | inl x => exact absurd rfl (hy x)
    | inr y => rfl

omit [AddCommGroup V] [Module K V] in
theorem symmetrisedProduct_inr {Λ' : Type} [Fintype Λ'] (g : Λ → Form K V)
    (g' : Λ' → Form K V) (μ : Λ' → ℕ) :
    symmetrisedProduct (d := d) (Sum.elim g g') (Sum.elim 0 μ) = symmetrisedProduct g' μ := by
  rw [symmetrisedProduct_embedding Embedding.inr]
  · rfl
  · intro y hy
    cases y with
    | inl x => rfl
    | inr y => exact absurd rfl (hy y)

end B0055
