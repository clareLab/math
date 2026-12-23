module

public import B0075.Rank.SymProd

@[expose] public section

namespace B0075

open Finset Function

open scoped Classical

namespace Labelling

variable {Λ : Type} {d : ℕ}

theorem card_fibre (L : Labelling Λ d) (x : Λ) :
    Fintype.card {B : {B // B ∈ L.supp} // (L B.1).get (mem_supp.1 B.2) = x} = L.count x := by
  rw [count, ← Fintype.card_subtype]
  refine Fintype.card_congr ⟨fun B => ⟨B.1.1, (Option.some_get _).symm.trans (congrArg some B.2)⟩,
    fun B => ⟨⟨B.1, mem_supp.2 (Option.isSome_iff_exists.2 ⟨x, B.2⟩)⟩,
      Option.some_injective _ ((Option.some_get _).trans B.2)⟩, fun B => rfl, fun B => rfl⟩

theorem exists_perm_of_count_eq [Fintype Λ] {L L' : Labelling Λ d} (k : Λ → ℕ)
    (hL : IsPartition univ L.supp) (hL' : IsPartition univ L'.supp)
    (hs : ∀ B x, L B = some x → B.card = k x) (hs' : ∀ B x, L' B = some x → B.card = k x)
    (hc : L.count = L'.count) : ∃ σ : Equiv.Perm (Fin d), L.permLabel σ = L' := by
  let X := {B // B ∈ L.supp}
  let X' := {B // B ∈ L'.supp}
  let lab : X → Λ := fun B => (L B.1).get (mem_supp.1 B.2)
  let lab' : X' → Λ := fun B => (L' B.1).get (mem_supp.1 B.2)
  have hfib : ∀ x, Fintype.card {B : X // lab B = x} = Fintype.card {B : X' // lab' B = x} :=
    fun x => by rw [card_fibre, card_fibre, hc]
  let φ : X ≃ X' := Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (hfib x)
  have hφlab : ∀ B, lab' (φ B) = lab B := Equiv.ofFiberEquiv_map _
  have hlab : ∀ B : X, L B.1 = some (lab B) := fun B => (Option.some_get _).symm
  have hlab' : ∀ B : X', L' B.1 = some (lab' B) := fun B => (Option.some_get _).symm
  have hφcard : ∀ B : X, (φ B).1.card = B.1.card := fun B => by
    rw [hs' _ _ (hlab' (φ B)), hs _ _ (hlab B), hφlab]
  let ψ : ∀ B : X, {i // i ∈ B.1} ≃ {i // i ∈ (φ B).1} := fun B =>
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hφcard])
  let P := hL.toFinpartition
  let P' := hL'.toFinpartition
  let σ' : (univ : Finset (Fin d)) ≃ (univ : Finset (Fin d)) :=
    P.equivSigmaParts.trans ((Equiv.sigmaCongr φ ψ).trans P'.equivSigmaParts.symm)
  let σ : Equiv.Perm (Fin d) := (Equiv.subtypeUnivEquiv mem_univ).symm.trans
    (σ'.trans (Equiv.subtypeUnivEquiv mem_univ))
  have key : ∀ i, σ i ∈ (φ ⟨P.part i, P.part_mem.2 (mem_univ i)⟩).1 := fun i =>
    (ψ _ ⟨i, P.mem_part (mem_univ i)⟩).2
  have key' : ∀ (B : X) (i : Fin d), i ∈ B.1 → σ i ∈ (φ B).1 := by
    intro B i hi
    have : (⟨P.part i, P.part_mem.2 (mem_univ i)⟩ : X) = B :=
      Subtype.ext (P.part_eq_of_mem B.2 hi)
    rw [← this]; exact key i
  have hmapB : ∀ B : X, B.1.map σ.toEmbedding = (φ B).1 := by
    intro B
    refine eq_of_subset_of_card_le (fun j hj => ?_) (by rw [card_map, hφcard])
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
    exact key' B i hi
  refine ⟨σ, funext fun B' => ?_⟩
  simp only [permLabel]
  by_cases hB' : B' ∈ L'.supp
  · let B := φ.symm ⟨B', hB'⟩
    have h1 : B.1.map σ.toEmbedding = B' := by rw [hmapB, Equiv.apply_symm_apply]
    have h2 : B'.map σ.symm.toEmbedding = B.1 := by rw [← h1, Term.map_map_symm]
    rw [h2, hlab B, hlab' ⟨B', hB'⟩]
    congr 1
    rw [← hφlab B, Equiv.apply_symm_apply]
  · rw [eq_none_of_notMem_supp hB']
    by_contra hne
    have hmem : B'.map σ.symm.toEmbedding ∈ L.supp := by
      rw [mem_supp]; exact Option.ne_none_iff_isSome.1 hne
    have := hmapB ⟨_, hmem⟩
    simp only at this
    rw [Finset.map_map] at this
    have e : B'.map (σ.symm.toEmbedding.trans σ.toEmbedding) = B' := by ext i; simp
    rw [e] at this
    exact hB' (this ▸ (φ ⟨_, hmem⟩).2)

theorem weight_supp_permLabel (σ : Equiv.Perm (Fin d)) (L : Labelling Λ d) :
    weight (L.permLabel σ).supp = weight L.supp := by
  rw [supp_permLabel, weight_image_map]

end Labelling

open Labelling

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ} {Λ : Type} [Fintype Λ]

omit [AddCommGroup V] [Module K V] [Fintype Λ] in
theorem labelEval_eq_zero_of_card_ne (g : Λ → Form K V) {L : Labelling Λ d}
    {B : Finset (Fin d)} {x : Λ} (hB : L B = some x) (hc : B.card ≠ (g x).1) (h : Fin d → V) :
    labelEval g L h = 0 := by
  unfold labelEval
  refine Finset.prod_eq_zero (mem_univ B) ?_
  rw [hB]
  simp [blockEval, hc]

omit [AddCommGroup V] [Module K V] [Fintype Λ] in
theorem count_le (L : Labelling Λ d) (hL : IsPartition univ L.supp) (x : Λ) :
    L.count x ≤ d := by
  refine le_trans ?_ hL.card_le_dim
  apply card_le_card
  intro B hB
  rw [mem_supp, (mem_filter.1 hB).2]; rfl

omit [AddCommGroup V] [Module K V] in
theorem sum_coeff_eq_sum_symmetrisedProduct (g : Λ → Form K V) (w : ℕ)
    (C : Labelling Λ d → K)
    (hinv : ∀ L, IsPartition univ L.supp → ∀ σ : Equiv.Perm (Fin d), C (L.permLabel σ) = C L)
    (hzero : ∀ L, (¬IsPartition univ L.supp ∨ weight L.supp ≠ w) → C L = 0) :
    ∃ c : (Λ → ℕ) → K, ∀ h, ∑ L, C L * labelEval g L h =
      ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)), c μ * symmetrisedProduct g μ h := by
  let Sized : Labelling Λ d → Prop := fun L => ∀ B x, L B = some x → B.card = (g x).1
  let c : (Λ → ℕ) → K := fun μ =>
    if hμ : ∃ L, IsPartition univ L.supp ∧ Sized L ∧ L.count = μ ∧ weight L.supp = w then
      C hμ.choose else 0
  have hc : ∀ L, IsPartition univ L.supp → Sized L → C L = c L.count := by
    intro L hL hS
    simp only [c]
    split_ifs with hμ
    · obtain ⟨hP₀, hS₀, hc₀, hw₀⟩ := hμ.choose_spec
      obtain ⟨σ, hσ⟩ := exists_perm_of_count_eq (fun x => (g x).1) hP₀ hL hS₀ hS hc₀
      calc C L = C (hμ.choose.permLabel σ) := by rw [hσ]
        _ = C hμ.choose := hinv _ hP₀ σ
    · by_cases hw : weight L.supp = w
      · exact absurd ⟨L, hL, hS, rfl, hw⟩ hμ
      · exact hzero L (Or.inr hw)
  refine ⟨c, fun h => ?_⟩
  have h1 : ∀ L, C L * labelEval g L h =
      if IsPartition univ L.supp then c L.count * labelEval g L h else 0 := by
    intro L
    split_ifs with hL
    · by_cases hS : Sized L
      · rw [hc L hL hS]
      · simp only [Sized, not_forall] at hS
        obtain ⟨B, x, hB, hne⟩ := hS
        rw [labelEval_eq_zero_of_card_ne g hB hne, mul_zero, mul_zero]
    · rw [hzero L (Or.inl hL), zero_mul]
  simp_rw [h1]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun L : Labelling Λ d => L.count)
    (t := Fintype.piFinset fun _ : Λ => range (d + 1))]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    unfold symmetrisedProduct
    rw [Finset.mul_sum, filter_filter]
    refine Finset.sum_congr (by ext L; simp [partitionLabellings]) fun L hL => ?_
    rw [(mem_filter.1 hL).2.2]
  · intro L hL
    rw [Fintype.mem_piFinset]
    intro x
    exact mem_range.2 (Nat.lt_succ_of_le (count_le L (mem_filter.1 hL).2 x))

end B0075
