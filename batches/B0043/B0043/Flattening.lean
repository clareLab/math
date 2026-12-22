module

public import B0043.Rank
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace B0043

open Finset Matrix Function Module Submodule Statements

variable {p : ℕ} {K F V I ι : Type*}

theorem exists_minimal_cover [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] (P : ι → Submodule K V) :
    ∃ s : Finset ι, (∀ a, P a ≤ ⨆ b ∈ s, P b) ∧ ∀ a ∈ s, ¬P a ≤ ⨆ b ∈ s.erase a, P b := by
  classical
  obtain ⟨s, hs, hmin⟩ := exists_min_image
    (univ.filter fun s : Finset ι => ∀ a, P a ≤ ⨆ b ∈ s, P b) card
    ⟨univ, mem_filter.2 ⟨mem_univ _, fun a => le_iSup₂_of_le a (mem_univ a) le_rfl⟩⟩
  refine ⟨s, (mem_filter.1 hs).2, fun a ha h => (card_erase_lt_of_mem ha).not_ge (hmin _ ?_)⟩
  refine mem_filter.2 ⟨mem_univ _, fun c => ((mem_filter.1 hs).2 c).trans
    (iSup₂_le fun b hb => ?_)⟩
  by_cases hba : b = a
  · subst hba
    exact h
  · exact le_iSup₂_of_le b (mem_erase.2 ⟨hba, hb⟩) le_rfl

theorem finrank_biSup_le [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P : ι → Submodule K V) (s : Finset ι) {m : ℕ} (h : ∀ a, finrank K (P a) ≤ m) :
    finrank K (⨆ a ∈ s, P a : Submodule K V) ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (h a) ih)

theorem card_le_finrank_span [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq ι] (s : Finset ι) (P : ι → Submodule K V) (f : ι → V) (hf : ∀ a, f a ∈ P a)
    (hs : ∀ a ∈ s, f a ∉ ⨆ b ∈ s.erase a, P b) : s.card ≤ finrank K (span K (Set.range f)) := by
  classical
  have hli : LinearIndependent K fun a : s => f a := by
    refine linearIndependent_iff_notMem_span.2 fun a ha => hs a a.2 (span_le.2 ?_ ha)
    rintro _ ⟨b, hb, rfl⟩
    exact (le_iSup₂_of_le b.1 (mem_erase.2 ⟨fun h => hb.2 (Subtype.ext h), b.2⟩) le_rfl :
      P b ≤ ⨆ c ∈ s.erase a, P c) (hf b)
  have h := finrank_span_eq_card hli
  rw [Fintype.card_coe] at h
  exact h.symm.le.trans (Submodule.finrank_mono (span_mono (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩)))

theorem exists_forall_notMem [Field F] [Infinite F] [AddCommGroup V] [Module F V] (s : Finset ι)
    (Φ : ι → (Fin p → I → F) → V) (O : ι → Submodule F V) (A : Finset (Fin p))
    (hlin : ∀ b ∈ s, ∀ k ∈ A, ∀ w, ∃ f : (I → F) →ₗ[F] V, ∀ u, f u = Φ b (update w k u))
    (w₀ : Fin p → I → F) (h : ∀ b ∈ s, ∃ w, (∀ k ∉ A, w k = w₀ k) ∧ Φ b w ∉ O b) :
    ∃ w, (∀ k ∉ A, w k = w₀ k) ∧ ∀ b ∈ s, Φ b w ∉ O b := by
  classical
  induction A using Finset.induction_on generalizing w₀ with
  | empty =>
    refine ⟨w₀, fun _ _ => rfl, fun b hb => ?_⟩
    obtain ⟨w, hw, hΦ⟩ := h b hb
    rwa [funext fun k => hw k (notMem_empty k)] at hΦ
  | insert k A hk ih =>
    choose w hw hΦ using h
    choose f hf using fun b hb => hlin b hb k (mem_insert_self k A) (w b hb)
    obtain ⟨u, hu⟩ : ∃ u, ∀ b : s, f b b.2 u ∉ O b := by
      by_contra! hc
      obtain ⟨b, hb⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
        (p := fun b : s => (O b).comap (f b b.2)) (Set.iUnion_eq_univ_iff.2 hc)
      have hmem : w b b.2 k ∈ (O b).comap (f b b.2) := by
        rw [hb]
        exact Submodule.mem_top
      rw [Submodule.mem_comap, hf, update_eq_self] at hmem
      exact hΦ b b.2 hmem
    have base (b) (hb : b ∈ s) :
        ∃ w', (∀ k' ∉ A, w' k' = update w₀ k u k') ∧ Φ b w' ∉ O b := by
      refine ⟨update (w b hb) k u, fun k' hk' => ?_, by rw [← hf]; exact hu ⟨b, hb⟩⟩
      by_cases e : k' = k
      · rw [e, update_self, update_self]
      · rw [update_of_ne e, update_of_ne e, hw b hb k' (by simp [e, hk'])]
    obtain ⟨w', hw', hΦ'⟩ := ih (fun b hb k' hk' => hlin b hb k' (mem_insert_of_mem hk')) _ base
    refine ⟨w', fun k' hk' => ?_, hΦ'⟩
    rw [hw' k' fun h => hk' (mem_insert_of_mem h), update_of_ne fun h => hk' (by simp [h])]

theorem mem_of_forall_single [Field F] [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V]
    (Φ : (Fin p → I → F) → V) (P : Submodule F V) (A : Finset (Fin p))
    (hlin : ∀ k ∈ A, ∀ w, ∃ f : (I → F) →ₗ[F] V, ∀ u, f u = Φ (update w k u))
    (w₀ : Fin p → I → F)
    (h : ∀ w, (∀ k ∉ A, w k = w₀ k) → (∀ k ∈ A, ∃ c, w k = Pi.single c 1) → Φ w ∈ P)
    (w : Fin p → I → F) (hw : ∀ k ∉ A, w k = w₀ k) : Φ w ∈ P := by
  induction A using Finset.induction_on generalizing w₀ w with
  | empty => exact h w hw fun k hk => absurd hk (notMem_empty k)
  | insert k A hk ih =>
    obtain ⟨f, hf⟩ := hlin k (mem_insert_self k A) w
    have hΦ : Φ w = ∑ c, w k c • Φ (update w k (Pi.single c 1)) := by
      have h1 := hf (w k)
      rw [update_eq_self] at h1
      rw [← h1]
      conv_lhs => rw [show w k = ∑ c, w k c • (Pi.single c 1 : I → F) by
        funext x
        simp [Finset.sum_apply, Pi.single_apply]]
      rw [_root_.map_sum]
      exact sum_congr rfl fun c _ => by rw [_root_.map_smul, hf]
    rw [hΦ]
    refine P.sum_mem fun c _ => P.smul_mem _ (ih (fun k' hk' => hlin k' (mem_insert_of_mem hk'))
      (update w₀ k (Pi.single c 1)) (fun w' h1 h2 => h w' (fun k' hk' => ?_) fun k' hk' => ?_)
      (update w k (Pi.single c 1)) fun k' hk' => ?_)
    · rw [h1 k' fun h => hk' (mem_insert_of_mem h), update_of_ne fun h => hk' (by simp [h])]
    · rcases mem_insert.mp hk' with e | e
      · exact ⟨c, by rw [e, h1 k hk, update_self]⟩
      · exact h2 k' e
    · by_cases e : k' = k
      · rw [e, update_self, update_self]
      · rw [update_of_ne e, update_of_ne e]
        exact hw k' fun h => (mem_insert.mp h).elim e hk'

theorem rank_partialFlattening_le [Field F] [Infinite F] [Fintype I] [DecidableEq I]
    {X : Tensor p I F} {m : ℕ} (hX : SliceMatrixRankLE X m) (i : Fin p) (A : Finset (Fin p))
    (hA : i ∉ A) (w : Fin p → I → F) : (partialFlattening X i A w).rank ≤ m ^ A.card := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨c₀⟩⟩
  · exact (rank_le_card_height _).trans (by simp)
  induction A using Finset.induction_on generalizing w with
  | empty =>
    have h : partialFlattening X i ∅ w = vecMulVec
        (fun a => contract X fun l => if l = i then Pi.single a 1 else w l) (fun _ => 1) := by
      ext a z
      simp [partialFlattening, vecMulVec_apply]
    rw [h, card_empty, pow_zero]
    exact rank_vecMulVec_le _ _
  | insert k A hk ih =>
    have hik : i ≠ k := fun h => hA (mem_insert.mpr (Or.inl h))
    have hiA : i ∉ A := fun h => hA (mem_insert_of_mem h)
    let P (b : I) := span F (Set.range (partialFlattening X i A (update w k (Pi.single b 1))).col)
    obtain ⟨s, hs, hmin⟩ := exists_minimal_cover P
    have key (b : I) (c : Fin p → I) (v : Fin p → I → F) (h1 : ∀ l ∉ A, v l = w l)
        (h2 : ∀ l ∈ A, v l = Pi.single (c l) 1) :
        (sliceMatrix X i k v).col b =
          (partialFlattening X i A (update w k (Pi.single b 1))).col c := by
      funext a
      show contract X _ = contract X _
      congr 1
      funext l
      rcases eq_or_ne l i with rfl | hli
      · simp [hik]
      rcases eq_or_ne l k with rfl | hlk
      · simp [hk, hli]
      by_cases hlA : l ∈ A
      · simp [hli, hlk, hlA, h2 l hlA]
      · simp [hli, hlk, hlA, h1 l hlA]
    have hlin (b k') (hk' : k' ∈ A) (v : Fin p → I → F) : ∃ f : (I → F) →ₗ[F] (I → F),
        ∀ u, f u = (sliceMatrix X i k (update v k' u)).col b := by
      refine ⟨LinearMap.pi fun a => contractLin X
        (update (update v i (Pi.single a 1)) k (Pi.single b 1)) k', fun u => funext fun a => ?_⟩
      show contract X _ = contract X _
      rw [update_comm (fun h => hiA (h ▸ hk') : k' ≠ i),
        update_comm (fun h => hk (h ▸ hk') : k' ≠ k)]
    have hz (b) (hb : b ∈ s) : ∃ z, (partialFlattening X i A (update w k (Pi.single b 1))).col z ∉
        ⨆ c ∈ s.erase b, P c := by
      by_contra! h
      exact hmin b hb (span_le.2 (by rintro _ ⟨z, rfl⟩; exact h z))
    choose z hz using hz
    obtain ⟨w', hw', hnotMem⟩ := exists_forall_notMem s (fun b v => (sliceMatrix X i k v).col b)
      (fun b => ⨆ c ∈ s.erase b, P c) A (fun b _ => hlin b) w fun b hb =>
        have hv := key b (z b hb) (fun l => if l ∈ A then Pi.single (z b hb l) 1 else w l)
          (fun l hl => ite_eq_right hl) fun l hl => ite_eq_left hl
        ⟨fun l => if l ∈ A then Pi.single (z b hb l) 1 else w l, fun l hl => ite_eq_right hl,
          by simpa only [hv] using hz b hb⟩
    have hmem (b) : (sliceMatrix X i k w').col b ∈ P b := by
      refine mem_of_forall_single (fun v => (sliceMatrix X i k v).col b) (P b) A (hlin b) w
        (fun v hv hu => ?_) w' hw'
      choose c hc using hu
      show (sliceMatrix X i k v).col b ∈ P b
      rw [key b (fun l => if h : l ∈ A then c l h else c₀) v hv fun l hl => by simp [hc l hl, hl]]
      exact subset_span ⟨_, rfl⟩
    rw [rank_eq_finrank_span_cols, card_insert_of_notMem hk, pow_succ']
    calc finrank F (span F (Set.range (partialFlattening X i (insert k A) w).col))
        ≤ finrank F (⨆ b ∈ s, P b : Submodule F (I → F)) := by
          refine Submodule.finrank_mono (span_le.2 ?_)
          rintro _ ⟨z, rfl⟩
          refine hs (z k) (subset_span ⟨z, funext fun a => ?_⟩)
          show contract X _ = contract X _
          congr 1
          funext l
          rcases eq_or_ne l k with rfl | hl
          · simp [hk, hik.symm]
          · simp [hl]
      _ ≤ s.card * m ^ A.card := finrank_biSup_le P s fun b =>
          (rank_eq_finrank_span_cols _).ge.trans (ih hiA _)
      _ ≤ m * m ^ A.card := by
          refine Nat.mul_le_mul_right _ ?_
          calc s.card ≤ finrank F (span F (Set.range (sliceMatrix X i k w').col)) :=
                card_le_finrank_span s P _ hmem hnotMem
            _ = (sliceMatrix X i k w').rank := (rank_eq_finrank_span_cols _).symm
            _ ≤ m := hX i k hik w'

theorem rank_flattening_le_pow [Field F] [Infinite F] [Fintype I] [DecidableEq I]
    {X : Tensor p I F} {m : ℕ} (hX : SliceMatrixRankLE X m) (i : Fin p) :
    (flattening X i).rank ≤ m ^ (p - 1) := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨c₀⟩⟩
  · exact (rank_le_card_height _).trans (by simp)
  have h : flattening X i = (partialFlattening X i (univ.erase i) 0).submatrix id
      (fun r => (Equiv.funSplitAt i I).symm (c₀, r)) := by
    ext a r
    simp only [submatrix_apply, id_eq, partialFlattening, of_apply, flattening]
    rw [← contract_single X ((Equiv.funSplitAt i I).symm (a, r))]
    congr 1
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp [Equiv.funSplitAt_symm_apply]
    · simp [hk, Equiv.funSplitAt_symm_apply]
  rw [h]
  refine (rank_submatrix_le _ _ _).trans
    ((rank_partialFlattening_le hX i _ (notMem_erase i univ) _).trans_eq ?_)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

theorem exists_spanningRows_of_field [Field F] [Infinite F] [Fintype I] [DecidableEq I]
    {X : Tensor p I F} {m : ℕ} (hX : SliceMatrixRankLE X m) {i j : Fin p} (hij : i ≠ j) :
    ∃ s : Finset I, s.card ≤ m ^ (p - 2) ∧
      ∃ Γ : I → I → s × I → F, HasSpanningRows X i j Subtype.val Γ := by
  classical
  let f (a b : I) : (Fin p → I) → F := fun z => X (update (update z i a) j b)
  let P (a : I) := span F (Set.range (f a))
  obtain ⟨s, hs, hmin⟩ := exists_minimal_cover P
  refine ⟨s, ?_, ?_⟩
  · have hz (a) (ha : a ∈ s) : ∃ b, f a b ∉ ⨆ c ∈ s.erase a, P c := by
      by_contra! h
      exact hmin a ha (span_le.2 (by rintro _ ⟨b, rfl⟩; exact h b))
    choose b hb using hz
    have key (a c : I) (v : Fin p → I → F) (hv : v j = Pi.single c 1) :
        (partialFlattening X i {i, j}ᶜ v).row a = f a c := by
      funext z
      show contract X _ = X (update (update z i a) j c)
      rw [← contract_single X (update (update z i a) j c)]
      congr 1
      funext k
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]
      rcases eq_or_ne k j with rfl | hkj
      · simp [hv, hki]
      · simp [hki, hkj]
    have hlin (a k) (hk : k ∈ ({j} : Finset (Fin p))) (v : Fin p → I → F) :
        ∃ g : (I → F) →ₗ[F] ((Fin p → I) → F),
          ∀ u, g u = (partialFlattening X i {i, j}ᶜ (update v k u)).row a := by
      rw [Finset.mem_singleton.1 hk]
      refine ⟨LinearMap.pi fun z => contractLin X (fun l => if l = i then Pi.single a 1
        else if l ∈ ({i, j} : Finset (Fin p))ᶜ then Pi.single (z l) 1 else v l) j,
        fun u => funext fun z => ?_⟩
      show contract X _ = contract X _
      congr 1
      funext l
      rcases eq_or_ne l j with rfl | hl
      · simp [hij.symm]
      · simp [hl]
    obtain ⟨u, -, hnotMem⟩ := exists_forall_notMem s
      (fun a v => (partialFlattening X i {i, j}ᶜ v).row a)
      (fun a => ⨆ c ∈ s.erase a, P c) {j} (fun a _ => hlin a) 0 fun a ha =>
        ⟨update 0 j (Pi.single (b a ha) 1), fun k hk => update_of_ne (by simpa using hk) _ _,
          by simpa only [key a (b a ha) (update 0 j (Pi.single (b a ha) 1)) (update_self _ _ _)]
            using hb a ha⟩
    have hmem (a) : (partialFlattening X i {i, j}ᶜ u).row a ∈ P a := by
      refine mem_of_forall_single (fun v => (partialFlattening X i {i, j}ᶜ v).row a) (P a) {j}
        (hlin a) u (fun v _ hv => ?_) u fun _ _ => rfl
      obtain ⟨c, hc⟩ := hv j (Finset.mem_singleton_self j)
      show (partialFlattening X i {i, j}ᶜ v).row a ∈ P a
      rw [key a c v hc]
      exact subset_span ⟨c, rfl⟩
    calc s.card ≤ finrank F (span F (Set.range (partialFlattening X i {i, j}ᶜ u).row)) :=
          card_le_finrank_span s P _ hmem hnotMem
      _ = (partialFlattening X i {i, j}ᶜ u).rank := (rank_eq_finrank_span_row _).symm
      _ ≤ m ^ ({i, j}ᶜ : Finset (Fin p)).card := rank_partialFlattening_le hX i _ (by simp) u
      _ = m ^ (p - 2) := by rw [card_compl, card_pair hij, Fintype.card_fin]
  · have sup : (⨆ a ∈ s, P a) ≤ span F (Set.range fun q : s × I => f q.1 q.2) :=
      iSup₂_le fun a ha => span_le.2 (by
        rintro _ ⟨b, rfl⟩
        exact subset_span ⟨(⟨a, ha⟩, b), rfl⟩)
    choose Γ hΓ using fun a b =>
      (mem_span_range_iff_exists_fun F).1 (sup (hs a (subset_span ⟨b, rfl⟩)))
    refine ⟨Γ, fun x => ?_⟩
    have h := congrFun (hΓ (x i) (x j)) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, update_eq_self] at h
    exact h.symm

theorem exists_spanningRows [Field K] [Field F] [Infinite F] [Algebra K F] [Fintype I]
    [DecidableEq I] {S : Tensor p I K} {m : ℕ} (hS : SliceMatrixRankLE (algebraMap K F ∘ S) m)
    {i j : Fin p} (hij : i ≠ j) : ∃ s : Finset I, s.card ≤ m ^ (p - 2) ∧
      ∃ Γ : I → I → s × I → K, HasSpanningRows S i j Subtype.val Γ := by
  obtain ⟨s, hs, Γ, hΓ⟩ := exists_spanningRows_of_field hS hij
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one K (one_ne_zero (α := F))
  refine ⟨s, hs, fun a b q => φ (Γ a b q), fun x => ?_⟩
  have h := congrArg φ (hΓ x)
  simp only [Function.comp_apply] at h
  rw [Algebra.algebraMap_eq_smul_one, _root_.map_smul, hφ, smul_eq_mul, mul_one,
    _root_.map_sum] at h
  rw [h]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_comm (Γ _ _ q), ← Algebra.smul_def, _root_.map_smul, smul_eq_mul]
  exact mul_comm _ _

end B0043
