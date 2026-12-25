module

public import B0117.PartitionRank
public import B0117.SliceSymmetrisation
public import Mathlib.Algebra.CharP.Two
public import B0117.Statements.Main

@[expose] public section

namespace B0117

open B0055

open Finset Function Statements B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}

noncomputable def twoBlockSum (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (i j : Fin (2 * m + 2))
    (h : Fin (2 * m + 2) → V) : K :=
  ∑ J ∈ (univ.powersetCard (m + 1)).filter (fun J => i ∈ J ∧ j ∉ J),
    blockVal σ J h * blockVal σ Jᶜ h

theorem blockVal_eq_blockEval (σ : (Fin (m + 1) → V) →ₘₗ[K] K) {d : ℕ} (J : Finset (Fin d))
    (h : Fin d → V) : blockVal σ J h = blockEval (⇑σ) J h := rfl

theorem twoBlock_eq_twoBlockSum (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (h : Fin (2 * m + 2) → V) :
    twoBlock σ h = twoBlockSum σ (penultPos m) (lastPos m) h := rfl

theorem twoBlockSum_self (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (i : Fin (2 * m + 2))
    (h : Fin (2 * m + 2) → V) : twoBlockSum σ i i h = 0 := by
  unfold twoBlockSum
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hJ' := (mem_filter.1 hJ).2
  exact absurd hJ'.1 hJ'.2

theorem map_compl_perm {d : ℕ} (J : Finset (Fin d)) (π : Equiv.Perm (Fin d)) :
    Jᶜ.map π.toEmbedding = (J.map π.toEmbedding)ᶜ := by
  ext x
  simp [mem_map_equiv]

theorem twoBlockSum_comp_perm {σ : (Fin (m + 1) → V) →ₘₗ[K] K}
    (hσ : ∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) (i j : Fin (2 * m + 2))
    (π : Equiv.Perm (Fin (2 * m + 2))) (h : Fin (2 * m + 2) → V) :
    twoBlockSum σ i j (h ∘ π) = twoBlockSum σ (π i) (π j) h := by
  have hs : IsSymmetricOn univ (⇑σ) := fun τ _ h => hσ τ h
  unfold twoBlockSum
  refine Finset.sum_nbij' (fun J => J.map π.toEmbedding) (fun J => J.map π.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_map, mem_map_equiv,
      Equiv.symm_apply_apply] at hJ ⊢
    exact hJ
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_map, mem_map_equiv,
      Equiv.symm_symm] at hJ ⊢
    exact hJ
  · intro J _
    exact Term.map_map_symm J π
  · intro J _
    have := Term.map_map_symm J π.symm
    rwa [Equiv.symm_symm] at this
  · intro J _
    rw [← map_compl_perm, blockVal_eq_blockEval, blockVal_eq_blockEval, blockVal_eq_blockEval,
      blockVal_eq_blockEval, blockEval_map_perm hs, blockEval_map_perm hs]

def IsTwoBlockCocycle (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (F : (Fin (2 * m + 2) → V) → K) : Prop :=
  ∀ (π : Equiv.Perm (Fin (2 * m + 2))) h,
    F h - F (h ∘ π) = twoBlockSum σ (π (lastPos m)) (lastPos m) h

theorem penultPos_ne_lastPos (m : ℕ) : penultPos m ≠ lastPos m := by
  simp [penultPos, lastPos, Fin.ext_iff]

theorem isTwoBlockCocycle_of_twoBlock [CharP K 2] {σ : (Fin (m + 1) → V) →ₘₗ[K] K}
    (hσ : ∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h)
    {F : (Fin (2 * m + 2) → V) → K}
    (hF : ∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m → ∀ h, F (h ∘ π) = F h)
    (hid : ∀ h, F h + F (h ∘ Equiv.swap (penultPos m) (lastPos m)) = twoBlock σ h) :
    IsTwoBlockCocycle σ F := by
  intro π h
  have hne := penultPos_ne_lastPos m
  by_cases hj : π (lastPos m) = lastPos m
  · rw [hF π hj, hj, twoBlockSum_self, sub_self]
  · let ρ := Equiv.swap (penultPos m) (π (lastPos m))
    have hρl : ρ (lastPos m) = lastPos m :=
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hj)
    have hρp : ρ (penultPos m) = π (lastPos m) := Equiv.swap_apply_left _ _
    have h1 := hid (h ∘ ρ)
    rw [hF ρ hρl, twoBlock_eq_twoBlockSum, twoBlockSum_comp_perm hσ, hρp, hρl] at h1
    obtain ⟨ν, hν⟩ : ∃ ν : Equiv.Perm (Fin (2 * m + 2)),
        ν = ρ * Equiv.swap (penultPos m) (lastPos m) := ⟨_, rfl⟩
    have hμ : (ν⁻¹ * π) (lastPos m) = lastPos m := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hν, Equiv.Perm.mul_apply]
      simp only [Equiv.swap_apply_right, hρp]
    have h2 : F ((h ∘ ρ) ∘ Equiv.swap (penultPos m) (lastPos m)) = F (h ∘ π) := by
      have e1 : (h ∘ ρ) ∘ Equiv.swap (penultPos m) (lastPos m) = h ∘ ν := by rw [hν]; rfl
      have e2 : h ∘ π = (h ∘ ν) ∘ ⇑(ν⁻¹ * π) := by
        funext x
        simp only [comp_apply, Equiv.Perm.mul_apply]
        exact congrArg h (Equiv.apply_symm_apply ν (π x)).symm
      rw [e1, e2, hF _ hμ]
    rw [h2] at h1
    rw [CharTwo.sub_eq_add]
    exact h1

theorem IsTwoBlockCocycle.sub {σ : (Fin (m + 1) → V) →ₘₗ[K] K} {F Θ : (Fin (2 * m + 2) → V) → K}
    (hF : IsTwoBlockCocycle σ F) (hΘ : ∀ (π : Equiv.Perm (Fin (2 * m + 2))) h, Θ (h ∘ π) = Θ h) :
    IsTwoBlockCocycle σ (fun h => F h - Θ h) := by
  intro π h
  show F h - Θ h - (F (h ∘ π) - Θ (h ∘ π)) = _
  rw [hΘ, ← hF π h]
  ring

theorem IsTwoBlockCocycle.comp_perm {σ : (Fin (m + 1) → V) →ₘₗ[K] K}
    {F : (Fin (2 * m + 2) → V) → K} (hF : IsTwoBlockCocycle σ F)
    (π : Equiv.Perm (Fin (2 * m + 2))) (hπ : π (lastPos m) = lastPos m)
    (h : Fin (2 * m + 2) → V) : F (h ∘ π) = F h := by
  have := hF π h
  rw [hπ, twoBlockSum_self] at this
  exact (sub_eq_zero.1 this).symm

noncomputable def twoBlockTerm (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (J : Finset (Fin (2 * m + 2))) :
    Term K V (2 * m + 2) :=
  ⟨{J, Jᶜ}, fun B => blockEval (⇑σ) B, 1⟩

theorem card_compl_half {J : Finset (Fin (2 * m + 2))} (hJ : J.card = m + 1) :
    Jᶜ.card = m + 1 := by
  rw [card_compl, Fintype.card_fin, hJ]
  omega

theorem twoBlockTerm_isValid (σ : (Fin (m + 1) → V) →ₘₗ[K] K) {J : Finset (Fin (2 * m + 2))}
    (hJ : J.card = m + 1) : (twoBlockTerm σ J).IsValid univ ∧ 2 ≤ (twoBlockTerm σ J).P.card := by
  have hne : J.Nonempty := card_pos.1 (by omega)
  have hne' : Jᶜ.Nonempty := card_pos.1 (by rw [card_compl_half hJ]; omega)
  refine ⟨⟨isPartition_pair hne hne', fun B _ =>
    blockEval_isMultilinearOn (isMultilinearOn_univ σ) B⟩, ?_⟩
  show 2 ≤ ({J, Jᶜ} : Finset (Finset (Fin (2 * m + 2)))).card
  rw [card_pair (ne_compl_of_nonempty hne)]

theorem twoBlockTerm_weight (σ : (Fin (m + 1) → V) →ₘₗ[K] K) {J : Finset (Fin (2 * m + 2))}
    (hJ : J.card = m + 1) : weight (twoBlockTerm σ J).P = 2 * (2 * m + 3) ^ (m + 1) := by
  have hne : J.Nonempty := card_pos.1 (by omega)
  show weight ({J, Jᶜ} : Finset (Finset (Fin (2 * m + 2)))) = _
  unfold weight
  rw [sum_pair (ne_compl_of_nonempty hne), card_compl_half hJ, hJ]
  ring

theorem twoBlockTerm_eval (σ : (Fin (m + 1) → V) →ₘₗ[K] K) {J : Finset (Fin (2 * m + 2))}
    (hJ : J.card = m + 1) (h : Fin (2 * m + 2) → V) :
    (twoBlockTerm σ J).eval h = blockVal σ J h * blockVal σ Jᶜ h := by
  have hne : J.Nonempty := card_pos.1 (by omega)
  simp only [Term.eval, twoBlockTerm, one_mul]
  rw [prod_pair (ne_compl_of_nonempty hne)]
  rfl

theorem twoBlockSum_relation (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (i j : Fin (2 * m + 2)) :
    ∃ (ρ : Type) (_ : Fintype ρ) (R : ρ → Term K V (2 * m + 2)),
      Fintype.card ρ ≤ 2 ^ (2 * m + 2) ∧
      (∀ b, (R b).IsValid univ ∧ 2 ≤ (R b).P.card ∧
        weight (R b).P = 2 * (2 * m + 3) ^ (m + 1)) ∧
      ∀ h, twoBlockSum σ i j h = ∑ b, (R b).eval h := by
  let S := (univ.powersetCard (m + 1)).filter (fun J : Finset (Fin (2 * m + 2)) => i ∈ J ∧ j ∉ J)
  have hS : ∀ J ∈ S, J.card = m + 1 := fun J hJ => (mem_powersetCard.1 (mem_filter.1 hJ).1).2
  refine ⟨S, inferInstance, fun J => twoBlockTerm σ J.1, ?_, fun J => ⟨(twoBlockTerm_isValid σ
    (hS J.1 J.2)).1, (twoBlockTerm_isValid σ (hS J.1 J.2)).2, twoBlockTerm_weight σ (hS J.1 J.2)⟩,
    fun h => ?_⟩
  · calc Fintype.card S ≤ Fintype.card (Finset (Fin (2 * m + 2))) := Fintype.card_subtype_le _
      _ = 2 ^ (2 * m + 2) := by rw [Fintype.card_finset, Fintype.card_fin]
  · unfold twoBlockSum
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun J _ => (twoBlockTerm_eval σ (hS J.1 J.2) h).symm

theorem map_perm_eq_self {d : ℕ} {J : Finset (Fin d)} {τ : Equiv.Perm (Fin d)}
    (h : ∀ i ∈ J, τ i ∈ J) : J.map τ.toEmbedding = J := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map])
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  exact h y hy

theorem twoBlockProduct_comp_perm {σ : (Fin (m + 1) → V) →ₘₗ[K] K}
    (hσ : ∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) {J : Finset (Fin (2 * m + 2))}
    {τ : Equiv.Perm (Fin (2 * m + 2))} (hJ : J.map τ.toEmbedding = J)
    (z : Fin (2 * m + 2) → V) :
    blockVal σ J (z ∘ τ) * blockVal σ Jᶜ (z ∘ τ) = blockVal σ J z * blockVal σ Jᶜ z := by
  have hs : IsSymmetricOn univ (⇑σ) := fun π _ h => hσ π h
  have hJc : Jᶜ.map τ.toEmbedding = Jᶜ := by rw [map_compl_perm, hJ]
  rw [blockVal_eq_blockEval, blockVal_eq_blockEval, blockVal_eq_blockEval, blockVal_eq_blockEval,
    ← blockEval_map_perm hs, ← blockEval_map_perm hs, hJ, hJc]

theorem IsTwoBlockCocycle.sliceProperty {σ : (Fin (m + 1) → V) →ₘₗ[K] K}
    (hσ : ∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h)
    {F : (Fin (2 * m + 2) → V) → K} (hFm : IsMultilinearOn univ F) (hF : IsTwoBlockCocycle σ F)
    {I : Finset (Fin (2 * m + 2))} (hI : I.Nonempty) (hIu : I ≠ univ) :
    HasSliceProperty Set.univ I F (2 ^ (2 * m + 2)) := by
  intro y _
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra hn
    exact hIu (eq_univ_of_forall fun j => Classical.byContradiction fun hj => hn ⟨j, hj⟩)
  let π := Equiv.swap j (lastPos m)
  have hπl : π (lastPos m) = j := Equiv.swap_apply_right _ _
  let S := (univ.powersetCard (m + 1)).filter
    (fun J : Finset (Fin (2 * m + 2)) => j ∈ J ∧ lastPos m ∉ J)
  have hS : ∀ J ∈ S, J.card = m + 1 := fun J hJ => (mem_powersetCard.1 (mem_filter.1 hJ).1).2
  let good := S.filter fun J => I ⊆ J ∨ I ⊆ Jᶜ
  let bad := S.filter fun J => ¬(I ⊆ J ∨ I ⊆ Jᶜ)
  let pw : (Fin (2 * m + 2) → V) → Fin (2 * m + 2) → V := fun x => I.piecewise x y
  let s : (Fin (2 * m + 2) → V) → K := fun x =>
    F (pw x ∘ π) + ∑ J ∈ good, blockVal σ J (pw x) * blockVal σ Jᶜ (pw x)
  have hbad : ∀ J : bad, ∀ B ∈ (twoBlockTerm σ J.1).P, ¬I ⊆ B := by
    intro J B hB
    have hJ := (mem_filter.1 J.2).2
    rcases mem_insert.1 hB with rfl | hB
    · exact fun h => hJ (Or.inl h)
    · rw [mem_singleton.1 hB]; exact fun h => hJ (Or.inr h)
  have hbadS : ∀ J : bad, J.1 ∈ S := fun J => (mem_filter.1 J.2).1
  refine ⟨s, ?_, ?_, ⟨bad, inferInstance, fun J => (twoBlockTerm σ J.1).slice I y, ?_,
    fun J => ⟨(twoBlockTerm_isValid σ (hS _ (hbadS J))).1.slice (subset_univ I) y,
      Term.two_le_card_slice (twoBlockTerm_isValid σ (hS _ (hbadS J))).1 (subset_univ I) hI
        (hbad J) y⟩, fun x _ => ?_⟩⟩
  · show IsMultilinearOn I fun x =>
      F (pw x ∘ π) + ∑ J ∈ good, blockVal σ J (pw x) * blockVal σ Jᶜ (pw x)
    refine IsMultilinearOn.add ?_ (IsMultilinearOn.sum _ fun J hJ => ?_)
    · have h1 := (hFm.comp_perm π).slice I y
      rw [map_univ_perm, inter_univ] at h1
      exact h1
    · have h1 := ((twoBlockTerm_isValid σ (hS J (mem_filter.1 hJ).1)).1.isMultilinearOn).slice I y
      rw [inter_univ] at h1
      exact h1.congr fun x => twoBlockTerm_eval σ (hS J (mem_filter.1 hJ).1) _
  · intro τ hτ x
    have hpw : pw (x ∘ τ) = pw x ∘ τ := piecewise_comp_perm τ hτ x y
    have hτj : τ j = j := hτ j hj
    simp only [s]
    rw [hpw]
    congr 1
    · let μ := π.symm * τ * π
      have hμ : μ (lastPos m) = lastPos m := by
        show π.symm (τ (π (lastPos m))) = lastPos m
        rw [hπl, hτj]
        simp only [π, Equiv.symm_swap, Equiv.swap_apply_left]
      calc F ((pw x ∘ τ) ∘ π) = F ((pw x ∘ π) ∘ μ) := by
            congr 1
            funext z
            simp only [comp_apply, μ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
        _ = F (pw x ∘ π) := hF.comp_perm μ hμ _
    · refine Finset.sum_congr rfl fun J hJ => twoBlockProduct_comp_perm hσ ?_ _
      refine map_perm_eq_self fun i hi => ?_
      rcases (mem_filter.1 hJ).2 with hIJ | hIJ
      · by_cases hiI : i ∈ I
        · by_contra hn
          have : τ i ∉ I := fun h => hn (hIJ h)
          exact this (by
            by_contra hn'
            have := hτ (τ i) hn'
            exact hn' (by rw [τ.injective this]; exact hiI))
        · rw [hτ i hiI]; exact hi
      · have hiI : i ∉ I := fun h => mem_compl.1 (hIJ h) hi
        rw [hτ i hiI]; exact hi
  · calc Fintype.card bad ≤ Fintype.card (Finset (Fin (2 * m + 2))) := Fintype.card_subtype_le _
      _ = 2 ^ (2 * m + 2) := by rw [Fintype.card_finset, Fintype.card_fin]
  · have h1 := hF π (pw x)
    rw [hπl] at h1
    have hsplit : ∑ J ∈ good, blockVal σ J (pw x) * blockVal σ Jᶜ (pw x) +
        ∑ J ∈ bad, blockVal σ J (pw x) * blockVal σ Jᶜ (pw x) =
        twoBlockSum σ j (lastPos m) (pw x) :=
      Finset.sum_filter_add_sum_filter_not S _ _
    show F (pw x) - s x = _
    simp only [s]
    have h2 : F (pw x) = F (pw x ∘ π) + twoBlockSum σ j (lastPos m) (pw x) := by
      rw [← h1]; ring
    rw [h2, ← hsplit, ← Finset.sum_coe_sort bad]
    have h3 : ∀ J : bad, ((twoBlockTerm σ J.1).slice I y).eval x =
        blockVal σ J.1 (pw x) * blockVal σ J.1ᶜ (pw x) := by
      intro J
      rw [Term.eval_slice (twoBlockTerm_isValid σ (hS _ (hbadS J))).1,
        twoBlockTerm_eval σ (hS _ (hbadS J))]
    simp only [h3]
    ring

end B0117
