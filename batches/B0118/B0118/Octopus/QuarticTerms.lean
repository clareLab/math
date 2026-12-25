module

public import B0118.Octopus.QuarticCombination
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {α : Type} [Fintype α]

theorem realInner_zero_right (f : α → ℂ) : realInner f 0 = 0 := by
  simp [realInner]

omit [Fintype α] in
theorem combinationOperator_flatMap {β γ : Type} (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ))
    (l : List γ) (F : γ → List (ℤ × Equiv.Perm β)) :
    combinationOperator ρ (l.flatMap F) = (l.map fun a => combinationOperator ρ (F a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, combinationOperator_append, ih, List.map_cons, List.sum_cons]

theorem sum_permutationsFour {M : Type} [AddCommMonoid M] (F : Equiv.Perm (Fin 4) → M) :
    (permutationsFour.map F).sum = ∑ σ, F σ := by
  have h : permutationsFour.toFinset = univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup permutationsFour_nodup, permutationsFour_length,
      Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [← h, List.sum_toFinset F permutationsFour_nodup]

theorem sum_fin_four {β M : Type} [Fintype β] [AddCommMonoid M] (F : (Fin 4 → β) → M) :
    ∑ t, F t = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  let e : (Fin 4 → β) ≃ β × β × β × β :=
    { toFun := fun t => (t 0, t 1, t 2, t 3)
      invFun := fun y => ![y.1, y.2.1, y.2.2.1, y.2.2.2]
      left_inv := fun t => by funext i; fin_cases i <;> rfl
      right_inv := fun y => rfl }
  rw [← Fintype.sum_equiv e.symm (fun y => F ![y.1, y.2.1, y.2.2.1, y.2.2.2]) F fun y => rfl]
  simp only [Fintype.sum_prod_type]

section Pair

variable {β : Type} [DecidableEq β] (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ))

def swapEnergyRep (ψ : α → ℂ) (i j : β) : ℝ :=
  realInner ψ (ψ - ρ (Equiv.swap i j) ψ)

def pairOperator (k i j : β) : Module.End ℝ (α → ℂ) :=
  combinationOperator ρ (pairCombination k i j)

omit [Fintype α] in
theorem pairOperator_apply (k i j : β) (ψ : α → ℂ) :
    pairOperator ρ k i j ψ = ρ (Equiv.swap i k) ψ + ρ (Equiv.swap j k) ψ -
      ρ (Equiv.swap i j) ψ + (if i = j then ψ else 0) := by
  unfold pairOperator pairCombination
  split_ifs with h <;> simp [combinationOperator] <;> abel

theorem realInner_pairOperator (k i j : β) (ψ : α → ℂ) :
    realInner ψ (pairOperator ρ k i j ψ) = (pairWeight i j : ℝ) * realInner ψ ψ -
      swapEnergyRep ρ ψ i k - swapEnergyRep ρ ψ j k + swapEnergyRep ρ ψ i j := by
  rw [pairOperator_apply]
  unfold swapEnergyRep pairWeight
  split_ifs with h
  · simp only [realInner_add_right, realInner_sub_right]
    push_cast
    ring
  · simp only [realInner_add_right, realInner_sub_right, realInner_zero_right]
    push_cast
    ring

theorem isSymmetricOperator_pairOperator (hρ : IsOrthogonal ρ) (k i j : β) :
    IsSymmetricOperator (pairOperator ρ k i j) := fun f f' => by
  have e : combinationInverse (pairCombination k i j) = pairCombination k i j := by
    unfold combinationInverse pairCombination
    split_ifs <;> simp [Equiv.swap_inv]
  rw [pairOperator, realInner_combinationOperator_left ρ hρ, e]

omit [Fintype α] in
theorem pairOperator_embedding {γ : Type} [DecidableEq γ] (e : γ ↪ β)
    (φ : Equiv.Perm γ →* Equiv.Perm β) (hφ : ∀ a b, φ (Equiv.swap a b) = Equiv.swap (e a) (e b))
    (k i j : γ) : pairOperator ρ (e k) (e i) (e j) = pairOperator (ρ.comp φ) k i j := by
  unfold pairOperator pairCombination
  by_cases h : i = j
  · subst h
    simp [combinationOperator, hφ]
    exact congrArg ρ (map_one φ).symm
  · have h' : e i ≠ e j := fun h'' => h (e.injective h'')
    simp [combinationOperator, hφ, h, h']

theorem pairWeight_embedding {γ : Type} [DecidableEq γ] (e : γ ↪ β) (i j : γ) :
    pairWeight (e i) (e j) = pairWeight i j := by
  simp [pairWeight, e.injective.eq_iff]

end Pair

section Quartic

variable {n : ℕ} (ρ : Equiv.Perm (Fin n) →* Module.End ℝ (α → ℂ))

def quarticTerm {β : Type} [DecidableEq β] (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ)) (k : β)
    (ψ : α → ℂ) (t : Fin 4 → β) : ℝ :=
  ((pairWeight (t 0) (t 1) * pairWeight (t 2) (t 3) : ℤ) : ℝ) * realInner ψ ψ -
    realInner (pairOperator ρ k (t 0) (t 1) ψ) (pairOperator ρ k (t 2) (t 3) ψ)

theorem realInner_quarticTerm_combination {β : Type} [DecidableEq β]
    (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ)) (hρ : IsOrthogonal ρ) (k : β) (t : Fin 4 → β)
    (ψ : α → ℂ) :
    realInner ψ (combinationOperator ρ
      ((pairWeight (t 0) (t 1) * pairWeight (t 2) (t 3), 1) ::
        combinationScale (-1) (combinationProduct (pairCombination k (t 0) (t 1))
          (pairCombination k (t 2) (t 3)))) ψ) = quarticTerm ρ k ψ t := by
  have hs := isSymmetricOperator_pairOperator ρ hρ k (t 0) (t 1) ψ
    (combinationOperator ρ (pairCombination k (t 2) (t 3)) ψ)
  unfold pairOperator at hs
  rw [combinationOperator_cons, combinationOperator_scale, combinationOperator_product]
  simp only [map_one, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, realInner_add_right, realInner_smul_right]
  rw [← hs]
  unfold quarticTerm pairOperator
  push_cast
  ring

theorem realInner_quarticCombination {β : Type} [DecidableEq β]
    (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ)) (hρ : IsOrthogonal ρ) (k : β) (t : Fin 4 → β)
    (ψ : α → ℂ) :
    realInner ψ (combinationOperator ρ (quarticCombination k t) ψ) =
      ∑ σ : Equiv.Perm (Fin 4), quarticTerm ρ k ψ (t ∘ σ) := by
  rw [quarticCombination, combinationOperator_flatMap, sum_permutationsFour, LinearMap.sum_apply,
    realInner_sum_right]
  exact Finset.sum_congr rfl fun σ _ => realInner_quarticTerm_combination ρ hρ k (t ∘ σ) ψ

theorem quarticTerm_embedding {β γ : Type} [DecidableEq β] [DecidableEq γ]
    (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ)) (e : γ ↪ β) (φ : Equiv.Perm γ →* Equiv.Perm β)
    (hφ : ∀ a b, φ (Equiv.swap a b) = Equiv.swap (e a) (e b)) (k : γ) (ψ : α → ℂ)
    (t : Fin 4 → γ) : quarticTerm ρ (e k) ψ (e ∘ t) = quarticTerm (ρ.comp φ) k ψ t := by
  unfold quarticTerm
  simp only [Function.comp_apply, pairWeight_embedding, pairOperator_embedding ρ e φ hφ]

theorem sum_quarticTerm_comp {β : Type} [DecidableEq β]
    (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ)) (k : β) (ψ : α → ℂ) (t : Fin 4 → β)
    (τ : Equiv.Perm (Fin 4)) :
    ∑ σ : Equiv.Perm (Fin 4), quarticTerm ρ k ψ ((t ∘ τ) ∘ σ) =
      ∑ σ : Equiv.Perm (Fin 4), quarticTerm ρ k ψ (t ∘ σ) :=
  Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

theorem viaEmbeddingHom_swap {β γ : Type} [DecidableEq β] [DecidableEq γ] (e : γ ↪ β) (a b : γ) :
    Equiv.Perm.viaEmbeddingHom e (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨y, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply,
      e.injective.swap_apply]
  · have ha : x ≠ e a := fun h => hx ⟨a, h.symm⟩
    have hb : x ≠ e b := fun h => hx ⟨b, h.symm⟩
    rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx,
      Equiv.swap_apply_of_ne_of_ne ha hb]

theorem sum_quarticTerm_nonneg_of_certificate {β : Type} [DecidableEq β]
    (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ)) (hρ : IsOrthogonal ρ) {m : ℕ}
    (e : Fin (m + 1) ↪ β) (q : Fin 4 → Fin (m + 1))
    (hq : positivityCertificate 96 (quarticCombination (Fin.last m) q) = true) (ψ : α → ℂ) :
    0 ≤ ∑ σ : Equiv.Perm (Fin 4), quarticTerm ρ (e (Fin.last m)) ψ ((e ∘ q) ∘ σ) := by
  have horth : IsOrthogonal (ρ.comp (Equiv.Perm.viaEmbeddingHom e)) :=
    fun g f f' => hρ _ f f'
  have h := realInner_nonneg_of_positivityCertificate _ horth (by norm_num) _ hq ψ
  rw [realInner_quarticCombination _ horth] at h
  refine h.trans_eq (Finset.sum_congr rfl fun σ _ => ?_)
  exact (quarticTerm_embedding ρ e _ (viaEmbeddingHom_swap e) (Fin.last m) ψ (q ∘ σ)).symm

theorem sum_quarticTerm_nonneg_of_factor {β : Type} [DecidableEq β]
    (ρ : Equiv.Perm β →* Module.End ℝ (α → ℂ)) (hρ : IsOrthogonal ρ) {m : ℕ} (k : β)
    (ψ : α → ℂ) (s : Fin 4 → β) (f : Fin (m + 1) → β) (hf : Function.Injective f)
    (q : Fin 4 → Fin (m + 1))
    (hq : positivityCertificate 96 (quarticCombination (Fin.last m) q) = true)
    (hk : f (Fin.last m) = k) (hs : f ∘ q = s) :
    0 ≤ ∑ σ : Equiv.Perm (Fin 4), quarticTerm ρ k ψ (s ∘ σ) := by
  subst hk hs
  exact sum_quarticTerm_nonneg_of_certificate ρ hρ ⟨f, hf⟩ q hq ψ

theorem injective_two {a k : Fin n} (ha : a ≠ k) : Function.Injective ![a, k] := by
  rw [Ne, Fin.ext_iff] at ha
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega

theorem injective_three {a b k : Fin n} (hab : a < b) (ha : a ≠ k) (hb : b ≠ k) :
    Function.Injective ![a, b, k] := by
  rw [Fin.lt_def] at hab
  rw [Ne, Fin.ext_iff] at ha hb
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega

theorem injective_four {a b c k : Fin n} (hab : a < b) (hbc : b < c) (ha : a ≠ k) (hb : b ≠ k)
    (hc : c ≠ k) : Function.Injective ![a, b, c, k] := by
  rw [Fin.lt_def] at hab hbc
  rw [Ne, Fin.ext_iff] at ha hb hc
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega

theorem injective_five {a b c d k : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : a ≠ k) (hb : b ≠ k) (hc : c ≠ k) (hd : d ≠ k) :
    Function.Injective ![a, b, c, d, k] := by
  rw [Fin.lt_def] at hab hbc hcd
  rw [Ne, Fin.ext_iff] at ha hb hc hd
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] at h ⊢ <;> omega

theorem sum_quarticTerm_nonneg (hρ : IsOrthogonal ρ) (k : Fin n) (ψ : α → ℂ) (t : Fin 4 → Fin n)
    (ht : ∀ i, t i ≠ k) : 0 ≤ ∑ σ : Equiv.Perm (Fin 4), quarticTerm ρ k ψ (t ∘ σ) := by
  rw [← sum_quarticTerm_comp ρ k ψ t (Tuple.sort t)]
  have hs : Monotone (t ∘ Tuple.sort t) := Tuple.monotone_sort t
  have hsk : ∀ i, (t ∘ Tuple.sort t) i ≠ k := fun i => ht _
  generalize t ∘ Tuple.sort t = s at hs hsk ⊢
  have h01 : s 0 ≤ s 1 := hs (by decide)
  have h12 : s 1 ≤ s 2 := hs (by decide)
  have h23 : s 2 ≤ s 3 := hs (by decide)
  rcases h01.lt_or_eq with h01 | h01 <;> rcases h12.lt_or_eq with h12 | h12 <;>
    rcases h23.lt_or_eq with h23 | h23
  · exact sum_quarticTerm_nonneg_of_factor ρ hρ k ψ s ![s 0, s 1, s 2, s 3, k]
      (injective_five h01 h12 h23 (hsk 0) (hsk 1) (hsk 2) (hsk 3)) ![0, 1, 2, 3]
      positivityCertificate_four rfl (by funext i; fin_cases i <;> simp)
  · exact sum_quarticTerm_nonneg_of_factor ρ hρ k ψ s ![s 0, s 1, s 2, k]
      (injective_four h01 h12 (hsk 0) (hsk 1) (hsk 2)) ![0, 1, 2, 2]
      positivityCertificate_three_three rfl (by funext i; fin_cases i <;> simp [h23])
  · exact sum_quarticTerm_nonneg_of_factor ρ hρ k ψ s ![s 0, s 1, s 3, k]
      (injective_four h01 (h12 ▸ h23) (hsk 0) (hsk 1) (hsk 3)) ![0, 1, 1, 2]
      positivityCertificate_three_two rfl (by funext i; fin_cases i <;> simp [h12])
  · exact sum_quarticTerm_nonneg_of_factor ρ hρ k ψ s ![s 0, s 1, k]
      (injective_three h01 (hsk 0) (hsk 1)) ![0, 1, 1, 1]
      positivityCertificate_two_three rfl (by funext i; fin_cases i <;> simp [h12, h23])
  · exact sum_quarticTerm_nonneg_of_factor ρ hρ k ψ s ![s 0, s 2, s 3, k]
      (injective_four (h01 ▸ h12) h23 (hsk 0) (hsk 2) (hsk 3)) ![0, 0, 1, 2]
      positivityCertificate_three_one rfl (by funext i; fin_cases i <;> simp [h01])
  · exact sum_quarticTerm_nonneg_of_factor ρ hρ k ψ s ![s 0, s 2, k]
      (injective_three (h01 ▸ h12) (hsk 0) (hsk 2)) ![0, 0, 1, 1]
      positivityCertificate_two_two rfl (by funext i; fin_cases i <;> simp [h01, h23])
  · exact sum_quarticTerm_nonneg_of_factor ρ hρ k ψ s ![s 0, s 3, k]
      (injective_three (h01 ▸ h12 ▸ h23) (hsk 0) (hsk 3)) ![0, 0, 0, 1]
      positivityCertificate_two_one rfl (by funext i; fin_cases i <;> simp [h01, h12])
  · exact sum_quarticTerm_nonneg_of_factor ρ hρ k ψ s ![s 0, k]
      (injective_two (hsk 0)) ![0, 0, 0, 0]
      positivityCertificate_one rfl (by funext i; fin_cases i <;> simp [h01, h12, h23])

end Quartic

end

end B0118
