module

public import B0169.FreeCoordinates
public import B0169.OrderAtMostFour

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements B0055.Labelling

open scoped Classical

def pairSet (j : Fin 10) : Finset (Fin 5) := {pairFirst j, pairSecond j}

theorem pairSet_injective : ∀ j j', pairSet j = pairSet j' → j = j' := by decide

theorem pairSet_ne_compl : ∀ j j', pairSet j ≠ (pairSet j')ᶜ := by decide

theorem exists_pairSet_of_card_eq_two :
    ∀ S : Finset (Fin 5), S.card = 2 → ∃ j, S = pairSet j := by decide

theorem mem_compl_pairSet : ∀ j x, x ∈ (pairSet j)ᶜ ↔ ∃ c, pairComplement j c = x := by decide

theorem card_pairSet : ∀ j, (pairSet j).card = 2 := by decide

theorem card_compl_pairSet : ∀ j, (pairSet j)ᶜ.card = 3 := by decide

def productOrder {b : ℕ} : Fin b ⊕ Fin b → ℕ := Sum.elim (fun _ => 2) (fun _ => 3)

noncomputable def pairLabel {b : ℕ} (j : Fin 10) (k : Fin b) : Labelling (Fin b ⊕ Fin b) 5 :=
  fun B => if B = pairSet j then some (Sum.inl k) else
    if B = (pairSet j)ᶜ then some (Sum.inr k) else none

theorem pairLabel_pairSet {b : ℕ} (j : Fin 10) (k : Fin b) :
    pairLabel j k (pairSet j) = some (Sum.inl k) := by
  simp [pairLabel]

theorem pairLabel_compl {b : ℕ} (j : Fin 10) (k : Fin b) :
    pairLabel j k (pairSet j)ᶜ = some (Sum.inr k) := by
  simp [pairLabel, (pairSet_ne_compl j j).symm]

theorem pairLabel_injective {b : ℕ} {j j' : Fin 10} {k k' : Fin b}
    (h : pairLabel j k = pairLabel j' k') : j = j' ∧ k = k' := by
  have h1 := (congrFun h (pairSet j)).symm.trans (pairLabel_pairSet j k)
  by_cases hj : pairSet j = pairSet j'
  · obtain rfl := pairSet_injective j j' hj
    rw [pairLabel_pairSet] at h1
    exact ⟨rfl, (Sum.inl_injective (Option.some_injective _ h1)).symm⟩
  · have e : pairLabel j' k' (pairSet j) = none := by
      simp [pairLabel, hj, pairSet_ne_compl j j']
    rw [e] at h1
    exact absurd h1 (by simp)

theorem permLabel_pairLabel {b : ℕ} (σ : Equiv.Perm (Fin 5)) (j : Fin 10) (k : Fin b) :
    ∃ j', (pairLabel j k).permLabel σ = pairLabel j' k := by
  have hc : ((pairSet j).map σ.toEmbedding).card = 2 := by rw [card_map, card_pairSet]
  obtain ⟨j', hj'⟩ := exists_pairSet_of_card_eq_two _ hc
  refine ⟨j', funext fun B => ?_⟩
  have key : ∀ X : Finset (Fin 5), B.map σ.symm.toEmbedding = X ↔ B = X.map σ.toEmbedding :=
    fun X => ⟨by rintro rfl; ext x; simp [Finset.mem_map_equiv],
      by rintro rfl; ext x; simp [Finset.mem_map_equiv]⟩
  have e1 : B.map σ.symm.toEmbedding = pairSet j ↔ B = pairSet j' := by
    rw [key, hj']
  have e2 : B.map σ.symm.toEmbedding = (pairSet j)ᶜ ↔ B = (pairSet j')ᶜ := by
    have hc' : ((pairSet j)ᶜ).map σ.toEmbedding = (pairSet j')ᶜ := by
      rw [← hj']
      ext x
      simp [Finset.mem_map_equiv]
    rw [key, hc']
  simp only [permLabel, pairLabel, e1, e2]

theorem supp_pairLabel {b : ℕ} (j : Fin 10) (k : Fin b) :
    (pairLabel j k).supp = {pairSet j, (pairSet j)ᶜ} := by
  ext B
  rw [mem_supp, mem_insert, mem_singleton]
  unfold pairLabel
  by_cases h1 : B = pairSet j
  · simp [h1]
  · by_cases h2 : B = (pairSet j)ᶜ
    · simp [h2, (pairSet_ne_compl j j).symm]
    · simp [h1, h2]

theorem isPartition_pairLabel {b : ℕ} (j : Fin 10) (k : Fin b) :
    IsPartition univ (pairLabel j k).supp := by
  rw [supp_pairLabel]
  refine isPartition_pair ?_ ?_
  · exact card_pos.1 (by rw [card_pairSet]; omega)
  · exact card_pos.1 (by rw [card_compl_pairSet]; omega)

theorem weight_pairLabel {b : ℕ} (j : Fin 10) (k : Fin b) :
    weight (pairLabel j k).supp = 252 := by
  rw [supp_pairLabel, weight, sum_pair (pairSet_ne_compl j j)]
  simp [card_pairSet, card_compl_pairSet]

section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

noncomputable def productForm {b : ℕ} (σ : Fin b → LinearMap.BilinForm K V)
    (C : Fin b → (Fin 3 → V) →ₘₗ[K] K) :
    (x : Fin b ⊕ Fin b) → (Fin (productOrder x) → V) →ₘₗ[K] K :=
  fun x => Sum.rec (motive := fun x => (Fin (productOrder x) → V) →ₘₗ[K] K)
    (fun i => B0066.bilinFormMultilinear (σ i)) (fun i => C i) x

omit [AddCommGroup V] [Module K V] in
theorem blockEval_compl_pairSet (C : (Fin 3 → V) → K) (j : Fin 10) (h : Fin 5 → V) :
    blockEval C (pairSet j)ᶜ h = C (h ∘ pairComplement j) := by
  unfold blockEval
  rw [dite_eq_left (card_compl_pairSet j)]
  have e : pairComplement j = ((pairSet j)ᶜ).orderEmbOfFin (card_compl_pairSet j) :=
    Finset.orderEmbOfFin_unique (card_compl_pairSet j)
      (fun c => (mem_compl_pairSet j _).2 ⟨c, rfl⟩) (pairComplement_strictMono j)
  rw [e]
  rfl

theorem exists_coeff_pairExpansion {b : ℕ} (σ : Fin b → LinearMap.BilinForm K V)
    (hσ : ∀ i x y, σ i x y = σ i y x) (C : Fin b → (Fin 3 → V) →ₘₗ[K] K) :
    ∃ c : (Fin b ⊕ Fin b → ℕ) → K, ∀ h : Fin 5 → V,
      ∑ j : Fin 10, ∑ i, σ i (h (pairFirst j)) (h (pairSecond j)) * C i (h ∘ pairComplement j) =
        ∑ μ ∈ Fintype.piFinset fun _ : Fin b ⊕ Fin b => range (5 + 1), c μ *
          symmetrisedProduct (fun x => (⟨productOrder x, ⇑(productForm σ C x)⟩ : Form K V)) μ h :=
            by
  let g : Fin b ⊕ Fin b → Form K V := fun x => ⟨productOrder x, ⇑(productForm σ C x)⟩
  let coeff : Labelling (Fin b ⊕ Fin b) 5 → K := fun L =>
    ∑ x : Fin 10 × Fin b, if L = pairLabel x.1 x.2 then 1 else 0
  have hcoeff : ∀ j k, coeff (pairLabel j k) = 1 := by
    intro j k
    simp only [coeff]
    rw [sum_eq_single (j, k)]
    · simp
    · intro x _ hx
      rw [ite_eq_right]
      intro h
      obtain ⟨h1, h2⟩ := pairLabel_injective h
      exact hx (Prod.ext h1.symm h2.symm)
    · simp
  have hcoeff0 : ∀ L, (∀ j k, L ≠ pairLabel j k) → coeff L = 0 :=
    fun L hL => sum_eq_zero fun x _ => ite_eq_right (hL x.1 x.2)
  have hinv : ∀ L : Labelling (Fin b ⊕ Fin b) 5, IsPartition univ L.supp →
      ∀ σ' : Equiv.Perm (Fin 5), coeff (L.permLabel σ') = coeff L := by
    intro L _ σ'
    by_cases hL : ∃ j k, L = pairLabel j k
    · obtain ⟨j, k, rfl⟩ := hL
      obtain ⟨j', hj'⟩ := permLabel_pairLabel σ' j k
      rw [hj', hcoeff, hcoeff]
    · push Not at hL
      rw [hcoeff0 L hL, hcoeff0]
      intro j k h
      obtain ⟨j', hj'⟩ := permLabel_pairLabel σ'.symm j k
      exact hL j' k (by rw [← hj', ← h, permLabel_symm])
  have hzero : ∀ L : Labelling (Fin b ⊕ Fin b) 5,
      (¬IsPartition univ L.supp ∨ weight L.supp ≠ 252) → coeff L = 0 := by
    intro L hL
    refine hcoeff0 L fun j k h => ?_
    subst h
    rcases hL with hL | hL
    · exact hL (isPartition_pairLabel j k)
    · exact hL (weight_pairLabel j k)
  obtain ⟨c, hc⟩ := sum_coeff_eq_sum_symmetrisedProduct g 252 coeff hinv hzero
  refine ⟨c, fun h => ?_⟩
  refine Eq.trans ?_ ((hc h).trans (by convert rfl))
  have hlab : ∀ j k, labelEval g (pairLabel j k) h =
      σ k (h (pairFirst j)) (h (pairSecond j)) * C k (h ∘ pairComplement j) := by
    intro j k
    rw [labelEval_eq, supp_pairLabel, prod_pair (pairSet_ne_compl j j), pairLabel_pairSet,
      pairLabel_compl]
    show blockEval (⇑(B0066.bilinFormMultilinear (σ k))) (pairSet j) h *
      blockEval (⇑(C k)) (pairSet j)ᶜ h = _
    rw [blockEval_compl_pairSet, pairSet,
      blockEval_pair (σ k) (hσ k) (ne_of_lt (pairFirst_lt_pairSecond j))]
  have hsum : ∑ L, coeff L * labelEval g L h = ∑ x : Fin 10 × Fin b,
      labelEval g (pairLabel x.1 x.2) h := by
    simp only [coeff, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true]
  rw [hsum, Fintype.sum_prod_type]
  simp only [hlab]

end

end B0169
