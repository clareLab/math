module

public import B0178.Statements.Main
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace B0178

variable {α : Type}

def IsPartialLinearSpace (𝓛 : Set (Set α)) : Prop :=
  ∀ ℓ ∈ 𝓛, ∀ ℓ' ∈ 𝓛, ∀ a b : α, a ≠ b → a ∈ ℓ → b ∈ ℓ → a ∈ ℓ' → b ∈ ℓ' → ℓ = ℓ'

def IsIndepOfLines (𝓛 : Set (Set α)) (I : Set α) : Prop :=
  I.ncard ≤ 2 ∨ (I.ncard = 3 ∧ ∀ ℓ ∈ 𝓛, ¬ I ⊆ ℓ)

variable [Finite α] {𝓛 : Set (Set α)}

theorem isIndepOfLines_subset {I J : Set α} (hJ : IsIndepOfLines 𝓛 J) (hIJ : I ⊆ J) :
    IsIndepOfLines 𝓛 I := by
  have hle : I.ncard ≤ J.ncard := Set.ncard_le_ncard hIJ
  rcases hJ with h | ⟨h3, hn⟩
  · exact Or.inl (hle.trans h)
  · by_cases hI : I.ncard ≤ 2
    · exact Or.inl hI
    · have hIJ' : I = J := Set.eq_of_subset_of_ncard_le hIJ (by omega)
      subst hIJ'
      exact Or.inr ⟨h3, hn⟩

omit [Finite α] in
theorem ncard_le_three_of_isIndepOfLines {I : Set α} (h : IsIndepOfLines 𝓛 I) : I.ncard ≤ 3 := by
  rcases h with h | h <;> omega

theorem isIndepOfLines_augment (h𝓛 : IsPartialLinearSpace 𝓛) {I J : Set α}
    (hI : IsIndepOfLines 𝓛 I) (hJ : IsIndepOfLines 𝓛 J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ IsIndepOfLines 𝓛 (insert e I) := by
  have hJ3 := ncard_le_three_of_isIndepOfLines hJ
  by_cases hI1 : I.ncard ≤ 1
  · obtain ⟨e, heJ, heI⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    refine ⟨e, heJ, heI, Or.inl ?_⟩
    rw [Set.ncard_insert_of_notMem heI]
    omega
  have hI2 : I.ncard = 2 := by
    have := ncard_le_three_of_isIndepOfLines hI
    omega
  have hJ' : ∀ ℓ ∈ 𝓛, ¬ J ⊆ ℓ := by
    rcases hJ with h | h
    · omega
    · exact h.2
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 hI2
  by_cases hline : ∃ ℓ ∈ 𝓛, ({a, b} : Set α) ⊆ ℓ
  · obtain ⟨ℓ, hℓ, hsub⟩ := hline
    obtain ⟨e, heJ, heℓ⟩ : ∃ e ∈ J, e ∉ ℓ := by
      by_contra hc
      push Not at hc
      exact hJ' ℓ hℓ hc
    have heI : e ∉ ({a, b} : Set α) := fun h => heℓ (hsub h)
    refine ⟨e, heJ, heI, Or.inr ⟨by rw [Set.ncard_insert_of_notMem heI, hI2],
      fun ℓ' hℓ' h' => heℓ ?_⟩⟩
    have := h𝓛 ℓ hℓ ℓ' hℓ' a b hab (hsub (by simp)) (hsub (by simp)) (h' (by simp))
      (h' (by simp))
    subst this
    exact h' (Set.mem_insert e _)
  · push Not at hline
    obtain ⟨e, heJ, heI⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    exact ⟨e, heJ, heI, Or.inr ⟨by rw [Set.ncard_insert_of_notMem heI, hI2],
      fun ℓ hℓ h' => hline ℓ hℓ ((Set.subset_insert e _).trans h')⟩⟩

def matroidOfLines (𝓛 : Set (Set α)) (h𝓛 : IsPartialLinearSpace 𝓛) : Matroid α :=
  (IndepMatroid.ofFinite Set.finite_univ (IsIndepOfLines 𝓛) (Or.inl (by simp))
    (fun _ _ hJ hIJ => isIndepOfLines_subset hJ hIJ)
    (fun _ _ hI hJ hlt => isIndepOfLines_augment h𝓛 hI hJ hlt)
    (fun _ _ => Set.subset_univ _)).matroid

variable {h𝓛 : IsPartialLinearSpace 𝓛}

theorem matroidOfLines_ground : (matroidOfLines 𝓛 h𝓛).E = Set.univ := rfl

theorem matroidOfLines_indep {I : Set α} :
    (matroidOfLines 𝓛 h𝓛).Indep I ↔ IsIndepOfLines 𝓛 I := Iff.rfl

theorem isBase_matroidOfLines_iff (hT : ∃ T : Set α, T.ncard = 3 ∧ ∀ ℓ ∈ 𝓛, ¬ T ⊆ ℓ)
    {B : Set α} : (matroidOfLines 𝓛 h𝓛).IsBase B ↔ B.ncard = 3 ∧ ∀ ℓ ∈ 𝓛, ¬ B ⊆ ℓ := by
  obtain ⟨T, hT3, hTl⟩ := hT
  have hTi : (matroidOfLines 𝓛 h𝓛).Indep T := Or.inr ⟨hT3, hTl⟩
  constructor
  · intro hB
    have hBi : IsIndepOfLines 𝓛 B := hB.indep
    by_cases hB3 : B.ncard = 3
    · rcases hBi with h | h
      · omega
      · exact h
    · have hlt : B.ncard < T.ncard := by
        have := ncard_le_three_of_isIndepOfLines hBi
        omega
      obtain ⟨e, -, heB, hins⟩ := isIndepOfLines_augment h𝓛 hBi (Or.inr ⟨hT3, hTl⟩) hlt
      have h' : B = insert e B := hB.eq_of_subset_indep hins (Set.subset_insert e B)
      exact (heB (by rw [h']; exact Set.mem_insert e B)).elim
  · rintro ⟨hB3, hBl⟩
    refine Matroid.Indep.isBase_of_maximal (Or.inr ⟨hB3, hBl⟩) fun J hJ hBJ => ?_
    have hJ3 := ncard_le_three_of_isIndepOfLines (show IsIndepOfLines 𝓛 J from hJ)
    exact Set.eq_of_subset_of_ncard_le hBJ (by omega)

theorem eRank_matroidOfLines (hT : ∃ T : Set α, T.ncard = 3 ∧ ∀ ℓ ∈ 𝓛, ¬ T ⊆ ℓ) :
    (matroidOfLines 𝓛 h𝓛).eRank = 3 := by
  obtain ⟨T, hT3, hTl⟩ := hT
  have hTB : (matroidOfLines 𝓛 h𝓛).IsBase T :=
    (isBase_matroidOfLines_iff ⟨T, hT3, hTl⟩).2 ⟨hT3, hTl⟩
  rw [← hTB.encard_eq_eRank, ← (Set.toFinite T).cast_ncard_eq, hT3]
  rfl

theorem isSimpleRankThree_matroidOfLines (hT : ∃ T : Set α, T.ncard = 3 ∧ ∀ ℓ ∈ 𝓛, ¬ T ⊆ ℓ) :
    IsSimpleRankThree (matroidOfLines 𝓛 h𝓛) := by
  refine ⟨eRank_matroidOfLines hT, fun I hI => Or.inl ?_⟩
  rw [← (Set.toFinite I).cast_ncard_eq] at hI
  exact_mod_cast hI

variable {K : Type} [Field K]

omit [Finite α] in
theorem linearIndepOn_iff_det_ne_zero (v : α → Fin 3 → K) {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndepOn K v {a, b, c} ↔ Matrix.det (Matrix.of ![v a, v b, v c]) ≠ 0 := by
  let f : Fin 3 → ({a, b, c} : Set α) := ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩]
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun x => ?_⟩
    · have hij' := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij' ⊢ <;> simp_all
    · obtain ⟨x, hx⟩ := x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have e := linearIndependent_equiv (R := K) (Equiv.ofBijective f hf)
    (f := fun x : ({a, b, c} : Set α) => v x)
  have h3 : ((fun x : ({a, b, c} : Set α) => v x) ∘ Equiv.ofBijective f hf) =
      (Matrix.of ![v a, v b, v c]).row := by
    funext i
    fin_cases i <;> rfl
  rw [LinearIndepOn, ← e, h3, Matrix.linearIndependent_row_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem indep_matroidOfLines_iff (hT : ∃ T : Set α, T.ncard = 3 ∧ ∀ ℓ ∈ 𝓛, ¬ T ⊆ ℓ)
    (v : α → Fin 3 → K)
    (hv : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
      (Matrix.det (Matrix.of ![v a, v b, v c]) = 0 ↔ ∃ ℓ ∈ 𝓛, a ∈ ℓ ∧ b ∈ ℓ ∧ c ∈ ℓ))
    (I : Set α) : (matroidOfLines 𝓛 h𝓛).Indep I ↔ LinearIndependent K (fun i : I => v i) := by
  have htri : ∀ B : Set α, B.ncard = 3 → (LinearIndepOn K v B ↔ ∀ ℓ ∈ 𝓛, ¬ B ⊆ ℓ) := by
    intro B hB
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.1 hB
    rw [linearIndepOn_iff_det_ne_zero v hab hac hbc, Ne, hv a b c hab hac hbc]
    simp [Set.insert_subset_iff]
  change IsIndepOfLines 𝓛 I ↔ LinearIndepOn K v I
  constructor
  · intro hI
    have hIM : (matroidOfLines 𝓛 h𝓛).Indep I := hI
    obtain ⟨B, hB, hIB⟩ := hIM.exists_isBase_superset
    obtain ⟨hB3, hBl⟩ := (isBase_matroidOfLines_iff hT).1 hB
    exact ((htri B hB3).2 hBl).mono hIB
  · intro hI
    have hcard : I.ncard ≤ 3 := by
      have : Fintype I := Fintype.ofFinite I
      have h := LinearIndependent.fintype_card_le_finrank hI
      rw [Module.finrank_fin_fun] at h
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact h
    by_cases h2 : I.ncard ≤ 2
    · exact Or.inl h2
    · have h3 : I.ncard = 3 := by omega
      exact Or.inr ⟨h3, (htri I h3).1 hI⟩

theorem ringChar_mem_linearCharacteristicSet_matroidOfLines
    (hT : ∃ T : Set α, T.ncard = 3 ∧ ∀ ℓ ∈ 𝓛, ¬ T ⊆ ℓ) (v : α → Fin 3 → K)
    (hv : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
      (Matrix.det (Matrix.of ![v a, v b, v c]) = 0 ↔ ∃ ℓ ∈ 𝓛, a ∈ ℓ ∧ b ∈ ℓ ∧ c ∈ ℓ)) :
    ringChar K ∈ linearCharacteristicSet (matroidOfLines 𝓛 h𝓛) :=
  ⟨K, inferInstance, 3, v, rfl, indep_matroidOfLines_iff hT v hv⟩

end B0178
