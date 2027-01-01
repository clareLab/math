module

public import B0194.Rank.Incidence
public import B0194.Rank.Schur

@[expose] public noncomputable section

namespace B0194

open Matrix

section PathMatrix

variable (R : Type*) [Ring R]

def pathMatrix (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  fun s t => if s = t then 1 else if (t : ℕ) + 1 = s then -1 else 0

def pathInverse (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  fun s t => if (t : ℕ) ≤ s then 1 else 0

variable {R}

theorem sum_pathMatrix_mul {k : ℕ} (s : Fin k) (f : Fin k → R) :
    ∑ t, pathMatrix R k s t * f t =
      f s - if h : (s : ℕ) = 0 then 0 else f ⟨(s : ℕ) - 1, by omega⟩ := by
  have h1 : ∀ t, pathMatrix R k s t * f t =
      (if s = t then f t else 0) + (if (t : ℕ) + 1 = s then -f t else 0) := by
    intro t
    unfold pathMatrix
    by_cases hst : s = t
    · have : ¬ (t : ℕ) + 1 = s := by rw [hst]; omega
      rw [ite_eq_left hst, ite_eq_left hst, ite_eq_right this, one_mul, add_zero]
    · rw [ite_eq_right hst, ite_eq_right hst, zero_add]
      by_cases hts : (t : ℕ) + 1 = s
      · rw [ite_eq_left hts, ite_eq_left hts, neg_one_mul]
      · rw [ite_eq_right hts, ite_eq_right hts, zero_mul]
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_add_distrib, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ s), sub_eq_add_neg]
  congr 1
  by_cases hs : (s : ℕ) = 0
  · rw [dite_eq_left hs, neg_zero]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right (by omega)
  · rw [dite_eq_right hs, Finset.sum_eq_single ⟨(s : ℕ) - 1, by omega⟩]
    · exact ite_eq_left (by simp only; omega)
    · intro t _ ht
      refine ite_eq_right fun h => ht (Fin.ext ?_)
      simp only
      omega
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem pathMatrix_mul_pathInverse (k : ℕ) : pathMatrix R k * pathInverse R k = 1 := by
  ext s u
  rw [Matrix.mul_apply, sum_pathMatrix_mul s fun t => pathInverse R k t u, Matrix.one_apply]
  unfold pathInverse
  by_cases hs : (s : ℕ) = 0
  · rw [dite_eq_left hs, sub_zero]
    by_cases hsu : s = u
    · rw [ite_eq_left hsu, ite_eq_left (by rw [hsu])]
    · rw [ite_eq_right hsu, ite_eq_right]
      intro h
      exact hsu (Fin.ext (by omega))
  · rw [dite_eq_right hs]
    by_cases hsu : s = u
    · subst hsu
      rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_right (by simp only; omega), sub_zero]
    · rw [ite_eq_right hsu]
      by_cases hus : (u : ℕ) ≤ s
      · have hus' : (u : ℕ) ≤ (s : ℕ) - 1 := by
          have : (u : ℕ) ≠ s := fun h => hsu (Fin.ext h.symm)
          omega
        rw [ite_eq_left hus, ite_eq_left (by simpa using hus'), sub_self]
      · rw [ite_eq_right hus, ite_eq_right (by simp only; omega), sub_zero]

theorem pathInverse_mul_pathMatrix (k : ℕ) : pathInverse R k * pathMatrix R k = 1 := by
  ext s u
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold pathInverse pathMatrix
  have h1 : ∀ t : Fin k, (if (t : ℕ) ≤ s then (1 : R) else 0) *
      (if t = u then 1 else if (u : ℕ) + 1 = t then -1 else 0) =
      (if t = u ∧ (t : ℕ) ≤ s then 1 else 0) +
        (if (u : ℕ) + 1 = t ∧ (t : ℕ) ≤ s then -1 else 0) := by
    intro t
    by_cases hts : (t : ℕ) ≤ s
    · rw [ite_eq_left hts, one_mul]
      by_cases htu : t = u
      · have : ¬ (u : ℕ) + 1 = t := by rw [htu]; omega
        rw [ite_eq_left htu, ite_eq_left ⟨htu, hts⟩,
          ite_eq_right fun h : (u : ℕ) + 1 = t ∧ (t : ℕ) ≤ s => this h.1, add_zero]
      · rw [ite_eq_right htu, ite_eq_right fun h : t = u ∧ (t : ℕ) ≤ s => htu h.1, zero_add]
        by_cases hut : (u : ℕ) + 1 = t
        · rw [ite_eq_left hut, ite_eq_left ⟨hut, hts⟩]
        · rw [ite_eq_right hut, ite_eq_right fun h : (u : ℕ) + 1 = t ∧ (t : ℕ) ≤ s => hut h.1]
    · rw [ite_eq_right hts, zero_mul, ite_eq_right fun h : t = u ∧ (t : ℕ) ≤ s => hts h.2,
        ite_eq_right fun h : (u : ℕ) + 1 = t ∧ (t : ℕ) ≤ s => hts h.2, add_zero]
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_add_distrib]
  have h2 : ∑ t : Fin k, (if t = u ∧ (t : ℕ) ≤ s then (1 : R) else 0) =
      if (u : ℕ) ≤ s then 1 else 0 := by
    rw [Finset.sum_eq_single u]
    · by_cases hus : (u : ℕ) ≤ s
      · rw [ite_eq_left ⟨rfl, hus⟩, ite_eq_left hus]
      · rw [ite_eq_right (not_and_of_not_right _ hus), ite_eq_right hus]
    · intro t _ htu
      exact ite_eq_right fun h => htu h.1
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h3 : ∑ t : Fin k, (if (u : ℕ) + 1 = t ∧ (t : ℕ) ≤ s then (-1 : R) else 0) =
      if (u : ℕ) + 1 ≤ s then -1 else 0 := by
    by_cases hus : (u : ℕ) + 1 ≤ s
    · rw [ite_eq_left hus, Finset.sum_eq_single ⟨(u : ℕ) + 1, by omega⟩]
      · exact ite_eq_left ⟨rfl, hus⟩
      · intro t _ htu
        refine ite_eq_right fun h => htu (Fin.ext ?_)
        simp only
        omega
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hus]
      exact Finset.sum_eq_zero fun t _ => ite_eq_right fun h : (u : ℕ) + 1 = t ∧ (t : ℕ) ≤ s =>
        hus (h.1 ▸ h.2)
  rw [h2, h3]
  by_cases hsu : s = u
  · subst hsu
    rw [ite_eq_left le_rfl, ite_eq_right (by omega), add_zero, ite_eq_left rfl]
  · rw [ite_eq_right hsu]
    by_cases hus : (u : ℕ) ≤ s
    · have : (u : ℕ) + 1 ≤ s := by
        have : (u : ℕ) ≠ s := fun h => hsu (Fin.ext h.symm)
        omega
      rw [ite_eq_left hus, ite_eq_left this, add_neg_cancel]
    · rw [ite_eq_right hus, ite_eq_right (by omega), add_zero]

end PathMatrix

section SupportLemmas

variable {G : Type*} [Group G]

theorem mem_support_single_one {a : MonoidAlgebra ℂ G} {c : ℂ}
    (ha : a = MonoidAlgebra.single 1 c) {h : G} (hh : h ∈ a.coeff.support) : h = 1 := by
  subst ha
  classical
  by_contra hne
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (Ne.symm hne)] at hh
  exact hh rfl

theorem mem_support_neg_one {h : G} (hh : h ∈ (-1 : MonoidAlgebra ℂ G).coeff.support) :
    h = 1 :=
  mem_support_single_one (c := -1) (by rw [MonoidAlgebra.single_neg, ← MonoidAlgebra.one_def]) hh

theorem mem_support_ite {p : Prop} [Decidable p] {a : MonoidAlgebra ℂ G} {h : G}
    (hh : h ∈ (if p then a else 0).coeff.support) : p ∧ h ∈ a.coeff.support := by
  by_cases hp : p
  · rw [ite_eq_left hp] at hh
    exact ⟨hp, hh⟩
  · rw [ite_eq_right hp] at hh
    simp at hh

theorem mem_support_pathMatrix {k : ℕ} {s t : Fin k} {h : G}
    (hh : h ∈ (pathMatrix (MonoidAlgebra ℂ G) k s t).coeff.support) :
    h = 1 ∧ (s = t ∨ (t : ℕ) + 1 = s) := by
  unfold pathMatrix at hh
  by_cases hst : s = t
  · rw [ite_eq_left hst] at hh
    exact ⟨mem_support_single_one MonoidAlgebra.one_def hh, Or.inl hst⟩
  · rw [ite_eq_right hst] at hh
    by_cases h2 : (t : ℕ) + 1 = s
    · rw [ite_eq_left h2] at hh
      exact ⟨mem_support_neg_one hh, Or.inr h2⟩
    · rw [ite_eq_right h2] at hh
      simp at hh

end SupportLemmas

section Linearization

variable {G : Type*} [Group G] (T : TreeAction G) (o : T.V) {ι κ : Type*}
  (A : Matrix ι κ (MonoidAlgebra ℂ G))

abbrev LinearMonomial : Type _ :=
  (p : ι × κ) × {g : G // g ∈ (A p.1 p.2).coeff.support}

def linearWalk (μ : LinearMonomial A) : T.graph.Walk o ((μ.2 : G)⁻¹ • o) :=
  Classical.choice (T.isTree.connected.preconnected o _)

abbrev LinearAux : Type _ :=
  (μ : LinearMonomial A) × Fin (linearWalk T o A μ).length

def linearCoeff (μ : LinearMonomial A) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.single (μ.2 : G) ((A μ.1.1 μ.1.2).coeff μ.2)

omit [Group G] in
theorem mem_support_linearCoeff {μ : LinearMonomial A} {h : G}
    (hh : h ∈ (linearCoeff A μ).coeff.support) : h = μ.2 := by
  classical
  by_contra hne
  rw [linearCoeff, Finsupp.mem_support_iff, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (Ne.symm hne)] at hh
  exact hh rfl

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq G]

def linearLocal [Fintype ι] [Fintype κ] : Matrix ι κ (MonoidAlgebra ℂ G) :=
  fun i j => ∑ μ : LinearMonomial A,
    if μ.1 = (i, j) ∧ (linearWalk T o A μ).length = 0 then linearCoeff A μ else 0

def linearOut : Matrix ι (LinearAux T o A) (MonoidAlgebra ℂ G) :=
  fun i a => if a.1.1.1 = i ∧ (a.2 : ℕ) + 1 = (linearWalk T o A a.1).length then
    linearCoeff A a.1 else 0

def linearIn : Matrix (LinearAux T o A) κ (MonoidAlgebra ℂ G) :=
  fun a j => if a.1.1.2 = j ∧ (a.2 : ℕ) = 0 then -1 else 0

def linearChain : Matrix (LinearAux T o A) (LinearAux T o A) (MonoidAlgebra ℂ G) :=
  blockDiagonal' fun μ => pathMatrix (MonoidAlgebra ℂ G) (linearWalk T o A μ).length

def linearChainInverse : Matrix (LinearAux T o A) (LinearAux T o A) (MonoidAlgebra ℂ G) :=
  blockDiagonal' fun μ => pathInverse (MonoidAlgebra ℂ G) (linearWalk T o A μ).length

variable [Fintype ι] [Fintype κ]

theorem linearChain_mul_inverse : linearChain T o A * linearChainInverse T o A = 1 := by
  rw [linearChain, linearChainInverse, ← blockDiagonal'_mul]
  simp only [pathMatrix_mul_pathInverse]
  exact blockDiagonal'_one

theorem linearChainInverse_mul : linearChainInverse T o A * linearChain T o A = 1 := by
  rw [linearChain, linearChainInverse, ← blockDiagonal'_mul]
  simp only [pathInverse_mul_pathMatrix]
  exact blockDiagonal'_one

theorem linearOut_mul_inverse_apply (i : ι) (μ : LinearMonomial A)
    (t : Fin (linearWalk T o A μ).length) :
    (linearOut T o A * linearChainInverse T o A) i ⟨μ, t⟩ =
      if μ.1.1 = i then linearCoeff A μ else 0 := by
  have hlen : 0 < (linearWalk T o A μ).length := by
    have := t.2
    omega
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single ⟨(linearWalk T o A μ).length - 1, by omega⟩]
    · rw [linearChainInverse, blockDiagonal'_apply_eq, linearOut]
      have h1 : ((⟨(linearWalk T o A μ).length - 1, by omega⟩ :
          Fin (linearWalk T o A μ).length) : ℕ) + 1 = (linearWalk T o A μ).length := by
        simp only
        omega
      unfold pathInverse
      have h2 : (t : ℕ) ≤ ((⟨(linearWalk T o A μ).length - 1, by omega⟩ :
          Fin (linearWalk T o A μ).length) : ℕ) := by
        simp only
        omega
      rw [ite_eq_left h2, mul_one]
      by_cases hi : μ.1.1 = i
      · rw [ite_eq_left ⟨hi, h1⟩, ite_eq_left hi]
      · rw [ite_eq_right (not_and_of_not_left _ hi), ite_eq_right hi]
    · intro s _ hs
      rw [linearOut]
      dsimp only
      rw [ite_eq_right (show ¬(μ.1.1 = i ∧ (s : ℕ) + 1 = (linearWalk T o A μ).length) from
        fun h => hs (Fin.ext (by have := h.2; simp only; omega))), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro μ' _ hμ'
    exact Finset.sum_eq_zero fun s _ => by
      rw [linearChainInverse, blockDiagonal'_apply_ne _ _ _ hμ', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem linearOut_mul_inverse_mul_apply (i : ι) (j : κ) :
    (linearOut T o A * linearChainInverse T o A * linearIn T o A) i j =
      ∑ μ : LinearMonomial A, if μ.1 = (i, j) ∧ (linearWalk T o A μ).length ≠ 0 then
        -linearCoeff A μ else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [linearOut_mul_inverse_apply]
  by_cases hlen : (linearWalk T o A μ).length = 0
  · rw [ite_eq_right (not_and_of_not_right _ (not_not_intro hlen))]
    exact Finset.sum_eq_zero fun t _ => absurd t.2 (by omega)
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [linearIn]
      by_cases hij : μ.1 = (i, j)
      · rw [ite_eq_left (Prod.ext_iff.1 hij).1, ite_eq_left ⟨(Prod.ext_iff.1 hij).2, rfl⟩,
          ite_eq_left ⟨hij, hlen⟩, mul_neg, mul_one]
      · rw [ite_eq_right (not_and_of_not_left _ hij)]
        by_cases hi : μ.1.1 = i
        · have hj : μ.1.2 ≠ j := fun hj => hij (Prod.ext hi hj)
          rw [ite_eq_right (not_and_of_not_left _ hj), mul_zero]
        · rw [ite_eq_right hi, zero_mul]
    · intro s _ hs
      rw [linearIn]
      dsimp only
      rw [ite_eq_right (show ¬(μ.1.2 = j ∧ (s : ℕ) = 0) from fun h => hs (Fin.ext h.2)),
        mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

omit [DecidableEq G] in
theorem sum_linearCoeff (i : ι) (j : κ) :
    ∑ μ : LinearMonomial A, (if μ.1 = (i, j) then linearCoeff A μ else 0) = A i j := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (i, j)]
  · refine (Finset.sum_congr rfl fun g _ => ite_eq_left rfl).trans ?_
    exact (Finset.sum_coe_sort (A i j).coeff.support
      fun g => MonoidAlgebra.single g ((A i j).coeff g)).trans
        (MonoidAlgebra.sum_coeff_single (A i j))
  · intro p _ hp
    exact Finset.sum_eq_zero fun g _ => ite_eq_right hp
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem linear_schur :
    linearLocal T o A - linearOut T o A * linearChainInverse T o A * linearIn T o A = A := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sub_apply, linearOut_mul_inverse_mul_apply]
  show (∑ μ : LinearMonomial A, (_ : MonoidAlgebra ℂ G)) - _ = _
  rw [← Finset.sum_sub_distrib, ← sum_linearCoeff A i j]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hij : μ.1 = (i, j)
  · rw [ite_eq_left hij]
    by_cases hlen : (linearWalk T o A μ).length = 0
    · rw [ite_eq_left (show μ.1 = (i, j) ∧ (linearWalk T o A μ).length = 0 from ⟨hij, hlen⟩),
        ite_eq_right (show ¬(μ.1 = (i, j) ∧ (linearWalk T o A μ).length ≠ 0) from
          fun h => h.2 hlen), sub_zero]
    · rw [ite_eq_right (show ¬(μ.1 = (i, j) ∧ (linearWalk T o A μ).length = 0) from
          fun h => hlen h.2),
        ite_eq_left (show μ.1 = (i, j) ∧ (linearWalk T o A μ).length ≠ 0 from ⟨hij, hlen⟩),
        zero_sub, neg_neg]
  · rw [ite_eq_right hij,
      ite_eq_right (show ¬(μ.1 = (i, j) ∧ (linearWalk T o A μ).length = 0) from
        fun h => hij h.1),
      ite_eq_right (show ¬(μ.1 = (i, j) ∧ (linearWalk T o A μ).length ≠ 0) from
        fun h => hij h.1), sub_zero]

def linearRow : ι ⊕ LinearAux T o A → T.V :=
  Sum.elim (fun _ => o) fun a => (linearWalk T o A a.1).getVert a.2

def linearEdge (a : LinearAux T o A) : T.V × T.V :=
  ((linearWalk T o A a.1).getVert a.2, (linearWalk T o A a.1).getVert ((a.2 : ℕ) + 1))

def linearMatrix :
    Matrix (ι ⊕ LinearAux T o A) (κ ⊕ LinearAux T o A) (MonoidAlgebra ℂ G) :=
  fromBlocks (linearLocal T o A) (linearOut T o A) (linearIn T o A) (linearChain T o A)

theorem isIncidence_linearMatrix :
    IsIncidence T (linearRow T o A) (fun _ : κ => o) (linearEdge T o A) (linearMatrix T o A) := by
  refine ⟨fun a => (linearWalk T o A a.1).adj_getVert_succ a.2.2, ?_, ?_⟩
  · intro r j h hh
    rcases r with i | a
    · rw [linearMatrix, fromBlocks_apply₁₁, linearLocal, MonoidAlgebra.coeff_sum,
        Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hh
      obtain ⟨μ, -, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
      have hμ' := mem_support_ite (Finsupp.mem_support_iff.2 hμ)
      rw [mem_support_linearCoeff A hμ'.2]
      have h0 := SimpleGraph.Walk.eq_of_length_eq_zero hμ'.1.2
      show (μ.2 : G) • o = o
      calc (μ.2 : G) • o = (μ.2 : G) • ((μ.2 : G)⁻¹ • o) := by rw [← h0]
        _ = o := smul_inv_smul _ _
    · rw [linearMatrix, fromBlocks_apply₂₁, linearIn] at hh
      have hμ := mem_support_ite hh
      rw [mem_support_neg_one hμ.2, one_smul]
      show o = (linearWalk T o A a.1).getVert a.2
      rw [hμ.1.2, SimpleGraph.Walk.getVert_zero]
  · intro r a h hh
    rcases r with i | a'
    · rw [linearMatrix, fromBlocks_apply₁₂, linearOut] at hh
      have hμ := mem_support_ite hh
      rw [mem_support_linearCoeff A hμ.2]
      right
      show (a.1.2 : G) • (linearWalk T o A a.1).getVert ((a.2 : ℕ) + 1) = o
      rw [hμ.1.2, SimpleGraph.Walk.getVert_length, smul_inv_smul]
    · rw [linearMatrix, fromBlocks_apply₂₂, linearChain] at hh
      obtain ⟨μ', s⟩ := a'
      obtain ⟨μ, t⟩ := a
      by_cases hμ : μ' = μ
      · subst hμ
        rw [blockDiagonal'_apply_eq] at hh
        obtain ⟨h1, h2⟩ := mem_support_pathMatrix hh
        rw [h1, one_smul, one_smul]
        rcases h2 with h2 | h2
        · left
          rw [h2]
          rfl
        · right
          show (linearWalk T o A _).getVert ((t : ℕ) + 1) =
            (linearWalk T o A _).getVert (s : ℕ)
          rw [h2]
      · rw [blockDiagonal'_apply_ne _ _ _ hμ] at hh
        simp at hh

theorem vnRank_linearMatrix :
    vnRank (linearMatrix T o A) = vnRank A + Fintype.card (LinearAux T o A) := by
  rw [linearMatrix, vnRank_fromBlocks_schur _ _ _ _ _ (linearChain_mul_inverse T o A)
    (linearChainInverse_mul T o A), linear_schur]

theorem vnRank_twistOf_linearMatrix {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) :
    vnRank (twistOf π (linearMatrix T o A)) =
      vnRank (twistOf π A) + d * Fintype.card (LinearAux T o A) := by
  rw [linearMatrix, vnRank_twistOf_fromBlocks_schur π _ _ _ _ _ (linearChain_mul_inverse T o A)
    (linearChainInverse_mul T o A), linear_schur]

end Linearization
section Reduction

universe u

variable {G : Type u} [Group G]

theorem twists_of_incidence (T : TreeAction G) {d : ℕ}
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (h : ∀ (ρ : Type u) (κ : Type) (ε : Type u) [Fintype ρ] [Fintype κ] [Fintype ε] (row : ρ → T.V)
      (loc : κ → T.V) (edge : ε → T.V × T.V) (M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)),
      IsIncidence T row loc edge M → vnRank (twistOf π M) = d * vnRank M) :
    Twists π := by
  classical
  intro m n A
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h1 := vnRank_twistOf_linearMatrix T o A π
  have h2 := vnRank_linearMatrix T o A
  have h3 := h _ _ _ _ _ _ _ (isIncidence_linearMatrix T o A)
  rw [h3, h2, mul_add] at h1
  rw [twist_eq_twistOf]
  linarith

end Reduction

end B0194
