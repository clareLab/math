module

public import B0114.Statements.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace B0114

open Module Matrix

variable {K : Type*} [Field K] {n : ℕ} {J : Finset ℕ}

def levelStart (J : Finset ℕ) (k : ℕ) : ℕ := (J.filter fun a => a ≤ k).sup id

def levelEnd (n : ℕ) (J : Finset ℕ) (k : ℕ) : ℕ :=
  (insert n (J.filter fun a => k < a)).min' (Finset.insert_nonempty _ _)

theorem levelStart_le (k : ℕ) : levelStart J k ≤ k :=
  Finset.sup_le fun _ ha => (Finset.mem_filter.mp ha).2

theorem le_levelStart {a k : ℕ} (ha : a ∈ J) (hak : a ≤ k) : a ≤ levelStart J k :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨ha, hak⟩)

theorem levelStart_mem (k : ℕ) : levelStart J k = 0 ∨ levelStart J k ∈ J := by
  rcases (J.filter fun a => a ≤ k).eq_empty_or_nonempty with h | h
  · left
    simp [levelStart, h]
  · right
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup _ h id
    rw [levelStart, hsup]
    exact (Finset.mem_filter.mp ha).1

theorem lt_levelEnd {k : ℕ} (hk : k < n) : k < levelEnd n J k := by
  rw [levelEnd, Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hk
  · exact (Finset.mem_filter.mp hy).2

theorem levelEnd_le {a k : ℕ} (ha : a ∈ J) (hka : k < a) : levelEnd n J k ≤ a :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha, hka⟩))

theorem levelEnd_le_n (k : ℕ) : levelEnd n J k ≤ n :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem levelEnd_mem (k : ℕ) : levelEnd n J k = n ∨ levelEnd n J k ∈ J := by
  have h := Finset.min'_mem (insert n (J.filter fun a => k < a)) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_filter.mp h).1

theorem levelStart_eq_of_mem {k k' : ℕ} (h1 : levelStart J k ≤ k')
    (h2 : k' < levelEnd n J k) : levelStart J k' = levelStart J k := by
  refine le_antisymm ?_ ?_
  · rcases levelStart_mem (J := J) k' with h | h
    · rw [h]
      exact Nat.zero_le _
    · by_cases hk : levelStart J k' ≤ k
      · exact le_levelStart h hk
      · have := levelEnd_le (n := n) h (not_le.mp hk)
        have := levelStart_le (J := J) k'
        omega
  · rcases levelStart_mem (J := J) k with h | h
    · rw [h]
      exact Nat.zero_le _
    · exact le_levelStart h h1

theorem levelEnd_eq_of_mem {k k' : ℕ} (h1 : levelStart J k ≤ k')
    (h2 : k' < levelEnd n J k) : levelEnd n J k' = levelEnd n J k := by
  refine le_antisymm ?_ ?_
  · rcases levelEnd_mem (n := n) (J := J) k with h | h
    · rw [h]
      exact levelEnd_le_n _
    · exact levelEnd_le h h2
  · rcases levelEnd_mem (n := n) (J := J) k' with h | h
    · rw [h]
      exact levelEnd_le_n _
    · have hk : k < levelEnd n J k' := by
        by_contra hk
        have h4 := le_levelStart h (not_lt.mp hk)
        have h5 : k' < n := h2.trans_le (levelEnd_le_n k)
        have h6 := lt_levelEnd (J := J) h5
        omega
      exact levelEnd_le h hk

def extP (fl : FlagPair K n J) (a : ℕ) : Submodule K (Fin n → K) :=
  if a ∈ J then fl.P a else ⊤

def extQ (fl : FlagPair K n J) (a : ℕ) : Submodule K (Fin n → K) :=
  if a ∈ J then fl.Q a else ⊤

def levelSpace (fl : FlagPair K n J) (k : ℕ) : Submodule K (Fin n → K) :=
  extP fl (levelEnd n J k) ⊓ extQ fl (levelStart J k)

theorem finrank_extP (fl : FlagPair K n J) {a : ℕ} (ha : a = n ∨ a ∈ J) :
    finrank K (extP fl a) = a := by
  by_cases h : a ∈ J
  · rw [extP, ite_eq_left h, fl.finrank_P a h]
  · rcases ha with rfl | ha
    · rw [extP, ite_eq_right h, finrank_top, Module.finrank_fin_fun]
    · exact absurd ha h

theorem finrank_extQ (fl : FlagPair K n J) {a : ℕ} (ha : a = 0 ∨ a ∈ J) :
    finrank K (extQ fl a) = n - a := by
  by_cases h : a ∈ J
  · rw [extQ, ite_eq_left h, fl.finrank_Q a h]
  · rcases ha with rfl | ha
    · rw [extQ, ite_eq_right h, finrank_top, Module.finrank_fin_fun, Nat.sub_zero]
    · exact absurd ha h

theorem le_finrank_levelSpace (fl : FlagPair K n J) {k : ℕ} (hk : k < n) :
    levelEnd n J k - levelStart J k ≤ finrank K (levelSpace fl k) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (extP fl (levelEnd n J k))
    (extQ fl (levelStart J k))
  have hle := Submodule.finrank_le (extP fl (levelEnd n J k) ⊔ extQ fl (levelStart J k))
  rw [finrank_extP fl (levelEnd_mem k), finrank_extQ fl (levelStart_mem k)] at h
  rw [Module.finrank_fin_fun] at hle
  have h1 := levelStart_le (J := J) k
  have h2 := lt_levelEnd (J := J) hk
  have h3 := levelEnd_le_n (n := n) (J := J) k
  change levelEnd n J k - levelStart J k ≤
    finrank K ↥(extP fl (levelEnd n J k) ⊓ extQ fl (levelStart J k))
  omega

noncomputable def levelBasisVector (fl : FlagPair K n J) (s j : ℕ) : levelSpace fl s :=
  if h : j < finrank K (levelSpace fl s) then finBasis K (levelSpace fl s) ⟨j, h⟩ else 0

noncomputable def adaptedVector (fl : FlagPair K n J) (k : ℕ) : Fin n → K :=
  (levelBasisVector fl (levelStart J k) (k - levelStart J k) : Fin n → K)

theorem levelBasisVector_repr (fl : FlagPair K n J) (s j j' : ℕ)
    (hj : j < finrank K (levelSpace fl s)) (hj' : j' < finrank K (levelSpace fl s)) :
    (finBasis K (levelSpace fl s)).repr (levelBasisVector fl s j) ⟨j', hj'⟩ =
      if j = j' then 1 else 0 := by
  rw [levelBasisVector, dite_eq_left hj, Basis.repr_self, Finsupp.single_apply]
  by_cases h : j = j'
  · subst h
    simp
  · rw [ite_eq_right (fun h' => h (congrArg Fin.val h')), ite_eq_right h]

theorem levelSpace_levelStart (fl : FlagPair K n J) {k : ℕ} (hk : k < n) :
    levelSpace fl (levelStart J k) = levelSpace fl k := by
  have h1 : levelStart J k ≤ levelStart J k := le_rfl
  have h2 : levelStart J k < levelEnd n J k := (levelStart_le k).trans_lt (lt_levelEnd hk)
  rw [levelSpace, levelSpace, levelStart_eq_of_mem h1 h2, levelEnd_eq_of_mem h1 h2]

theorem adaptedVector_mem (fl : FlagPair K n J) {k : ℕ} (hk : k < n) :
    adaptedVector fl k ∈ levelSpace fl k := by
  rw [← levelSpace_levelStart fl hk]
  exact (levelBasisVector fl _ _).2

theorem adaptedVector_mem_P (fl : FlagPair K n J) (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n) {a k : ℕ}
    (ha : a ∈ J) (hka : k < a) : adaptedVector fl k ∈ fl.P a := by
  have hk : k < n := hka.trans (hJ a ha).2
  have hmem := (Submodule.mem_inf.mp (adaptedVector_mem fl hk)).1
  have hle : levelEnd n J k ≤ a := levelEnd_le ha hka
  rcases levelEnd_mem (n := n) (J := J) k with h | h
  · have := (hJ a ha).2
    omega
  · rw [extP, ite_eq_left h] at hmem
    exact fl.mono_P _ h a ha hle hmem

theorem adaptedVector_mem_Q (fl : FlagPair K n J) (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n) {a k : ℕ}
    (ha : a ∈ J) (hak : a ≤ k) (hk : k < n) : adaptedVector fl k ∈ fl.Q a := by
  have hmem := (Submodule.mem_inf.mp (adaptedVector_mem fl hk)).2
  have hle : a ≤ levelStart J k := le_levelStart ha hak
  rcases levelStart_mem (J := J) k with h | h
  · have := (hJ a ha).1
    omega
  · rw [extQ, ite_eq_left h] at hmem
    exact fl.anti_Q a ha _ h hle hmem

theorem sum_lt_eq_zero (fl : FlagPair K n J) (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n) (g : Fin n → K)
    (hg : ∑ k, g k • adaptedVector fl k = 0) {a : ℕ} (ha : a = 0 ∨ a = n ∨ a ∈ J) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < a), g k • adaptedVector fl k = 0 := by
  rcases ha with rfl | rfl | ha
  · simp
  · rw [Finset.filter_true_of_mem fun k _ => k.isLt]
    exact hg
  · set x := ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < a), g k • adaptedVector fl k
    set y := ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val < a), g k • adaptedVector fl k
    have hxy : x + y = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact hg
    have hx : x ∈ fl.P a := Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (adaptedVector_mem_P fl hJ ha (Finset.mem_filter.mp hk).2)
    have hy : y ∈ fl.Q a := Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (adaptedVector_mem_Q fl hJ ha
        (not_lt.mp (Finset.mem_filter.mp hk).2) k.isLt)
    have hx' : x ∈ fl.Q a := by
      have : x = -y := eq_neg_of_add_eq_zero_left hxy
      rw [this]
      exact Submodule.neg_mem _ hy
    have hbot := (fl.isCompl a ha).inf_eq_bot
    have : x ∈ fl.P a ⊓ fl.Q a := Submodule.mem_inf.mpr ⟨hx, hx'⟩
    rw [hbot] at this
    exact (Submodule.mem_bot K).mp this

theorem linearIndependent_adaptedVector (fl : FlagPair K n J) (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n) :
    LinearIndependent K fun k : Fin n => adaptedVector fl k := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  set s := levelStart J k.val
  set e := levelEnd n J k.val
  have hks : s ≤ k.val := levelStart_le _
  have hke : k.val < e := lt_levelEnd k.isLt
  have hse : s ≤ e := hks.trans hke.le
  have hfil : Finset.univ.filter (fun k' : Fin n => k'.val < e) =
      Finset.univ.filter (fun k' : Fin n => k'.val < s) ∪
        Finset.univ.filter (fun k' : Fin n => s ≤ k'.val ∧ k'.val < e) := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun k' : Fin n => k'.val < s))
      (Finset.univ.filter (fun k' : Fin n => s ≤ k'.val ∧ k'.val < e)) := by
    rw [Finset.disjoint_filter]
    intro k' _ h1 h2
    omega
  have he := sum_lt_eq_zero fl hJ g hg (a := e) (by
    rcases levelEnd_mem (n := n) (J := J) k.val with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  have hs := sum_lt_eq_zero fl hJ g hg (a := s) (by
    rcases levelStart_mem (J := J) k.val with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h))
  rw [hfil, Finset.sum_union hdisj, hs, zero_add] at he
  set S := Finset.univ.filter (fun k' : Fin n => s ≤ k'.val ∧ k'.val < e)
  have hvec : ∀ k' ∈ S, adaptedVector fl k'.val =
      (levelBasisVector fl s (k'.val - s) : Fin n → K) := by
    intro k' hk'
    have h' := (Finset.mem_filter.mp hk').2
    rw [adaptedVector, levelStart_eq_of_mem h'.1 h'.2]
  have hsum : ∑ k' ∈ S, g k' • levelBasisVector fl s (k'.val - s) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero, ← he]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    rw [Submodule.coe_smul, hvec k' hk']
  have hfin : e - s ≤ finrank K (levelSpace fl s) := by
    rw [levelSpace_levelStart fl k.isLt]
    exact le_finrank_levelSpace fl k.isLt
  have hk' : k.val - s < finrank K (levelSpace fl s) := by omega
  have hrepr := congrArg (fun z => (finBasis K (levelSpace fl s)).repr z ⟨k.val - s, hk'⟩) hsum
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
  have hterm : ∀ k' ∈ S, g k' *
      (finBasis K (levelSpace fl s)).repr (levelBasisVector fl s (k'.val - s))
        ⟨k.val - s, hk'⟩ = if k' = k then g k else 0 := by
    intro k' hmem
    have h' := (Finset.mem_filter.mp hmem).2
    rw [levelBasisVector_repr fl s _ _ (by omega) hk']
    by_cases hkk : k' = k
    · subst hkk
      simp
    · have : k'.val - s ≠ k.val - s := fun h => hkk (Fin.ext (by omega))
      simp [this, hkk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hrepr
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks, hke⟩
  rw [ite_eq_left hkS] at hrepr
  exact hrepr

noncomputable def adaptedMatrix (fl : FlagPair K n J) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i k => adaptedVector fl k.val i

theorem isUnit_adaptedMatrix (fl : FlagPair K n J) (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n) :
    IsUnit (adaptedMatrix fl) :=
  linearIndependent_col_iff_isUnit.mp (linearIndependent_adaptedVector fl hJ)

theorem mulVec_adaptedMatrix (fl : FlagPair K n J) (x : Fin n → K) :
    adaptedMatrix fl *ᵥ x = ∑ k, x k • adaptedVector fl k.val := by
  funext i
  simp only [mulVec, dotProduct, adaptedMatrix, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem add_eq_of_P_eq_Q (fl fl' : FlagPair K n J) {a b : ℕ} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n) (h : fl'.P a = fl.Q b) : a + b = n := by
  have h1 := fl'.finrank_P a ha
  have h2 := fl.finrank_Q b hb
  rw [h] at h1
  have := (hJ b hb).2
  omega

theorem inv_mul_adaptedMatrix_eq_zero (fl fl' : FlagPair K n J) (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n)
    {a b : ℕ} (ha : a ∈ J) (hb : b ∈ J) (h : fl'.P a = fl.Q b) (k k' : Fin n)
    (hk : k.val < a) (hk' : k'.val < b) :
    ((adaptedMatrix fl)⁻¹ * adaptedMatrix fl') k' k = 0 := by
  classical
  have hG : IsUnit (adaptedMatrix fl).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_adaptedMatrix fl hJ)
  have hv : adaptedVector fl' k.val ∈ fl.Q b := by
    rw [← h]
    exact adaptedVector_mem_P fl' hJ ha hk
  obtain ⟨x, hxdef⟩ : ∃ x, x = (adaptedMatrix fl)⁻¹ *ᵥ adaptedVector fl' k.val := ⟨_, rfl⟩
  have hx : ((adaptedMatrix fl)⁻¹ * adaptedMatrix fl') k' k = x k' := by
    rw [hxdef]
    rfl
  have hGx : adaptedMatrix fl *ᵥ x = adaptedVector fl' k.val := by
    rw [hxdef, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
  obtain ⟨xl, hxl⟩ : ∃ xl : Fin n → K, xl = fun j => if j.val < b then x j else 0 := ⟨_, rfl⟩
  obtain ⟨xr, hxr⟩ : ∃ xr : Fin n → K, xr = fun j => if j.val < b then 0 else x j := ⟨_, rfl⟩
  have hsplit : x = xl + xr := by
    funext j
    rw [hxl, hxr, Pi.add_apply]
    split_ifs <;> simp
  have hl : adaptedMatrix fl *ᵥ xl ∈ fl.P b := by
    rw [mulVec_adaptedMatrix]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j.val < b
    · exact Submodule.smul_mem _ _ (adaptedVector_mem_P fl hJ hb hj)
    · simp [hxl, hj]
  have hr : adaptedMatrix fl *ᵥ xr ∈ fl.Q b := by
    rw [mulVec_adaptedMatrix]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j.val < b
    · simp [hxr, hj]
    · exact Submodule.smul_mem _ _ (adaptedVector_mem_Q fl hJ hb (not_lt.mp hj) j.isLt)
  have hl' : adaptedMatrix fl *ᵥ xl ∈ fl.Q b := by
    have : adaptedMatrix fl *ᵥ xl = adaptedVector fl' k.val - adaptedMatrix fl *ᵥ xr := by
      rw [← hGx, hsplit, mulVec_add]
      abel
    rw [this]
    exact Submodule.sub_mem _ hv hr
  have hzero : adaptedMatrix fl *ᵥ xl = 0 := by
    have : adaptedMatrix fl *ᵥ xl ∈ fl.P b ⊓ fl.Q b := Submodule.mem_inf.mpr ⟨hl, hl'⟩
    rw [(fl.isCompl b hb).inf_eq_bot] at this
    exact (Submodule.mem_bot K).mp this
  have hxl0 : xl = 0 := by
    have : (adaptedMatrix fl)⁻¹ *ᵥ (adaptedMatrix fl *ᵥ xl) = xl := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
    rw [← this, hzero, mulVec_zero]
  have := congrFun hxl0 k'
  rw [hxl] at this
  simp only [ite_eq_left hk', Pi.zero_apply] at this
  rw [hx, this]

end B0114
