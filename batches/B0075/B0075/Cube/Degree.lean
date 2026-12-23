module

public import B0075.Cube.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace B0075

open Finset

variable {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]

def indicatorVertex (T : Finset ι) : ι → Fin 2 :=
  fun i => if i ∈ T then 1 else 0

omit [DecidableEq ι] in
theorem forall_mem_iff_subset_support (S : Finset ι) (v : ι → Fin 2) :
    (∀ i ∈ S, v i = 1) ↔ S ⊆ support v := by
  simp [Finset.subset_iff, mem_support]

theorem indicatorVertex_support (v : ι → Fin 2) : indicatorVertex (support v) = v := by
  funext i
  by_cases h : v i = 1
  · simp [indicatorVertex, mem_support, h]
  · simp only [indicatorVertex, mem_support, h, ite_false]
    exact ((fin_two_cases _).resolve_right h).symm

omit [Fintype ι] in
theorem sum_filter_subset_neg_one_pow {T U : Finset ι} (hTU : T ⊆ U) :
    ∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (S.card - T.card) = if T = U then 1 else 0 := by
  have h : ∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (S.card - T.card) =
      ∑ R ∈ (U \ T).powerset, (-1 : ℤ) ^ R.card := by
    symm
    refine Finset.sum_nbij' (fun R => T ∪ R) (fun S => S \ T) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      simp only [mem_powerset, mem_filter] at hR ⊢
      exact ⟨Finset.union_subset hTU (hR.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro S hS
      simp only [mem_powerset, mem_filter] at hS ⊢
      exact Finset.sdiff_subset_sdiff hS.1 subset_rfl
    · intro R hR
      simp only [mem_powerset] at hR
      have hdisj : Disjoint T R := Finset.disjoint_of_subset_right hR Finset.disjoint_sdiff
      exact Finset.union_sdiff_cancel_left hdisj
    · intro S hS
      simp only [mem_powerset, mem_filter] at hS
      exact Finset.union_sdiff_of_subset hS.2
    · intro R hR
      simp only [mem_powerset] at hR
      have hdisj : Disjoint T R := Finset.disjoint_of_subset_right hR Finset.disjoint_sdiff
      rw [Finset.card_union_eq_card_add_card.2 hdisj, Nat.add_sub_cancel_left]
  rw [h, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  apply propext
  rw [Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Finset.Subset.antisymm hTU h, fun h => h ▸ subset_rfl⟩

omit [Fintype ι] in
theorem sum_filter_subset_neg_one_pow' {T U : Finset ι} (hTU : T ⊆ U) :
    ∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - S.card) = if T = U then 1 else 0 := by
  have h : ∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - S.card) =
      ∑ R ∈ (U \ T).powerset, (-1 : ℤ) ^ R.card := by
    symm
    refine Finset.sum_nbij' (fun R => U \ R) (fun S => U \ S) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      simp only [mem_powerset, mem_filter] at hR ⊢
      refine ⟨Finset.sdiff_subset, fun i hi => ?_⟩
      rw [Finset.mem_sdiff]
      exact ⟨hTU hi, fun h => (Finset.mem_sdiff.1 (hR h)).2 hi⟩
    · intro S hS
      simp only [mem_powerset, mem_filter] at hS ⊢
      exact Finset.sdiff_subset_sdiff subset_rfl hS.2
    · intro R hR
      simp only [mem_powerset] at hR
      exact Finset.sdiff_sdiff_eq_self (hR.trans Finset.sdiff_subset)
    · intro S hS
      simp only [mem_powerset, mem_filter] at hS
      exact Finset.sdiff_sdiff_eq_self hS.1
    · intro R hR
      simp only [mem_powerset] at hR
      have hRU : R ⊆ U := hR.trans Finset.sdiff_subset
      rw [Finset.card_sdiff_of_subset hRU]
      congr 1
      have := Finset.card_le_card hRU
      omega
  rw [h, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  apply propext
  rw [Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Finset.Subset.antisymm hTU h, fun h => h ▸ subset_rfl⟩

omit [Fintype ι] in
theorem sum_powerset_sum_powerset {β : Type*} [AddCommMonoid β] (U : Finset ι)
    (g : Finset ι → Finset ι → β) :
    ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, g S T =
      ∑ T ∈ U.powerset, ∑ S ∈ U.powerset.filter (T ⊆ ·), g S T := by
  refine Finset.sum_comm' fun S T => ?_
  simp only [mem_powerset, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2⟩, h2.trans h1⟩
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨h1, h2⟩

def mobius (f : (ι → Fin 2) → A) (S : Finset ι) : A :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • f (indicatorVertex T)

def monomialSum {ι A : Type*} [Fintype ι] [AddCommGroup A] (a : Finset ι → A) (v : ι → Fin 2) :
    A :=
  ∑ S, if ∀ i ∈ S, v i = 1 then a S else 0

def IsDegreeLT (ι : Type*) [Fintype ι] {A : Type*} [AddCommGroup A] (r : ℕ)
    (f : (ι → Fin 2) → A) : Prop :=
  ∃ a : Finset ι → A, (∀ S, r ≤ S.card → a S = 0) ∧ ∀ v, f v = monomialSum a v

theorem monomialSum_eq_sum_powerset (a : Finset ι → A) (v : ι → Fin 2) :
    monomialSum a v = ∑ S ∈ (support v).powerset, a S := by
  have h : monomialSum a v = ∑ S, if S ∈ (support v).powerset then a S else 0 :=
    Finset.sum_congr rfl fun S _ =>
      ite_eq_ite_of_iff (by rw [mem_powerset, forall_mem_iff_subset_support])
  rw [h, Finset.sum_ite_mem, Finset.univ_inter]

omit [DecidableEq ι] in
theorem monomialSum_add (a b : Finset ι → A) (v : ι → Fin 2) :
    monomialSum (fun S => a S + b S) v = monomialSum a v + monomialSum b v := by
  unfold monomialSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

theorem monomialSum_single (S : Finset ι) (z : A) (v : ι → Fin 2) :
    monomialSum (fun S' => if S' = S then z else 0) v = if ∀ i ∈ S, v i = 1 then z else 0 := by
  simp only [monomialSum]
  rw [Finset.sum_eq_single S]
  · by_cases h : ∀ i ∈ S, v i = 1
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right h]
  · intro S' _ hS'
    by_cases h : ∀ i ∈ S', v i = 1
    · rw [ite_eq_left h, ite_eq_right hS']
    · rw [ite_eq_right h]
  · intro h
    exact absurd (Finset.mem_univ S) h

theorem support_indicatorVertex (T : Finset ι) : support (indicatorVertex T) = T := by
  ext i
  by_cases h : i ∈ T <;> simp [mem_support, indicatorVertex, h]

theorem sum_mobius (f : (ι → Fin 2) → A) (v : ι → Fin 2) : monomialSum (mobius f) v = f v := by
  rw [monomialSum_eq_sum_powerset]
  unfold mobius
  rw [sum_powerset_sum_powerset]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single (support v)]
  · rw [sum_filter_subset_neg_one_pow subset_rfl, indicatorVertex_support]
    simp
  · intro T hT hne
    rw [sum_filter_subset_neg_one_pow (mem_powerset.1 hT)]
    simp [hne]
  · intro h
    exact absurd (mem_powerset_self _) h

theorem mobius_eq_of_sum {f : (ι → Fin 2) → A} {a : Finset ι → A}
    (h : ∀ v, f v = monomialSum a v) (U : Finset ι) : mobius f U = a U := by
  unfold mobius
  have h1 : ∀ T, f (indicatorVertex T) = ∑ S ∈ T.powerset, a S := by
    intro T
    rw [h, monomialSum_eq_sum_powerset, support_indicatorVertex]
  simp_rw [h1, Finset.smul_sum]
  rw [sum_powerset_sum_powerset]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single U]
  · rw [sum_filter_subset_neg_one_pow' subset_rfl]
    simp
  · intro T hT hne
    rw [sum_filter_subset_neg_one_pow' (mem_powerset.1 hT)]
    simp [hne]
  · intro h
    exact absurd (mem_powerset_self _) h

theorem isDegreeLT_iff {r : ℕ} {f : (ι → Fin 2) → A} :
    IsDegreeLT ι r f ↔ ∀ S, r ≤ S.card → mobius f S = 0 :=
  ⟨fun ⟨_, ha, hf⟩ S hS => (mobius_eq_of_sum hf S).trans (ha S hS),
    fun h => ⟨mobius f, h, fun v => (sum_mobius f v).symm⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem mem_degree_iff {n k : ℕ} {c : (Fin n → Fin 2) → A} :
    c ∈ (CubeStructure.degree k A).cube n ↔ IsDegreeLT (Fin n) (k + 1) c := by
  constructor <;> rintro ⟨a, ha, h⟩ <;>
    exact ⟨a, fun S hS => ha S (by omega), fun v => (h v).trans
      (Finset.sum_congr rfl fun S _ => ite_eq_ite_of_iff Iff.rfl)⟩

theorem mobius_univ_eq_zero {r : ℕ} {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f)
    (hr : r ≤ Fintype.card ι) : mobius f univ = 0 :=
  isDegreeLT_iff.1 hf univ (by rwa [Finset.card_univ])

theorem support_faceProjection (T : Finset ι) (v : ι → Fin 2) :
    support (faceProjection T v) = (support v).filter (· ∈ T) := by
  ext i
  by_cases h : i ∈ T <;> simp [mem_support, faceProjection, h]

theorem mobius_comp_faceProjection (f : (ι → Fin 2) → A) (T S : Finset ι) :
    mobius (fun v => f (faceProjection T v)) S = if S ⊆ T then mobius f S else 0 := by
  refine mobius_eq_of_sum (f := fun v => f (faceProjection T v))
    (a := fun S => if S ⊆ T then mobius f S else 0) (fun v => ?_) S
  rw [← sum_mobius f (faceProjection T v), monomialSum_eq_sum_powerset, monomialSum_eq_sum_powerset,
    ← Finset.sum_filter]
  congr 1
  ext S'
  simp only [mem_powerset, mem_filter, support_faceProjection, Finset.subset_iff]
  constructor
  · intro h
    exact ⟨fun i hi => (h hi).1, fun i hi => (h hi).2⟩
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨h1 hi, h2 hi⟩

end B0075
