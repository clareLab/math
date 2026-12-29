module

public import B0058.Cube.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace B0058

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

def monomialSum {ι' : Type*} [Fintype ι'] {A' : Type*} [AddCommGroup A'] (a : Finset ι' → A')
    (v : ι' → Fin 2) : A' :=
  ∑ S, if ∀ i ∈ S, v i = 1 then a S else 0

def IsDegreeLT (ι' : Type*) [Fintype ι'] {A' : Type*} [AddCommGroup A'] (r : ℕ)
    (f : (ι' → Fin 2) → A') : Prop :=
  ∃ a : Finset ι' → A', (∀ S, r ≤ S.card → a S = 0) ∧ ∀ v, f v = monomialSum a v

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

namespace IsDegreeLT

omit [DecidableEq ι] in
theorem zero (r : ℕ) : IsDegreeLT ι r (fun _ => (0 : A)) :=
  ⟨0, fun _ _ => rfl, fun v => by simp [monomialSum]⟩

omit [DecidableEq ι] in
theorem add {r : ℕ} {f g : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f) (hg : IsDegreeLT ι r g) :
    IsDegreeLT ι r (fun v => f v + g v) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨a + b, fun S hS => by simp [ha S hS, hb S hS], fun v => ?_⟩
  show f v + g v = _
  rw [hfa, hgb]
  exact (monomialSum_add a b v).symm

omit [DecidableEq ι] in
theorem neg {r : ℕ} {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f) :
    IsDegreeLT ι r (fun v => -f v) := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨-a, fun S hS => by simp [ha S hS], fun v => ?_⟩
  show -f v = _
  rw [hfa]
  unfold monomialSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem sub {r : ℕ} {f g : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f) (hg : IsDegreeLT ι r g) :
    IsDegreeLT ι r (fun v => f v - g v) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

omit [DecidableEq ι] in
theorem zsmul {r : ℕ} {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f) (m : ℤ) :
    IsDegreeLT ι r (fun v => m • f v) := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨m • a, fun S hS => by simp [ha S hS], fun v => ?_⟩
  show m • f v = _
  rw [hfa]
  unfold monomialSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem sum {α : Type*} (s : Finset α) {r : ℕ} {f : α → (ι → Fin 2) → A}
    (hf : ∀ a ∈ s, IsDegreeLT ι r (f a)) : IsDegreeLT ι r (fun v => ∑ a ∈ s, f a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDegreeLT.zero (ι := ι) (A := A) r
  | insert b s hb ih =>
    have h := (hf b (Finset.mem_insert_self b s)).add
      (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))
    convert h using 1
    funext v
    rw [Finset.sum_insert hb]

omit [DecidableEq ι] in
theorem mono {r r' : ℕ} (h : r ≤ r') {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f) :
    IsDegreeLT ι r' f := by
  obtain ⟨a, ha, hfa⟩ := hf
  exact ⟨a, fun S hS => ha S (h.trans hS), hfa⟩

omit [DecidableEq ι] in
theorem of_card_lt {r : ℕ} (h : Fintype.card ι < r) (f : (ι → Fin 2) → A) :
    IsDegreeLT ι r f := by
  classical
  exact ⟨mobius f, fun S hS => absurd (S.card_le_univ.trans_lt h) (by omega),
    fun v => (sum_mobius f v).symm⟩

omit [DecidableEq ι] in
theorem const (c : A) : IsDegreeLT ι 1 (fun _ => c) := by
  classical
  refine ⟨fun S => if S = ∅ then c else 0, fun S hS => ?_, fun v => ?_⟩
  · have : S ≠ ∅ := by
      rintro rfl
      simp at hS
    simp [this]
  · unfold monomialSum
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      simp [hS]
    · simp

omit [DecidableEq ι] in
theorem coord (j : ι) : IsDegreeLT ι 2 (fun v => ((v j : ℕ) : ℤ)) := by
  classical
  refine ⟨fun S => if S = {j} then 1 else 0, fun S hS => ?_, fun v => ?_⟩
  · have : S ≠ {j} := by
      rintro rfl
      simp at hS
    simp [this]
  · unfold monomialSum
    rw [Finset.sum_eq_single {j}]
    · rcases fin_two_cases (v j) with h | h <;> simp [h]
    · intro S _ hS
      simp [hS]
    · simp

theorem monomial_mul (S : Finset ι) {r : ℕ} {g : (ι → Fin 2) → A} (hg : IsDegreeLT ι r g) :
    IsDegreeLT ι (S.card + r) (fun v => if ∀ i ∈ S, v i = 1 then g v else 0) := by
  classical
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun U => ∑ T, if S ∪ T = U then b T else 0, fun U hU => ?_, fun v => ?_⟩
  · refine Finset.sum_eq_zero fun T _ => ?_
    split_ifs with hST
    · have := Finset.card_union_le S T
      rw [hST] at this
      exact hb T (by omega)
    · rfl
  · rw [monomialSum_eq_sum_powerset, Finset.sum_comm]
    have key : ∀ T, (∑ U ∈ (support v).powerset, if S ∪ T = U then b T else 0) =
        if S ∪ T ∈ (support v).powerset then b T else 0 := fun T => Finset.sum_ite_eq _ _ _
    simp_rw [key]
    by_cases hS : ∀ i ∈ S, v i = 1
    · rw [ite_eq_left hS, hgb, monomialSum_eq_sum_powerset]
      rw [forall_mem_iff_subset_support] at hS
      have e2 : (∑ T, if S ∪ T ∈ (support v).powerset then b T else 0) =
          ∑ T, if T ∈ (support v).powerset then b T else 0 :=
        Finset.sum_congr rfl fun T _ => ite_eq_ite_of_iff (by
          simp only [mem_powerset, Finset.union_subset_iff]
          exact ⟨fun h => h.2, fun h => ⟨hS, h⟩⟩)
      rw [e2, Finset.sum_ite_mem, Finset.univ_inter]
    · rw [ite_eq_right hS]
      symm
      refine Finset.sum_eq_zero fun T _ => ite_eq_right ?_
      rw [forall_mem_iff_subset_support] at hS
      simp only [mem_powerset, Finset.union_subset_iff]
      exact fun h => hS h.1

theorem smul {r r' : ℕ} {f : (ι → Fin 2) → ℤ} {g : (ι → Fin 2) → A}
    (hf : IsDegreeLT ι r f) (hg : IsDegreeLT ι r' g) :
    IsDegreeLT ι (r + r' - 1) (fun v => f v • g v) := by
  classical
  obtain ⟨a, ha, hfa⟩ := hf
  have hterm : ∀ S : Finset ι, IsDegreeLT ι (r + r' - 1)
      (fun v => a S • (if ∀ i ∈ S, v i = 1 then g v else 0)) := by
    intro S
    by_cases hS : r ≤ S.card
    · simpa [ha S hS] using IsDegreeLT.zero (ι := ι) (A := A) (r + r' - 1)
    · exact ((monomial_mul S hg).zsmul (a S)).mono (by omega)
  convert IsDegreeLT.sum (Finset.univ : Finset (Finset ι)) fun S _ => hterm S using 1
  funext v
  rw [hfa]
  unfold monomialSum
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : ∀ i ∈ S, v i = 1
  · rw [ite_eq_left hS, ite_eq_left hS]
  · rw [ite_eq_right hS, ite_eq_right hS, zero_smul, smul_zero]

omit [DecidableEq ι] in
theorem prod {α : Type*} (s : Finset α) {g : α → (ι → Fin 2) → ℤ}
    (hg : ∀ a ∈ s, IsDegreeLT ι 2 (g a)) :
    IsDegreeLT ι (s.card + 1) (fun v => ∏ a ∈ s, g a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) (1 : ℤ)
  | insert b s hb ih =>
    have h := (hg b (Finset.mem_insert_self b s)).smul
      (ih fun a ha => hg a (Finset.mem_insert_of_mem ha))
    rw [Finset.card_insert_of_notMem hb]
    convert h using 2 with v
    · omega
    · rw [Finset.prod_insert hb, smul_eq_mul]

end IsDegreeLT

omit [Fintype ι] [DecidableEq ι] in
theorem isDegreeLT_two_of_isDiscreteCubeMorphism [Fintype κ] {φ : (κ → Fin 2) → ι → Fin 2}
    (hφ : IsDiscreteCubeMorphism φ) (i : ι) : IsDegreeLT κ 2 (fun v => ((φ v i : ℕ) : ℤ)) := by
  classical
  obtain ⟨M, t, hM⟩ := hφ
  have h : IsDegreeLT κ 2 (fun v => t i + ∑ j, M i j • ((v j : ℕ) : ℤ)) :=
    ((IsDegreeLT.const (t i)).mono (by omega)).add
      (IsDegreeLT.sum _ fun j _ => (IsDegreeLT.coord j).zsmul (M i j))
  convert h using 1
  funext v
  rw [hM v i]
  simp

omit [DecidableEq ι] in
theorem IsDegreeLT.comp [Fintype κ] {r : ℕ} {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f)
    {φ : (κ → Fin 2) → ι → Fin 2} (hφ : IsDiscreteCubeMorphism φ) :
    IsDegreeLT κ r (fun v => f (φ v)) := by
  classical
  obtain ⟨a, ha, hfa⟩ := hf
  have hterm : ∀ S : Finset ι, IsDegreeLT κ r
      (fun v => (∏ i ∈ S, ((φ v i : ℕ) : ℤ)) • a S) := by
    intro S
    by_cases hS : r ≤ S.card
    · simpa [ha S hS] using IsDegreeLT.zero (ι := κ) (A := A) r
    · have h := (IsDegreeLT.prod S fun i _ => isDegreeLT_two_of_isDiscreteCubeMorphism hφ i).smul
        (IsDegreeLT.const (ι := κ) (a S))
      exact h.mono (by omega)
  convert IsDegreeLT.sum (Finset.univ : Finset (Finset ι)) fun S _ => hterm S using 1
  funext v
  rw [hfa]
  unfold monomialSum
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : ∀ i ∈ S, φ v i = 1
  · rw [ite_eq_left h, Finset.prod_eq_one (fun i hi => by simp [h i hi]), one_smul]
  · rw [ite_eq_right h]
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ S, φ v i ≠ 1 := by
      by_contra h'
      simp only [not_exists, not_and, not_not] at h'
      exact h h'
    rw [Finset.prod_eq_zero hi (by rw [(fin_two_cases _).resolve_right hne]; rfl), zero_smul]

theorem mobius_univ_eq_zero {r : ℕ} {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι r f)
    (hr : r ≤ Fintype.card ι) : mobius f univ = 0 :=
  isDegreeLT_iff.1 hf univ (by rwa [Finset.card_univ])

theorem support_faceProj (T : Finset ι) (v : ι → Fin 2) :
    support (faceProj T v) = (support v).filter (· ∈ T) := by
  ext i
  by_cases h : i ∈ T <;> simp [mem_support, faceProj, h]

theorem mobius_comp_faceProj (f : (ι → Fin 2) → A) (T S : Finset ι) :
    mobius (fun v => f (faceProj T v)) S = if S ⊆ T then mobius f S else 0 := by
  refine mobius_eq_of_sum (f := fun v => f (faceProj T v))
    (a := fun S => if S ⊆ T then mobius f S else 0) (fun v => ?_) S
  rw [← sum_mobius f (faceProj T v), monomialSum_eq_sum_powerset, monomialSum_eq_sum_powerset,
    ← Finset.sum_filter]
  congr 1
  ext S'
  simp only [mem_powerset, mem_filter, support_faceProj, Finset.subset_iff]
  constructor
  · intro h
    exact ⟨fun i hi => (h hi).1, fun i hi => (h hi).2⟩
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨h1 hi, h2 hi⟩

end B0058
