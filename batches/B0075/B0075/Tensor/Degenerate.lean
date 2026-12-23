module

public import B0075.Multilinear.Form
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace B0075

open Finset Module

section

variable {F : Type*} [Field F] {A : Type*} [CommRing A] [Algebra F A]

theorem mem_biSup_of_mem {ι : Type*} {s : Finset ι} {M : ι → Submodule F A} {i : ι} (hi : i ∈ s)
    {x : A} (hx : x ∈ M i) : x ∈ ⨆ i ∈ s, M i :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hx)

theorem exists_eq_sum_mul_of_mem_mul {P Q : Submodule F A} [FiniteDimensional F Q] {r : A}
    (hr : r ∈ P * Q) : ∃ a : Fin (finrank F Q) → A, (∀ i, a i ∈ P) ∧
      r = ∑ i, a i * (Module.finBasis F Q i : A) := by
  refine Submodule.mul_induction_on hr (fun p hp q hq => ?_) (fun x y hx hy => ?_)
  · let b := Module.finBasis F Q
    refine ⟨fun i => b.repr ⟨q, hq⟩ i • p, fun i => P.smul_mem _ hp, ?_⟩
    have hq' : q = ∑ i, b.repr ⟨q, hq⟩ i • (b i : A) := by
      have h := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
      rw [Submodule.coe_sum] at h
      simpa using h.symm
    refine (congrArg (p * ·) hq').trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨a', ha', rfl⟩ := hy
    exact ⟨a + a', fun i => P.add_mem (ha i) (ha' i), by simp [add_mul, sum_add_distrib]⟩

theorem exists_le_mul_of_mem_mul {P Q : Submodule F A} [FiniteDimensional F Q] {r : A}
    (hr : r ∈ P * Q) : ∃ P' ≤ P, finrank F P' ≤ finrank F Q ∧ r ∈ P' * Q := by
  obtain ⟨a, ha, rfl⟩ := exists_eq_sum_mul_of_mem_mul hr
  refine ⟨Submodule.span F (Set.range a), Submodule.span_le.2 (Set.range_subset_iff.2 ha),
    (finrank_range_le_card a).trans (Fintype.card_fin _).le, sum_mem fun i _ => ?_⟩
  exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_range_self i)) (Subtype.prop _)

end

section

variable {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]

theorem finrank_iSup_le {ι : Type*} (s : Finset ι) (W : ι → Submodule F M) :
    finrank F ↥(⨆ i ∈ s, W i) ≤ ∑ i ∈ s, finrank F (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_iSup_le_mul {ι : Type*} (s : Finset ι) (W : ι → Submodule F M) {k : ℕ}
    (h : ∀ i ∈ s, finrank F (W i) ≤ k) : finrank F ↥(⨆ i ∈ s, W i) ≤ s.card * k :=
  (finrank_iSup_le s W).trans ((sum_le_sum h).trans (by rw [sum_const, smul_eq_mul]))

end

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {α : Type*} [DecidableEq α]

def IsDegenerate (S : Finset α) (e : α) (k : ℕ) (r : (α → V) → F) : Prop :=
  ∃ H : Finset α → Submodule F ((α → V) → F), (∀ J, H J ≤ forms J ∧ finrank F (H J) ≤ k) ∧
    r ∈ ⨆ J ∈ (S.erase e).powerset.erase ∅, H J * forms (S \ J)

variable {S J : Finset α} {e : α} {k k' : ℕ} {r r' : (α → V) → F}

theorem IsDegenerate.mono (h : IsDegenerate S e k r) (hk : k ≤ k') : IsDegenerate S e k' r := by
  obtain ⟨H, hH, hr⟩ := h
  exact ⟨H, fun J => ⟨(hH J).1, (hH J).2.trans hk⟩, hr⟩

theorem isDegenerate_zero : IsDegenerate S e k (0 : (α → V) → F) :=
  ⟨fun _ => ⊥, fun _ => ⟨bot_le, by simp⟩, Submodule.zero_mem _⟩

theorem IsDegenerate.add [Fintype α] [Fintype V] (h : IsDegenerate S e k r)
    (h' : IsDegenerate S e k' r') :
    IsDegenerate S e (k + k') (r + r') := by
  obtain ⟨H, hH, hr⟩ := h
  obtain ⟨H', hH', hr'⟩ := h'
  refine ⟨fun J => H J ⊔ H' J, fun J => ⟨sup_le (hH J).1 (hH' J).1,
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (hH J).2
      (hH' J).2)⟩, Submodule.add_mem _ ?_ ?_⟩
  · exact iSup₂_mono (fun J _ => mul_le_mul' (le_sup_left (b := H' J)) le_rfl) hr
  · exact iSup₂_mono (fun J _ => mul_le_mul' (le_sup_right (a := H J)) le_rfl) hr'

theorem IsDegenerate.smul (h : IsDegenerate S e k r) (c : F) : IsDegenerate S e k (c • r) := by
  obtain ⟨H, hH, hr⟩ := h
  exact ⟨H, hH, Submodule.smul_mem _ c hr⟩

theorem IsDegenerate.neg (h : IsDegenerate S e k r) : IsDegenerate S e k (-r) := by
  obtain ⟨H, hH, hr⟩ := h
  exact ⟨H, hH, Submodule.neg_mem _ hr⟩

theorem IsDegenerate.sub [Fintype α] [Fintype V] (h : IsDegenerate S e k r)
    (h' : IsDegenerate S e k' r') :
    IsDegenerate S e (k + k') (r - r') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem isDegenerate_of_mem_mul_left (hJ : J ∈ (S.erase e).powerset.erase ∅)
    {P Q : Submodule F ((α → V) → F)} (hP : P ≤ forms J) (hk : finrank F P ≤ k)
    (hQ : Q ≤ forms (S \ J)) (hr : r ∈ P * Q) : IsDegenerate S e k r := by
  classical
  refine ⟨Function.update (fun _ => ⊥) J P, fun J' => ?_, ?_⟩
  · by_cases h : J' = J
    · subst h
      rw [Function.update_self]
      exact ⟨hP, hk⟩
    · rw [Function.update_of_ne h]
      exact ⟨bot_le, by simp⟩
  · refine mem_biSup_of_mem hJ ?_
    rw [Function.update_self]
    exact mul_le_mul' le_rfl hQ hr

theorem isDegenerate_of_mem_mul_right [Fintype α] [Fintype V]
    (hJ : J ∈ (S.erase e).powerset.erase ∅)
    {P Q : Submodule F ((α → V) → F)} (hP : P ≤ forms J) (hQ : Q ≤ forms (S \ J))
    (hk : finrank F Q ≤ k) (hr : r ∈ P * Q) : IsDegenerate S e k r := by
  obtain ⟨P', hP', hfin, hr'⟩ := exists_le_mul_of_mem_mul hr
  exact isDegenerate_of_mem_mul_left hJ (hP'.trans hP) (hfin.trans hk) hQ hr'

theorem mem_erase_powerset_of {S J : Finset α} {e : α} (hJS : J ⊆ S) (he : e ∉ J)
    (hJ : J.Nonempty) : J ∈ (S.erase e).powerset.erase ∅ :=
  mem_erase.2 ⟨hJ.ne_empty, mem_powerset.2 fun _ hi => mem_erase.2
    ⟨fun h => he (h ▸ hi), hJS hi⟩⟩

theorem isDegenerate_of_mem_mul [Fintype α] [Fintype V] (hJS : J ⊆ S) (hJ : J.Nonempty)
    (hJS' : J ≠ S)
    {P Q : Submodule F ((α → V) → F)} (hP : P ≤ forms J) (hQ : Q ≤ forms (S \ J))
    (hk : finrank F P ≤ k ∨ finrank F Q ≤ k) (hr : r ∈ P * Q) : IsDegenerate S e k r := by
  by_cases he : e ∈ J
  · have hJ' : S \ J ∈ (S.erase e).powerset.erase ∅ := by
      refine mem_erase_powerset_of sdiff_subset (fun h => (mem_sdiff.1 h).2 he) ?_
      obtain ⟨i, hi⟩ := exists_of_ssubset (lt_of_le_of_ne hJS hJS')
      exact ⟨i, mem_sdiff.2 hi⟩
    have hSJ : S \ (S \ J) = J := Finset.sdiff_sdiff_eq_self hJS
    have hP' : P ≤ forms (S \ (S \ J)) := by rw [hSJ]; exact hP
    rw [Submodule.mul_comm] at hr
    rcases hk with hk | hk
    · exact isDegenerate_of_mem_mul_right hJ' hQ (hP') hk hr
    · exact isDegenerate_of_mem_mul_left hJ' hQ hk (hP') hr
  · have hJ' := mem_erase_powerset_of hJS he hJ
    rcases hk with hk | hk
    · exact isDegenerate_of_mem_mul_left hJ' hP hk hQ hr
    · exact isDegenerate_of_mem_mul_right hJ' hP hQ hk hr

theorem isDegenerate_of_mem_iSup [Fintype α] [Fintype V] {ι : Type*} (s : Finset ι)
    (M : ι → Submodule F ((α → V) → F))
    (h : ∀ i ∈ s, ∀ x ∈ M i, IsDegenerate S e k x) (hr : r ∈ ⨆ i ∈ s, M i) :
    IsDegenerate S e (s.card * k) r := by
  classical
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum M r).1 hr
  have key : ∀ t ⊆ s, IsDegenerate S e (t.card * k) (∑ i ∈ t, (μ i : (α → V) → F)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using isDegenerate_zero
    | insert a t ha ih =>
      intro hts
      have h1 := (h a (hts (mem_insert_self a t)) _ (μ a).2).add
        (ih ((subset_insert a t).trans hts))
      rw [sum_insert ha, card_insert_of_notMem ha]
      exact h1.mono (Nat.le_of_eq (by ring))
  exact key s le_rfl

theorem IsDegenerate.exists_right [Fintype α] [Fintype V] (h : IsDegenerate S e k r) :
    ∃ H : Finset α → Submodule F ((α → V) → F), (∀ J, H J ≤ forms (S \ J) ∧
      finrank F (H J) ≤ k) ∧ r ∈ ⨆ J ∈ (S.erase e).powerset.erase ∅, forms J * H J := by
  obtain ⟨H, hH, hr⟩ := h
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ r).1 hr
  choose H' hH' hfin hμ using fun J =>
    exists_le_mul_of_mem_mul ((Submodule.mul_comm (H J) (forms (S \ J))).le (μ J).2)
  refine ⟨H', fun J => ⟨hH' J, (hfin J).trans (hH J).2⟩, sum_mem fun J hJ => ?_⟩
  refine mem_biSup_of_mem hJ ?_
  rw [Submodule.mul_comm]
  exact mul_le_mul' le_rfl (hH J).1 (hμ J)

end B0075
