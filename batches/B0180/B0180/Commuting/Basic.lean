module

public import B0180.Section.Displacement
public import B0041.Statements.Main
import Mathlib.Tactic.Common

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

section Generic

variable {Y : Type*} {d : ℕ}

structure IsCommutingOn (R : Finset Y) (t : Fin d → Y → Y) : Prop where
  maps : ∀ j, ∀ z ∈ R, t j z ∈ R
  inj : ∀ j, Set.InjOn (t j) ↑R
  comm : ∀ j k, ∀ z ∈ R, t j (t k z) = t k (t j z)

variable [DecidableEq Y]

def cost (T t : Fin d → Y → Y) (R : Finset Y) : ℕ := ∑ j, (R.filter fun z => t j z ≠ T j z).card

def CommApprox (T : Fin d → Y → Y) (R : Finset Y) (c : ℕ) : Prop :=
  ∃ t, IsCommutingOn R t ∧ cost T t R ≤ c

variable {T : Fin d → Y → Y}

theorem CommApprox.mono {R : Finset Y} {c c' : ℕ} (h : CommApprox T R c) (hc : c ≤ c') :
    CommApprox T R c' := by
  obtain ⟨t, ht, h1⟩ := h
  exact ⟨t, ht, h1.trans hc⟩

theorem commApprox_empty : CommApprox T (∅ : Finset Y) 0 := by
  refine ⟨fun _ z => z, ⟨fun _ _ hz => absurd hz (notMem_empty _), fun _ => ?_,
    fun _ _ _ hz => absurd hz (notMem_empty _)⟩, by simp [cost]⟩
  intro a ha
  exact absurd ha (notMem_empty a)

theorem commApprox_of_eq_empty {R : Finset Y} (hR : R = ∅) (c : ℕ) : CommApprox T R c := by
  subst hR
  exact commApprox_empty.mono (Nat.zero_le c)

theorem commApprox_union {R₁ R₂ : Finset Y} {c₁ c₂ : ℕ} (hd : Disjoint R₁ R₂)
    (h₁ : CommApprox T R₁ c₁) (h₂ : CommApprox T R₂ c₂) : CommApprox T (R₁ ∪ R₂) (c₁ + c₂) := by
  obtain ⟨t₁, ht₁, hc₁⟩ := h₁
  obtain ⟨t₂, ht₂, hc₂⟩ := h₂
  have hn : ∀ z ∈ R₂, z ∉ R₁ := fun z hz h => Finset.disjoint_left.1 hd h hz
  refine ⟨fun j z => if z ∈ R₁ then t₁ j z else t₂ j z, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j z hz
    show (if z ∈ R₁ then t₁ j z else t₂ j z) ∈ R₁ ∪ R₂
    by_cases h : z ∈ R₁
    · rw [ite_eq_left h]
      exact mem_union_left _ (ht₁.maps j z h)
    · rw [ite_eq_right h]
      exact mem_union_right _ (ht₂.maps j z ((mem_union.1 hz).resolve_left h))
  · intro j z hz z' hz' he0
    have hz2 : z ∈ R₁ ∨ z ∈ R₂ := mem_union.1 hz
    have hz2' : z' ∈ R₁ ∨ z' ∈ R₂ := mem_union.1 hz'
    have he : (if z ∈ R₁ then t₁ j z else t₂ j z) = (if z' ∈ R₁ then t₁ j z' else t₂ j z') := he0
    by_cases h : z ∈ R₁ <;> by_cases h' : z' ∈ R₁
    · rw [ite_eq_left h, ite_eq_left h'] at he
      exact ht₁.inj j h h' he
    · rw [ite_eq_left h, ite_eq_right h'] at he
      have a := ht₁.maps j z h
      rw [he] at a
      exact absurd a (hn _ (ht₂.maps j z' (hz2'.resolve_left h')))
    · rw [ite_eq_right h, ite_eq_left h'] at he
      have a := ht₁.maps j z' h'
      rw [← he] at a
      exact absurd a (hn _ (ht₂.maps j z (hz2.resolve_left h)))
    · rw [ite_eq_right h, ite_eq_right h'] at he
      exact ht₂.inj j (hz2.resolve_left h) (hz2'.resolve_left h') he
  · intro j k z hz
    by_cases h : z ∈ R₁
    · have h1 := ht₁.maps k z h
      have h2 := ht₁.maps j z h
      simp only [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
      exact ht₁.comm j k z h
    · have hz2 := (mem_union.1 hz).resolve_left h
      have h1 := ht₂.maps k z hz2
      have h2 := ht₂.maps j z hz2
      simp only [ite_eq_right h, ite_eq_right (hn _ h1), ite_eq_right (hn _ h2)]
      exact ht₂.comm j k z hz2
  · have e : ∀ j, ((R₁ ∪ R₂).filter fun z => (if z ∈ R₁ then t₁ j z else t₂ j z) ≠ T j z) =
        (R₁.filter fun z => t₁ j z ≠ T j z) ∪ (R₂.filter fun z => t₂ j z ≠ T j z) := by
      intro j
      ext z
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hz | hz, hne⟩
        · rw [ite_eq_left hz] at hne
          exact Or.inl ⟨hz, hne⟩
        · by_cases h : z ∈ R₁
          · rw [ite_eq_left h] at hne
            exact Or.inl ⟨h, hne⟩
          · rw [ite_eq_right h] at hne
            exact Or.inr ⟨hz, hne⟩
      · rintro (⟨hz, hne⟩ | ⟨hz, hne⟩)
        · exact ⟨Or.inl hz, by rw [ite_eq_left hz]; exact hne⟩
        · exact ⟨Or.inr hz, by rw [ite_eq_right (hn z hz)]; exact hne⟩
    show ∑ j, ((R₁ ∪ R₂).filter fun z => (if z ∈ R₁ then t₁ j z else t₂ j z) ≠ T j z).card ≤
      c₁ + c₂
    calc ∑ j, ((R₁ ∪ R₂).filter fun z => (if z ∈ R₁ then t₁ j z else t₂ j z) ≠ T j z).card
        = ∑ j, ((R₁.filter fun z => t₁ j z ≠ T j z).card +
            (R₂.filter fun z => t₂ j z ≠ T j z).card) := by
          refine sum_congr rfl fun j _ => ?_
          rw [e j, card_union_of_disjoint (disjoint_filter_filter hd)]
      _ = cost T t₁ R₁ + cost T t₂ R₂ := by rw [sum_add_distrib]; rfl
      _ ≤ c₁ + c₂ := Nat.add_le_add hc₁ hc₂

theorem commApprox_fibers {ι : Type*} [DecidableEq ι] (f : Y → ι) (c : ι → ℕ) :
    ∀ (S : Finset ι) (R : Finset Y), (∀ z ∈ R, f z ∈ S) →
      (∀ k ∈ S, CommApprox T (R.filter fun z => f z = k) (c k)) → CommApprox T R (∑
            k ∈ S, c k) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro R hR _
    exact commApprox_of_eq_empty (eq_empty_of_forall_notMem fun z hz => by simpa using hR z hz) _
  | insert k S hk ih =>
    intro R hR hc
    have e : R = (R.filter fun z => f z = k) ∪ (R.filter fun z => ¬ f z = k) :=
      (filter_union_filter_not_eq _ R).symm
    rw [sum_insert hk, e]
    refine commApprox_union (disjoint_filter_filter_not R R _) (hc k (mem_insert_self k S)) ?_
    refine ih _ (fun z hz => ?_) (fun k' hk' => ?_)
    · obtain ⟨hz, hne⟩ := mem_filter.1 hz
      exact (mem_insert.1 (hR z hz)).resolve_left hne
    · have e2 : ((R.filter fun z => ¬ f z = k).filter fun z => f z = k') =
          R.filter fun z => f z = k' := by
        rw [filter_filter]
        refine filter_congr fun z _ => ?_
        constructor
        · rintro ⟨_, h⟩
          exact h
        · intro h
          refine ⟨fun h' => hk ?_, h⟩
          rw [← h', h]
          exact hk'
      rw [e2]
      exact hc k' (mem_insert_of_mem hk')

theorem commApprox_image {Y' : Type*} [DecidableEq Y'] {T' : Fin d → Y' → Y'} {R : Finset Y} {c : ℕ}
    (g : Y → Y') (hg : Set.InjOn g ↑R) (hT : ∀ j, ∀ z ∈ R, g (T j z) = T' j (g z))
    (h : CommApprox T R c) : CommApprox T' (R.image g) c := by
  classical
  obtain ⟨t, ht, hc⟩ := h
  set t' : Fin d → Y' → Y' := fun j p =>
    if hp : ∃ z ∈ R, g z = p then g (t j (Classical.choose hp)) else p with ht'
  have key : ∀ j, ∀ z ∈ R, t' j (g z) = g (t j z) := by
    intro j z hz
    have hex : ∃ z' ∈ R, g z' = g z := ⟨z, hz, rfl⟩
    simp only [ht', dite_eq_left hex]
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    rw [hg h1 hz h2]
  refine ⟨t', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j p hp
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
    rw [key j z hz]
    exact mem_image_of_mem g (ht.maps j z hz)
  · intro j p hp p' hp' he
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨z', hz', rfl⟩ := mem_image.1 (mem_coe.1 hp')
    rw [key j z hz, key j z' hz'] at he
    rw [ht.inj j hz hz' (hg (ht.maps j z hz) (ht.maps j z' hz') he)]
  · intro j k p hp
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hp
    rw [key k z hz, key j z hz, key j _ (ht.maps k z hz), key k _ (ht.maps j z hz),
      ht.comm j k z hz]
  · unfold cost at hc ⊢
    refine le_trans (sum_le_sum fun j _ => ?_) hc
    refine (card_le_card (t := (R.filter fun z => t j z ≠ T j z).image g) fun p hp => ?_).trans
      card_image_le
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hp1
    refine mem_image.2 ⟨z, mem_filter.2 ⟨hz, fun he => hp2 ?_⟩, rfl⟩
    rw [key j z hz, he, hT j z hz]

omit [DecidableEq Y] in
theorem exists_perm_of_isCommutingOn [Fintype Y] {t : Fin d → Y → Y}
    (ht : IsCommutingOn (univ : Finset Y) t) :
    ∃ σ : Fin d → Equiv.Perm Y, (∀ j z, σ j z = t j z) ∧ PairwiseCommuting σ := by
  have hb : ∀ j, Function.Bijective (t j) := fun j =>
    Finite.injective_iff_bijective.1 fun z z' he => ht.inj j (mem_univ z) (mem_univ z') he
  refine ⟨fun j => Equiv.ofBijective (t j) (hb j), fun j z => rfl, fun i j => ?_⟩
  ext z
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact ht.comm i j z (mem_univ z)

end Generic

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

noncomputable def stepS (i : ℕ) (j : Fin d) (z : Fin d → ℤ) : Fin d → ℤ :=
  redS Λ i (z + Pi.single j 1)

variable {Λ}

theorem commApprox_lift {i : ℕ} (h : IsSection Λ i) (h' : IsSection Λ (i + 1)) {R : Finset (Fin d
      → ℤ)}
    (hR : ∀ z ∈ R, z ∈ canS Λ (i + 1)) {c : ℕ} (hc : CommApprox (stepS Λ i) R c) :
    CommApprox (stepS Λ (i + 1)) R c := by
  obtain ⟨t, ht, h1⟩ := hc
  refine ⟨t, ht, le_trans (sum_le_sum fun j _ => card_le_card fun z hz => ?_) h1⟩
  obtain ⟨hz, hne⟩ := mem_filter.1 hz
  refine mem_filter.2 ⟨hz, fun he => hne ?_⟩
  simp only [stepS] at he ⊢
  have hmem := hR _ (ht.maps j z hz)
  refine h'.uniq _ _ hmem (h'.red_mem _) ?_
  rw [he]
  have e : redS Λ (i + 1) (z + Pi.single j 1) - redS Λ i (z + Pi.single j 1) =
      (redS Λ (i + 1) (z + Pi.single j 1) - (z + Pi.single j 1)) -
        (redS Λ i (z + Pi.single j 1) - (z + Pi.single j 1)) := by abel
  rw [e]
  exact (Hs Λ (i + 1)).sub_mem (h'.red_sub _) (Hs_mono Λ (Nat.le_succ i) (h.red_sub _))

end B0180
