module

public import B0180.Commuting.Product
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

section Generic

variable {Y : Type*} [DecidableEq Y] {d : ℕ} {T : Fin d → Y → Y}

def ApproximatedBy (T : Fin d → Y → Y) (R : Finset Y) (c : ℕ) (t : Fin d → Y → Y) : Prop :=
  IsCommutingOn R t ∧ cost T t R ≤ c

theorem ApproximatedBy.commApprox {R : Finset Y} {c : ℕ} {t : Fin d → Y → Y} (h : ApproximatedBy
      T R c t) :
    CommApprox T R c :=
  ⟨t, h⟩

theorem ApproximatedBy.mono {R : Finset Y} {c c' : ℕ} {t : Fin d → Y → Y} (h : ApproximatedBy T R
      c t)
    (hc : c ≤ c') : ApproximatedBy T R c' t :=
  ⟨h.1, h.2.trans hc⟩

theorem approximatedBy_empty (t : Fin d → Y → Y) (c : ℕ) : ApproximatedBy T (∅ : Finset Y) c t := by
  refine ⟨⟨fun _ _ hz => absurd hz (notMem_empty _), fun _ => ?_,
    fun _ _ _ hz => absurd hz (notMem_empty _)⟩, by simp [cost]⟩
  intro a ha
  exact absurd ha (notMem_empty a)

theorem approximatedBy_of_eq_empty {R : Finset Y} (hR : R = ∅) (c : ℕ) (t : Fin d → Y → Y) :
    ApproximatedBy T R c t := by
  subst hR
  exact approximatedBy_empty t c

def unionMap (R₁ : Finset Y) (t₁ t₂ : Fin d → Y → Y) : Fin d → Y → Y :=
  fun j z => if z ∈ R₁ then t₁ j z else t₂ j z

theorem approximatedBy_union {R₁ R₂ : Finset Y} {c₁ c₂ : ℕ} {t₁ t₂ : Fin d → Y → Y}
    (hd : Disjoint R₁ R₂) (h₁ : ApproximatedBy T R₁ c₁ t₁) (h₂ : ApproximatedBy T R₂ c₂ t₂) :
    ApproximatedBy T (R₁ ∪ R₂) (c₁ + c₂) (unionMap R₁ t₁ t₂) := by
  obtain ⟨ht₁, hc₁⟩ := h₁
  obtain ⟨ht₂, hc₂⟩ := h₂
  have hn : ∀ z ∈ R₂, z ∉ R₁ := fun z hz h => Finset.disjoint_left.1 hd h hz
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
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
    show unionMap R₁ t₁ t₂ j (unionMap R₁ t₁ t₂ k z) = unionMap R₁ t₁ t₂ k (unionMap R₁ t₁ t₂ j z)
    unfold unionMap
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

def fiberMap {ι : Type*} (f : Y → ι) (ts : ι → Fin d → Y → Y) : Fin d → Y → Y :=
  fun j z => ts (f z) j z

theorem approximatedBy_fibers {ι : Type*} [DecidableEq ι] (f : Y → ι) (c : ι → ℕ)
    (ts : ι → Fin d → Y → Y) (S : Finset ι) (R : Finset Y) (hR : ∀ z ∈ R, f z ∈ S)
    (h : ∀ k ∈ S, ApproximatedBy T (R.filter fun z => f z = k) (c k) (ts k)) :
    ApproximatedBy T R (∑ k ∈ S, c k) (fiberMap f ts) := by
  have hmem : ∀ z ∈ R, z ∈ R.filter fun z' => f z' = f z := fun z hz => mem_filter.2 ⟨hz, rfl⟩
  have hstay : ∀ j, ∀ z ∈ R, ts (f z) j z ∈ R ∧ f (ts (f z) j z) = f z := fun j z hz =>
    mem_filter.1 ((h (f z) (hR z hz)).1.maps j z (hmem z hz))
  refine ⟨⟨fun j z hz => (hstay j z hz).1, fun j z hz z' hz' he => ?_, fun j k z hz => ?_⟩, ?_⟩
  · have hz1 : z ∈ R := mem_coe.1 hz
    have hz1' : z' ∈ R := mem_coe.1 hz'
    have he' : ts (f z) j z = ts (f z') j z' := he
    have hf : f z = f z' := by rw [← (hstay j z hz1).2, he', (hstay j z' hz1').2]
    rw [← hf] at he'
    exact (h (f z) (hR z hz1)).1.inj j (mem_coe.2 (hmem z hz1))
      (mem_coe.2 (mem_filter.2 ⟨hz1', hf.symm⟩)) he'
  · show ts (f (ts (f z) k z)) j (ts (f z) k z) = ts (f (ts (f z) j z)) k (ts (f z) j z)
    rw [(hstay k z hz).2, (hstay j z hz).2]
    exact (h (f z) (hR z hz)).1.comm j k z (hmem z hz)
  · unfold cost
    have e : ∀ j, (R.filter fun z => fiberMap f ts j z ≠ T j z).card =
        ∑ k ∈ S, ((R.filter fun z => f z = k).filter fun z => ts k j z ≠ T j z).card := by
      intro j
      rw [card_eq_sum_card_fiberwise (f := f) (t := S) (fun z hz => hR z (mem_filter.1 hz).1)]
      refine sum_congr rfl fun k _ => congrArg card ?_
      ext z
      rw [mem_filter, mem_filter, mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨hz, hne⟩, rfl⟩
        exact ⟨⟨hz, rfl⟩, hne⟩
      · rintro ⟨⟨hz, rfl⟩, hne⟩
        exact ⟨⟨hz, hne⟩, rfl⟩
    rw [sum_congr rfl fun j _ => e j, sum_comm]
    exact sum_le_sum fun k hk => (h k hk).2

open Classical in
noncomputable def imageMap {Y' : Type*} (g : Y → Y') (R : Finset Y) (t : Fin d → Y → Y) :
    Fin d → Y' → Y' :=
  fun j p => if hp : ∃ z ∈ R, g z = p then g (t j (Classical.choose hp)) else p

omit [DecidableEq Y] in
theorem imageMap_apply {Y' : Type*} {g : Y → Y'} {R : Finset Y} (hg : Set.InjOn g ↑R)
    (t : Fin d → Y → Y) (j : Fin d) {z : Y} (hz : z ∈ R) : imageMap g R t j (g z) = g (t j z) := by
  classical
  have hex : ∃ z' ∈ R, g z' = g z := ⟨z, hz, rfl⟩
  unfold imageMap
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [hg h1 hz h2]

theorem approximatedBy_image {Y' : Type*} [DecidableEq Y'] {T' : Fin d → Y' → Y'} {R : Finset Y}
    {c : ℕ} {t : Fin d → Y → Y} (g : Y → Y') (hg : Set.InjOn g ↑R)
    (hT : ∀ j, ∀ z ∈ R, g (T j z) = T' j (g z)) (h : ApproximatedBy T R c t) :
    ApproximatedBy T' (R.image g) c (imageMap g R t) := by
  obtain ⟨ht, hc⟩ := h
  have key : ∀ j, ∀ z ∈ R, imageMap g R t j (g z) = g (t j z) := fun j z hz =>
    imageMap_apply hg t j hz
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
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

end Generic

variable {d : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

theorem approximatedBy_lift {i : ℕ} (h : IsSection Λ i) (h' : IsSection Λ (i + 1)) {R : Finset
      (Fin d → ℤ)}
    (hR : ∀ z ∈ R, z ∈ canS Λ (i + 1)) {c : ℕ} {t : Fin d → (Fin d → ℤ) → Fin d → ℤ}
    (hc : ApproximatedBy (stepS Λ i) R c t) : ApproximatedBy (stepS Λ (i + 1)) R c t := by
  obtain ⟨ht, h1⟩ := hc
  refine ⟨ht, le_trans (sum_le_sum fun j _ => card_le_card fun z hz => ?_) h1⟩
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

noncomputable def repMap (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (lo hi : Fin d → ℤ) :
    Fin d → (Fin d → ℤ) → Fin d → ℤ :=
  fun j z => rep Λ i lo hi (z + Pi.single j 1)

theorem approximatedBy_prism {i : ℕ} (h : IsSection Λ i) {lo hi : Fin d → ℤ}
    (hout : ∀ m < i, Out Λ (Wc Λ m)) (L : ℕ) (hL : ∀ t ∉ Piv Λ i, hi t - lo t + 1 ≤ L) :
    ApproximatedBy (stepS Λ i) (prism Λ i lo hi)
      (2 * d * (d - i) * (1 + Bs d d) * ms Λ i * L ^ (d - i - 1)) (repMap Λ i lo hi) := by
  classical
  have hg : HasPivots (cv Λ) i := hasPivots_cv Λ hout
  by_cases hlh : ∀ t ∉ Piv Λ i, lo t ≤ hi t
  · refine ⟨isCommutingOn_rep h hlh, (cost_rep_le h L hL).trans ?_⟩
    rw [card_free Λ hg]
    have hs : ∀ j : Fin d, displacement Λ i (Pi.single j 1) ≤ Bs d d * ms Λ i := fun j =>
      (displacement_le Λ i hout _ ((nrm_single_le j 1).trans (by simp))).trans
        (Nat.mul_le_mul_right _ (Bs_mono (le_d_of_out Λ hout)))
    calc ∑ j : Fin d, ∑ _t ∈ (Piv Λ i)ᶜ, 2 * (ms Λ i + displacement Λ i (Pi.single j 1)) *
          L ^ (d - i - 1)
        ≤ ∑ _j : Fin d, ∑ _t ∈ (Piv Λ i)ᶜ, 2 * (ms Λ i + Bs d d * ms Λ i) * L ^ (d - i - 1) :=
          sum_le_sum fun j _ => sum_le_sum fun _ _ =>
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hs j) _))
      _ = 2 * d * (d - i) * (1 + Bs d d) * ms Λ i * L ^ (d - i - 1) := by
          rw [sum_const, sum_const, card_free Λ hg, card_univ, Fintype.card_fin, smul_eq_mul,
            smul_eq_mul]
          ring
  · push Not at hlh
    obtain ⟨t, ht, hlt⟩ := hlh
    refine approximatedBy_of_eq_empty (eq_empty_of_forall_notMem fun z hz => ?_) _ _
    obtain ⟨-, hb⟩ := (mem_prism Λ h).1 hz
    obtain ⟨a, b⟩ := hb t (mem_compl.2 ht)
    omega

end B0180
