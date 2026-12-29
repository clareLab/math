module

public import B0180.Cover.Final
public import B0180.Lower.Count
public import B0180.Statements.Main
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

section Generic

variable {Y : Type*} [DecidableEq Y] {d : ℕ} {T : Fin d → Y → Y}

theorem commApprox_union_maps {R₁ R₂ : Finset Y} {c₁ c₂ : ℕ} {S₁ S₂ : Set (Finset Y)}
    (hd : Disjoint R₁ R₂)
    (h₁ : ∃ t, IsCommutingOn R₁ t ∧ cost T t R₁ ≤ c₁ ∧ ∀ A ∈ S₁, A ⊆ R₁ ∧ ∀ j, ∀ z ∈ A, t j z ∈ A)
    (h₂ : ∃ t, IsCommutingOn R₂ t ∧ cost T t R₂ ≤ c₂ ∧ ∀ A ∈ S₂, A ⊆ R₂ ∧ ∀ j, ∀ z ∈ A, t j z ∈ A) :
    ∃ t, IsCommutingOn (R₁ ∪ R₂) t ∧ cost T t (R₁ ∪ R₂) ≤ c₁ + c₂ ∧
      ∀ A ∈ S₁ ∪ S₂, A ⊆ R₁ ∪ R₂ ∧ ∀ j, ∀ z ∈ A, t j z ∈ A := by
  obtain ⟨t₁, ht₁, hc₁, hS₁⟩ := h₁
  obtain ⟨t₂, ht₂, hc₂, hS₂⟩ := h₂
  have hn : ∀ z ∈ R₂, z ∉ R₁ := fun z hz h => Finset.disjoint_left.1 hd h hz
  refine ⟨fun j z => if z ∈ R₁ then t₁ j z else t₂ j z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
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
  · intro A hA
    rcases hA with hA | hA
    · obtain ⟨hsub, hmap⟩ := hS₁ A hA
      refine ⟨hsub.trans subset_union_left, fun j z hz => ?_⟩
      show (if z ∈ R₁ then t₁ j z else t₂ j z) ∈ A
      rw [ite_eq_left (hsub hz)]
      exact hmap j z hz
    · obtain ⟨hsub, hmap⟩ := hS₂ A hA
      refine ⟨hsub.trans subset_union_right, fun j z hz => ?_⟩
      show (if z ∈ R₁ then t₁ j z else t₂ j z) ∈ A
      rw [ite_eq_right (hn z (hsub hz))]
      exact hmap j z hz

theorem commApprox_biUnion_maps {ι : Type*} [DecidableEq ι] (B : ι → Finset Y) (c : ι → ℕ) :
    ∀ I : Finset ι, (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i ∈ I, CommApprox T (B i) (c i)) →
      ∃ t, IsCommutingOn (I.biUnion B) t ∧ cost T t (I.biUnion B) ≤ ∑ i ∈ I, c i ∧
        ∀ i ∈ I, ∀ j, ∀ z ∈ B i, t j z ∈ B i := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _
    obtain ⟨t, ht, hc⟩ := commApprox_empty (T := T)
    rw [biUnion_empty, sum_empty]
    exact ⟨t, ht, hc, fun i hi => absurd hi (notMem_empty i)⟩
  | insert i I hi ih =>
    intro hd hc
    obtain ⟨t, ht, hct, hmap⟩ := ih (fun a ha b hb hab =>
      hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
      fun a ha => hc a (mem_insert_of_mem ha)
    obtain ⟨t₁, ht₁, hc₁⟩ := hc i (mem_insert_self i I)
    have hdis : Disjoint (B i) (I.biUnion B) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd i (mem_insert_self i I) j (mem_insert_of_mem hj) fun e => hi (by rw [e]; exact hj)
    obtain ⟨u, hu, hcu, hmu⟩ := commApprox_union_maps (T := T) (S₁ := {B i})
      (S₂ := {A | ∃ a ∈ I, A = B a}) hdis
      ⟨t₁, ht₁, hc₁, fun A hA => by
        rw [Set.mem_singleton_iff.1 hA]
        exact ⟨subset_rfl, fun j z hz => ht₁.maps j z hz⟩⟩
      ⟨t, ht, hct, fun A hA => by
        obtain ⟨a, ha, rfl⟩ := hA
        exact ⟨subset_biUnion_of_mem B ha, hmap a ha⟩⟩
    rw [biUnion_insert, sum_insert hi]
    refine ⟨u, hu, hcu, fun a ha j z hz => ?_⟩
    rcases mem_insert.1 ha with rfl | ha
    · exact (hmu (B a) (Set.mem_union_left _ (Set.mem_singleton _))).2 j z hz
    · exact (hmu (B a) (Set.mem_union_right _ ⟨a, ha, rfl⟩)).2 j z hz

end Generic

section Orbit

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

omit [Fintype X] in
theorem apply_mem_iff_of_mem_closure {t : Fin d → Equiv.Perm X} {A : Finset X}
    (hA : ∀ j, ∀ z ∈ A, t j z ∈ A) {g : Equiv.Perm X}
    (hg : g ∈ Subgroup.closure (Set.range t)) : ∀ z, g z ∈ A ↔ z ∈ A := by
  have hgen : ∀ j, ∀ z, t j z ∈ A ↔ z ∈ A := by
    intro j
    have himg : A.image (t j) = A := eq_of_subset_of_card_le
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        exact hA j z hz)
      (card_image_of_injective A (t j).injective).ge
    intro z
    refine ⟨fun h => ?_, hA j z⟩
    rw [← himg] at h
    obtain ⟨y, hy, he⟩ := mem_image.1 h
    rwa [← (t j).injective he]
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j, rfl⟩ := hg
    exact hgen j
  | one => intro z; simp
  | mul a b _ _ ha hb => intro z; rw [Equiv.Perm.mul_apply, ha, hb]
  | inv a _ ha =>
    intro z
    rw [← ha (a⁻¹ z), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

omit [Fintype X] in
theorem card_orbit_le {t : Fin d → Equiv.Perm X} {A : Finset X}
    (hA : ∀ j, ∀ z ∈ A, t j z ∈ A) {x : X} (hx : x ∈ A) :
    Nat.card (MulAction.orbit (Subgroup.closure (Set.range t)) x) ≤ A.card := by
  have hsub : MulAction.orbit (Subgroup.closure (Set.range t)) x ⊆ (A : Set X) := by
    rintro y ⟨g, rfl⟩
    show (g : Equiv.Perm X) x ∈ A
    exact (apply_mem_iff_of_mem_closure hA g.2 x).2 hx
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset A]
  exact Set.ncard_le_ncard hsub A.finite_toSet

theorem defectCount_le_card_defect (s : Fin d → Equiv.Perm X) :
    defectCount s ≤ (univ.filter (IsDefect s)).card * d.choose 2 := by
  rw [defectCount_eq_card]
  calc #{p : X × Fin d × Fin d | p.2.1 < p.2.2 ∧ s p.2.1 (s p.2.2 p.1) ≠ s p.2.2 (s p.2.1 p.1)}
      ≤ #((univ.filter (IsDefect s)) ×ˢ
          {x ∈ (univ : Finset (Fin d)) ×ˢ (univ : Finset (Fin d)) | x.1 < x.2}) := by
        refine card_le_card fun p hp => ?_
        simp only [mem_filter, mem_univ, true_and] at hp
        simp only [mem_product, mem_filter, mem_univ, true_and]
        exact ⟨⟨p.2.1, p.2.2, hp.1, true, true, by simpa using hp.2⟩, hp.1⟩
    _ = (univ.filter (IsDefect s)).card * d.choose 2 := by
        rw [card_product, card_product_filter_lt, card_univ, Fintype.card_fin]

end Orbit

variable {d : ℕ} [NeZero d] {X : Type*} [Fintype X] [LinearOrder X] {s : Fin d → Equiv.Perm X}

theorem commApprox_univ_maps (K : ℕ) : ∃ t : Fin d → X → X, IsCommutingOn (univ : Finset X) t ∧
    cost (fun j => ⇑(s j)) t univ ≤ ∑ c ∈ CS s K, costC s K c + d * (UX s K).card ∧
    (∀ c ∈ CS s K, ∀ j, ∀ z ∈ PB s K c, t j z ∈ PB s K c) ∧ ∀ j, ∀ z ∈ UX s K, t j z = z := by
  obtain ⟨t₁, ht₁, hc₁, hm₁⟩ := commApprox_biUnion_maps (T := fun j => ⇑(s j)) (PB s K) (costC s K)
    (CS s K) (fun c hc c' hc' hne => PB_disjoint hc hc' hne) fun c hc => commApprox_PB hc
  have hd : Disjoint ((CS s K).biUnion (PB s K)) (UX s K) := by
    rw [biUnion_PB, Finset.disjoint_left]
    intro p hp hpU
    exact (mem_filter.1 hpU).2 hp
  have hid : cost (fun j => ⇑(s j)) (fun _ z => z) (UX s K) ≤ d * (UX s K).card := by
    unfold cost
    calc ∑ j, ((UX s K).filter fun z => z ≠ s j z).card ≤ ∑ _j : Fin d, (UX s K).card :=
          sum_le_sum fun j _ => card_filter_le _ _
      _ = d * (UX s K).card := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨t, ht, hc, hm⟩ := commApprox_union_maps (T := fun j => ⇑(s j))
    (S₁ := {A | ∃ c ∈ CS s K, A = PB s K c}) (S₂ := {A | ∃ z ∈ UX s K, A = {z}}) hd
    ⟨t₁, ht₁, hc₁, fun A hA => by
      obtain ⟨c, hc, rfl⟩ := hA
      exact ⟨subset_biUnion_of_mem _ hc, hm₁ c hc⟩⟩
    ⟨fun _ z => z, ⟨fun _ z hz => hz, fun _ => fun a _ b _ h => h, fun _ _ _ _ => rfl⟩, hid,
      fun A hA => by
        obtain ⟨z, hz, rfl⟩ := hA
        exact ⟨singleton_subset_iff.2 hz, fun j y hy => hy⟩⟩
  have e : (CS s K).biUnion (PB s K) ∪ UX s K = univ := by
    rw [biUnion_PB]
    ext p
    simp only [mem_union, mem_univ, iff_true]
    by_cases hp : p ∈ covS s K (K + 1)
    · exact Or.inl hp
    · exact Or.inr (mem_filter.2 ⟨mem_univ p, hp⟩)
  rw [e] at ht hc
  refine ⟨t, ht, hc, fun c hc' j z hz => ?_, fun j z hz => ?_⟩
  · exact (hm (PB s K c) (Set.mem_union_left _ ⟨c, hc', rfl⟩)).2 j z hz
  · exact mem_singleton.1
      ((hm {z} (Set.mem_union_right _ ⟨z, hz, rfl⟩)).2 j z (mem_singleton_self z))

theorem card_PB_le {K : ℕ} {c : ℕ × X} :
    (PB s K c).card ≤ (2 * c0B d + 1) ^ d * scl K c.1 ^ d := by
  have hr := one_le_scl K c.1
  have h1 : PB s K c ⊆ EC s c.2 (scl K c.1) := by
    intro p hp
    unfold PB at hp
    exact (mem_filter.1 hp).1
  have h2 : QC s c.2 (scl K c.1) ⊆ box (c0B d * scl K c.1) := fun z hz =>
    mem_box.2 (nrm_le_of_mem_QC hz)
  calc (PB s K c).card ≤ (EC s c.2 (scl K c.1)).card := card_le_card h1
    _ ≤ (QC s c.2 (scl K c.1)).card := by unfold EC; exact card_image_le
    _ ≤ (box (c0B d * scl K c.1) : Finset (Fin d → ℤ)).card := card_le_card h2
    _ = (2 * (c0B d * scl K c.1) + 1) ^ d := card_box _
    _ ≤ ((2 * c0B d + 1) * scl K c.1) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    _ = (2 * c0B d + 1) ^ d * scl K c.1 ^ d := mul_pow _ _ _

theorem upper_bound_orbit (hd : 2 ≤ d) (s : Fin d → Equiv.Perm X) :
    ∃ σ : Fin d → Equiv.Perm X, PairwiseCommuting σ ∧
      changeCount s σ ^ d ≤ cD d * Fintype.card X ^ (d - 1) *
        defectCount s ∧
      ∀ x : X, defectCount s *
        Nat.card (MulAction.orbit (Subgroup.closure (Set.range σ)) x) ≤
          d.choose 2 * (2 * c0B d + 1) ^ d * Fintype.card X := by
  by_cases hD : defectCount s = 0
  · refine ⟨s, pairwiseCommuting_of_defect_zero s hD, ?_, fun x => ?_⟩
    · have h0 : changeCount s s = 0 := by
        rw [changeCount_eq_sum]
        simp
      rw [h0, zero_pow (by omega)]
      exact Nat.zero_le _
    · rw [hD, zero_mul]
      exact Nat.zero_le _
  · set B := (univ.filter (IsDefect s)).card with hB
    set n := Fintype.card X with hn
    have hB1 : 1 ≤ B := by
      have hpos : 0 < defectCount s := Nat.pos_of_ne_zero hD
      unfold defectCount at hpos
      rw [Nat.card_eq_fintype_card] at hpos
      obtain ⟨⟨⟨x, i, j⟩, hij, hne⟩⟩ := Fintype.card_pos_iff.1 hpos
      refine card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, i, j, hij, true, true, ?_⟩⟩
      simpa using hne
    have hBn : B ≤ n := card_le_univ _
    set K := Nat.findGreatest (fun k => 2 ^ (k * d) * B ≤ n) n with hK
    have hK1 : 2 ^ (K * d) * B ≤ n := Nat.findGreatest_spec (P := fun k => 2 ^ (k * d) * B ≤ n)
      (Nat.zero_le n) (by simpa using hBn)
    have hK2 : n < 2 ^ ((K + 1) * d) * B := by
      by_cases hKn : K + 1 ≤ n
      · have := Nat.findGreatest_is_greatest (Nat.lt_succ_self K) hKn
        push Not at this
        exact this
      · have h1 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (K + 1) ≤ 2 ^ ((K + 1) * d) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
        have h3 : 2 ^ ((K + 1) * d) ≤ 2 ^ ((K + 1) * d) * B := Nat.le_mul_of_pos_right _ hB1
        omega
    obtain ⟨t, ht, hcost, hPB, hUX⟩ := commApprox_univ_maps (s := s) K
    obtain ⟨σ, hσ, hcomm⟩ := exists_perm_of_isCommutingOn ht
    have hDB := defectCount_le_card_defect s
    rw [← hB] at hDB
    refine ⟨σ, hcomm, ?_, fun x => ?_⟩
    · set E := changeCount s σ with hE
      have hEle : E ≤ ∑ c ∈ CS s K, costC s K c + d * (UX s K).card := by
        refine le_trans (le_of_eq ?_) hcost
        rw [hE, changeCount_eq_sum]
        unfold cost
        refine sum_congr rfl fun j _ => ?_
        congr 1
        refine filter_congr fun x _ => ?_
        rw [hσ]
        exact ne_comm
      have hRE : 2 ^ K * E ≤ cC d * n := (Nat.mul_le_mul_left _ hEle).trans (total_le hd K hK1)
      have h1 : (2 ^ K * E) ^ d ≤ (cC d * n) ^ d := Nat.pow_le_pow_left hRE d
      have h2 : (cC d * n) ^ d ≤ cC d ^ d * n ^ (d - 1) * (2 ^ d * (2 ^ K) ^ d * B) := by
        have e : (cC d * n) ^ d = cC d ^ d * n ^ (d - 1) * n := by
          rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        have e2 : 2 ^ ((K + 1) * d) = 2 ^ d * (2 ^ K) ^ d := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
        rw [e]
        rw [e2] at hK2
        exact Nat.mul_le_mul_left _ hK2.le
      have h3 : (2 ^ K) ^ d * E ^ d ≤ (2 ^ K) ^ d * ((2 * cC d) ^ d * n ^ (d - 1) * B) := by
        have := h1.trans h2
        rw [mul_pow] at this
        calc (2 ^ K) ^ d * E ^ d ≤ cC d ^ d * n ^ (d - 1) * (2 ^ d * (2 ^ K) ^ d * B) := this
          _ = (2 ^ K) ^ d * ((2 * cC d) ^ d * n ^ (d - 1) * B) := by rw [mul_pow]; ring
      have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
      have h5 := card_defect_le s
      rw [← hB] at h5
      calc E ^ d ≤ (2 * cC d) ^ d * n ^ (d - 1) * B := h4
        _ ≤ (2 * cC d) ^ d * n ^ (d - 1) * (4 * defectCount s) :=
            Nat.mul_le_mul_left _ h5
        _ = cD d * n ^ (d - 1) * defectCount s := by unfold cD; ring
    · have hM1 : 1 ≤ (2 * c0B d + 1) ^ d := Nat.one_le_pow _ _ (by omega)
      by_cases hx : x ∈ UX s K
      · have ho := card_orbit_le (t := σ) (A := {x}) (fun j z hz => by
          rw [mem_singleton] at hz ⊢
          rw [hσ, hz]
          exact hUX j x hx) (mem_singleton_self x)
        rw [card_singleton] at ho
        calc defectCount s * Nat.card (MulAction.orbit
              (Subgroup.closure (Set.range σ)) x)
            ≤ B * d.choose 2 * 1 := Nat.mul_le_mul hDB ho
          _ ≤ d.choose 2 * (2 * c0B d + 1) ^ d * n := by
            rw [mul_one, mul_comm B]
            exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hM1) hBn
      · have hxc : x ∈ (CS s K).biUnion (PB s K) := by
          rw [biUnion_PB]
          by_contra h
          exact hx (mem_filter.2 ⟨mem_univ x, h⟩)
        obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hxc
        have ho := card_orbit_le (t := σ) (A := PB s K c) (fun j z hz => by
          rw [hσ]
          exact hPB c hc j z hz) hxc
        have hcard := card_PB_le (s := s) (K := K) (c := c)
        have hr : scl K c.1 ^ d * B ≤ n := by
          have : scl K c.1 ^ d ≤ 2 ^ (K * d) := by
            rw [pow_mul]
            refine Nat.pow_le_pow_left ?_ d
            unfold scl
            exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
          exact (Nat.mul_le_mul_right _ this).trans hK1
        calc defectCount s * Nat.card (MulAction.orbit
              (Subgroup.closure (Set.range σ)) x)
            ≤ B * d.choose 2 * ((2 * c0B d + 1) ^ d * scl K c.1 ^ d) :=
              Nat.mul_le_mul hDB (ho.trans hcard)
          _ = d.choose 2 * (2 * c0B d + 1) ^ d * (scl K c.1 ^ d * B) := by ring
          _ ≤ d.choose 2 * (2 * c0B d + 1) ^ d * n := Nat.mul_le_mul_left _ hr

theorem commuting_correction_short_orbits :
    ∀ d : ℕ, 2 ≤ d → ∃ C C' : ℕ,
    ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)), ∃ t : Fin d → Equiv.Perm (Fin n),
      PairwiseCommuting t ∧ changeCount s t ^ d ≤ C * n ^ (d - 1) * defectCount s ∧
        ∀ x : Fin n,
          defectCount s * Nat.card (MulAction.orbit (Subgroup.closure (Set.range t)) x) ≤
            C' * n := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  refine ⟨cD d, d.choose 2 * (2 * c0B d + 1) ^ d, fun n s => ?_⟩
  obtain ⟨σ, hσ, hle, horb⟩ := upper_bound_orbit hd s
  rw [Fintype.card_fin] at hle horb
  exact ⟨σ, hσ, hle, horb⟩

end B0180
