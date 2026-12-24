module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Subgroup.Finite
public import B0100.Statements.Main
public import B0100.Basic

@[expose] public section

namespace B0100

section Burnside

variable {K α β : Type*} [Group K] [MulAction K α] [MulAction K β]

theorem smul_smul_eq_iff (k m : K) (u : α) :
    m • (k • u) = k • u ↔ (k⁻¹ * m * k) • u = u := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

open Classical in
theorem exists_bijOn_of_marks [Finite K] [Nonempty β] (n : ℕ) :
    ∀ (s : Finset α) (t : Finset β), s.card = n →
      (∀ k : K, ∀ a ∈ s, k • a ∈ s) → (∀ k : K, ∀ b ∈ t, k • b ∈ t) →
      (∀ L : Subgroup K, (s.filter fun a => ∀ l ∈ L, l • a = a).card =
        (t.filter fun b => ∀ l ∈ L, l • b = b).card) →
      ∃ f : α → β, Set.BijOn f s t ∧ ∀ k : K, ∀ a ∈ s, f (k • a) = k • f a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s t hs hsK htK hm
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have h0 := hm ⊥
    have hfil : (t.filter fun b => ∀ l ∈ (⊥ : Subgroup K), l • b = b) = t := by
      apply Finset.filter_true_of_mem
      intro b _ l hl
      rw [Subgroup.mem_bot.mp hl, one_smul]
    rw [hfil] at h0
    have ht : t = ∅ := by
      rw [← Finset.card_eq_zero, ← h0]
      simp
    subst ht
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  obtain ⟨u, hu, humax⟩ :=
    s.exists_max_image (fun a => Nat.card (MulAction.stabilizer K a)) hne
  have hu1 : u ∈ s.filter fun a => ∀ l ∈ MulAction.stabilizer K u, l • a = a := by
    rw [Finset.mem_filter]
    exact ⟨hu, fun l hl => hl⟩
  obtain ⟨v, hv⟩ : (t.filter fun b => ∀ l ∈ MulAction.stabilizer K u, l • b = b).Nonempty := by
    rw [← Finset.card_pos, ← hm]
    exact Finset.card_pos.mpr ⟨u, hu1⟩
  rw [Finset.mem_filter] at hv
  obtain ⟨hvt, hvL⟩ := hv
  have hLv : MulAction.stabilizer K u ≤ MulAction.stabilizer K v := fun l hl => hvL l hl
  have hv1 : v ∈ t.filter fun b => ∀ l ∈ MulAction.stabilizer K v, l • b = b := by
    rw [Finset.mem_filter]
    exact ⟨hvt, fun l hl => hl⟩
  obtain ⟨u', hu'⟩ : (s.filter fun a => ∀ l ∈ MulAction.stabilizer K v, l • a = a).Nonempty := by
    rw [← Finset.card_pos, hm]
    exact Finset.card_pos.mpr ⟨v, hv1⟩
  rw [Finset.mem_filter] at hu'
  have hvu' : MulAction.stabilizer K v ≤ MulAction.stabilizer K u' := fun l hl => hu'.2 l hl
  have hstab : MulAction.stabilizer K u = MulAction.stabilizer K v := by
    apply Subgroup.eq_of_le_of_card_ge hLv
    calc Nat.card (MulAction.stabilizer K v) ≤ Nat.card (MulAction.stabilizer K u') :=
          Subgroup.card_le_of_le hvu'
      _ ≤ Nat.card (MulAction.stabilizer K u) := humax u' hu'.1
  have hfix : ∀ k m : K, m • (k • u) = k • u ↔ m • (k • v) = k • v := by
    intro k m
    rw [smul_smul_eq_iff, smul_smul_eq_iff, ← MulAction.mem_stabilizer_iff,
      ← MulAction.mem_stabilizer_iff, hstab]
  have hwd : ∀ k k' : K, k • u = k' • u ↔ k • v = k' • v := by
    intro k k'
    rw [← inv_smul_eq_iff, ← inv_smul_eq_iff, smul_smul, smul_smul,
      ← MulAction.mem_stabilizer_iff, ← MulAction.mem_stabilizer_iff, hstab]
  let g : α → β := fun a =>
    if h : ∃ k : K, k • u = a then h.choose • v else Classical.arbitrary β
  have hg : ∀ k : K, g (k • u) = k • v := by
    intro k
    have h : ∃ k' : K, k' • u = k • u := ⟨k, rfl⟩
    show (if h : ∃ k' : K, k' • u = k • u then h.choose • v else Classical.arbitrary β) = k • v
    rw [dite_eq_left h]
    exact (hwd _ _).mp h.choose_spec
  have hpinv : ∀ (k : K) (a : α), (∃ k' : K, k' • u = k • a) ↔ ∃ k' : K, k' • u = a := by
    intro k a
    constructor
    · rintro ⟨k', hk'⟩
      exact ⟨k⁻¹ * k', by rw [mul_smul, hk', inv_smul_smul]⟩
    · rintro ⟨k', rfl⟩
      exact ⟨k * k', mul_smul _ _ _⟩
  have hqinv : ∀ (k : K) (b : β), (∃ k' : K, k' • v = k • b) ↔ ∃ k' : K, k' • v = b := by
    intro k b
    constructor
    · rintro ⟨k', hk'⟩
      exact ⟨k⁻¹ * k', by rw [mul_smul, hk', inv_smul_smul]⟩
    · rintro ⟨k', rfl⟩
      exact ⟨k * k', mul_smul _ _ _⟩
  set s' := s.filter fun a => ¬∃ k : K, k • u = a with hs'
  set t' := t.filter fun b => ¬∃ k : K, k • v = b with ht'
  have hcard : s'.card < n := by
    rw [← hs]
    apply Finset.card_lt_card
    rw [hs', Finset.filter_ssubset]
    exact ⟨u, hu, fun h => h ⟨1, one_smul _ _⟩⟩
  have hsK' : ∀ k : K, ∀ a ∈ s', k • a ∈ s' := by
    intro k a ha
    rw [hs', Finset.mem_filter] at ha ⊢
    exact ⟨hsK k a ha.1, fun h => ha.2 ((hpinv k a).mp h)⟩
  have htK' : ∀ k : K, ∀ b ∈ t', k • b ∈ t' := by
    intro k b hb
    rw [ht', Finset.mem_filter] at hb ⊢
    exact ⟨htK k b hb.1, fun h => hb.2 ((hqinv k b).mp h)⟩
  have horb : ∀ M : Subgroup K,
      ((s.filter fun a => ∀ l ∈ M, l • a = a).filter fun a => ∃ k : K, k • u = a).card =
        ((t.filter fun b => ∀ l ∈ M, l • b = b).filter fun b => ∃ k : K, k • v = b).card := by
    intro M
    apply Finset.card_bij (fun a _ => g a)
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      obtain ⟨⟨_, hM⟩, k, rfl⟩ := ha
      rw [hg]
      exact ⟨⟨htK k v hvt, fun l hl => (hfix k l).mp (hM l hl)⟩, k, rfl⟩
    · intro a ha a' ha' he
      simp only [Finset.mem_filter] at ha ha'
      obtain ⟨_, k, rfl⟩ := ha
      obtain ⟨_, k', rfl⟩ := ha'
      rw [hg, hg] at he
      exact (hwd k k').mpr he
    · intro b hb
      simp only [Finset.mem_filter] at hb
      obtain ⟨⟨_, hM⟩, k, rfl⟩ := hb
      refine ⟨k • u, ?_, hg k⟩
      simp only [Finset.mem_filter]
      exact ⟨⟨hsK k u hu, fun l hl => (hfix k l).mpr (hM l hl)⟩, k, rfl⟩
  have hm' : ∀ L : Subgroup K, (s'.filter fun a => ∀ l ∈ L, l • a = a).card =
      (t'.filter fun b => ∀ l ∈ L, l • b = b).card := by
    intro L
    have e1 := Finset.card_filter_add_card_filter_not
      (s := s.filter fun a => ∀ l ∈ L, l • a = a) (fun a => ∃ k : K, k • u = a)
    have e2 := Finset.card_filter_add_card_filter_not
      (s := t.filter fun b => ∀ l ∈ L, l • b = b) (fun b => ∃ k : K, k • v = b)
    have f1 : (s'.filter fun a => ∀ l ∈ L, l • a = a) =
        (s.filter fun a => ∀ l ∈ L, l • a = a).filter fun a => ¬∃ k : K, k • u = a := by
      rw [hs', Finset.filter_filter, Finset.filter_filter]
      exact Finset.filter_congr fun _ _ => and_comm
    have f2 : (t'.filter fun b => ∀ l ∈ L, l • b = b) =
        (t.filter fun b => ∀ l ∈ L, l • b = b).filter fun b => ¬∃ k : K, k • v = b := by
      rw [ht', Finset.filter_filter, Finset.filter_filter]
      exact Finset.filter_congr fun _ _ => and_comm
    rw [f1, f2]
    have := hm L
    have := horb L
    omega
  obtain ⟨f', hf', hfe'⟩ := ih _ hcard s' t' rfl hsK' htK' hm'
  refine ⟨fun a => if ∃ k : K, k • u = a then g a else f' a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    by_cases hp : ∃ k : K, k • u = a
    · simp only [ite_eq_left hp]
      obtain ⟨k, rfl⟩ := hp
      rw [hg]
      exact htK k v hvt
    · simp only [ite_eq_right hp]
      have : a ∈ s' := by rw [hs', Finset.mem_filter]; exact ⟨ha, hp⟩
      have := hf'.mapsTo this
      rw [ht', Finset.coe_filter] at this
      exact this.1
  · intro a ha a' ha' he
    by_cases hp : ∃ k : K, k • u = a <;> by_cases hp' : ∃ k : K, k • u = a' <;>
      simp only [ite_eq_left, ite_eq_right, hp, hp', not_false_eq_true] at he
    · obtain ⟨k, rfl⟩ := hp
      obtain ⟨k', rfl⟩ := hp'
      rw [hg, hg] at he
      exact (hwd k k').mpr he
    · obtain ⟨k, rfl⟩ := hp
      rw [hg] at he
      have : a' ∈ s' := by rw [hs', Finset.mem_filter]; exact ⟨ha', hp'⟩
      have := hf'.mapsTo this
      rw [ht', Finset.coe_filter, ← he] at this
      exact absurd ⟨k, rfl⟩ this.2
    · obtain ⟨k', rfl⟩ := hp'
      rw [hg] at he
      have : a ∈ s' := by rw [hs', Finset.mem_filter]; exact ⟨ha, hp⟩
      have := hf'.mapsTo this
      rw [ht', Finset.coe_filter, he] at this
      exact absurd ⟨k', rfl⟩ this.2
    · have h1 : a ∈ s' := by rw [hs', Finset.mem_filter]; exact ⟨ha, hp⟩
      have h2 : a' ∈ s' := by rw [hs', Finset.mem_filter]; exact ⟨ha', hp'⟩
      exact hf'.injOn h1 h2 he
  · intro b hb
    by_cases hq : ∃ k : K, k • v = b
    · obtain ⟨k, rfl⟩ := hq
      refine ⟨k • u, hsK k u hu, ?_⟩
      simp only [ite_eq_left (⟨k, rfl⟩ : ∃ k' : K, k' • u = k • u)]
      exact hg k
    · have : b ∈ t' := by rw [ht', Finset.mem_filter]; exact ⟨hb, hq⟩
      obtain ⟨a, ha, rfl⟩ := hf'.surjOn this
      have ha' := ha
      rw [hs', Finset.coe_filter] at ha'
      exact ⟨a, ha'.1, by simp only [ite_eq_right ha'.2]⟩
  · intro k a ha
    by_cases hp : ∃ k' : K, k' • u = a
    · have hp2 := (hpinv k a).mpr hp
      simp only [ite_eq_left hp, ite_eq_left hp2]
      obtain ⟨k', rfl⟩ := hp
      rw [← mul_smul, hg, hg, mul_smul]
    · have hp2 : ¬∃ k' : K, k' • u = k • a := fun h => hp ((hpinv k a).mp h)
      simp only [ite_eq_right hp, ite_eq_right hp2]
      have : a ∈ s' := by rw [hs', Finset.mem_filter]; exact ⟨ha, hp⟩
      exact hfe' k a this

theorem exists_equivariant_equiv_of_marks [Finite K] [Finite α] [Finite β] [Nonempty β]
    (h : ∀ L : Subgroup K, Nat.card {a : α // ∀ l ∈ L, l • a = a} =
      Nat.card {b : β // ∀ l ∈ L, l • b = b}) :
    ∃ e : α ≃ β, ∀ k : K, ∀ a, e (k • a) = k • e a := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  obtain ⟨f, hf, hfe⟩ := exists_bijOn_of_marks (K := K) _ (Finset.univ : Finset α)
    (Finset.univ : Finset β) rfl (by simp) (by simp) (fun L => by
      have := h L
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype] at this
      convert this using 2)
  have hb : Function.Bijective f := by
    rw [← Set.bijOn_univ]
    simpa using hf
  exact ⟨Equiv.ofBijective f hb, fun k a => hfe k a (Finset.mem_univ _)⟩

end Burnside

section Counts

variable {G : Type} [Group G]

noncomputable def fixedCount (H L : Subgroup G) : ℕ :=
  Nat.card {z : G ⧸ H // ∀ l ∈ L, l • z = z}

noncomputable def conjugatorCount (H L : Subgroup G) : ℕ :=
  Nat.card {g : G // ∀ l ∈ L, g⁻¹ * l * g ∈ H}

theorem smul_mk_eq_iff (H : Subgroup G) (l g : G) :
    l • (g : G ⧸ H) = g ↔ g⁻¹ * l * g ∈ H := by
  rw [smul_coe, QuotientGroup.eq, ← H.inv_mem_iff]
  simp [mul_assoc]

theorem conjugatorCount_eq (H L : Subgroup G) :
    conjugatorCount H L = Nat.card H * fixedCount H L := by
  let T : Set (G ⧸ H) := {z | ∀ l ∈ L, l • z = z}
  have e1 : {g : G // ∀ l ∈ L, g⁻¹ * l * g ∈ H} ≃ (QuotientGroup.mk ⁻¹' T : Set G) :=
    Equiv.subtypeEquivRight fun g => by
      simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, smul_mk_eq_iff]
  rw [conjugatorCount, fixedCount, Nat.card_congr e1,
    Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H T), Nat.card_prod]
  rfl

theorem solvablyEquivalent_iff_fixedCount [Finite G] (H₁ H₂ : Subgroup G) :
    SolvablyEquivalent H₁ H₂ ↔
      ∀ L : Subgroup G, Group.IsSolvable L → fixedCount H₁ L = fixedCount H₂ L := by
  constructor
  · intro h L hL
    obtain ⟨e, he⟩ := h L hL
    apply Nat.card_congr
    refine e.subtypeEquiv fun z => ⟨fun hz l hl => ?_, fun hz l hl => ?_⟩
    · rw [← he l hl, hz l hl]
    · apply e.injective
      rw [he l hl, hz l hl]
  · intro h K hK
    have key : ∀ L' : Subgroup K,
        Nat.card {a : G ⧸ H₁ // ∀ l ∈ L', l • a = a} =
          Nat.card {b : G ⧸ H₂ // ∀ l ∈ L', l • b = b} := by
      intro L'
      have hsolv : Group.IsSolvable (L'.map K.subtype) :=
        Group.isSolvable_of_isSolvable_injective
          (Subgroup.inclusion_injective (Subgroup.map_subtype_le L'))
      have hmap : ∀ (X : Type) [MulAction G X] (a : X),
          (∀ l ∈ L', l • a = a) ↔ ∀ l ∈ L'.map K.subtype, l • a = a := by
        intro X _ a
        constructor
        · rintro hl _ ⟨l, hl', rfl⟩
          exact hl l hl'
        · intro hl l hl'
          exact hl l ⟨l, hl', rfl⟩
      have := h _ hsolv
      rw [fixedCount, fixedCount] at this
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => hmap (G ⧸ H₁) a),
        Nat.card_congr (Equiv.subtypeEquivRight fun a => hmap (G ⧸ H₂) a)]
      exact this
    obtain ⟨e, he⟩ := exists_equivariant_equiv_of_marks (K := K) key
    exact ⟨e, fun k hk z => he ⟨k, hk⟩ z⟩

theorem solvablyEquivalent_iff_conjugatorCount [Finite G] {H₁ H₂ : Subgroup G}
    (h : Nat.card H₁ = Nat.card H₂) :
    SolvablyEquivalent H₁ H₂ ↔
      ∀ L : Subgroup G, Group.IsSolvable L → conjugatorCount H₁ L = conjugatorCount H₂ L := by
  rw [solvablyEquivalent_iff_fixedCount]
  refine forall₂_congr fun L _ => ?_
  rw [conjugatorCount_eq, conjugatorCount_eq, h]
  exact (Nat.mul_left_cancel_iff Nat.card_pos).symm

theorem conjugatorCount_map_conj (H L : Subgroup G) (c : G) :
    conjugatorCount H (L.map (MulAut.conj c).toMonoidHom) = conjugatorCount H L := by
  apply Nat.card_congr
  refine ⟨fun g => ⟨c⁻¹ * g.1, fun l hl => ?_⟩, fun g => ⟨c * g.1, fun l hl => ?_⟩,
    fun g => Subtype.ext (by simp), fun g => Subtype.ext (by simp)⟩
  · have := g.2 _ ⟨l, hl, rfl⟩
    simpa [mul_assoc] using this
  · obtain ⟨l, hl, rfl⟩ := hl
    simpa [mul_assoc] using g.2 l hl

theorem conjugatorCount_map_mulEquiv (H L : Subgroup G) (φ : G ≃* G) :
    conjugatorCount (H.map φ.toMonoidHom) (L.map φ.toMonoidHom) = conjugatorCount H L := by
  apply Nat.card_congr
  refine ⟨fun g => ⟨φ.symm g.1, fun l hl => ?_⟩, fun g => ⟨φ g.1, fun l hl => ?_⟩,
    fun g => Subtype.ext (by simp), fun g => Subtype.ext (by simp)⟩
  · have := g.2 (φ l) ⟨l, hl, rfl⟩
    obtain ⟨h, hh, he⟩ := this
    have : (φ.symm g.1)⁻¹ * l * φ.symm g.1 = h := by
      apply φ.injective
      simp only [MulEquiv.coe_toMonoidHom] at he
      simp [he]
    rw [this]
    exact hh
  · obtain ⟨l, hl, rfl⟩ := hl
    refine ⟨g.1⁻¹ * l * g.1, g.2 l hl, ?_⟩
    simp

end Counts

end B0100
