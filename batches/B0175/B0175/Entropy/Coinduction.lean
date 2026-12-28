module

public import B0175.Statements.Main
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0175

variable {G A : Type*} [Group G] (L N : Subgroup G)

def pullbackName (φ : G ⧸ N → A) (v : G ⧸ N) : G → A :=
  fun h => φ (h⁻¹ • v)

def coinduced (Y : Set (L → A)) : Set (G → A) :=
  {x | ∀ g : G, (fun l : L => x (g * l)) ∈ Y}

def periodicPoints (Y : Set (L → A)) : Set (L → A) :=
  {y | y ∈ Y ∧ ∀ n : L, (n : G) ∈ N → ∀ l : L, y (n * l) = y l}

def exactMicrostates (X : Set (G → A)) : Set (G ⧸ N → A) :=
  {φ | ∀ v, pullbackName N φ v ∈ X}

theorem pullbackName_smul (φ : G ⧸ N → A) (g : G) (v : G ⧸ N) (h : G) :
    pullbackName N φ (g • v) h = pullbackName N φ v (g⁻¹ * h) := by
  simp only [pullbackName, mul_inv_rev, inv_inv, mul_smul]

theorem mem_exactMicrostates_coinduced_iff (Y : Set (L → A)) (φ : G ⧸ N → A) :
    φ ∈ exactMicrostates N (coinduced L Y) ↔ ∀ v, (fun l : L => φ ((l : G)⁻¹ • v)) ∈ Y := by
  constructor
  · intro h v
    have := h v 1
    simpa [pullbackName] using this
  · intro h v g
    have hfun : (fun l : L => pullbackName N φ v (g * l)) =
        fun l : L => φ ((l : G)⁻¹ • g⁻¹ • v) := by
      funext l
      simp only [pullbackName, mul_inv_rev, mul_smul]
    show (fun l : L => pullbackName N φ v (g * l)) ∈ Y
    rw [hfun]
    exact h _

variable {L N}

theorem mem_of_smul_eq_self [hN : N.Normal] {g : G} {u : G ⧸ N} (h : g • u = u) : g ∈ N := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, mul_inv_rev, mul_assoc] at h
  have h2 := hN.conj_mem _ h a
  rw [mul_inv_cancel_left, mul_inv_cancel_right] at h2
  exact inv_mem_iff.mp h2

theorem smul_eq_self_of_mem [hN : N.Normal] {n : G} (hn : n ∈ N) (u : G ⧸ N) : n • u = u := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, mul_inv_rev, mul_assoc]
  have h2 := hN.conj_mem _ (inv_mem hn) a⁻¹
  rwa [inv_inv, mul_assoc] at h2

theorem periodicPoints_apply_eq [N.Normal] {Y : Set (L → A)} {y : L → A}
    (hy : y ∈ periodicPoints L N Y) {l l' : L} {v u : G ⧸ N} (h : (l : G) • v = u)
    (h' : (l' : G) • v = u) : y l' = y l := by
  have hmem : ((l' * l⁻¹ : L) : G) ∈ N := by
    apply mem_of_smul_eq_self (u := u)
    rw [Subgroup.coe_mul, InvMemClass.coe_inv, mul_smul, inv_smul_eq_iff.mpr h.symm, h']
  have := hy.2 (l' * l⁻¹) hmem l
  rwa [inv_mul_cancel_right] at this

theorem exists_smul_eq_out (v : G ⧸ N) :
    ∃ l : L, (l : G) • v = (Quotient.mk (MulAction.orbitRel L (G ⧸ N)) v).out := by
  obtain ⟨l, hl⟩ := Quotient.mk_out (s := MulAction.orbitRel L (G ⧸ N)) v
  exact ⟨l, hl⟩

noncomputable def orbitElement (v : G ⧸ N) : L :=
  (exists_smul_eq_out (L := L) v).choose

theorem orbitElement_smul (v : G ⧸ N) :
    (orbitElement (L := L) v : G) • v = (Quotient.mk (MulAction.orbitRel L (G ⧸ N)) v).out :=
  (exists_smul_eq_out (L := L) v).choose_spec

theorem orbitRel_mk_smul (l : L) (v : G ⧸ N) :
    Quotient.mk (MulAction.orbitRel L (G ⧸ N)) ((l : G) • v) =
      Quotient.mk (MulAction.orbitRel L (G ⧸ N)) v :=
  Quotient.sound (MulAction.mem_orbit v l)

noncomputable def exactMicrostatesCoinducedEquiv [N.Normal] {Y : Set (L → A)}
    (hY : ∀ l₀ : L, ∀ y ∈ Y, (fun l => y (l₀ * l)) ∈ Y) :
    exactMicrostates N (coinduced L Y) ≃
      (MulAction.orbitRel.Quotient L (G ⧸ N) → periodicPoints L N Y) where
  toFun φ O := ⟨fun l : L => φ.1 ((l : G)⁻¹ • O.out), by
    refine ⟨(mem_exactMicrostates_coinduced_iff L N Y φ.1).mp φ.2 O.out, fun n hn l => ?_⟩
    simp only [Subgroup.coe_mul, mul_inv_rev, mul_smul,
      smul_eq_self_of_mem (inv_mem hn)]⟩
  invFun f := ⟨fun v => (f (Quotient.mk _ v)).1 (orbitElement v), by
    rw [mem_exactMicrostates_coinduced_iff]
    intro v
    have hfun : (fun l : L => (f (Quotient.mk _ ((l : G)⁻¹ • v))).1
        (orbitElement ((l : G)⁻¹ • v))) =
        fun l : L => (f (Quotient.mk _ v)).1 (orbitElement v * l) := by
      funext l
      have hq : Quotient.mk (MulAction.orbitRel L (G ⧸ N)) ((l : G)⁻¹ • v) =
          Quotient.mk (MulAction.orbitRel L (G ⧸ N)) v := by
        rw [← InvMemClass.coe_inv]
        exact orbitRel_mk_smul _ _
      rw [hq]
      refine periodicPoints_apply_eq (f (Quotient.mk _ v)).2
        (v := (l : G)⁻¹ • v) (u := (Quotient.mk (MulAction.orbitRel L (G ⧸ N)) v).out) ?_ ?_
      · rw [Subgroup.coe_mul, mul_smul, smul_inv_smul, orbitElement_smul]
      · rw [orbitElement_smul, hq]
    exact hfun ▸ hY _ _ (f (Quotient.mk _ v)).2.1⟩
  left_inv φ := by
    apply Subtype.ext
    funext v
    show φ.1 (((orbitElement v : L) : G)⁻¹ • (Quotient.mk _ v).out) = φ.1 v
    rw [← orbitElement_smul (L := L) v, inv_smul_smul]
  right_inv f := by
    funext O
    apply Subtype.ext
    funext l
    show (f (Quotient.mk _ ((l : G)⁻¹ • O.out))).1 (orbitElement ((l : G)⁻¹ • O.out)) =
      (f O).1 l
    have hq : Quotient.mk (MulAction.orbitRel L (G ⧸ N)) ((l : G)⁻¹ • O.out) = O := by
      rw [← InvMemClass.coe_inv, orbitRel_mk_smul]
      exact Quotient.out_eq O
    rw [hq]
    refine periodicPoints_apply_eq (f O).2 (v := (l : G)⁻¹ • O.out) (u := O.out) ?_ ?_
    · rw [smul_inv_smul]
    · rw [orbitElement_smul, hq]

theorem card_exactMicrostates_coinduced [N.Normal] [Finite (G ⧸ N)] {Y : Set (L → A)}
    (hY : ∀ l₀ : L, ∀ y ∈ Y, (fun l => y (l₀ * l)) ∈ Y) :
    Nat.card (exactMicrostates N (coinduced L Y)) =
      Nat.card (periodicPoints L N Y) ^ Nat.card (MulAction.orbitRel.Quotient L (G ⧸ N)) := by
  rw [Nat.card_congr (exactMicrostatesCoinducedEquiv hY), Nat.card_fun]

theorem stabilizer_eq_subgroupOf [N.Normal] (u : G ⧸ N) :
    MulAction.stabilizer L u = N.subgroupOf L := by
  ext l
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
  exact ⟨mem_of_smul_eq_self, fun h => smul_eq_self_of_mem h u⟩

theorem card_orbits_mul_index [N.Normal] [Finite (G ⧸ N)] :
    Nat.card (MulAction.orbitRel.Quotient L (G ⧸ N)) * (N.subgroupOf L).index = N.index := by
  classical
  have := Fintype.ofFinite (G ⧸ N)
  have : Finite (MulAction.orbitRel.Quotient L (G ⧸ N)) := Quotient.finite _
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient L (G ⧸ N))
  have h := Nat.card_congr (MulAction.selfEquivSigmaOrbits L (G ⧸ N))
  rw [Nat.card_sigma] at h
  have horb : ∀ ω : MulAction.orbitRel.Quotient L (G ⧸ N),
      Nat.card (MulAction.orbit L ω.out) = (N.subgroupOf L).index := by
    intro ω
    rw [← stabilizer_eq_subgroupOf ω.out, MulAction.index_stabilizer, Nat.card_coe_set_eq]
  simp only [horb, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient L (G ⧸ N))]
  exact h.symm

end B0175
