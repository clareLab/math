module

public import B0199.Moment.Main.LowColumns
public import B0199.Moment.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField

variable {D : Datum}

theorem residueMap_twistedAct (T : Set (SpaceP D.p D.n)) {l k : ℕ} (h : l ≤ k)
    (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) (x : Residue D T k) :
    residueMap D T h (twistedAct D T k χ g x) = twistedAct D T l χ g (residueMap D T h x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rfl

theorem residueMap_residueMap (T : Set (SpaceP D.p D.n)) {a l k : ℕ} (h₁ : a ≤ l) (h₂ : l ≤ k)
    (x : Residue D T k) :
    residueMap D T h₁ (residueMap D T h₂ x) = residueMap D T (h₁.trans h₂) x := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rfl

theorem representatives_reduce (T : Set (SpaceP D.p D.n)) (j : ℕ) (χ : PChar D.p D.F D.L)
    {c : Gal(D.L/D.F) → Residue D T (j + 1)} (hc : c ∈ representatives D T (j + 1) χ) :
    (fun g => residueMap D T (Nat.le_succ j) (c g)) ∈ representatives D T j χ := by
  refine ⟨hc.1.comp _, fun g h => ?_, fun v => ?_⟩
  · simp only
    rw [hc.2.1 g h, map_add, residueMap_twistedAct]
  · exact (allowed_reduction T j χ v).1 _ (hc.2.2 v)

theorem hasLift_of_succ (T : Set (SpaceP D.p D.n)) {j : ℕ} (hj : 2 ≤ j) (χ : PChar D.p D.F D.L)
    {c : Gal(D.L/D.F) → Residue D T 2} (h : HasLift D T 2 (j + 1) χ c) :
    HasLift D T 2 j χ c := by
  obtain ⟨_, c', hc', hceq⟩ := h
  refine ⟨hj, _, representatives_reduce T j χ hc', fun g => ?_⟩
  rw [residueMap_residueMap]
  exact hceq g

theorem liftSet_succ_subset (d : LowDatum D) (R j : ℕ) (H : ℝ) (hj : 2 ≤ j) :
    liftSet d R (j + 1) H ⊆ liftSet d R j H := fun _ hi =>
  ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
    hasLift_of_succ d.lattice hj _ hi.2.2.2.2.2.2⟩

def fullSet (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L) :
    Set (Gal(D.L/D.F) → Residue D d.lattice 2) :=
  {θ | θ ∈ representatives D d.lattice 2 χ ∧
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
    IsFull d 2 H χ θ}

theorem fullCount_eq (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L) :
    fullCount d H χ = (fullSet d H χ).ncard := rfl

theorem liftSet_fibre_subset (d : LowDatum D) (R j : ℕ) (H : ℝ)
    (χ : charSample D.p D.L (enlargedSet D) H) :
    {c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H} ⊆ Subtype.val ⁻¹' fullSet d H χ.1 :=
  fun c hc => ⟨c.2, hc.2.2.2.2.2.1, hc.2.2.2.2.1⟩

theorem liftSet_fibre_finite (d : LowDatum D) (R j : ℕ) (H : ℝ)
    (χ : charSample D.p D.L (enlargedSet D) H) :
    {c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H}.Finite := by
  rcases Set.eq_empty_or_nonempty {c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H} with
    hS | ⟨c0, hc0⟩
  · rw [hS]
    exact Set.finite_empty
  have hfin : (fullSet d H χ.1).Finite := Set.finite_of_ncard_pos hc0.2.1
  exact (hfin.preimage Subtype.val_injective.injOn).subset (liftSet_fibre_subset d R j H χ)

theorem liftSet_fibre_le (d : LowDatum D) (R j : ℕ) (H : ℝ)
    (χ : charSample D.p D.L (enlargedSet D) H) :
    {c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H}.ncard ≤ R := by
  rcases Set.eq_empty_or_nonempty {c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H} with
    hS | ⟨c0, hc0⟩
  · rw [hS, Set.ncard_empty]
    exact Nat.zero_le R
  have hfin : (fullSet d H χ.1).Finite := Set.finite_of_ncard_pos hc0.2.1
  have h1 := Set.ncard_le_ncard_of_injOn
    (s := {c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H}) (t := fullSet d H χ.1) Subtype.val
    (fun c hc => liftSet_fibre_subset d R j H χ hc) Subtype.val_injective.injOn hfin
  exact h1.trans hc0.2.2.1

theorem nat_le_sq (R : ℕ) : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos R with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ R := by exact_mod_cast h
    nlinarith

theorem liftSet_fibre_ncard (d : LowDatum D) (R j : ℕ) (H : ℝ)
    (χ : charSample D.p D.L (enlargedSet D) H) :
    ({c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H}.ncard : ℝ) ≤ (R : ℝ) ^ 2 :=
  (by exact_mod_cast liftSet_fibre_le d R j H χ : (_ : ℝ) ≤ R).trans (nat_le_sq R)

theorem liftSet_finite (d : LowDatum D) (R j : ℕ) (H : ℝ)
    (hS : (charSample D.p D.L (enlargedSet D) H).Finite) : (liftSet d R j H).Finite := by
  have := hS.to_subtype
  refine (Set.finite_iUnion fun χ : charSample D.p D.L (enlargedSet D) H =>
    (liftSet_fibre_finite d R j H χ).image (Sigma.mk χ)).subset fun i hi => ?_
  exact Set.mem_iUnion.2 ⟨i.1, i.2, hi, rfl⟩

theorem liftSet_ncard_le (d : LowDatum D) (R j : ℕ) (H : ℝ)
    (hS : (charSample D.p D.L (enlargedSet D) H).Finite) :
    (liftSet d R j H).ncard ≤ R * (charSample D.p D.L (enlargedSet D) H).ncard := by
  classical
  have := hS.to_subtype
  have : Fintype (charSample D.p D.L (enlargedSet D) H) := Fintype.ofFinite _
  let s : Finset (liftCarrier d H) := Finset.univ.sigma fun χ =>
    (liftSet_fibre_finite d R j H χ).toFinset
  have hsub : liftSet d R j H ⊆ (s : Set (liftCarrier d H)) := by
    intro i hi
    simp only [s, Finset.coe_sigma, Finset.coe_univ, Set.mem_sigma_iff, Set.mem_univ,
      Set.Finite.coe_toFinset, true_and]
    exact hi
  calc (liftSet d R j H).ncard ≤ (s : Set (liftCarrier d H)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet s)
    _ = s.card := Set.ncard_coe_finset s
    _ = ∑ χ, ((liftSet_fibre_finite d R j H χ).toFinset).card := Finset.card_sigma _ _
    _ ≤ ∑ _χ : charSample D.p D.L (enlargedSet D) H, R := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [← Set.ncard_eq_toFinset_card _ (liftSet_fibre_finite d R j H χ)]
        exact liftSet_fibre_le d R j H χ
    _ = R * (charSample D.p D.L (enlargedSet D) H).ncard := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
          Set.ncard_eq_toFinset_card' (charSample D.p D.L (enlargedSet D) H),
          Set.toFinset_card]

theorem liftSet_ncard_real (d : LowDatum D) (R j : ℕ) (H : ℝ)
    (hS : (charSample D.p D.L (enlargedSet D) H).Finite) :
    ((liftSet d R j H).ncard : ℝ) ≤
      (R : ℝ) ^ 2 * (charSample D.p D.L (enlargedSet D) H).ncard := by
  have h := liftSet_ncard_le d R j H hS
  have h' : ((liftSet d R j H).ncard : ℝ) ≤ R * (charSample D.p D.L (enlargedSet D) H).ncard := by
    exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_right (nat_le_sq R) (Nat.cast_nonneg _))

theorem good_subset_lowGood (m : ℕ) (H : ℝ) : Good D m H ⊆ LowGood D H := fun _ h => h.1

end B0199.Moment
