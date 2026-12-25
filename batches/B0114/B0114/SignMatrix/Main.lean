module

public import B0114.Haemers.Representation
public import B0114.SignMatrix.ThreeBlock
public import B0114.Statements.Main

@[expose] public section

namespace B0114

open Matrix Module

theorem sum_dite_subtype {K R : Type*} [Fintype K] [AddCommMonoid R] (p : K → Prop)
    [DecidablePred p] (g : Subtype p → R) :
    ∑ k, (if h : p k then g ⟨k, h⟩ else 0) = ∑ x : Subtype p, g x := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h1 : ∀ x : {k // p k}, (if h : p x.1 then g ⟨x.1, h⟩ else 0) = g x := fun x => by
    rw [dite_eq_left x.2]
  have h2 : ∀ x : {k // ¬ p k}, (if h : p x.1 then g ⟨x.1, h⟩ else 0) = 0 := fun x => by
    rw [dite_eq_right x.2]
  simp only [h1, h2, Finset.sum_const_zero, add_zero]

theorem exists_normalized {F K V : Type*} [Field F] [Fintype K] [DecidableEq K] [DecidableEq V]
    (lab : K → V) (Conf : V → V → Prop) (M : Matrix K K F)
    (hunit : ∀ v, IsUnit (M.submatrix (fun k : {k // lab k = v} => k.1)
      (fun k : {k // lab k = v} => k.1)))
    (hsupp : ∀ k k', lab k ≠ lab k' → ¬ Conf (lab k) (lab k') → M k k' = 0) :
    ∃ M' : Matrix K K F, M'.rank ≤ M.rank ∧
      (∀ k k', lab k = lab k' → M' k k' = if k = k' then 1 else 0) ∧
      (∀ k k', lab k ≠ lab k' → ¬ Conf (lab k) (lab k') → M' k k' = 0) := by
  let Msub : (v : V) → Matrix {k // lab k = v} {k // lab k = v} F := fun v =>
    M.submatrix (fun k : {k // lab k = v} => k.1) (fun k : {k // lab k = v} => k.1)
  let Δ : Matrix K K F := fun k k'' =>
    if h : lab k'' = lab k then (Msub (lab k))⁻¹ ⟨k, rfl⟩ ⟨k'', h⟩ else 0
  refine ⟨Δ * M, rank_mul_le_right _ _, ?_, ?_⟩
  · intro k k' hkk'
    have hinv : (Msub (lab k))⁻¹ * Msub (lab k) = 1 :=
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hunit (lab k)))
    have h1 := congrFun (congrFun hinv ⟨k, rfl⟩) ⟨k', hkk'.symm⟩
    have h2 : ∀ k'', Δ k k'' * M k'' k' = if h : lab k'' = lab k then
        (Msub (lab k))⁻¹ ⟨k, rfl⟩ ⟨k'', h⟩ * M k'' k' else 0 := fun k'' => by
      simp only [Δ]
      split_ifs <;> simp
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun k'' _ => h2 k'',
      sum_dite_subtype (fun k'' => lab k'' = lab k)
        (fun x => (Msub (lab k))⁻¹ ⟨k, rfl⟩ x * M x.1 k')]
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    refine h1.trans ?_
    simp [Subtype.ext_iff]
  · intro k k' hne hc
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k'' _ => ?_
    by_cases h : lab k'' = lab k
    · rw [hsupp k'' k' (h ▸ hne) (h ▸ hc), mul_zero]
    · simp only [Δ, dite_eq_right h, zero_mul]

section Signs

variable {R S : Type*} {D : R → S → ℤˣ}

theorem conflict_or_eq_of {F K : Type*} [Field F] [DecidableEq R] [DecidableEq S]
    (lab : K → SignVertex D) (M : Matrix K K F)
    (hN2 : ∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0) (k k' : K)
    (h : M k k' ≠ 0) : lab k = lab k' ∨ (lab k).Conflict (lab k') := by
  by_contra hc
  push Not at hc
  exact h (hN2 k k' hc.1 hc.2)

theorem units_ne_neg (u : ℤˣ) : u ≠ -u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem same_signs_entry {F K : Type*} [Field F] [DecidableEq R] [DecidableEq S]
    (lab : K → SignVertex D) (M : Matrix K K F) [DecidableEq K]
    (hN1 : ∀ k k', lab k = lab k' → M k k' = if k = k' then 1 else 0)
    (hN2 : ∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0) (k k' : K)
    (ha : (lab k).a = (lab k').a) (hb : (lab k).b = (lab k').b) :
    M k k' = if k = k' then 1 else 0 := by
  by_cases h : lab k = lab k'
  · exact hN1 k k' h
  · have hk : k ≠ k' := fun h' => h (h' ▸ rfl)
    rw [ite_eq_right hk]
    refine hN2 k k' h ?_
    rintro (⟨-, h'⟩ | ⟨-, h'⟩)
    exacts [h' ha, h' hb]

theorem rank_bound_rowFirst {F K : Type*} [Field F] [Fintype K] [DecidableEq K] [Fintype R]
    [DecidableEq R] [Fintype S] [DecidableEq S] (lab : K → SignVertex D) (M : Matrix K K F)
    (hN1 : ∀ k k', lab k = lab k' → M k k' = if k = k' then 1 else 0)
    (hN2 : ∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0) (α β : ℤˣ) :
    Fintype.card {k // (lab k).a = α ∧ (lab k).b = -β} +
      5 * Fintype.card {k // (lab k).a = α ∧ (lab k).b = β} +
      Fintype.card {k // (lab k).a = -α ∧ (lab k).b = β} ≤ 6 * M.rank := by
  have hent := same_signs_entry lab M hN1 hN2
  have hnz := conflict_or_eq_of lab M hN2
  refine three_block_rank_bound M _ _ _ (fun k => (lab k).s) (fun k => (lab k).r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩
    exact hent k k' (ha.trans ha'.symm) (hb.trans hb'.symm)
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩
    exact hent k k' (ha.trans ha'.symm) (hb.trans hb'.symm)
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩
    exact hent k k' (ha.trans ha'.symm) (hb.trans hb'.symm)
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ h
    rcases hnz k k' h with heq | ⟨-, hc⟩ | ⟨hs, -⟩
    · exact (units_ne_neg β (hb.symm.trans ((congrArg SignVertex.b heq).trans hb'))).elim
    · exact (hc (ha.trans ha'.symm)).elim
    · exact hs
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ h
    rcases hnz k k' h with heq | ⟨hr, -⟩ | ⟨-, hc⟩
    · exact (units_ne_neg α (ha'.symm.trans ((congrArg SignVertex.a heq).symm.trans ha))).elim
    · exact hr
    · exact (hc (hb.trans hb'.symm)).elim
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ h
    rcases hnz k k' h with heq | ⟨hr, -⟩ | ⟨hs, -⟩
    · exact (units_ne_neg α (ha'.symm.trans ((congrArg SignVertex.a heq).symm.trans ha))).elim
    · exact Or.inr hr
    · exact Or.inl hs
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ hr hs
    have e1 := (lab k).mul_eq
    have e2 := (lab k').mul_eq
    rw [ha, hb, hr, hs, ← e2, ha', hb', neg_mul] at e1
    exact units_ne_neg _ e1.symm
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ hs hr
    have e1 := (lab k).mul_eq
    have e2 := (lab k').mul_eq
    rw [ha, hb, hr, hs, ← e2, ha', hb', mul_neg] at e1
    exact units_ne_neg _ e1

theorem rank_bound_colFirst {F K : Type*} [Field F] [Fintype K] [DecidableEq K] [Fintype R]
    [DecidableEq R] [Fintype S] [DecidableEq S] (lab : K → SignVertex D) (M : Matrix K K F)
    (hN1 : ∀ k k', lab k = lab k' → M k k' = if k = k' then 1 else 0)
    (hN2 : ∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0) (α β : ℤˣ) :
    Fintype.card {k // (lab k).a = -α ∧ (lab k).b = β} +
      5 * Fintype.card {k // (lab k).a = α ∧ (lab k).b = β} +
      Fintype.card {k // (lab k).a = α ∧ (lab k).b = -β} ≤ 6 * M.rank := by
  have hent := same_signs_entry lab M hN1 hN2
  have hnz := conflict_or_eq_of lab M hN2
  refine three_block_rank_bound M _ _ _ (fun k => (lab k).r) (fun k => (lab k).s)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩
    exact hent k k' (ha.trans ha'.symm) (hb.trans hb'.symm)
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩
    exact hent k k' (ha.trans ha'.symm) (hb.trans hb'.symm)
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩
    exact hent k k' (ha.trans ha'.symm) (hb.trans hb'.symm)
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ h
    rcases hnz k k' h with heq | ⟨hr, -⟩ | ⟨-, hc⟩
    · exact (units_ne_neg α (ha.symm.trans ((congrArg SignVertex.a heq).trans ha'))).elim
    · exact hr
    · exact (hc (hb.trans hb'.symm)).elim
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ h
    rcases hnz k k' h with heq | ⟨-, hc⟩ | ⟨hs, -⟩
    · exact (units_ne_neg β (hb'.symm.trans ((congrArg SignVertex.b heq).symm.trans hb))).elim
    · exact (hc (ha.trans ha'.symm)).elim
    · exact hs
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ h
    rcases hnz k k' h with heq | ⟨hr, -⟩ | ⟨hs, -⟩
    · exact (units_ne_neg α (ha.symm.trans ((congrArg SignVertex.a heq).trans ha'))).elim
    · exact Or.inl hr
    · exact Or.inr hs
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ hs hr
    have e1 := (lab k).mul_eq
    have e2 := (lab k').mul_eq
    rw [ha, hb, hr, hs, ← e2, ha', hb', mul_neg] at e1
    exact units_ne_neg _ e1.symm
  · rintro k k' ⟨ha, hb⟩ ⟨ha', hb'⟩ hr hs
    have e1 := (lab k).mul_eq
    have e2 := (lab k').mul_eq
    rw [ha, hb, hr, hs, ← e2, ha', hb', neg_mul] at e1
    exact units_ne_neg _ e1

theorem card_eq_four {K : Type*} [Fintype K] [DecidableEq R] [DecidableEq S]
    (lab : K → SignVertex D) :
    Fintype.card K = Fintype.card {k // (lab k).a = 1 ∧ (lab k).b = 1} +
      Fintype.card {k // (lab k).a = -1 ∧ (lab k).b = 1} +
      Fintype.card {k // (lab k).a = -1 ∧ (lab k).b = -1} +
      Fintype.card {k // (lab k).a = 1 ∧ (lab k).b = -1} := by
  have hsum : ∀ g : ℤˣ → ℕ, ∑ u, g u = g 1 + g (-1) := fun g =>
    Fintype.sum_eq_add 1 (-1) (units_ne_neg 1) fun u hu => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact absurd rfl hu.1
      · exact absurd rfl hu.2
  have h1 : Fintype.card K =
      ∑ v : ℤˣ × ℤˣ, Fintype.card {k // ((lab k).a, (lab k).b) = v} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv _).symm
  have h2 : ∀ α β : ℤˣ, Fintype.card {k // ((lab k).a, (lab k).b) = (α, β)} =
      Fintype.card {k // (lab k).a = α ∧ (lab k).b = β} := fun α β =>
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.of_eq (Prod.mk.injEq _ _ _ _))
  rw [h1]
  simp only [Fintype.sum_prod_type, hsum, h2]
  omega

end Signs

theorem signMatrixConflictRank :
    ∀ (F : Type) [Field F] (R S : Type) [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
      (D : R → S → ℤˣ) (K : Type) [Fintype K] [DecidableEq K] (lab : K → SignVertex D)
      (M : Matrix K K F),
      (∀ v : SignVertex D, IsUnit (M.submatrix (fun k : {k // lab k = v} => k.1)
        (fun k : {k // lab k = v} => k.1))) →
      (∀ k k', lab k ≠ lab k' → ¬ (lab k).Conflict (lab k') → M k k' = 0) →
      7 * Fintype.card K ≤ 24 * M.rank := by
  intro F _ R S _ _ _ _ D K _ _ lab M hunit hsupp
  obtain ⟨M', hrank, hN1, hN2⟩ := exists_normalized lab SignVertex.Conflict M hunit hsupp
  have hrow1 := rank_bound_rowFirst lab M' hN1 hN2 1 1
  have hcol1 := rank_bound_colFirst lab M' hN1 hN2 (-1) 1
  have hrow2 := rank_bound_rowFirst lab M' hN1 hN2 (-1) (-1)
  have hcol2 := rank_bound_colFirst lab M' hN1 hN2 1 (-1)
  simp only [neg_neg] at hrow1 hcol1 hrow2 hcol2
  have hcard := card_eq_four lab
  omega

theorem exists_minrank {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (G : SimpleGraph V) : ∃ M : Matrix V V F, (∀ v, M v v ≠ 0) ∧
      (∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0) ∧ M.rank = minrank G F := by
  have hne : {n | ∃ M : Matrix V V F, (∀ v, M v v ≠ 0) ∧
      (∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0) ∧ M.rank = n}.Nonempty :=
    ⟨(1 : Matrix V V F).rank, 1, fun v => by simp, fun u v h _ => by simp [h], rfl⟩
  exact Nat.sInf_mem hne

theorem conflictGraphMinrank :
    ∀ (F : Type) [Field F] (R S : Type) [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
      (D : R → S → ℤˣ),
      7 * Fintype.card (SignVertex D) ≤ 24 * minrank (conflictGraph D) F ∧
        7 * (Fintype.card (SignVertex D) : ℝ) / 24 ≤ fractionalHaemers (conflictGraph D) F := by
  intro F _ R S _ _ _ _ D
  constructor
  · obtain ⟨M, hd, hz, hr⟩ := exists_minrank (F := F) (conflictGraph D)
    rw [← hr]
    refine signMatrixConflictRank F R S D (SignVertex D) id M (fun v => ?_)
      (fun k k' h hc => hz k k' h hc)
    let _ : Unique {k : SignVertex D // id k = v} :=
      { default := ⟨v, rfl⟩, uniq := fun x => Subtype.ext x.2 }
    rw [isUnit_iff_isUnit_det, det_unique]
    exact (hd v).isUnit
  · unfold fractionalHaemers
    refine le_ciInf fun p => ?_
    obtain ⟨d, M, hM⟩ := p
    dsimp only
    have hu : ∀ v : SignVertex D, IsUnit (M.submatrix (fun k : {k // Prod.fst k = v} => k.1)
        (fun k : {k // Prod.fst k = v} => k.1)) := by
      intro v
      have : M.submatrix (fun k : {k // Prod.fst k = v} => k.1)
          (fun k : {k // Prod.fst k = v} => k.1) = 1 := by
        ext a b
        obtain ⟨⟨va, i⟩, ha⟩ := a
        obtain ⟨⟨vb, j⟩, hb⟩ := b
        simp only at ha hb
        subst ha hb
        simp [hM.1, Matrix.one_apply]
      rw [this]
      exact isUnit_one
    have h := signMatrixConflictRank F R S D (SignVertex D × Fin d) Prod.fst M hu
      (fun k k' h hc => hM.2 _ _ h hc _ _)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
    rw [le_div_iff₀ hd]
    have h' : ((7 * (Fintype.card (SignVertex D) * (d : ℕ)) : ℕ) : ℝ) ≤
        ((24 * M.rank : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith

end B0114
