module

public import B0188.ProP.CosetColumn

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Matrix Module MonoidAlgebra

universe u v w

variable {k : Type u} [Field k] {q a b c m : ℕ}

theorem finrank_iSup_of_common_subspace {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (W : Submodule k V) (L : Fin q → Submodule k V)
    (hw : ∀ i, W ≤ L i) (hm : ∀ i, finrank k (L i) ≤ m) :
    finrank k (⨆ i, L i : Submodule k V) + q * finrank k W ≤ finrank k W + q * m := by
  suffices ∀ t : Finset (Fin q),
      finrank k (W ⊔ ⨆ i ∈ t, L i : Submodule k V) + t.card * finrank k W ≤
        finrank k W + t.card * m by
    have h := this Finset.univ
    have ht : (⨆ i ∈ (Finset.univ : Finset (Fin q)), L i) = ⨆ i, L i :=
      le_antisymm (iSup_le fun i => iSup_le fun _ => le_iSup L i)
        (iSup_le fun i => le_iSup₂_of_le i (Finset.mem_univ _) le_rfl)
    rw [ht, Finset.card_univ, Fintype.card_fin] at h
    exact (Nat.add_le_add_right (Submodule.finrank_mono le_sup_right) _).trans h
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have he : (⨆ i ∈ (∅ : Finset (Fin q)), L i) = ⊥ :=
      bot_unique (iSup_le fun i => iSup_le fun hi => absurd hi (Finset.notMem_empty _))
    rw [he, sup_bot_eq, Finset.card_empty, zero_mul, zero_mul]
  | @insert i t hi ih =>
    let U := W ⊔ ⨆ j ∈ t, L j
    have hh := Submodule.finrank_sup_add_finrank_inf_eq U (L i)
    have hle : W ≤ U ⊓ L i := le_inf le_sup_left (hw i)
    have := Submodule.finrank_mono hle
    have := hm i
    rw [Finset.card_insert_of_notMem hi, Finset.iSup_insert, Nat.succ_mul, Nat.succ_mul,
      show W ⊔ (L i ⊔ ⨆ j ∈ t, L j) = U ⊔ L i by unfold U; rw [sup_assoc, sup_comm (L i)]]
    change finrank k U + _ ≤ _ at ih
    omega

variable {C : Type v} [Group C] {D : Type w} [Group D] [Fintype D]
  (f : D →* C) (r : Fin q → C) (he : Function.Bijective (cosetMap f r))

include he in
def cosetTranslation (a : ℕ) (g : C) :
    Module.End k (Fin (a * q) × D → k) :=
  let e := cosetEquiv f r he a
  let t := fun z => e.symm ((e z).1, (e z).2 * g⁻¹)
  { toFun := fun x => x ∘ t
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

include he in
theorem cosetTranslation_col (A : Mat (MonoidAlgebra k C) a b)
    (x : Fin (b * q) × D) (g : C) :
    let M := regularMatrix (cosetMatrix f r A)
    let e := cosetEquiv f r he b
    cosetTranslation f r he a g (M.col x) = M.col (e.symm ((e x).1, (e x).2 * g)) := by
  have : Finite C := Finite.of_surjective _ he.surjective
  let _ := Fintype.ofFinite C
  dsimp only
  rw [regularMatrix_coset _ _ he]
  funext z
  simp only [cosetTranslation, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    Matrix.col, Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    regularMatrix, Matrix.of_apply, _root_.mul_inv_rev, mul_assoc]

include he in
theorem cosetTranslation_invariant (A : Mat (MonoidAlgebra k C) a b) (g : C) :
    let M := regularMatrix (cosetMatrix f r A)
    let W := Submodule.span k (Set.range M.col)
    W ≤ W.map (cosetTranslation f r he a g) := by
  dsimp only
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  let e := cosetEquiv f r he b
  let y := e.symm ((e x).1, (e x).2 * g⁻¹)
  refine ⟨_, Submodule.subset_span ⟨y, rfl⟩, ?_⟩
  rw [cosetTranslation_col]
  simp [y, e]

include he in
theorem cosetTranslation_cover (A : Mat (MonoidAlgebra k C) a b) (j : Fin q)
    (x : Fin (b * q) × D) :
    ∃ (i : Fin q) (l : Fin b) (d : D), cosetTranslation f r he a (r i)⁻¹
      ((regularMatrix (cosetMatrix f r A)).col (finProdFinEquiv (l, j), d)) =
        (regularMatrix (cosetMatrix f r A)).col x := by
  let e := cosetEquiv f r he b
  obtain ⟨⟨i, d⟩, hd⟩ := he.surjective ((e x).2⁻¹ * r j)
  change r i * f d = (e x).2⁻¹ * r j at hd
  have hg : r j * f d⁻¹ * (r i)⁻¹ = (e x).2 := by
    rw [map_inv, mul_assoc, ← _root_.mul_inv_rev, hd]
    group
  refine ⟨i, (e x).1, d⁻¹, ?_⟩
  rw [cosetTranslation_col]
  have hh (l : Fin b) : e (finProdFinEquiv (l, j), d⁻¹) = (l, r j * f d⁻¹) := by
    simp only [e, cosetEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd, Equiv.symm_apply_apply, Equiv.prodAssoc_apply, Equiv.refl_apply]
    rfl
  simp only [show cosetEquiv f r he b = e from rfl, hh, hg, Prod.mk.eta, Equiv.symm_apply_apply]

include he in
theorem rank_cosetMatrix_of_column (A : Mat (MonoidAlgebra k C) a c)
    (T : Mat (MonoidAlgebra k C) a b) (j : Fin q)
    (P : Mat (MonoidAlgebra k D) (a * q) b) (Q : Mat (MonoidAlgebra k D) b (c * q))
    (ht : P = (cosetMatrix f r T).submatrix id (fun l => finProdFinEquiv (l, j)))
    (ha : cosetMatrix f r A = P * Q) :
    let s := (regularMatrix (cosetMatrix f r A)).rank
    (regularMatrix (cosetMatrix f r T)).rank + q * s ≤ s + q * (b * Fintype.card D) := by
  let W := Submodule.span k (Set.range (regularMatrix (cosetMatrix f r A)).col)
  let M := Submodule.span k (Set.range (regularMatrix P).col)
  let L := fun i => M.map (cosetTranslation f r he a (r i)⁻¹)
  have hw : W ≤ M := by
    unfold W
    rw [ha, regularMatrix_mul]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hh : (regularMatrix P * regularMatrix Q).col x =
        ∑ y, regularMatrix Q y x • (regularMatrix P).col y := by
      funext i
      simp [Matrix.col, Matrix.mul_apply, Finset.sum_apply, mul_comm]
    rw [hh]
    exact Submodule.sum_mem _ fun y _ => M.smul_mem _ (Submodule.subset_span ⟨y, rfl⟩)
  have hL (i) : W ≤ L i := (cosetTranslation_invariant f r he A (r i)⁻¹).trans
    (Submodule.map_mono hw)
  have hm (i) : finrank k (L i) ≤ b * Fintype.card D := by
    refine (Submodule.finrank_map_le _ _).trans ?_
    have h := rank_le_card_width (regularMatrix P)
    rw [rank_eq_finrank_span_cols, Fintype.card_prod, Fintype.card_fin] at h
    exact h
  have ht' : Submodule.span k (Set.range (regularMatrix (cosetMatrix f r T)).col) ≤ ⨆ i, L i := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, l, d, hd⟩ := cosetTranslation_cover f r he T j x
    apply (le_iSup L i : L i ≤ _)
    refine ⟨_, Submodule.subset_span ⟨(l, d), rfl⟩, ?_⟩
    rw [ht]
    exact hd
  dsimp only
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  exact (Nat.add_le_add_right (Submodule.finrank_mono ht') _).trans
    (finrank_iSup_of_common_subspace W L hL hm)

end B0188
