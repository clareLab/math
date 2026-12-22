module

public import B0017.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

@[expose] public section

open B0017 Finset Module
noncomputable section
namespace B0017.Subgroups
open B0017.Statements

theorem included : closedCone IsFqCharacterizable ⊆ closedCone IsAbelianCharacterizable := by
  apply closure_mono
  rintro r ⟨n, a, h, valid, eq⟩
  refine ⟨n, a, h, fun i => ⟨(valid i).1, ?_⟩, eq⟩
  obtain ⟨K, V, field, fk, add, modu, fd, fv, W, eq'⟩ := (valid i).2
  exact ⟨V, add, fv, _, eq'⟩

theorem finite_field_nonpos {r : SetFunction} (h : IsFqCharacterizable r) : setIneqT r ≤ 0 := by
  obtain ⟨K, V, field, fk, add, modu, fd, fv, W, rfl⟩ := h
  let v : Fin 8 → Submodule K (Module.Dual K V) := fun i => (W i).dualAnnihilator
  let u : SetFunction := fun s => dim (s.sup v)
  have incl (s : Subsets) :
      s.inf (fun i => (W i).toAddSubgroup) = (s.inf W).toAddSubgroup := by
    induction s using Finset.induction_on with
    | empty => rw [inf_empty, inf_empty]; rfl
    | @insert i s hi ih => rw [inf_insert, inf_insert, ih]; rfl
  have du (s : Subsets) : s.sup v = (s.inf W).dualAnnihilator := by
    induction s using Finset.induction_on with
    | empty => rw [sup_empty, inf_empty, Submodule.dualAnnihilator_top]
    | @insert i s hi ih => rw [sup_insert, inf_insert, ih, Subspace.dualAnnihilator_inf_eq]
  let c := Real.log (Nat.card K) / Real.log 2
  have cp : 0 ≤ c := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Nat.card_pos))
    (Real.log_nonneg (by norm_num))
  have eq : logIndex 2 (fun i => (W i).toAddSubgroup) = c • u := by
    funext s
    rw [logIndex, incl, Pi.smul_apply, smul_eq_mul]
    change (Real.log (Nat.card V) - Real.log (Nat.card ↥(s.inf W))) / Real.log 2 =
      c * dim (s.sup v)
    rw [du, Module.natCard_eq_pow_finrank (K := K) (V := V),
      Module.natCard_eq_pow_finrank (K := K) (V := ↥(s.inf W)),
      Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, dim,
      ← Subspace.finrank_add_finrank_dualAnnihilator_eq (s.inf W), Nat.cast_add]
    unfold c
    ring
  have nonpos : setIneqT u ≤ 0 := by
    unfold u
    rw [setIneqT_sup]
    exact rank_ineqT_nonpos _ _ _ _ _ _ _ _
  rw [eq]
  change functional (c • u) ≤ 0
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos cp nonpos

theorem mixed_nonpositive : closedCone IsFqCharacterizable ⊆ {r | setIneqT r ≤ 0} :=
  closedCone_subset functional fun _ => finite_field_nonpos

open B0017.Witness

def varHom (i : Fin 8) : Cube →+ Out where
  toFun := witnessVar i
  map_zero' := by
    have e := additive i 0 0
    simpa using e.symm
  map_add' := additive i

theorem witness : IsAbelianCharacterizable witnessEntropy := by
  let H := fun i => (varHom i).ker
  have mem (s : Subsets) (x : Cube) : x ∈ s.inf H ↔ ∀ i ∈ s, witnessVar i x = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [inf_insert, AddSubgroup.mem_inf, ih]
      simp only [H, AddMonoidHom.mem_ker, varHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        forall_mem_insert]
  refine ⟨Cube, inferInstance, inferInstance, H, ?_⟩
  funext s
  have card : Nat.card ↥(s.inf H) = size s := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congrArg Finset.card
    exact filter_congr fun x _ => mem s x
  obtain ⟨k, _, eq⟩ := size_pow s
  rw [logIndex, card, witnessEntropy_eq, bits, eq, Nat.log2_eq_log_two,
    Nat.log_pow (by decide : 1 < 2),
    show Nat.card Cube = 2^6 by simp [Nat.card_eq_fintype_card, Cube],
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast
  field_simp

theorem fq_ssubset_abelian :
    closedCone IsFqCharacterizable ⊂ closedCone IsAbelianCharacterizable := by
  apply (Set.ssubset_iff_of_subset included).mpr
  refine ⟨witnessEntropy, ?_, ?_⟩
  · apply subset_closure
    exact ⟨1, fun _ => 1, fun _ => witnessEntropy, fun _ => ⟨zero_le_one, witness⟩,
      by simp⟩
  · intro hm
    have le : setIneqT witnessEntropy ≤ 0 := mixed_nonpositive hm
    rw [separated.1] at le
    exact one_pos.not_ge le

end B0017.Subgroups
