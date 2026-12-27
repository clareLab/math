module

public import B0074.Permutation.Prism
public import B0074.Permutation.Orbit
public import B0074.Gluing.Action
public import B0074.MonomialRepresentation
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace B0074

open Statements

theorem exists_prism_permutation_solution {n k : ℕ} (B : TriangleFreeGraph n k)
    (σ : Fin (k + k + n) → Bool) {m : ℕ} [NeZero m] (b : Fin (n + n) → ℤ) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (X : Fin (k + k + n) → Equiv.Perm (D × ZMod m)),
      IsGroupSolution m (prismIncidence B.tail B.head σ) b X (shift D m) := by
  classical
  suffices h : ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (X : Fin (k + k + n) → Equiv.Perm (D × ZMod m)),
      IsGroupSolution m (prismIncidence B.tail B.head fun _ => false) b X (shift D m) by
    obtain ⟨D, i1, i2, i3, X, hX⟩ := h
    refine ⟨D, i1, i2, i3, fun j => if σ j then (X j)⁻¹ else X j, ?_⟩
    rw [prismIncidence_eq_reorient]
    exact hX.reorient σ
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => 1,
      { pow_x := fun _ => one_pow _
        comm_J := fun _ => Commute.one_left _
        comm := fun _ _ _ _ _ => Commute.one_left _
        row := fun i => absurd i.isLt (by omega) }⟩
  set c : Fin n → ZMod m := fun v => ((b (Fin.castAdd n v) + b (Fin.natAdd n v) : ℤ) : ZMod m)
  set Q : Subgroup (Equiv.Perm (B.GluedSpace c)) :=
    Subgroup.centralizer (Set.range (B.translation c)) with hQdef
  have hQ : CommutesWith (B.translation c) Q := fun q hq a => by
    rw [hQdef] at hq
    exact (Subgroup.mem_centralizer_iff.1 hq (B.translation c a) ⟨a, rfl⟩).symm
  have hfree : ∀ a a' y, B.translation c a y = B.translation c a' y → a = a' := fun a a' y h =>
    Multiplicative.toAdd.injective
      (B.translation_injective_of_apply_eq c (a := a.toAdd) (b := a'.toAdd) (y := y) h)
  obtain ⟨A, hAdef⟩ : ∃ A : Fin k → Q, ∀ e, (A e : Equiv.Perm (B.GluedSpace c)) = B.edgePerm c e :=
    ⟨fun e => ⟨B.edgePerm c e, by
      rw [hQdef]
      exact Subgroup.mem_centralizer_iff.2 (by
        rintro _ ⟨a, rfl⟩
        exact (B.edgePerm_commute_translation c e a).eq.symm)⟩, fun _ => rfl⟩
  have hA : ∀ e, A e ^ m = 1 := fun e => Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one, hAdef]
    exact B.edgePerm_pow_self c e)
  have hAA : ∀ v e f, IsIncident B.tail B.head v e → IsIncident B.tail B.head v f →
      Commute (A e) (A f) :=
    fun v e f he hf => Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hAdef, hAdef]
      exact (B.edgePerm_commute c he hf).eq)
  have hrow : ∀ v, ((rowProduct B.tail B.head A v : Q) : Equiv.Perm (B.GluedSpace c))
      (B.embed c ⟨0, hn⟩ (0, 0)) =
        B.translation c (Multiplicative.ofAdd (c v)) (B.embed c ⟨0, hn⟩ (0, 0)) := by
    intro v
    rw [rowProduct, Subgroup.val_list_prod, List.map_map]
    simp only [Function.comp_def, Subgroup.coe_zpow, hAdef]
    exact B.vertexProduct_basePoint c v ⟨0, hn⟩
  have hl : ∀ v q, orbitCocycle (B.translation c) (B.embed c ⟨0, hn⟩ (0, 0))
      (rowProduct B.tail B.head A v * q) =
        ((b (Fin.castAdd n v) + b (Fin.natAdd n v) : ℤ) : ZMod m) +
          orbitCocycle (B.translation c) (B.embed c ⟨0, hn⟩ (0, 0)) q := fun v q =>
    orbitCocycle_mul _ hfree hQ _ q (c v) (hrow v)
  have : Fintype (B.GluedSpace c) := Fintype.ofFinite _
  have : Fintype Q := Fintype.ofFinite _
  exact ⟨Q, inferInstance, inferInstance, ⟨1⟩, _,
    prism_isGroupSolution_of_orbitCocycle _ A hA hAA b hl⟩

theorem IsGroupSolution.centralizer_shift {D : Type*} {m r c : ℕ}
    {A : Matrix (Fin r) (Fin c) ℤ} {b : Fin r → ℤ} {X : Fin c → Equiv.Perm (D × ZMod m)}
    (hX : IsGroupSolution m A b X (shift D m)) :
    IsGroupSolution m A b
      (fun j => (⟨X j, Subgroup.mem_centralizer_singleton_iff.2 (hX.comm_J j).eq⟩ :
        Subgroup.centralizer {shift D m}))
      ⟨shift D m, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ :=
  IsGroupSolution.of_map (ψ := (Subgroup.centralizer {shift D m}).subtype) Subtype.val_injective hX

theorem exists_unitarySolution {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {m : ℕ}
    [NeZero m] {r c : ℕ} {A : Matrix (Fin r) (Fin c) ℤ} {b : Fin r → ℤ}
    {X : Fin c → Equiv.Perm (D × ZMod m)} (hX : IsGroupSolution m A b X (shift D m)) :
    ∃ d, 0 < d ∧ ∃ Y, UnitarySolution m A b d Y := by
  have hm : m ≠ 0 := NeZero.ne m
  set ψ := ((Fintype.equivFin D).prodCongr (Equiv.refl (ZMod m))).permCongrHom
  have hψ : ψ (shift D m) = shift (Fin (Fintype.card D)) m := Equiv.ext fun p => by
    obtain ⟨i, j⟩ := p
    show ((Fintype.equivFin D).prodCongr (Equiv.refl (ZMod m))).permCongr (shift D m) (i, j) = _
    simp [Equiv.permCongr_apply, shift, shiftHom_apply]
  have hY : IsGroupSolution m A b (fun j => ψ (X j)) (shift (Fin (Fintype.card D)) m) := by
    have h := hX.map ψ.toMonoidHom
    rwa [show ψ.toMonoidHom (shift D m) = shift (Fin (Fintype.card D)) m from hψ] at h
  have hU := hY.centralizer_shift.map (unitaryHom (exp_pow_eq_one hm) (star_exp_mul_exp hm))
  refine ⟨Fintype.card D, Fintype.card_pos, _, hU.pow_x, hU.comm, fun i => ?_⟩
  refine (congrArg Subtype.val (hU.row i)).trans ?_
  rw [← map_zpow, coe_unitaryHom, Subgroup.coe_zpow]
  change monomialMatrix _ (shift (Fin (Fintype.card D)) m ^ b i) = _
  rw [shift_zpow, monomialMatrix_shiftHom, toAdd_ofAdd, exp_pow_val hm]

theorem prism_operator_solutions : PrismOperatorSolutions := by
  intro n k t h hs htf hdeg σ m hm b
  have : NeZero m := ⟨by omega⟩
  obtain ⟨D, _, _, _, X, hX⟩ := exists_prism_permutation_solution (m := m) ⟨t, h, hs, htf, hdeg⟩ σ b
  exact exists_unitarySolution hX

end B0074
