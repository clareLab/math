module

public import B0151.Game.Regular

@[expose] public section

namespace B0151

open B0040 B0064

open scoped commutatorElement

def centralGenerator : FreeGroup ℕ := FreeGroup.of 0

def variableGenerator (x : ℕ) : FreeGroup ℕ := FreeGroup.of (x + 1)

namespace Constraint

variable {m : ℕ}

def relators : Constraint m → List (FreeGroup ℕ)
  | .zero x => [variableGenerator x]
  | .tri x y z c => [⁅variableGenerator x, variableGenerator y⁆,
      ⁅variableGenerator y, variableGenerator z⁆, ⁅variableGenerator x, variableGenerator z⁆,
      variableGenerator x * variableGenerator y * variableGenerator z *
        (centralGenerator ^ (c : ℕ))⁻¹]

end Constraint

namespace Instance

variable {m : ℕ} (X : Instance m)

def relators : List (FreeGroup ℕ) :=
  centralGenerator ^ m :: ((X.flatMap Constraint.vars).flatMap fun x =>
    [variableGenerator x ^ m, ⁅variableGenerator x, centralGenerator⁆]) ++
    X.flatMap Constraint.relators

abbrev solutionGroup : Type := PresentedGroup {r | r ∈ X.relators}

def centralElement : X.solutionGroup := PresentedGroup.of 0

def variableElement (x : ℕ) : X.solutionGroup := PresentedGroup.of (x + 1)

theorem mk_relator {r : FreeGroup ℕ} (hr : r ∈ X.relators) :
    (PresentedGroup.mk _ r : X.solutionGroup) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hr)

theorem mem_relators_var {x : ℕ} (hx : x ∈ X.vars) :
    variableGenerator x ^ m ∈ X.relators ∧
      ⁅variableGenerator x, centralGenerator⁆ ∈ X.relators := by
  have hx' : x ∈ X.flatMap Constraint.vars := by
    simpa [vars] using hx
  constructor <;> refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_) <;>
    exact List.mem_flatMap.mpr ⟨x, hx', by simp⟩

theorem mem_relators_cons {c : Constraint m} (hc : c ∈ X) {r : FreeGroup ℕ}
    (hr : r ∈ c.relators) : r ∈ X.relators :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hr⟩))

theorem isSol_solutionGroup :
    LinList.IsSol X.toLin (fun v => X.variableElement v.1) X.centralElement := by
  refine ⟨fun v => ?_, ?_, fun v => ?_, fun c hc => ?_⟩
  · have := X.mk_relator (X.mem_relators_var v.2).1
    rwa [map_pow] at this
  · have := X.mk_relator (List.mem_cons_self : centralGenerator ^ m ∈ X.relators)
    rwa [map_pow] at this
  · have h := X.mk_relator (X.mem_relators_var v.2).2
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
    exact h
  · obtain ⟨c', h, i, -, rfl⟩ := X.mem_toLin hc
    cases c' with
    | zero x =>
      exact X.mk_relator (X.mem_relators_cons h (by simp [Constraint.relators, variableGenerator]))
    | tri x y z b =>
      have r1 := X.mk_relator (X.mem_relators_cons h
        (show ⁅variableGenerator x, variableGenerator y⁆ ∈ (Constraint.tri x y z b).relators by
          simp [Constraint.relators]))
      have r2 := X.mk_relator (X.mem_relators_cons h
        (show ⁅variableGenerator y, variableGenerator z⁆ ∈ (Constraint.tri x y z b).relators by
          simp [Constraint.relators]))
      have r3 := X.mk_relator (X.mem_relators_cons h
        (show ⁅variableGenerator x, variableGenerator z⁆ ∈ (Constraint.tri x y z b).relators by
          simp [Constraint.relators]))
      have r4 := X.mk_relator (X.mem_relators_cons h
        (show variableGenerator x * variableGenerator y * variableGenerator z *
          (centralGenerator ^ (b : ℕ))⁻¹ ∈ (Constraint.tri x y z b).relators by
          simp [Constraint.relators]))
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at r1 r2 r3
      rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at r4
      refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨r1, r2, r3, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt]
      exact r4

theorem orderOf_centralElement_of_hasOpSol (hm : 2 ≤ m) (h : X.toLin.HasOpSol) :
    orderOf X.centralElement = m := by
  classical
  obtain ⟨W, _, _, _, _, Y, hY1, hY2⟩ := h
  let f : ℕ → unitary (W →L[ℂ] W) := fun k =>
    if k = 0 then ωU m W else if hx : k - 1 ∈ X.vars then Y ⟨k - 1, hx⟩ else 1
  have hf0 : f 0 = ωU m W := rfl
  have hfv : ∀ x (hx : x ∈ X.vars), f (x + 1) = Y ⟨x, hx⟩ := fun x hx => by
    simp only [f, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, dite_eq_left hx]
  have hlift : ∀ c (hc : c ∈ X), ∀ r ∈ c.relators, FreeGroup.lift f r = 1 := by
    intro c hc r hr
    have hh := hY2 _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩)
    cases c with
    | zero x =>
      simp only [Constraint.relators, List.mem_singleton] at hr
      subst hr
      rw [variableGenerator, FreeGroup.lift_apply_of,
        hfv x (mem_vars hc (by simp [Constraint.vars]))]
      exact hh
    | tri x y z b =>
      obtain ⟨h1, h2, h3, h4⟩ := (LinCons.holds_tri _ _ _ _ _ _).mp hh
      have hx := mem_vars hc (show x ∈ (Constraint.tri x y z b).vars by simp [Constraint.vars])
      have hy := mem_vars hc (show y ∈ (Constraint.tri x y z b).vars by simp [Constraint.vars])
      have hz := mem_vars hc (show z ∈ (Constraint.tri x y z b).vars by simp [Constraint.vars])
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at h4
      simp only [Constraint.relators, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp only [variableGenerator, centralGenerator, map_commutatorElement, map_mul, map_inv,
          map_pow, FreeGroup.lift_apply_of, hfv x hx, hfv y hy, hfv z hz, hf0,
          commutatorElement_eq_one_iff_mul_comm, mul_inv_eq_one]
      · exact h1.eq
      · exact h2.eq
      · exact h3.eq
      · exact h4
  have hrel : ∀ r ∈ {r | r ∈ X.relators}, FreeGroup.lift f r = 1 := by
    intro r hr
    simp only [Set.mem_ofPred_eq, relators, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | ⟨x, ⟨c', hc', hxc⟩, rfl | rfl⟩) | ⟨c, hc, hr⟩
    · rw [map_pow, centralGenerator, FreeGroup.lift_apply_of, hf0, ωU_pow_self (by omega) W]
    · have hx' : x ∈ X.vars := mem_vars hc' hxc
      rw [map_pow, variableGenerator, FreeGroup.lift_apply_of, hfv x hx']
      exact hY1 _
    · have hx' : x ∈ X.vars := mem_vars hc' hxc
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, variableGenerator,
        centralGenerator, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hfv x hx', hf0]
      exact (ωU_central W _).eq
    · exact hlift c hc r hr
  have hφ : PresentedGroup.toGroup hrel X.centralElement = ωU m W :=
    PresentedGroup.toGroup.of hrel
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one X.isSol_solutionGroup.pow_j) ?_
  have e := orderOf_map_dvd (PresentedGroup.toGroup hrel) X.centralElement
  rwa [hφ, orderOf_ωU (by omega) W] at e

theorem hasOpSol_iff_orderOf (hm : 2 ≤ m) :
    X.toLin.HasOpSol ↔ orderOf X.centralElement = m :=
  ⟨X.orderOf_centralElement_of_hasOpSol hm, fun h =>
    (LinList.opSol_of_isSol (by omega) X.toLin X.isSol_solutionGroup h).1⟩

end Instance

end B0151
