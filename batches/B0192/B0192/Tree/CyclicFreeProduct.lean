module

public import B0192.Tree.TorsionFreeAction

@[expose] public section

namespace B0192

universe u

variable {ι G B : Type u} [Group G] [Group B] (H : Subgroup G)

def cosetTranslation (c : G ⧸ H → B) : G →* Equiv.Perm (G ⧸ H → B) where
  toFun g :=
    { toFun := fun f x => (c x)⁻¹ * c (g⁻¹ • x) * f (g⁻¹ • x)
      invFun := fun f x => (c x)⁻¹ * c (g • x) * f (g • x)
      left_inv := fun f => funext fun x => by simp [mul_assoc]
      right_inv := fun f => funext fun x => by simp [mul_assoc] }
  map_one' := by
    apply Equiv.ext
    intro f
    funext x
    simp
  map_mul' := by
    intro a b
    apply Equiv.ext
    intro f
    funext x
    simp [mul_assoc, mul_smul]

theorem exists_freeGroup_embedding_of_finite_cyclic_factors (h : IsTorsionFreeGroup H)
    (a : ι → G) (ha : ∀ i, IsOfFinOrder (a i))
    (hg : Function.Surjective (FreeGroup.lift a))
    (hl : ∀ (D : Type u) [Group D] (v : ι → D), (∀ i, v i ^ orderOf (a i) = 1) →
      ∃ t : G →* D, ∀ i, t (a i) = v i) :
    ∃ f : H →* FreeGroup (ι × (G ⧸ H)), Function.Injective f := by
  choose b hb using fun i => exists_equivariant_map_of_finite_order H h (a i) (ha i)
  let F := FreeGroup (ι × (G ⧸ H))
  let e : F →* G := FreeGroup.lift fun j => b j.1 j.2
  let c (i : ι) (x : G ⧸ H) : F := FreeGroup.of (i, x)
  let v (i : ι) := cosetTranslation H (c i) (a i)
  have hv (i : ι) : v i ^ orderOf (a i) = 1 := by
    unfold v
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨t, ht⟩ := hl _ v hv
  have hp (g : G) (x : G ⧸ H) (f : G ⧸ H → F) :
      t g f x = t g 1 x * f (g⁻¹ • x) ∧ e (t g 1 x) = g := by
    obtain ⟨w, rfl⟩ := hg g
    induction w generalizing x f with
    | one => simp
    | of i =>
      rw [FreeGroup.lift_apply_of, ht]
      have he (y) : e (c i y) = b i y := FreeGroup.lift_apply_of
      simp [v, cosetTranslation, he, hb]
    | inv_of i _ =>
      rw [map_inv, FreeGroup.lift_apply_of, map_inv, ht, inv_inv]
      have he (y) : e (c i y) = b i y := FreeGroup.lift_apply_of
      have hh : b i (a i • x) = b i x * (a i)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, ← hb, inv_smul_smul]
      unfold v
      rw [← map_inv]
      simp [cosetTranslation, he, hh]
    | mul z w hz hw =>
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        (hz _ _).1, (hz _ (t _ 1)).1, (hw _ f).1]
      constructor
      · rw [mul_assoc, mul_inv_rev, mul_smul]
      rw [map_mul, (hz _ 1).2, (hw _ 1).2]
  let o : G ⧸ H := ↑(1 : G)
  let j : H →* F :=
    { toFun := fun g => t g.val 1 o
      map_one' := by simp
      map_mul' := by
        intro g g'
        have ho : g.val⁻¹ • o = o := by
          change (↑(g.val⁻¹ * 1) : G ⧸ H) = ↑(1 : G)
          rw [QuotientGroup.eq, mul_one, mul_one, inv_inv]
          exact g.2
        rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, (hp _ _ _).1, ho] }
  refine ⟨j, fun x y he => Subtype.ext ?_⟩
  exact (hp x.val o 1).2.symm.trans ((congrArg e he).trans (hp y.val o 1).2)

end B0192
