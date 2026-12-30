module

public import B0192.Tree.Relator

@[expose] public section

namespace B0192

universe u

variable {ι G : Type u} [Group G] {Q : Type} [Group Q]

theorem exists_equivariant_zpowers (p : G →* Q) (g : G) (h : orderOf (p g) = orderOf g) :
    ∃ b : Q → G, ∀ x, b (x * p g) = b x * g := by
  let L := Subgroup.zpowers (p g)
  let r (x : Q) := (QuotientGroup.mk x : Q ⧸ L).out
  have he (x : Q) : ∃ k : ℤ, r x = x * p g ^ k := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (s := L) x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
    exact ⟨k, by rw [hk]; exact hz⟩
  choose k hk using he
  refine ⟨fun x => (g ^ k x)⁻¹, fun x => ?_⟩
  have hr : r (x * p g) = r x := by
    unfold r
    rw [QuotientGroup.mk_mul_of_mem x (show p g ∈ L from Subgroup.mem_zpowers _)]
  rw [hk, hk, mul_assoc] at hr
  have he' : p g ^ (1 + k (x * p g)) = p g ^ k x := by
    rw [zpow_add, zpow_one]
    exact mul_left_cancel hr
  have ht : g ^ (1 + k (x * p g)) = g ^ k x := by
    rw [← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one, ← h,
      orderOf_dvd_iff_zpow_eq_one, zpow_sub, he', mul_inv_cancel]
  dsimp only
  rw [← ht, zpow_add, zpow_one, mul_inv_rev, inv_mul_cancel_right]

def conjugateTranslation {B : Type u} [Group B] (c : Q → B) :
    Q →* Equiv.Perm (Q → B) where
  toFun g :=
    { toFun := fun f x => (c x)⁻¹ * c (x * g) * f (x * g)
      invFun := fun f x => (c x)⁻¹ * c (x * g⁻¹) * f (x * g⁻¹)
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
    simp [mul_assoc]

theorem exists_freeGroup_embedding_ker (a : ι → G) (q : G →* Q)
    (hq : ∀ i, orderOf (q (a i)) = orderOf (a i))
    (hg : Function.Surjective (FreeGroup.lift a))
    (hl : ∀ (H : Type u) [Group H] (v : ι → H), (∀ i, v i ^ orderOf (a i) = 1) →
      ∃ t : G →* H, ∀ i, t (a i) = v i) :
    ∃ f : q.ker →* FreeGroup (ι × Q), Function.Injective f := by
  choose b hb using fun i => exists_equivariant_zpowers q (a i) (hq i)
  let B := FreeGroup (ι × Q)
  let e : B →* G := FreeGroup.lift fun j => b j.1 j.2
  let c (i : ι) (x : Q) : B := FreeGroup.of (i, x)
  let v (i : ι) := conjugateTranslation (c i) (q (a i))
  have hv (i : ι) : v i ^ orderOf (a i) = 1 := by
    unfold v
    rw [← map_pow, ← hq, pow_orderOf_eq_one, map_one]
  obtain ⟨t, ht⟩ := hl _ v hv
  have hp (g : G) (x : Q) (f : Q → B) :
      t g f x = t g 1 x * f (x * q g) ∧ e (t g 1 x) = g := by
    obtain ⟨w, rfl⟩ := hg g
    induction w generalizing x f with
    | one => simp
    | of i =>
      rw [FreeGroup.lift_apply_of, ht]
      have he (y) : e (c i y) = b i y := FreeGroup.lift_apply_of
      simp [v, conjugateTranslation, he, hb]
    | inv_of i _ =>
      rw [map_inv, FreeGroup.lift_apply_of, map_inv, map_inv, ht]
      have he (y) : e (c i y) = b i y := FreeGroup.lift_apply_of
      have hh : b i (x * (q (a i))⁻¹) = b i x * (a i)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, ← hb, inv_mul_cancel_right]
      change conjugateTranslation (c i) ((q (a i))⁻¹) f x =
        conjugateTranslation (c i) ((q (a i))⁻¹) 1 x * f (x * (q (a i))⁻¹) ∧
        e (conjugateTranslation (c i) ((q (a i))⁻¹) 1 x) = (a i)⁻¹
      simp [conjugateTranslation, he, hh]
    | mul z w hz hw =>
      rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        (hz _ _).1, (hz _ (t _ 1)).1, (hw _ f).1]
      constructor
      · rw [mul_assoc, mul_assoc]
      · rw [map_mul, (hz _ 1).2, (hw _ 1).2]
  let f : q.ker →* B :=
    { toFun := fun g => t g.val 1 1
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, (hp _ _ _).1,
          MonoidHom.mem_ker.mp g.2, one_mul] }
  refine ⟨f, fun x y h => Subtype.ext ?_⟩
  exact (hp x.val 1 1).2.symm.trans ((congrArg e h).trans (hp y.val 1 1).2)

end B0192
