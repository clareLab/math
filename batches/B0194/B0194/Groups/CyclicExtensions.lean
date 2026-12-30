module

public import B0194.Groups.FreeTree
public import B0194.Groups.TorsionFree
public import B0194.Rank.ClassTRanks
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic.Group

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G]

theorem classT_of_integer_character (p : G →* Multiplicative ℤ)
    (h : ClassT p.ker ∧ IsTorsionFree p.ker) : ClassT G ∧ IsTorsionFree G := by
  let e : FreeGroup PUnit.{u+1} ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  let q := e.symm.toMonoidHom.comp p
  let T := (freeTree PUnit.{u+1}).comap q
  have he (v : T.V) : T.stab v = p.ker := by
    rw [freeTree_stab]
    ext x
    exact ⟨fun hx => e.symm.injective ((show e.symm (p x) = 1 from hx).trans
      (map_one e.symm).symm), fun hx => (congrArg e.symm (show p x = 1 from hx)).trans
        (map_one e.symm)⟩
  exact ⟨classT_treeClosed G T fun v => by rw [he]; exact h.1,
    T.isTorsionFree fun v => by rw [he]; exact h.2⟩

theorem classT_zpowers {y : G} (hy : ¬ IsOfFinOrder y) :
    ClassT (Subgroup.zpowers y) ∧ IsTorsionFree (Subgroup.zpowers y) := by
  let f : Multiplicative ℤ →* Subgroup.zpowers y :=
    { toFun := fun n => ⟨y ^ n.toAdd, Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩⟩
      map_one' := Subtype.ext (zpow_zero y)
      map_mul' := fun a b => Subtype.ext (zpow_add y a.toAdd b.toAdd) }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Multiplicative.toAdd.injective
        ((injective_zpow_iff_not_isOfFinOrder.mpr hy) (congrArg Subtype.val h))
    intro a
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
    exact ⟨Multiplicative.ofAdd n, Subtype.ext hn⟩
  let e := MulEquiv.ofBijective f hf
  apply classT_of_integer_character e.symm.toMonoidHom
  have : Subsingleton e.symm.toMonoidHom.ker := by
    refine ⟨fun x y => Subtype.ext (e.symm.injective ?_)⟩
    exact (show e.symm x.val = 1 from x.property).trans
      (show e.symm y.val = 1 from y.property).symm
  exact ⟨fun _ _ h _ _ => h _ inferInstance, fun _ _ => Subsingleton.elim _ _⟩

theorem classT_of_cyclic_conjugates (x y : G) (hy : ¬ IsOfFinOrder y)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hrel : x⁻¹ * y * x ∈ Subgroup.zpowers y)
    (p : G →* Multiplicative ℤ) (hx : p x = Multiplicative.ofAdd 1) (hp : p y = 1) :
    ClassT G ∧ IsTorsionFree G := by
  let z (n : ℤ) := MulAut.conj (x ^ n) y
  let L (n : ℤ) := Subgroup.zpowers (z n)
  have hm : Monotone L := by
    apply monotone_int_of_le_succ
    intro n
    obtain ⟨m, he⟩ := Subgroup.mem_zpowers_iff.mp hrel
    apply Subgroup.zpowers_le.mpr
    refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
    unfold z
    rw [← map_zpow, he, zpow_add_one, MulAut.conj_apply, MulAut.conj_apply]
    group
  have hs (g : G) (n : ℤ) (hg : g * (x ^ (p g).toAdd)⁻¹ ∈ L n)
      (a : G) (ha : a ∈ Subgroup.zpowers y) :
      ∃ k, g * a * (x ^ (p (g * a)).toAdd)⁻¹ ∈ L k := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    let j := (p g).toAdd
    refine ⟨max n j, ?_⟩
    rw [map_mul, map_zpow, hp, one_zpow, mul_one]
    have hu := (L (max n j)).mul_mem (hm (le_max_left n j) hg)
      (hm (le_max_right n j) (show (z j) ^ m ∈ L j from
        Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩))
    unfold z j at hu
    rw [← map_zpow, MulAut.conj_apply, mul_assoc g, ← mul_assoc (x ^ _)⁻¹,
      ← mul_assoc (x ^ _)⁻¹, inv_mul_cancel, one_mul, ← mul_assoc] at hu
    exact hu
  have hc (g : G) : ∃ n, g * (x ^ (p g).toAdd)⁻¹ ∈ L n := by
    have hg : g ∈ Subgroup.closure ({x, y} : Set G) := by rw [hgen]; trivial
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, by simp⟩
    | mul_right g _ a ha ih =>
      obtain ⟨n, hn⟩ := ih
      rcases ha with ha | ha
      · subst a
        refine ⟨n, ?_⟩
        rw [map_mul, hx]
        change g * x * (x ^ ((p g).toAdd + 1))⁻¹ ∈ L n
        rw [zpow_add_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
        exact hn
      have he : a = y := ha
      subst a
      exact hs g n hn y (Subgroup.mem_zpowers y)
    | mul_inv_cancel g _ a ha ih =>
      obtain ⟨n, hn⟩ := ih
      rcases ha with ha | ha
      · subst a
        refine ⟨n, ?_⟩
        rw [map_mul, map_inv, hx]
        change g * x⁻¹ * (x ^ ((p g).toAdd + -1))⁻¹ ∈ L n
        rw [zpow_add, zpow_neg, zpow_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
        exact hn
      have he : a = y := ha
      subst a
      exact hs g n hn _ ((Subgroup.zpowers y).inv_mem (Subgroup.mem_zpowers y))
  let S := fun n => (L n).subgroupOf p.ker
  have hd : DirectedOn (· ≤ ·) (Set.range S) := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨_, ⟨max n m, rfl⟩, fun _ h => hm (le_max_left n m) h,
      fun _ h => hm (le_max_right n m) h⟩
  have hu (g : p.ker) : ∃ A ∈ Set.range S, g ∈ A := by
    obtain ⟨n, hn⟩ := hc g.val
    rw [show p g.val = 1 from g.property] at hn
    change g.val * (x ^ (0 : ℤ))⁻¹ ∈ L n at hn
    rw [zpow_zero, inv_one, mul_one] at hn
    exact ⟨S n, ⟨n, rfl⟩, hn⟩
  have ht (n : ℤ) : ClassT (S n) ∧ IsTorsionFree (S n) := by
    have hl : L n ≤ p.ker := by
      apply Subgroup.zpowers_le.mpr
      rw [MonoidHom.mem_ker, show z n = x ^ n * y * (x ^ n)⁻¹ from rfl,
        map_mul, map_mul, map_inv, hp, mul_one, mul_inv_cancel]
    have hz : ¬ IsOfFinOrder (z n) := by
      intro h
      have hf := isOfFinOrder_map (MulAut.conj (x ^ n)).symm.toMonoidHom h
      exact hy (by simpa [z] using hf)
    let e := (Subgroup.subgroupOfEquivOfLe hl).symm
    exact ⟨classT_isoClosed _ _ e (classT_zpowers hz).1,
      isTorsionFree_isoClosed _ _ e (classT_zpowers hz).2⟩
  apply classT_of_integer_character p
  refine ⟨classT_unionClosed _ _ hd hu ?_, isTorsionFree_unionClosed _ _ hd hu ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (ht n).1
  rintro _ ⟨n, rfl⟩
  exact (ht n).2

end B0194
