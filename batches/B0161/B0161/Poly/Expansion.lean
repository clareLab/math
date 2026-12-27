module

public import B0161.Poly.Diagonal

@[expose] public section

namespace B0161

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff
open Finset Function
open scoped BigOperators ComplexConjugate

noncomputable section

def lowerDegreeTerm (p : ℕ) {V : Type} [AddCommGroup V] (k : ℕ) (P : V → UnitAddCircle)
    (q : (Fin k → V) × V) (x : V) : UnitAddCircle :=
  P x + toCircle p (((k + 1).factorial : ZMod p)⁻¹ *
    topForm p P (k + 1) (Fin.snoc (fun i => x - q.1 i) (q.2 - x)))

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def topFormMultilinear {k : ℕ} {P : V → UnitAddCircle} (hP : IsNonclassicalPoly (k + 1) P) :
    (Fin (k + 1) → V) →ₘₗ[ZMod p] ZMod p where
  toFun := topForm p P (k + 1)
  map_update_add' := fun h i a b => by
    convert (isMultilinearOn_topForm (p := p) hP (Nat.succ_pos k)).map_add h i (mem_univ i) a b
  map_update_smul' := fun h i c a => by
    rw [smul_eq_mul]
    convert (isMultilinearOn_topForm (p := p) hP (Nat.succ_pos k)).map_smul h i (mem_univ i) c a

theorem topFormMultilinear_apply {k : ℕ} {P : V → UnitAddCircle}
    (hP : IsNonclassicalPoly (k + 1) P) (h : Fin (k + 1) → V) :
    topFormMultilinear (p := p) hP h = topForm p P (k + 1) h :=
  rfl

theorem cubeDiff_eq_toCircle_topFormMultilinear {k : ℕ} {P : V → UnitAddCircle}
    (hP : IsNonclassicalPoly (k + 1) P) (h : Fin (k + 1) → V) (x : V) :
    cubeDiff P h x = toCircle p (topFormMultilinear (p := p) hP h) :=
  (toCircle_topForm hP (Nat.succ_pos k) h x).symm

theorem topFormMultilinear_comp_perm {k : ℕ} {P : V → UnitAddCircle}
    (hP : IsNonclassicalPoly (k + 1) P) (σ : Equiv.Perm (Fin (k + 1))) (h : Fin (k + 1) → V) :
    topFormMultilinear (p := p) hP (h ∘ σ) = topFormMultilinear (p := p) hP h :=
  isSymmetricOn_of_toCircle (cubeDiff_eq_toCircle_topFormMultilinear (p := p) hP) σ
    (fun i hi => absurd (mem_univ i) hi) h

omit [Module (ZMod p) V] in
theorem factorial_mul_inv {k : ℕ} (hp : k + 1 < p) :
    ((k + 1).factorial : ZMod p) * ((k + 1).factorial : ZMod p)⁻¹ = 1 := by
  refine mul_inv_cancel₀ ?_
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd ((Fact.out : p.Prime).dvd_factorial.1 h) (by omega)

theorem isNonclassicalPoly_lowerDegreeTerm {k : ℕ} {P : V → UnitAddCircle}
    (hP : IsNonclassicalPoly (k + 1) P) (hp : k + 1 < p) (q : (Fin k → V) × V) :
    IsNonclassicalPoly k (lowerDegreeTerm p k P q) := by
  classical
  set T := topFormMultilinear (p := p) hP with hTdef
  set c : ZMod p := ((k + 1).factorial : ZMod p)⁻¹ with hcdef
  have hc : ((k + 1).factorial : ZMod p) * c = 1 := factorial_mul_inv hp
  let χ : ZMod p →+ UnitAddCircle := (toCircleHom p).comp (AddMonoidHom.mulLeft c)
  have hχ : ∀ a, χ a = toCircle p (c * a) := fun a => rfl
  have hP0 : IsNonclassicalPoly k (fun x => P x - toCircle p (c * T (fun _ => x))) := by
    intro h x
    have e : cubeDiff (fun y => toCircle p (c * T (fun _ => y))) h x =
        χ (cubeDiff (fun y => T (fun _ => y)) h x) := by
      rw [cubeDiff_eq_mixedDiff, cubeDiff_eq_mixedDiff]
      exact mixedDiff_comp_hom χ (fun y => T fun _ => y) h univ x
    rw [cubeDiff_eq_mixedDiff, B0055.mixedDiff_sub, ← cubeDiff_eq_mixedDiff,
      ← cubeDiff_eq_mixedDiff, e,
      cubeDiff_diagonal_of_symmetric T (topFormMultilinear_comp_perm (p := p) hP) h x,
      cubeDiff_eq_toCircle_topFormMultilinear (p := p) hP h x, hχ, ← mul_assoc, mul_comm c, hc,
      one_mul, sub_self]
  have hA : IsNonclassicalPoly k (fun x => T (Fin.snoc (fun i => x - q.1 i) q.2)) := by
    have h1 := isNonclassicalPoly_multilinear_affine T k (univ.erase (Fin.last k))
      (Fin.snoc (fun i => -q.1 i) q.2) (by rw [card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, Nat.add_sub_cancel])
    refine (congrArg (IsNonclassicalPoly k) (funext fun x => ?_)).mp h1
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last, mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        add_zero]
    · simp only [Fin.snoc_castSucc, mem_erase, ne_eq, Fin.castSucc_ne_last, not_false_eq_true,
        mem_univ, and_self, ↓reduceIte]
      abel
  have hB : IsNonclassicalPoly k (fun x =>
      T ((fun _ => x) + Fin.snoc (fun i => -q.1 i) 0) - T (fun _ => x)) := by
    have h1 := isNonclassicalPoly_diagonal_add_sub T (Fin.snoc (fun i => -q.1 i) 0)
    rwa [Nat.add_sub_cancel] at h1
  have hAB := B0105.IsNonclassicalPoly.addMonoidHom_comp (hA.sub hB) χ
  have key : lowerDegreeTerm p k P q = fun x => (P x - toCircle p (c * T (fun _ => x))) +
      χ (T (Fin.snoc (fun i => x - q.1 i) q.2) -
        (T ((fun _ => x) + Fin.snoc (fun i => -q.1 i) 0) - T (fun _ => x))) := by
    funext x
    have h1 : T (Fin.snoc (fun i => x - q.1 i) (q.2 - x)) =
        T (Fin.snoc (fun i => x - q.1 i) q.2) - T (Fin.snoc (fun i => x - q.1 i) x) := by
      have := T.map_update_sub (Fin.snoc (fun i => x - q.1 i) 0) (Fin.last k) q.2 x
      simpa only [Fin.update_snoc_last] using this
    have h2 : (Fin.snoc (fun i => x - q.1 i) x : Fin (k + 1) → V) =
        (fun _ => x) + Fin.snoc (fun i => -q.1 i) 0 := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [sub_eq_add_neg]
    show P x + toCircle p (c * T (Fin.snoc (fun i => x - q.1 i) (q.2 - x))) = _
    rw [hχ, h1, h2]
    have h3 : c * (T (Fin.snoc (fun i => x - q.1 i) q.2) -
        T ((fun _ => x) + Fin.snoc (fun i => -q.1 i) 0)) =
        c * (T (Fin.snoc (fun i => x - q.1 i) q.2) -
          (T ((fun _ => x) + Fin.snoc (fun i => -q.1 i) 0) - T (fun _ => x))) -
          c * T (fun _ => x) := by ring
    rw [h3, B0055.toCircle_sub]
    abel
  rw [key]
  exact isNonclassicalPoly_add hP0 hAB

theorem gowersAvg_mul_toCircle_eq_expect [Fintype V] {k : ℕ} {P : V → UnitAddCircle}
    (hP : IsNonclassicalPoly (k + 1) P) (hp : k + 1 < p) (x : V) :
    gowersAvg (k + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)) *
        (AddCircle.toCircle (P x) : ℂ) =
      𝔼 q : (Fin k → V) × V, (AddCircle.toCircle (lowerDegreeTerm p k P q x) : ℂ) := by
  classical
  set T := topFormMultilinear (p := p) hP with hTdef
  set c : ZMod p := ((k + 1).factorial : ZMod p)⁻¹ with hcdef
  have hc : ((k + 1).factorial : ZMod p) * c = 1 := factorial_mul_inv hp
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc
    exact zero_ne_one hc
  have hw : ∀ u : Fin k → V, 𝔼 w : V,
      (AddCircle.toCircle (lowerDegreeTerm p k P (u, w) x) : ℂ) =
        (AddCircle.toCircle (P x) : ℂ) *
          if ∀ y, T (Fin.snoc (fun i => x - u i) y) = 0 then 1 else 0 := by
    intro u
    have hadd : ∀ y y', c * T (Fin.snoc (fun i => x - u i) (y + y')) =
        c * T (Fin.snoc (fun i => x - u i) y) + c * T (Fin.snoc (fun i => x - u i) y') := by
      intro y y'
      have h1 := T.map_update_add (Fin.snoc (fun i => x - u i) 0) (Fin.last k) y y'
      simp only [Fin.update_snoc_last] at h1
      rw [h1, mul_add]
    let φ : V →+ ZMod p := AddMonoidHom.mk' (fun y => c * T (Fin.snoc (fun i => x - u i) y)) hadd
    have e1 : ∀ w : V, (AddCircle.toCircle (lowerDegreeTerm p k P (u, w) x) : ℂ) =
        (AddCircle.toCircle (P x) : ℂ) * (AddCircle.toCircle (toCircle p (φ (w - x))) : ℂ) :=
      fun w => coe_toCircle_add _ _
    simp only [e1]
    rw [← Finset.mul_expect]
    congr 1
    rw [Fintype.expect_equiv (Equiv.subRight x)
      (fun w => (AddCircle.toCircle (toCircle p (φ (w - x))) : ℂ))
      (fun w => (AddCircle.toCircle (toCircle p (φ w)) : ℂ)) (fun w => rfl),
      expect_toCircle_addMonoidHom φ]
    simp only [φ, AddMonoidHom.mk'_apply, mul_eq_zero, hc0, false_or]
  have hcount : 𝔼 u : Fin k → V,
      (if ∀ y, T (Fin.snoc (fun i => x - u i) y) = 0 then (1 : ℂ) else 0) =
        ((#(univ.filter fun h' : Fin k → V => ∀ y, T (Fin.snoc h' y) = 0) : ℂ) /
          (Fintype.card V ^ k : ℂ)) := by
    rw [Fintype.expect_equiv (Equiv.subLeft (fun _ : Fin k => x))
      (fun u => if ∀ y, T (Fin.snoc (fun i => x - u i) y) = 0 then (1 : ℂ) else 0)
      (fun h' => if ∀ y, T (Fin.snoc h' y) = 0 then (1 : ℂ) else 0) (fun u => rfl),
      Finset.expect_eq_sum_div_card, sum_boole, card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  rw [B0105.gowersAvg_eq_card P T (cubeDiff_eq_toCircle_topFormMultilinear (p := p) hP),
    B0057.expect_prod_type]
  simp only [hw]
  rw [← Finset.mul_expect, hcount, mul_comm]

end

end B0161
