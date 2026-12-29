module

public import B0188.ProP.RowAction
public import B0188.ProP.QuotientCosets

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z t

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {Q : Type w} [Group Q] (π : C →* Q) {V : Type z} [AddCommGroup V] [Module k V]
  (ρ : C →* Module.End k V) {a b c : ℕ}

local notation "B" => MonoidAlgebra k C

variable {D : Type*} [Group D] [Fintype D] {m : ℕ} (f : D →* C) (r : Fin m → C)
  (he : Function.Bijective (cosetMap f r)) (hs : Function.Surjective π) (hk : π.ker ≤ f.range)

local notation "L" => MonoidHom.range (MonoidHom.comp π f)

def cosetRow (x : Fin a → Q → V) (l : Fin (a * m)) (h : L) : V :=
  let v := finProdFinEquiv.symm l
  ρ (r v.2)⁻¹ (x v.1 (π (r v.2) * h.val))

omit [Fintype C] [Fintype D] in
theorem cosetRow_apply (x : Fin a → Q → V) (i : Fin a) (j : Fin m) (h : L) :
    cosetRow π ρ f r x (finProdFinEquiv (i, j)) h = ρ (r j)⁻¹ (x i (π (r j) * h.val)) := by
  simp [cosetRow]

include hs he hk in
omit [Fintype C] [Fintype D] in
theorem cosetRow_bijective (a : ℕ) :
    Function.Bijective (cosetRow π ρ f r (a := a)) := by
  let e := Equiv.ofBijective _ (cosetMap_range f r he π hk hs)
  let g (y : Fin (a * m) → L → V) (i : Fin a) (q : Q) :=
    let v := e.symm q
    ρ (r v.1) (y (finProdFinEquiv (i, v.1)) v.2)
  have heq (j : Fin m) (h : L) : e.symm (π (r j) * h.val) = (j, h) :=
    e.symm_apply_apply (j, h)
  have h₁ : Function.LeftInverse g (cosetRow π ρ f r (a := a)) := by
    intro x
    funext i q
    obtain ⟨⟨j, h⟩, rfl⟩ := e.surjective q
    change ρ (r (e.symm (e (j, h))).1) (cosetRow π ρ f r x
      (finProdFinEquiv (i, (e.symm (e (j, h))).1)) (e.symm (e (j, h))).2) = _
    rw [e.symm_apply_apply, cosetRow_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
      map_one, one_apply_eq_self]
    rfl
  refine ⟨h₁.injective, fun y => ⟨g y, ?_⟩⟩
  funext l h
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [cosetRow_apply]
  simp only [g, heq]
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

include he in
theorem cosetRow_action (T : Mat B a b) (x : Fin a → Q → V) :
    cosetRow π ρ f r (rowAction π ρ T x) =
      rowAction (π.comp f).rangeRestrict (ρ.comp f) (cosetMatrix f r T) (cosetRow π ρ f r x) := by
  funext l h
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [cosetRow_apply, rowAction_apply, rowAction_apply, map_sum,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, ← Fintype.sum_prod_type']
  let e := (Equiv.ofBijective _ he).trans (Equiv.mulRight (r v)⁻¹)
  symm
  refine Fintype.sum_equiv e _ _ fun ⟨u, d⟩ => ?_
  rw [cosetMatrix_apply, coeff_cosetEntry, cosetRow_apply, map_smul]
  change (T i j).coeff (r u * f d * (r v)⁻¹) • ρ (f d⁻¹)
    (ρ (r u)⁻¹ (x i (π (r u) * (π (f d) * h.val)))) =
    (T i j).coeff (r u * f d * (r v)⁻¹) • ρ (r v)⁻¹ (ρ (r u * f d * (r v)⁻¹)⁻¹
      (x i (π (r u * f d * (r v)⁻¹) * (π (r v) * h.val))))
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, map_inv f]
  simp only [mul_inv_rev, inv_inv, map_mul π, map_inv π, mul_assoc, inv_mul_cancel_left]

end B0188
