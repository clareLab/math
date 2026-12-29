module

public import B0188.ProP.CosetRow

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

variable (M : Submodule k V) (hm : ∀ g, ∀ x ∈ M, ρ g x ∈ M)

include hm in
theorem rowAction_mem (T : Mat B a b) (x : Fin a → Q → V)
    (hx : ∀ i q, x i q ∈ M) (j : Fin b) (q : Q) : rowAction π ρ T x j q ∈ M := by
  rw [rowAction_apply]
  exact M.sum_mem fun _ _ => M.sum_mem fun _ _ => M.smul_mem _ (hm _ _ (hx _ _))

include hs he hk hm in
omit [Fintype C] [Fintype D] in
theorem cosetRow_mem (x : Fin a → Q → V) :
    (∀ i q, cosetRow π ρ f r x i q ∈ M) ↔ ∀ i q, x i q ∈ M := by
  constructor
  · intro hx i q
    obtain ⟨⟨j, h⟩, rfl⟩ := (cosetMap_range f r he π hk hs).surjective q
    have hh := hm (r j) _ (hx (finProdFinEquiv (i, j)) h)
    rw [cosetRow_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self] at hh
    exact hh
  · exact fun hx _ _ => hm _ _ (hx _ _)

include hs he hk hm in
theorem exists_rowAction_lift (T : Mat B a b)
    (J : Mat (MonoidAlgebra k D) (b * m) (a * m))
    (hj : cosetMatrix f r T * J * cosetMatrix f r T = cosetMatrix f r T)
    (y : Fin b → Q → V) (hy : y ∈ LinearMap.range (rowAction π ρ T))
    (h : ∀ i q, y i q ∈ M) :
    ∃ x, rowAction π ρ T x = y ∧ ∀ i q, x i q ∈ M := by
  let ψ := (π.comp f).rangeRestrict
  let σ := ρ.comp f
  let z := rowAction ψ σ J (cosetRow π ρ f r y)
  obtain ⟨x, hx⟩ := (cosetRow_bijective π ρ f r he hs hk a).surjective z
  refine ⟨x, ?_, ?_⟩
  · apply (cosetRow_bijective π ρ f r he hs hk b).injective
    rw [cosetRow_action π ρ f r he, hx]
    unfold z ψ σ
    obtain ⟨w, hw⟩ := hy
    rw [← hw, cosetRow_action π ρ f r he, ← rowAction_mul, ← rowAction_mul,
      ← Matrix.mul_assoc, hj]
  · apply (cosetRow_mem π ρ f r he hs hk M hm x).mp
    rw [hx]
    exact rowAction_mem ψ σ M (fun g => hm (f g)) J _
      ((cosetRow_mem π ρ f r he hs hk M hm y).mpr h)

end B0188
