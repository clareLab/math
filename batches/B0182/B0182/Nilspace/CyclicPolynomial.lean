module

public import B0182.Nilspace.CyclicLift

@[expose] public section

namespace B0182

open B0058 Function Finset

variable {Γ Z : Type} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {N : Nilspace Z} {k m p r : ℕ}
  (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)
  (he : ∀ n, N.cube n = dynamicalCubes Γ n) (hk : N.IsStep k)
  (H : AddSubgroup Γ) {z : Z} (hd : DenseRange (fun γ : Γ => γ +ᵥ z)) (t : Γ)
  (ht : m • t = 0) (hm : 0 < m) (hg : ∀ x : Γ, ∃ n : ℕ, x - n • t ∈ H)

include hc hd ht hm hg in
theorem isOrbitPolynomial_extension (h1 : 1 ≤ k)
    (Q : orbitClosure H z → UnitAddCircle)
    (hQ : let _ := orbitClosureAction H z hc
          IsOrbitPolynomial H k Q)
    {P : Z → UnitAddCircle} (hl : IsLocallyConstant P) {a : UnitAddCircle}
    (hp : ∀ (i : ℕ) (y : orbitClosure H z), P (i • t +ᵥ y.val) = Q y + i • a) :
    IsOrbitPolynomial Γ k P := by
  let : AddAction H (orbitClosure H z) := orbitClosureAction H z hc
  refine IsOrbitPolynomial.of_continuousPolynomialMaps (Q := ⟨P, hl.continuous⟩) hl ?_
  intro γ x
  obtain ⟨i, y, rfl⟩ := exists_vadd_mem_orbitClosure hc H hd t ht hm hg x
  choose b hb using fun j => hg (γ j)
  let g := fun j => (⟨γ j - b j • t, hb j⟩ : H)
  dsimp only at hQ
  have he := hQ.2 y g 0
  simp only [B0057.Statements.cubeDiff, zero_add] at he
  have he' := ((B0057.isNonclassicalPoly_hom
    (AddMonoidHom.id UnitAddCircle)).mono h1) (fun j => b j • a) (i.val • a)
  simp only [B0057.Statements.cubeDiff, AddMonoidHom.id_apply] at he'
  have e (S : Finset (Fin (k + 1))) :
      P ((∑ j ∈ S, γ j) +ᵥ i.val • t +ᵥ y.val) =
        Q ((∑ j ∈ S, g j) +ᵥ y) + (i.val • a + ∑ j ∈ S, b j • a) := by
    have e1 : (∑ j ∈ S, g j).val = (∑ j ∈ S, γ j) - (∑ j ∈ S, b j) • t := by
      change H.subtype (∑ j ∈ S, g j) = _
      rw [map_sum, sum_smul, ← sum_sub_distrib]
      rfl
    have e2 : (∑ j ∈ S, γ j) +ᵥ i.val • t +ᵥ y.val =
        (i.val + ∑ j ∈ S, b j) • t +ᵥ ((∑ j ∈ S, g j) +ᵥ y).val := by
      change _ = _ +ᵥ (∑ j ∈ S, g j).val +ᵥ y.val
      rw [e1, ← add_vadd, ← add_vadd, add_smul]
      congr 1
      abel
    rw [e2, hp, add_smul, sum_smul]
  simp only [smul_add, sum_add_distrib] at he'
  simp only [ContinuousMap.coe_mk, e, smul_add, sum_add_distrib, he, he', add_zero]

end B0182
