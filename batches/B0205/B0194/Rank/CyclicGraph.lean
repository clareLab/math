module

public import B0194.Rank.CyclicComparison

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E D : Type*} [Group G] [DivisionRing E] [DivisionRing D]
  (φ : MonoidAlgebra E G →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  {C : Type} [Group C] [Fintype C] (b : Multiplicative ℤ →* C)

def cyclicGraph : Subring (D × Matrix C C D) :=
  divisionClosure ((subgroupRepresentation φ).prod (cyclicRepresentation φ χ b)).range

theorem mem_cyclicGraph (g : H) (a : E) :
    (φ (single g.val a), cyclicRepresentation φ χ b (single g a)) ∈ cyclicGraph φ χ b := by
  rw [← subgroupRepresentation_single φ g a]
  exact le_divisionClosure _ ⟨single g a, rfl⟩

theorem scalar_mem_cyclicGraph {x : D} (hx : x ∈ kernelDivisionRing φ χ) :
    (x, Matrix.scalar C x) ∈ cyclicGraph φ χ b := by
  let T := cyclicGraph φ χ b
  let f := (RingHom.id D).prod (Matrix.scalar C)
  let K : Subfield D :=
    { (T.comap f) with
      inv_mem' := by
        intro a ha
        by_cases h : a = 0
        · rw [h, inv_zero]
          exact (T.comap f).zero_mem
        change f a ∈ T at ha
        change f a⁻¹ ∈ T
        exact inv_mem_divisionClosure _ ha
          (by rw [← map_mul, mul_inv_cancel₀ h, map_one])
          (by rw [← map_mul, inv_mul_cancel₀ h, map_one]) }
  suffices kernelDivisionRing φ χ ≤ K from this hx
  refine Subfield.closure_le.mpr ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← sum_coeff_single p, map_finsuppSum]
  refine K.sum_mem fun g hg => ?_
  obtain ⟨u, hu, rfl⟩ := hp g hg
  have he : cyclicRepresentation φ χ b (single u (p.coeff u.val)) =
      Matrix.scalar C (φ (single u.val (p.coeff u.val))) := by
    refine Matrix.ext fun i j => ?_
    change _ = Matrix.diagonal (fun _ => φ (single u.val (p.coeff u.val))) i j
    rw [cyclicRepresentation_single, hu, map_one, one_mul, Matrix.diagonal_apply,
      eq_comm (a := j)]
  have hm := mem_cyclicGraph φ χ b u (p.coeff u.val)
  rw [he] at hm
  exact hm

theorem matrixRank_faithful (A : Matrix C C D) (ha : (matrixRank D C).scalarRank A = 0) :
    A = 0 := by
  let M := Matrix.of fun (_ _ : Fin 1) => A
  let e : Fin 1 × C ≃ C :=
    ⟨Prod.snd, fun j => (0, j), fun p => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
  have he : representationMatrix (RingHom.id (Matrix C C D)) M = A.submatrix e e := rfl
  change (rowRank (representationMatrix (RingHom.id (Matrix C C D)) M) : ℝ) /
    Fintype.card C = 0 at ha
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [he, rowRank_submatrix_equiv, div_eq_zero_iff, or_iff_left hc, Nat.cast_eq_zero] at ha
  have hz : Submodule.span D (Set.range A) = ⊥ := Submodule.finrank_eq_zero.mp ha
  refine Matrix.ext fun i j => ?_
  have hi : A i ∈ Submodule.span D (Set.range A) := Submodule.subset_span ⟨i, rfl⟩
  rw [hz, Submodule.mem_bot] at hi
  exact congrFun hi j

theorem CyclicInvariant.eq_zero_of_mem_cyclicGraph {r : SylvesterRank (MonoidAlgebra E G)}
    (hr : ∀ i j (X : Mat (MonoidAlgebra E G) i j), r.rank X = rowRank (X.map φ))
    (h : CyclicInvariant r χ) {Y : Matrix C C D} (hy : (0, Y) ∈ cyclicGraph φ χ b) :
    Y = 0 := by
  have he := scalarRank_of_mem_graph (subgroupRepresentation φ)
    (cyclicRepresentation φ χ b) (matrixRank D C) (h.matrixRank_eq φ χ hr b) hy
  rw [SylvesterRank.scalarRank_zero] at he
  exact matrixRank_faithful Y he

end B0194
