module

public import B0191.Hyperlinear.CornerDistance

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {G : Type} {S : Finset G} {d m : ℕ} {p : ComplexMatrix d}
  {V : Matrix (Fin d) (Fin m) ℂ} {k : ℝ} {U : G → UnitaryMatrix d}

def HasScalarGap (S : Finset G) (v : G → Bool → UnitaryMatrix m) (k : ℝ) : Prop :=
  ∀ X : ComplexMatrix m, k * ‖matrixVector (X - (X.trace / m) • (1 : ComplexMatrix m))‖ ^ 2 ≤
    Spectral.commutatorEnergy (fun j : S × Bool => (v j.1 j.2).val) X

theorem exists_unitary_compression (hv : Vᴴ * V = 1) (u : UnitaryMatrix d) :
    ∃ v : Bool → UnitaryMatrix m,
      (1 / 2 : ℂ) • ((v true).val + (v false).val) = Vᴴ * u.val * V := by
  have ha := ((Spectral.isContraction_conjTranspose_of_conjTranspose_mul_self_eq_one hv).mul
    (Spectral.isContraction_of_mem_unitaryGroup u.property)).mul
      (Spectral.isContraction_of_conjTranspose_mul_self_eq_one hv)
  obtain ⟨x, y, hx, hy, he⟩ := Spectral.exists_unitary_mean_eq ha
  exact ⟨fun b => cond b ⟨x, hx⟩ ⟨y, hy⟩, he⟩

theorem HasCornerExpansion.exists_unitaries (h : HasCornerExpansion S U p k)
    (hk : 0 < k) (hv : Vᴴ * V = 1) (hp : V * Vᴴ = p) :
    ∃ v : G → Bool → UnitaryMatrix m, HasScalarGap S v (k ^ 2) ∧
      ∀ g, (1 / 2 : ℂ) • ((v g true).val + (v g false).val) = Vᴴ * (U g).val * V := by
  classical
  obtain ⟨u, hu, hmean, hgap⟩ := Spectral.exists_unitary_tuple_scalarGap hv
    (w := fun g : S => (U g).val) (fun g => (U g).property) hk.le
    (by
      rw [hp, Fintype.card_fin]
      exact h)
  choose w hw using fun g => exists_unitary_compression hv (U g)
  let v (g : G) (b : Bool) : UnitaryMatrix m :=
    if hg : g ∈ S then ⟨u (⟨g, hg⟩, b), hu _⟩ else w g b
  refine ⟨v, ?_, ?_⟩
  · intro X
    have he : (fun j : S × Bool => (v j.1 j.2).val) = u := by
      funext j
      simp [v, j.1.property]
    rw [he, matrixVector_sq_eq]
    simpa only [Fintype.card_fin] using hgap X
  · intro g
    by_cases hg : g ∈ S
    · simpa only [v, dite_eq_left hg] using hmean ⟨g, hg⟩
    simpa only [v, dite_eq_right hg] using hw g

theorem unitary_compression_one (hv : Vᴴ * V = 1) (hp : V * Vᴴ = p)
    (hh : star p = p) (hi : p * p = p) (hd : 0 < d) {v : Bool → UnitaryMatrix m}
    (he : (1 / 2 : ℂ) • ((v true).val + (v false).val) = Vᴴ * (1 : ComplexMatrix d) * V)
    (b : Bool) :
    v b = 1 := by
  have h := cornerMatrix_distance hv hp hh hi (U := 1) (v := v) he b
  change ‖matrixVector (1 * p - cornerMatrix V (v b).val)‖ ^ 2 ≤
    4 * ‖matrixVector (1 * p - p * 1)‖ ^ 2 at h
  have hz : ‖matrixVector (0 : ComplexMatrix d)‖ ^ 2 = 0 := by simp [matrixVector_norm_sq]
  rw [one_mul, mul_one, sub_self, hz, mul_zero] at h
  have ht : p - cornerMatrix V (v b).val = 0 := by
    by_contra hn
    have hm := matrixVector_ne_zero hd hn
    exact (sq_pos_of_pos (norm_pos_iff.mpr hm)).not_ge h
  have hx : cornerMatrix V (v b).val = cornerMatrix V 1 :=
    (sub_eq_zero.mp ht).symm.trans (cornerMatrix_one hp).symm
  have hy := congrArg (fun x => Vᴴ * x * V) hx
  simp only [cornerMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul,
    Matrix.mul_one] at hy
  exact Subtype.ext hy

end

end B0191
