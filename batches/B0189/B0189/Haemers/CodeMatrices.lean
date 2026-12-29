module

public import B0189.Haemers.Monotone

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H : Graph} {m d t r : ℕ}

theorem exists_product_resolution
    {P : Fin (edgeless m).n → Fin (strongProduct G H).n → Matrix (Fin d) (Fin d) ℂ}
    (hP : IsResolution (edgeless m) (strongProduct G H) P) :
    ∃ Q : Fin m → Fin G.n → Fin H.n → Matrix (Fin d) (Fin d) ℂ,
      (∀ a, ∑ v, ∑ y, Q a v y = 1) ∧
      ∀ a b v w y z, G.rel v w → H.rel y z →
        Q a v y * Q b w z =
          if a = b ∧ v = w ∧ y = z then Q a v y else 0 := by
  let e : Fin G.n × Fin H.n ≃ Fin (strongProduct G H).n := Fintype.equivFin _
  refine ⟨fun a v y => P a (e (v, y)), fun a => ?_, fun a b v w y z hvw hyz => ?_⟩
  · rw [← Fintype.sum_prod_type' (f := fun v y => P a (e (v, y)))]
    exact (e.sum_comp (P a)).trans (hP.1 _)
  · dsimp only
    by_cases hab : a = b
    · subst b
      refine (hP.2.1 a (e (v, y)) (e (w, z))).trans ?_
      simp
    · have he : (strongProduct G H).rel (e (v, y)) (e (w, z)) := by
        change G.rel (e.symm (e (v, y))).1 (e.symm (e (w, z))).1 ∧
          H.rel (e.symm (e (v, y))).2 (e.symm (e (w, z))).2
        simpa using And.intro hvw hyz
      rw [hP.2.2 _ _ _ _ hab he, ite_eq_right (fun h => hab h.1)]

open scoped Matrix.Norms.L2Operator in
theorem exists_code_matrices
    {P : Fin (edgeless m).n → Fin (strongProduct G H).n → Matrix (Fin d) (Fin d) ℂ}
    (hP : IsResolution (edgeless m) (strongProduct G H) P)
    (X : Fin H.n → Matrix (Fin t) (Fin r) ℂ) (Y : Fin H.n → Matrix (Fin r) (Fin t) ℂ)
    (h : ∀ v, X v * Y v = 1) (ho : ∀ v w, ¬ H.rel v w → X v * Y w = 0) :
    ∃ U V : Fin G.n → (Fin m × Fin t × Fin d) → (Fin r × Fin d) → ℂ,
      (∀ i j, ∑ v, U v i ⬝ᵥ V v j = if i = j then 1 else 0) ∧
      ∀ v w, v ≠ w → G.rel v w → ∀ i j, U v i ⬝ᵥ V w j = 0 := by
  obtain ⟨Q, hs, hp⟩ := exists_product_resolution hP
  let A := fun v a => matrixSum (H := H) X (Q a v)
  let B := fun w b => matrixSum (H := H) Y (Q b w)
  have he (v w) (hvw : G.rel v w) (a b) (i j) :
      (A v a * B w b) i j =
        if a = b ∧ v = w ∧ i = j then ∑ y, Q a v y else 0 := by
    unfold A B
    rw [matrixSum_mul]
    have ht (y) : ∑ z, (X y * Y z) i j • (Q a v y * Q b w z) =
        if a = b ∧ v = w ∧ i = j then Q a v y else 0 := by
      rw [Finset.sum_eq_single y]
      · rw [hp a b v w y y hvw (H.refl y), h, Matrix.one_apply]
        by_cases hab : a = b <;> by_cases heq : v = w <;> by_cases hij : i = j <;>
          simp [hab, heq, hij]
      · intro z _ hzy
        by_cases hyz : H.rel y z
        · rw [hp _ _ _ _ _ _ hvw hyz, ite_eq_right (fun he => hzy he.2.2.symm), smul_zero]
        · rw [ho y z hyz, Matrix.zero_apply, zero_smul]
      · simp
    simp only [ht]
    split <;> simp
  let U := fun v (i : Fin m × Fin t × Fin d) (k : Fin r × Fin d) =>
    A v i.1 i.2.1 k.1 i.2.2 k.2
  let V := fun w (j : Fin m × Fin t × Fin d) (k : Fin r × Fin d) =>
    B w j.1 k.1 j.2.1 k.2 j.2.2
  have huv (v w a b i j x y) :
      U v (a, i, x) ⬝ᵥ V w (b, j, y) = (A v a * B w b) i j x y := by
    simp only [U, V, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.sum_apply]
  refine ⟨U, V, ?_, ?_⟩
  · rintro ⟨a, i, x⟩ ⟨b, j, y⟩
    simp only [huv, he _ _ (G.refl _), Prod.mk.injEq]
    by_cases hab : a = b <;> by_cases hij : i = j <;>
      simp [hab, hij, ← Matrix.sum_apply, hs, Matrix.one_apply]
  · rintro v w hvw hr ⟨a, i, x⟩ ⟨b, j, y⟩
    rw [huv, he _ _ hr, ite_eq_right (fun hh => hvw hh.2.1)]
    rfl

end B0189

end
