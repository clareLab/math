module

public import B0153.GenericPoint
public import B0078.Twist.Choice

@[expose] public section

open Module B0078 KMod

namespace B0153

noncomputable section

def diagonalUpdate (P : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j then x i else P i j

lemma diagonalUpdate_apply_of_ne (P : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) {i j : Fin 3}
    (h : i ≠ j) : diagonalUpdate P x i j = P i j := by
  simp [diagonalUpdate, h]

lemma diagonalUpdate_apply_self (P : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
    diagonalUpdate P x i i = x i := by
  simp [diagonalUpdate]

lemma diagonalUpdate_add_smul_single (P : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) (i : Fin 3)
    (t : ℂ) : diagonalUpdate P (x + t • Pi.single i 1) =
      diagonalUpdate P x + t • Matrix.single i i 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hi : i = a
    · subst hi
      simp [diagonalUpdate]
    · simp [diagonalUpdate, Pi.single_apply, hi, Ne.symm hi]
  · have h : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
    simp [diagonalUpdate, hab, h]

theorem exists_parameter_in {ι : Type} (T : ι → KMod) (X Y : Type) [AddCommGroup X]
    [Module ℂ X] [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : ∀ i j, i ≠ j → P i j ≠ 0) (U : Fin 3 → Set ℂ)
    (hU : ∀ i, (U i).Infinite ∧ Cardinal.mk ι < Cardinal.mk (U i)) :
    ∃ Q, (∀ i j, i ≠ j → Q i j = P i j) ∧ (∀ i, Q i i ∈ U i) ∧ Q ∈ offDiag ∧
      ∀ l, DiagonalStable (T l) X Q ∧ DiagonalStable (T l) Y Q := by
  let φ : ∀ l, Matrix (Fin 3) (Fin 3) ℂ → _ := fun l Q =>
    ((Lmap (T l) X Q).prodMap (Rmap (T l) X Q)).prodMap
      ((Lmap (T l) Y Q).prodMap (Rmap (T l) Y Q))
  let DD : ∀ l, Matrix (Fin 3) (Fin 3) ℂ → _ := fun l S =>
    ((DL (T l) X S).prodMap (DR (T l) X S)).prodMap ((DL (T l) Y S).prodMap (DR (T l) Y S))
  have key : ∀ l Q S (ε : ℂ), φ l (Q + ε • S) = φ l Q - ε • DD l S := by
    intro l Q S ε
    simp only [φ, DD, Lmap_add_smul, Rmap_add_smul, prodMap_sub_smul]
  obtain ⟨x₀, hx₀U, hx₀⟩ := exists_generic_point 3 U hU (fun l x => φ l (diagonalUpdate P x))
    (fun l i => DD l (Matrix.single i i 1))
    (fun l x i t => by rw [diagonalUpdate_add_smul_single, key])
  set Q := diagonalUpdate P x₀ with hQdef
  have hQP : ∀ i j, i ≠ j → Q i j = P i j := fun i j h => diagonalUpdate_apply_of_ne P x₀ h
  have hD : ∀ l i u, φ l Q u = 0 →
      DD l (Matrix.single i i 1) u ∈ LinearMap.range (φ l Q) := by
    intro l i u hu
    by_contra hnot
    have hfin := Perturbation.finite_rank_not_up (φ l Q) (DD l (Matrix.single i i 1)) hu hnot
    have huniv : {ε : ℂ | finrank ℂ (LinearMap.range (φ l Q - ε • DD l (Matrix.single i i 1)))
        ≤ finrank ℂ (LinearMap.range (φ l Q))} = Set.univ :=
      Set.eq_univ_of_forall fun δ => by
        change finrank ℂ (LinearMap.range (φ l Q - δ • DD l (Matrix.single i i 1))) ≤ _
        rw [← key, hQdef, ← diagonalUpdate_add_smul_single]
        exact hx₀ l _
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  refine ⟨Q, hQP, fun i => ?_, fun i j hij => ?_, fun l => ⟨⟨fun i g hg => ?_, fun i g hg => ?_⟩,
    ⟨fun i g hg => ?_, fun i g hg => ?_⟩⟩⟩
  · rw [hQdef, diagonalUpdate_apply_self]
    exact hx₀U i
  · rw [hQP i j hij]
    exact hP i j hij
  · obtain ⟨w, hw⟩ := hD l i ((g, 0), (0, 0)) (by
      simp only [φ, LinearMap.prodMap_apply, map_zero, LinearMap.mem_ker.mp hg]; rfl)
    exact ⟨w.1.1, congrArg (fun p => p.1.1) hw⟩
  · obtain ⟨w, hw⟩ := hD l i ((0, g), (0, 0)) (by
      simp only [φ, LinearMap.prodMap_apply, map_zero, LinearMap.mem_ker.mp hg]; rfl)
    exact ⟨w.1.2, congrArg (fun p => p.1.2) hw⟩
  · obtain ⟨w, hw⟩ := hD l i ((0, 0), (g, 0)) (by
      simp only [φ, LinearMap.prodMap_apply, map_zero, LinearMap.mem_ker.mp hg]; rfl)
    exact ⟨w.2.1, congrArg (fun p => p.2.1) hw⟩
  · obtain ⟨w, hw⟩ := hD l i ((0, 0), (0, g)) (by
      simp only [φ, LinearMap.prodMap_apply, map_zero, LinearMap.mem_ker.mp hg]; rfl)
    exact ⟨w.2.2, congrArg (fun p => p.2.2) hw⟩

end

end B0153
