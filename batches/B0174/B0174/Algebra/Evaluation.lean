module

public import B0174.Algebra.Localization
public import B0174.Linear.Filtration
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

variable {F : Type*} [Field F]

theorem rank_lift_le_of_mem_span {k : ℕ} {G : Set (FreeAlgebra F (Fin k))}
    {x : FreeAlgebra F (Fin k)} (hx : x ∈ TwoSidedIdeal.span G) :
    ∃ C : ℕ, ∀ (M : ℕ) (ζ : Fin k → Matrix (Fin M) (Fin M) F) (ϱ : ℕ),
      (∀ g ∈ G, (FreeAlgebra.lift F ζ g).rank ≤ ϱ) → (FreeAlgebra.lift F ζ x).rank ≤ C * ϱ := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem x h => exact ⟨1, fun M ζ ϱ hϱ => by simpa using hϱ x h⟩
  | zero => exact ⟨0, fun M ζ ϱ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C₁, h₁⟩ := hx
    obtain ⟨C₂, h₂⟩ := hy
    refine ⟨C₁ + C₂, fun M ζ ϱ hϱ => ?_⟩
    rw [map_add]
    refine (rank_add_le_add _ _).trans ?_
    have := h₁ M ζ ϱ hϱ
    have := h₂ M ζ ϱ hϱ
    rw [Nat.add_mul]
    omega
  | neg x _ hx =>
    obtain ⟨C, h⟩ := hx
    refine ⟨C, fun M ζ ϱ hϱ => ?_⟩
    rw [map_neg, show -(FreeAlgebra.lift F ζ x) = 0 - FreeAlgebra.lift F ζ x by rw [zero_sub],
      rank_sub_comm, sub_zero]
    exact h M ζ ϱ hϱ
  | left_absorb a x _ hx =>
    obtain ⟨C, h⟩ := hx
    exact ⟨C, fun M ζ ϱ hϱ => by
      rw [map_mul]
      exact (Matrix.rank_mul_le_right _ _).trans (h M ζ ϱ hϱ)⟩
  | right_absorb b x _ hx =>
    obtain ⟨C, h⟩ := hx
    exact ⟨C, fun M ζ ϱ hϱ => by
      rw [map_mul]
      exact (Matrix.rank_mul_le_left _ _).trans (h M ζ ϱ hϱ)⟩

theorem lift_shiftVariables {c M : ℕ} (ζ : Fin (c + 1) → Matrix (Fin M) (Fin M) ℂ)
    (y : FreeAlgebra ℂ (Fin c)) :
    FreeAlgebra.lift ℂ ζ (shiftVariables c y) = FreeAlgebra.lift ℂ (fun i => ζ i.succ) y := by
  have h : (FreeAlgebra.lift ℂ ζ).comp (shiftVariables c) =
      FreeAlgebra.lift ℂ (fun i => ζ i.succ) :=
    FreeAlgebra.hom_ext (funext fun i => by simp [shiftVariables])
  rw [← h, AlgHom.comp_apply]

theorem rank_lift_le_of_mem_localizationIdeal {c : ℕ} (D : FreeAlgebra ℂ (Fin c))
    {x : FreeAlgebra ℂ (Fin (c + 1))} (hx : x ∈ localizationIdeal D) :
    ∃ C : ℕ, ∀ (M : ℕ) (τ : Fin c → Matrix (Fin M) (Fin M) ℂ) (Δ' : Matrix (Fin M) (Fin M) ℂ)
      (ϱ : ℕ), (∀ a b, (τ a * τ b - τ b * τ a).rank ≤ ϱ) →
        FreeAlgebra.lift ℂ τ D * Δ' = 1 → Δ' * FreeAlgebra.lift ℂ τ D = 1 →
          (FreeAlgebra.lift ℂ (Fin.cons Δ' τ) x).rank ≤ C * ϱ := by
  obtain ⟨C₀, h₀⟩ := rank_lift_le_of_mem_span hx
  have hcomm : ∀ i : Fin c, FreeAlgebra.ι ℂ i * D - D * FreeAlgebra.ι ℂ i ∈ commutatorIdeal ℂ c :=
    fun i => ι_comm_sub_mem i D
  choose Cd hCd using fun i => rank_lift_le_of_mem (hcomm i)
  set C₁ := Finset.univ.sup Cd + 1 with hC₁
  refine ⟨C₀ * C₁, fun M τ Δ' ϱ hϱ hΔ₁ hΔ₂ => ?_⟩
  set ζ : Fin (c + 1) → Matrix (Fin M) (Fin M) ℂ := Fin.cons Δ' τ with hζ
  set Δ := FreeAlgebra.lift ℂ τ D with hΔdef
  have hCdle : ∀ i, Cd i ≤ C₁ := fun i =>
    (Finset.le_sup (f := Cd) (Finset.mem_univ i)).trans (Nat.le_succ _)
  have hτΔ : ∀ i, (Δ' * τ i - τ i * Δ').rank ≤ C₁ * ϱ := by
    intro i
    have e : Δ' * τ i - τ i * Δ' = Δ' * (τ i * Δ - Δ * τ i) * Δ' := by
      rw [Matrix.mul_sub, Matrix.sub_mul,
        show Δ' * (τ i * Δ) * Δ' = Δ' * τ i * (Δ * Δ') by simp only [Matrix.mul_assoc],
        show Δ' * (Δ * τ i) * Δ' = Δ' * Δ * τ i * Δ' by simp only [Matrix.mul_assoc],
        hΔ₁, hΔ₂, Matrix.mul_one, Matrix.one_mul]
    rw [e]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    have h := hCd i M τ ϱ hϱ
    simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply] at h
    exact h.trans (Nat.mul_le_mul_right _ (hCdle i))
  have hgen : ∀ g ∈ ({x | ∃ a b : Fin (c + 1), x = FreeAlgebra.ι ℂ a * FreeAlgebra.ι ℂ b -
      FreeAlgebra.ι ℂ b * FreeAlgebra.ι ℂ a} ∪ {shiftVariables c D * FreeAlgebra.ι ℂ 0 - 1} :
        Set (FreeAlgebra ℂ (Fin (c + 1)))), (FreeAlgebra.lift ℂ ζ g).rank ≤ C₁ * ϱ := by
    rintro g (⟨a, b, rfl⟩ | hg)
    · simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply]
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => simp
        | succ b' => simpa [hζ] using hτΔ b'
      | succ a' =>
        induction b using Fin.cases with
        | zero =>
          simp only [hζ, Fin.cons_zero, Fin.cons_succ]
          rw [rank_sub_comm]
          exact hτΔ a'
        | succ b' =>
          simp only [hζ, Fin.cons_succ]
          exact (hϱ a' b').trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [map_sub, map_mul, lift_shiftVariables, FreeAlgebra.lift_ι_apply, map_one]
      simp only [hζ, Fin.cons_zero, Fin.cons_succ]
      rw [← hΔdef, hΔ₁, sub_self, Matrix.rank_zero]
      exact Nat.zero_le _
  refine (h₀ M ζ (C₁ * ϱ) hgen).trans ?_
  rw [Nat.mul_assoc]

def blockMatrix (b N : ℕ) :
    Matrix (Fin b) (Fin b) (Matrix (Fin N) (Fin N) ℂ) ≃ₐ[ℂ] Matrix (Fin (b * N)) (Fin (b * N)) ℂ :=
  (Matrix.compAlgEquiv (Fin b) (Fin N) ℂ ℂ).trans (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv)

theorem blockMatrix_apply {b N : ℕ} (Z : Matrix (Fin b) (Fin b) (Matrix (Fin N) (Fin N) ℂ))
    (x y : Fin (b * N)) :
    blockMatrix b N Z x y =
      Z (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1
        (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 :=
  rfl

theorem rank_finset_sum_le {M : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin M) (Fin M) ℂ) : (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le_add _ _).trans (Nat.add_le_add_left ih _)

theorem rank_blockMatrix_single_le {b N : ℕ} (k l : Fin b) (Y : Matrix (Fin N) (Fin N) ℂ) :
    (blockMatrix b N (Matrix.of fun i j => if i = k ∧ j = l then Y else 0)).rank ≤ Y.rank := by
  classical
  set P : Matrix (Fin (b * N)) (Fin N) ℂ :=
    Matrix.of fun x a => if finProdFinEquiv.symm x = (k, a) then 1 else 0 with hP
  set Q : Matrix (Fin N) (Fin (b * N)) ℂ :=
    Matrix.of fun a y => if finProdFinEquiv.symm y = (l, a) then 1 else 0 with hQ
  have e : blockMatrix b N (Matrix.of fun i j => if i = k ∧ j = l then Y else 0) = P * Y * Q := by
    ext x y
    rw [blockMatrix_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, hP, hQ, Matrix.of_apply]
    obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq]
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [hi, hj, Finset.sum_ite_eq]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_blockMatrix_le {b N : ℕ} (Z : Matrix (Fin b) (Fin b) (Matrix (Fin N) (Fin N) ℂ)) :
    (blockMatrix b N Z).rank ≤ ∑ k, ∑ l, (Z k l).rank := by
  classical
  have e : Z = ∑ k, ∑ l, Matrix.of fun i j => if i = k ∧ j = l then Z k l else 0 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp),
      Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
    simp
  conv_lhs => rw [e]
  rw [map_sum]
  refine (rank_finset_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_sum]
  exact (rank_finset_sum_le _ _).trans
    (Finset.sum_le_sum fun l _ => rank_blockMatrix_single_le k l (Z k l))

def blockCoord (b N : ℕ) : (Fin (b * N) → ℂ) ≃ₗ[ℂ] (Fin b → Fin N → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ finProdFinEquiv).trans (LinearEquiv.curry ℂ ℂ (Fin b) (Fin N))

theorem blockCoord_apply {b N : ℕ} (v : Fin (b * N) → ℂ) (k : Fin b) (a : Fin N) :
    blockCoord b N v k a = v (finProdFinEquiv (k, a)) :=
  rfl

theorem blockCoord_symm_apply {b N : ℕ} (w : Fin b → Fin N → ℂ) (k : Fin b) (a : Fin N) :
    (blockCoord b N).symm w (finProdFinEquiv (k, a)) = w k a := by
  have h := congrFun (congrFun (LinearEquiv.apply_symm_apply (blockCoord b N) w) k) a
  rw [blockCoord_apply] at h
  exact h

theorem toLin'_blockMatrix_diagonal {b N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    toLin' (blockMatrix b N (Matrix.diagonal fun _ => Y)) =
      (blockCoord b N).symm.toLinearMap ∘ₗ piMap b (toLin' Y) ∘ₗ (blockCoord b N).toLinearMap := by
  classical
  refine LinearMap.ext fun v => funext fun x => ?_
  obtain ⟨⟨k, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, blockCoord_symm_apply, piMap_apply,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, blockMatrix_apply, Equiv.symm_apply_apply,
    blockCoord_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
  simp

end

end B0174
