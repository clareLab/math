module

public import B0187.Rank.Sylvester

@[expose] public section

namespace B0187

noncomputable section

open Matrix Statements

universe u v

variable {A : Type u} [Ring A] {D : Type v} [Ring D] {q : ℕ}

structure IsMatrixUnitSystem (e : Fin q → Fin q → D) (φ : A →+* D) : Prop where
  mul_eq : ∀ α β γ δ, e α β * e γ δ = if β = γ then e α δ else 0
  sum_diag : ∑ α, e α α = 1
  comm : ∀ c α β, φ c * e α β = e α β * φ c

namespace IsMatrixUnitSystem

variable {e : Fin q → Fin q → D} {φ : A →+* D} (h : IsMatrixUnitSystem e φ)
include h

theorem mul_assoc_eq (α β γ δ : Fin q) (x : D) :
    e α β * (e γ δ * x) = if β = γ then e α δ * x else 0 := by
  rw [← mul_assoc, h.mul_eq]
  split_ifs <;> simp

theorem comm_assoc (c : A) (α β : Fin q) (x : D) :
    φ c * (e α β * x) = e α β * (φ c * x) := by
  rw [← mul_assoc, h.comm, mul_assoc]

end IsMatrixUnitSystem

def unitMap (e : Fin q → Fin q → D) (φ : A →+* D) (Z : Matrix (Fin q) (Fin q) A) : D :=
  ∑ α, ∑ β, e α β * φ (Z α β)

namespace IsMatrixUnitSystem

variable {e : Fin q → Fin q → D} {φ : A →+* D} (h : IsMatrixUnitSystem e φ)
include h

theorem unitMap_mul (Z W : Matrix (Fin q) (Fin q) A) :
    unitMap e φ (Z * W) = unitMap e φ Z * unitMap e φ W := by
  classical
  have key : ∀ α β γ δ, e α β * φ (Z α β) * (e γ δ * φ (W γ δ)) =
      if β = γ then e α δ * φ (Z α β * W γ δ) else 0 := by
    intro α β γ δ
    rw [mul_assoc, h.comm_assoc, ← mul_assoc, h.mul_eq]
    split_ifs <;> simp [map_mul]
  symm
  calc unitMap e φ Z * unitMap e φ W =
      ∑ α, ∑ β, ∑ γ, ∑ δ, e α β * φ (Z α β) * (e γ δ * φ (W γ δ)) := by
        simp only [unitMap]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [Finset.sum_mul_sum]
        exact Finset.sum_comm
    _ = ∑ α, ∑ β, ∑ γ, ∑ δ, if β = γ then e α δ * φ (Z α β * W γ δ) else 0 := by
        simp only [key]
    _ = ∑ α, ∑ β, ∑ δ, e α δ * φ (Z α β * W β δ) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_eq_single β (fun γ _ hγ => by simp [Ne.symm hγ]) (by simp)]
        simp
    _ = ∑ α, ∑ δ, ∑ β, e α δ * φ (Z α β * W β δ) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = unitMap e φ (Z * W) := by
        simp only [unitMap, Matrix.mul_apply, map_sum, Finset.mul_sum]

theorem unitMap_one : unitMap e φ (1 : Matrix (Fin q) (Fin q) A) = 1 := by
  classical
  simp only [unitMap, Matrix.one_apply]
  rw [← h.sum_diag]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    simp [Ne.symm hβ]
  · simp

omit h in
theorem unitMap_add (Z W : Matrix (Fin q) (Fin q) A) :
    unitMap e φ (Z + W) = unitMap e φ Z + unitMap e φ W := by
  simp only [unitMap, Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib]

def unitRingHom : Matrix (Fin q) (Fin q) A →+* D where
  toFun := unitMap e φ
  map_one' := h.unitMap_one
  map_mul' := h.unitMap_mul
  map_zero' := by simp [unitMap]
  map_add' := unitMap_add

theorem unitRingHom_apply (Z : Matrix (Fin q) (Fin q) A) : h.unitRingHom Z = unitMap e φ Z := rfl


theorem unit_conj (α γ β : Fin q) (c : A) :
    e α γ * (e γ γ * φ c) * e γ β = e α β * φ c := by
  rw [mul_assoc, mul_assoc, h.comm, ← mul_assoc (e γ γ), h.mul_eq, ite_eq_left rfl,
    ← mul_assoc, h.mul_eq, ite_eq_left rfl]

theorem unit_mul_entry_mul_unit (α γ δ β : Fin q) (c : A) (α₀ : Fin q) :
    e α₀ α * (e γ δ * φ c) * e β α₀ = if α = γ ∧ δ = β then e α₀ α₀ * φ c else 0 := by
  rw [mul_assoc, mul_assoc, h.comm, ← mul_assoc (e γ δ), ← mul_assoc, h.mul_eq]
  by_cases h₁ : δ = β
  · subst h₁
    rw [ite_eq_left rfl, h.mul_eq]
    by_cases h₂ : α = γ
    · simp [h₂]
    · simp [h₂]
  · rw [ite_eq_right h₁, mul_zero, zero_mul, ite_eq_right fun h' => h₁ h'.2]

end IsMatrixUnitSystem

section Products

variable {ι κ : Type*} [DecidableEq ι]

def blockDiagonalRow (u : Fin q → D) : Matrix ι (ι × Fin q) D :=
  Matrix.of fun s p => if s = p.1 then u p.2 else 0

def blockDiagonalColumn (u : Fin q → D) : Matrix (ι × Fin q) ι D :=
  Matrix.of fun p t => if p.1 = t then u p.2 else 0

theorem blockDiagonalRow_mul_apply [Fintype ι] (u : Fin q → D)
    (M : Matrix (ι × Fin q) κ D) (s : ι)
    (x : κ) : ((blockDiagonalRow u : Matrix ι (ι × Fin q) D) * M) s x =
     ∑ α, u α * M (s, α) x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single s (fun y _ hy => by simp [blockDiagonalRow, Ne.symm hy]) (by simp)]
  simp [blockDiagonalRow]

theorem mul_blockDiagonalColumn_apply [Fintype ι] (u : Fin q → D)
    (M : Matrix κ (ι × Fin q) D) (x : κ)
    (t : ι) : (M * (blockDiagonalColumn u : Matrix (ι × Fin q) ι D)) x t =
     ∑ β, M x (t, β) * u β := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single t (fun y _ hy => by simp [blockDiagonalColumn, hy]) (by simp)]
  simp [blockDiagonalColumn]

theorem blockDiagonalColumn_mul_apply [Fintype ι] (u : Fin q → D)
    (M : Matrix ι κ D) (s : ι) (α : Fin q)
    (x : κ) : ((blockDiagonalColumn u : Matrix (ι × Fin q) ι D) * M) (s, α) x =
     u α * M s x := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single s (fun y _ hy => by simp [blockDiagonalColumn, Ne.symm hy]) (by simp)]
  simp [blockDiagonalColumn]

theorem mul_blockDiagonalRow_apply [Fintype ι] (u : Fin q → D)
    (M : Matrix κ ι D) (x : κ) (t : ι)
    (β : Fin q) : (M * (blockDiagonalRow u : Matrix ι (ι × Fin q) D)) x (t, β) =
     M x t * u β := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single t (fun y _ hy => by simp [blockDiagonalRow, hy]) (by simp)]
  simp [blockDiagonalRow]

end Products

namespace IsMatrixUnitSystem

variable {e : Fin q → Fin q → D} {φ : A →+* D} (h : IsMatrixUnitSystem e φ)
include h

theorem rank_map_unitMap {r : RankFunction D} (hr : IsSylvesterRank r) (α₀ : Fin q) {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) (Matrix (Fin q) (Fin q) A)) :
    r a b (X.map (unitMap e φ)) * q = r (a * q) (b * q) ((blockExpand X).map φ) := by
  classical
  let Yh : Matrix (Fin a × Fin q) (Fin b × Fin q) D :=
    Matrix.of fun p p' => φ (X p.1 p'.1 p.2 p'.2)
  let Yd : Fin q → Matrix (Fin a × Fin q) (Fin b × Fin q) D :=
    fun δ => Matrix.of fun p p' => e δ δ * φ (X p.1 p'.1 p.2 p'.2)
  have h₁ : r (a * q) (b * q) ((blockExpand X).map φ) = rankOn r Yh := by
    rw [hr.rankOn_eq Yh finProdFinEquiv.symm finProdFinEquiv.symm]
    rfl
  have h₂ : r a b (X.map (unitMap e φ)) = rankOn r (X.map (unitMap e φ)) :=
    (hr.rankOn_fin _).symm
  have hconj : ∀ δ, Yd δ = Matrix.diagonal (fun _ => e δ α₀) * Yd α₀ *
      Matrix.diagonal (fun _ => e α₀ δ) := by
    intro δ
    ext p p'
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Yd, Matrix.of_apply]
    exact (h.unit_conj δ α₀ δ _).symm
  have hconj' : ∀ δ, Yd α₀ = Matrix.diagonal (fun _ => e α₀ δ) * Yd δ *
      Matrix.diagonal (fun _ => e δ α₀) := by
    intro δ
    ext p p'
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Yd, Matrix.of_apply]
    exact (h.unit_conj α₀ δ α₀ _).symm
  have hδ : ∀ δ, rankOn r (Yd δ) = rankOn r (Yd α₀) := by
    intro δ
    refine le_antisymm ?_ ?_
    · rw [hconj δ]
      exact (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)
    · rw [hconj' δ]
      exact (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)
  have hsum : Yh = ∑ δ, Yd δ := by
    ext p p'
    simp only [Yh, Yd, Matrix.sum_apply, Matrix.of_apply, ← Finset.sum_mul, h.sum_diag, one_mul]
  have hupper : rankOn r Yh ≤ q * rankOn r (Yd α₀) := by
    rw [hsum]
    refine (hr.rankOn_sum_le _ _).trans ?_
    simp [hδ]
  have hblock : blockDiagonal Yd =
      (blockDiagonalColumn (fun δ => e δ δ) :
          Matrix ((Fin a × Fin q) × Fin q) (Fin a × Fin q) D) * Yh *
        (blockDiagonalRow (fun δ => e δ δ) :
          Matrix (Fin b × Fin q) ((Fin b × Fin q) × Fin q) D) := by
    ext ⟨p, δ⟩ ⟨p', δ'⟩
    rw [mul_blockDiagonalRow_apply, blockDiagonalColumn_mul_apply, blockDiagonal_apply]
    simp only [Yh, Yd, Matrix.of_apply]
    rw [mul_assoc, h.comm, ← mul_assoc, h.mul_eq]
    split_ifs with hd <;> simp [hd]
  have hlower : q * rankOn r (Yd α₀) ≤ rankOn r Yh := by
    have := hr.rankOn_blockDiagonal q Yd
    simp only [hδ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [← this, hblock]
    exact (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)
  have hmid : X.map (unitMap e φ) =
      (blockDiagonalRow (fun α => e α α₀) : Matrix (Fin a) (Fin a × Fin q) D) * Yd α₀ *
        (blockDiagonalColumn (fun β => e α₀ β) : Matrix (Fin b × Fin q) (Fin b) D) := by
    ext s t
    rw [mul_blockDiagonalColumn_apply]
    simp only [blockDiagonalRow_mul_apply, Yd, Matrix.of_apply, Finset.sum_mul, h.unit_conj,
      Matrix.map_apply, unitMap]
    exact Finset.sum_comm
  have hmid' : Yd α₀ =
      (blockDiagonalColumn (fun α => e α₀ α) :
          Matrix (Fin a × Fin q) (Fin a) D) * X.map (unitMap e φ) *
        (blockDiagonalRow (fun β => e β α₀) : Matrix (Fin b) (Fin b × Fin q) D) := by
    ext ⟨s, α⟩ ⟨t, β⟩
    rw [mul_blockDiagonalRow_apply, blockDiagonalColumn_mul_apply]
    simp only [Yd, Matrix.of_apply, Matrix.map_apply, unitMap, Finset.mul_sum, Finset.sum_mul,
      h.unit_mul_entry_mul_unit]
    rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [Ne.symm hγ]) (by simp)]
    rw [Finset.sum_eq_single β (fun δ _ hδ => by simp [hδ]) (by simp)]
    simp
  have hY : rankOn r (X.map (unitMap e φ)) = rankOn r (Yd α₀) := by
    refine le_antisymm ?_ ?_
    · rw [hmid]
      exact (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)
    · rw [hmid']
      exact (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)
  rw [h₁, h₂, hY]
  linarith

end IsMatrixUnitSystem

end

end B0187
