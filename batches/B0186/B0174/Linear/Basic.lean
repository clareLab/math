module

public import B0174.Statements.Main

@[expose] public section

namespace B0174.Statements

open Matrix Module

noncomputable def expansion {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V) (W : Submodule K V) : ℕ :=
  finrank K ↥(W ⊔ W.map B) - finrank K ↥W

noncomputable def symDim {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U W : Submodule K V) : ℕ :=
  finrank K ↥U + finrank K ↥W - 2 * finrank K ↥(U ⊓ W)

noncomputable def hsSq {ι : Type*} [Fintype ι] (L : Matrix ι ι ℂ) : ℝ :=
  ∑ x, ∑ y, ‖L x y‖ ^ 2

def blockProj {s m : ℕ} (i : Fin s) : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ :=
  Matrix.diagonal fun k => if k.1 = i then 1 else 0

def blockSpan {s m : ℕ} (I : Finset (Fin s)) : Submodule ℂ (Fin s × Fin m → ℂ) where
  carrier := {v | ∀ k, k.1 ∉ I → v k = 0}
  add_mem' := fun ha hb k hk => by simp [ha k hk, hb k hk]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hv k hk => by simp [hv k hk]

def countVec {s m : ℕ} (S : Finset (Fin s × Fin m)) : Fin s → ℝ :=
  fun i => ((S.filter fun k => k.1 = i).card : ℝ)

def elemA (p : ℕ) : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) :=
  ⟨Matrix.transvection 0 1 1, Matrix.det_transvection_of_ne _ _ (by decide) _⟩

def cycB (p : ℕ) : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) :=
  ⟨Matrix.of fun i j => if i = j + 1 then 1 else 0, by
    rw [Matrix.det_fin_three]
    simp [Matrix.of_apply]⟩

def BlockLemma : Prop :=
  ∀ (s m : ℕ) (C c₀ : ℝ), 0 ≤ C → 0 ≤ c₀ →
    ∀ 𝓑 : Finset (Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ),
      (∀ B ∈ 𝓑, B ∈ unitary _ ∧ ∀ i j a b, i ≠ j → B (i, a) (j, b) = 0) →
      (∀ P : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ, Pᴴ = P → P * P = P →
        hsSq (P - ∑ i, ((∑ a, P (i, a) (i, a)) / m) • blockProj i) ≤
          C * ∑ B ∈ 𝓑, hsSq (B * P - P * B) + c₀) →
      ∀ W : Submodule ℂ (Fin s × Fin m → ℂ), ∃ I : Finset (Fin s),
        (symDim W (blockSpan I) : ℝ) ≤ 4 * C * ∑ B ∈ 𝓑, (expansion (toLin' B) W : ℝ) + 2 * c₀

def BlockMinMax : Prop :=
  ∀ (s m w : ℕ) (M : Matrix (Fin s × Fin m) (Fin w) ℂ), M.rank = w →
    IsGreatest ((fun x : Fin s → ℝ => ∑ i, min (x i) (m - x i)) ''
        convexHull ℝ {v | ∃ e : Fin w ↪ Fin s × Fin m,
          (M.submatrix e id).det ≠ 0 ∧ v = countVec (Finset.univ.map e)})
      (⨅ I : Finset (Fin s), (symDim (LinearMap.range M.mulVecLin) (blockSpan I) : ℝ))

def SL3SpectralGap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (𝒦 : Type) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (ρ : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) →* (𝒦 →ₗᵢ[ℂ] 𝒦)) (v : 𝒦),
    (∀ u : 𝒦, (∀ g, ρ g u = u) → inner ℂ u v = 0) →
      ‖v‖ ≤ 39600 * max ‖ρ (elemA p) v - v‖ ‖ρ (cycB p) v - v‖

end B0174.Statements
