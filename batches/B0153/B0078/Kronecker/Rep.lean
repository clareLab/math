module

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import B0078.Kronecker.Basic
public import B0078.Statements.Main

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

lemma subset_zariskiClosure {ι : Type*} (s : Set (ι → ℂ)) : s ⊆ zariskiClosure s :=
  fun x hx _ hf => hf x hx

namespace Rep

variable {d₀ d₁ e₀ e₁ : ℕ}

abbrev toKMod (a : Rep ℂ d₀ d₁) : KMod where
  V₀ := Fin d₀ → ℂ
  V₁ := Fin d₁ → ℂ
  arr j := Matrix.toLin' (a j)

def homEquiv (a : Rep ℂ d₀ d₁) (b : Rep ℂ e₀ e₁) :
    KMod.homSpace (toKMod a) (toKMod b) ≃ₗ[ℂ] Hom a b where
  toFun f := ⟨(LinearMap.toMatrix' f.1.1, LinearMap.toMatrix' f.1.2), fun j => by
    change LinearMap.toMatrix' f.1.2 * a j = b j * LinearMap.toMatrix' f.1.1
    have h := congrArg LinearMap.toMatrix' (f.2 j)
    change LinearMap.toMatrix' (f.1.2 ∘ₗ Matrix.toLin' (a j)) =
      LinearMap.toMatrix' (Matrix.toLin' (b j) ∘ₗ f.1.1) at h
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin'] at h⟩
  invFun f := ⟨(Matrix.toLin' f.1.1, Matrix.toLin' f.1.2), fun j => by
    change Matrix.toLin' f.1.2 ∘ₗ Matrix.toLin' (a j) = Matrix.toLin' (b j) ∘ₗ Matrix.toLin' f.1.1
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, f.2 j]⟩
  map_add' f g := by ext <;> simp
  map_smul' c f := by ext <;> simp
  left_inv f := by ext <;> simp
  right_inv f := by ext <;> simp

lemma finrank_hom (a : Rep ℂ d₀ d₁) (b : Rep ℂ e₀ e₁) :
    finrank ℂ (Hom a b) = KMod.hdim (toKMod a) (toKMod b) :=
  (homEquiv a b).finrank_eq.symm

end Rep

end

end B0078
