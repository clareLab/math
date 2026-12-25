module

public import B0055.Bounds
public import B0055.Terms

@[expose] public section

namespace B0117

open B0055

open Finset Function

theorem map_univ_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (univ : Finset (Fin d)).map σ.toEmbedding = univ := by
  ext i; simp

theorem le_polyBound_one (r : ℕ) : r ≤ polyBound 1 r := by
  unfold polyBound; rw [pow_one, one_mul]; omega

def PolyBounded (f : ℕ → ℕ) : Prop := ∃ C, ∀ n, f n ≤ polyBound C n

theorem PolyBounded.const (c : ℕ) : PolyBounded fun _ => c := ⟨c, fun n => le_polyBound_const c n⟩

theorem PolyBounded.id : PolyBounded fun n => n := ⟨1, le_polyBound_one⟩

theorem PolyBounded.add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun n => f n + g n := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  exact ⟨C₁ + C₂, fun n => polyBound_add (h₁ n) (h₂ n)⟩

theorem PolyBounded.mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun n => f n * g n := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  exact ⟨C₁ * C₂ + C₁ + C₂, fun n => polyBound_mul (h₁ n) (h₂ n)⟩

theorem PolyBounded.pow {f : ℕ → ℕ} (hf : PolyBounded f) (k : ℕ) :
    PolyBounded fun n => f n ^ k := by
  induction k with
  | zero => simpa using PolyBounded.const 1
  | succ k ih =>
    have := ih.mul hf
    simpa only [pow_succ] using this

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

omit [AddCommGroup V] [Module K V] in
theorem _root_.B0055.IsSymmetricOn.add {B : Finset (Fin d)} {f g : (Fin d → V) → K}
    (hf : IsSymmetricOn B f) (hg : IsSymmetricOn B g) :
    IsSymmetricOn B (fun h => f h + g h) := fun σ hσ h => by
    show f (h ∘ σ) + g (h ∘ σ) = f h + g h; rw [hf σ hσ, hg σ hσ]

end B0117
