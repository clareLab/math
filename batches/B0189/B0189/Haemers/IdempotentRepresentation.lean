module

public import B0189.Haemers.MatrixDimension
public import B0189.Haemers.FiniteSeparation

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix
open scoped ComplexOrder

variable {G : Graph} {k : ℕ}

def HasIdempotentRepresentation (G : Graph) (k : ℕ) : Prop :=
  ∃ (R : Type) (_ : Ring R) (_ : Algebra ℂ R) (d : IdempotentDimension R)
    (P : Fin G.n → R), (∀ a b, d.dim (a * b) ≤ d.dim a) ∧
      (∀ a b, d.dim (a * b) ≤ d.dim b) ∧ d.dim 1 = k ∧
      (∀ i, P i * P i = P i) ∧ (∀ i, d.dim (P i) = 1) ∧
      ∀ i j, ¬ G.rel i j → P i * P j = 0

theorem representation_of_rank {x : ℝ} (hx : x ∈ regularFittingRanks G)
    (f : Fin k → Fin G.n) (hf : ∀ i j, i ≠ j → ¬ G.rel (f i) (f j))
    (hk : x ≤ k) : HasIdempotentRepresentation G k := by
  obtain ⟨R, _, _, ρ, M, _, hρ, hd, hz, rfl⟩ := hx
  have he := independent_factorization ρ hρ M hd hz f hf hk
  let X : Fin G.n → B0177.RM R k 1 := fun v => Matrix.of fun i _ => M (f i) v
  let Y : Fin G.n → B0177.RM R 1 k := fun v => Matrix.of fun _ i => M v (f i)
  have hyx (v w) (i j : Fin 1) : (Y v * X w) i j = M v w :=
    (congrFun (congrFun he v) w).symm
  have hy (v) : Y v * X v = 1 := by
    ext i j
    rw [hyx, hd, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
  have ho (v w) (h : ¬ G.rel v w) : Y v * X w = 0 := by
    ext i j
    rw [hyx, hz v w h, Matrix.zero_apply]
  refine ⟨B0177.RM R k k, inferInstance, inferInstance, matrixDimension ρ k hρ,
    fun v => X v * Y v, ρ.left, ρ.right, dimension_one ρ hρ k, fun v => ?_,
    fun v => rank_of_retraction ρ _ _ (hy v), fun v w h => ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc (X v), hy, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc (X v), ho v w h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem degeneration_of_nonexistence (hg : 0 < G.n)
    (f : Fin k → Fin G.n) (hf : ∀ i j, i ≠ j → ¬ G.rel (f i) (f j))
    (h : ¬ HasIdempotentRepresentation G k) :
    ∃ n m l, 0 < n ∧ k * n < m ∧ IsFittingPencilDegeneration G n m l := by
  refine exists_degeneration_of_regular_bound hg ?_
  exact fun _ hx => lt_of_not_ge fun hle => h (representation_of_rank hx f hf hle)

theorem separations_of_nonexistence {N : ℕ} (hG : G.n = 9630) (hN : N = 27494)
    (X Y : Fin N → Fin 5 → ℂ) (hxy : ∀ i, X i ⬝ᵥ Y i ≠ 0)
    (a : Fin 5 → Fin N) (ha : ∀ i j, i ≠ j → X (a i) ⬝ᵥ Y (a j) = 0)
    (f : Fin N → Fin G.n) (E : Fin N → Matrix (Fin 6) (Fin 6) ℂ)
    (hp : ∀ i, (E i).PosSemidef)
    (hs : ∀ v, ∑ i, (if f i = v then E i else 0) = 1)
    (ho : ∀ i j, ¬ G.rel (f i) (f j) → E i * E j ≠ 0 →
      X i ⬝ᵥ Y j = 0 ∧ X j ⬝ᵥ Y i = 0)
    (x : Fin G.n) (hx : ∀ i, f i ≠ x → IsIdempotentElem (E i))
    (e : Fin 4 ↪ Fin N) (he : ∀ i, (f i = x ∧ E i ≠ 0) ↔ i ∈ Set.range e)
    (hq : ∀ i, E (e i) * E (e i) = (3 / 4 : ℂ) • E (e i))
    (u : Fin 5 → Fin G.n) (hu : ∀ i j, i ≠ j → ¬ G.rel (u i) (u j))
    (h : ¬ HasIdempotentRepresentation G 5) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  obtain ⟨_, _, _, hn, hm, hd⟩ := degeneration_of_nonexistence (by omega) u hu h
  exact separations_of_pairings hG hN X Y hxy a ha f E hp hs ho x hx e he hq hn hm hd

end B0189.FittingPencil

end
