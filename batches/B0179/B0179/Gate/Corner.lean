module

public import B0179.Gate.Reevaluation
public import B0177.Realization.MatrixRing
public import B0179.Statements.Main

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix

universe u

variable {R : Type u} [Ring R] {n : ℕ}

namespace SylvesterRank

open B0177.SylvesterRank

theorem matrixRing_rankOf (r : SylvesterRank R) [Nonempty (Fin n)] (A : RM R n n) :
    (r.matrixRing (Fin n)).rankOf A = r.rank A / n := by
  let e : Fin n ≃ Fin 1 × Fin n :=
    ⟨fun i => (0, i), Prod.snd, fun i => rfl,
      fun i => Prod.ext (Subsingleton.elim _ _) rfl⟩
  rw [rankOf, matrixRing_rank, Fintype.card_fin, r.rankOn_eq _ e e]
  rfl

theorem exists_corner_rank (r : SylvesterRank R) {p : RM R n n} (hp : IsIdempotentElem p)
    (h : 0 < r.rank p) :
    ∃ s : SylvesterRank hp.Corner, ∀ x, s.rankOf x = r.rank (cornerVal hp x) / r.rank p := by
  have hn : (0 : ℝ) < n := h.trans_le (r.rank_le_cols p)
  have hn' : 0 < n := by exact_mod_cast hn
  let : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
  let t := r.matrixRing (Fin n)
  have h₁ : t.rankOf (cornerVal hp 1) = r.rank p / n := SylvesterRank.matrixRing_rankOf r p
  refine ⟨t.comapScaled (cornerVal hp) (h₁.symm ▸ div_pos h hn), fun x => ?_⟩
  change t.rankOf (cornerVal hp x) / t.rankOf (cornerVal hp 1) = _
  rw [h₁, matrixRing_rankOf, div_div_div_cancel_right₀ hn.ne']

end SylvesterRank

namespace RingExpr

variable {ι : Type}

def scalarMatrix (R : Type u) [Ring R] : R →+* RM R 1 1 where
  toFun x := Matrix.of fun _ _ => x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by
    ext i j
    rw [Subsingleton.elim i j]
    simp
  map_mul' x y := by
    ext i j
    simp [Matrix.mul_apply]

theorem eval_scalarMatrix (v : ι → R) (t : RingExpr ι) :
    eval (fun i => scalarMatrix R (v i)) t = scalarMatrix R (eval v t) := by
  induction t <;> simp_all only [eval, map_one, map_zero, map_neg, map_add, map_mul]

theorem eval_corner {p : R} (hp : IsIdempotentElem p) (v : ι → hp.Corner) (t : RingExpr ι) :
    cornerVal hp (eval v t) = cornerEval p (fun i => cornerVal hp (v i)) t := by
  induction t <;>
    simp_all only [eval, cornerEval, cornerVal_one, map_zero, map_neg, map_add, map_mul]

end RingExpr

namespace TermSystem

open RingExpr

variable {ι : Type} {k : ℕ} (E : Fin k → RingExpr ι × RingExpr ι)

def errorSum (r : SylvesterRank R) (v : ι → RM R n n) : ℝ :=
  ∑ j, r.rank (eval v (E j).2 - eval v (E j).1)

def MatrixBound (P Z : ι) (α K : ℝ) : Prop :=
  ∀ (S : Type u) [Ring S] (s : SylvesterRank S) (m : ℕ) (v : ι → RM S m m),
    α * s.rank (v P) ≤ 2 * s.rank (v Z) + K * errorSum E s v

variable {E} {P Z : ι} {α K : ℝ}

theorem MatrixBound.scalar (h : MatrixBound.{u} E P Z α K) (s : SylvesterRank R) (v : ι → R) :
    α * s.rankOf (v P) ≤ 2 * s.rankOf (v Z) +
      K * ∑ j, s.rankOf (eval v (E j).2 - eval v (E j).1) := by
  have h' := h R s 1 (fun i => scalarMatrix R (v i))
  simp only [errorSum, eval_scalarMatrix, ← map_sub] at h'
  exact h'

theorem MatrixBound.corner (h : MatrixBound.{u} E P Z α K) (hK : 0 ≤ K) (r : SylvesterRank R)
    {p : RM R n n} (hp : IsIdempotentElem p) (v : ι → RM R n n)
    (hv : ∀ i, p * v i = v i ∧ v i * p = v i) :
    α * r.rank (v P) ≤ 2 * r.rank (v Z) +
      K * ∑ j, r.rank (cornerEval p v (E j).2 - cornerEval p v (E j).1) := by
  by_cases hpos : 0 < r.rank p
  · obtain ⟨s, hs⟩ := SylvesterRank.exists_corner_rank r hp hpos
    let w : ι → hp.Corner := fun i => ⟨v i, mem_corner hp (hv i).1 (hv i).2⟩
    have H := h.scalar s w
    have hw : ∀ i, cornerVal hp (w i) = v i := fun i => rfl
    have hsum (f : Fin k → ℝ) : ∑ j, f j / r.rank p = (∑ j, f j) / r.rank p := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    simp only [hs, map_sub, eval_corner, hw, hsum, ← mul_div_assoc, ← add_div] at H
    exact (div_le_div_iff_of_pos_right hpos).mp H
  · have h₁ := r.rank_mul_le_left p (v P)
    rw [(hv P).1] at h₁
    have hz : r.rank (v P) = 0 := le_antisymm (h₁.trans (le_of_not_gt hpos)) (r.rank_nonneg _)
    rw [hz, mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (r.rank_nonneg _))
      (mul_nonneg hK (Finset.sum_nonneg fun _ _ => r.rank_nonneg _))

end TermSystem

end B0179
