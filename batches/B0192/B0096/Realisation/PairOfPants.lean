module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.DeriveFintype
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

namespace B0096

variable {k U : Type} [Field k]

def alternatingFaceSum (c : (Fin 3 → U) → k) (σ : Fin 4 → U) : k :=
  ∑ i : Fin 4, (-1) ^ i.val * c (σ ∘ i.succAbove)

theorem alternatingFaceSum_eq (c : (Fin 3 → U) → k) (σ : Fin 4 → U) :
    alternatingFaceSum c σ =
      c ![σ 1, σ 2, σ 3] - c ![σ 0, σ 2, σ 3] + c ![σ 0, σ 1, σ 3] - c ![σ 0, σ 1, σ 2] := by
  have four (a : Fin 4 → k) : ∑ i, (-1) ^ i.val * a i = a 0 - a 1 + a 2 - a 3 := by
    simp [Fin.sum_univ_four]; ring
  exact .trans (by simp only [alternatingFaceSum, FinVec.etaExpand_eq])
    (four fun i => c (FinVec.etaExpand (σ ∘ i.succAbove)))

namespace PairOfPants

inductive Inner
  | core (j : Fin 5)
  | collar (i : Fin 3) (j : Fin 4)
  deriving DecidableEq, Fintype

abbrev Point : Type := Inner ⊕ Fin 3 × Fin 4

def collarPoint (i : Fin 3) (n : ℕ) : Point :=
  if n < 4 then .inl (.core ((i.castAdd 2).succAbove (.ofNat 4 n)))
  else if n < 8 then .inl (.collar i (.ofNat 4 n)) else .inr (i, .ofNat 4 n)

abbrev Cell : Type := Fin 2 ⊕ Fin 3 × Fin 8 × Fin 3

def vertices : Cell → Fin 4 → Point
  | .inl j, l => .inl (.core ((j.natAdd 3).succAbove l))
  | .inr (i, t, j), l => collarPoint i (t + j.succ.castSucc.succAbove l)

theorem eq_of_touches_cuff : ∀ σ l i j, vertices σ l = .inr (i, j) →
    ∀ l', ∃ j', vertices σ l' = .inr (i, j') ∨ vertices σ l' = .inl (.collar i j') := by
  decide +kernel

@[simp] def height : Point → ℕ
  | .inl (.core j) => j + 2
  | .inl (.collar _ j) => j + 7
  | .inr (_, j) => j + 12

theorem strictMono_height : ∀ σ, StrictMono (height ∘ vertices σ) := by
  simp only [Fin.strictMono_iff_lt_succ]
  decide +kernel

def sign : Cell → k
  | .inl j => (-1) ^ j.val
  | .inr (i, t, j) => -(-1) ^ i.val * ((-1) ^ t.val * (-1) ^ j.val)

theorem sum_alternatingFaceSum_collar (c : (Fin 3 → U) → k) (x : ℕ → U) (n : ℕ) :
    ∑ t : Fin n, ∑ j : Fin 3, (-1) ^ t.val * (-1) ^ j.val *
        alternatingFaceSum c (fun l => x (t + j.succ.castSucc.succAbove l)) =
      alternatingFaceSum c (fun l => x l) - (-1) ^ n * alternatingFaceSum c fun l => x (n + l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih]
    simp [Fin.sum_univ_three, alternatingFaceSum_eq, Fin.succAbove, add_assoc]
    ring

theorem sum_alternatingFaceSum (c : (Fin 3 → Point) → k) :
    ∑ σ, sign σ * alternatingFaceSum c (vertices σ) =
      ∑ i : Fin 3, (-1) ^ i.val * alternatingFaceSum c fun j => .inr (i, j) := by
  have collar (i : Fin 3) :
      ∑ t, ∑ j, sign (.inr (i, t, j)) * alternatingFaceSum c (vertices (.inr (i, t, j))) =
        -(-1) ^ i.val * (alternatingFaceSum c (fun l => collarPoint i l) -
          (-1) ^ 8 * alternatingFaceSum c fun l => collarPoint i (8 + l)) := by
    rw [← sum_alternatingFaceSum_collar c (collarPoint i) 8]
    simp only [Finset.mul_sum, sign, mul_assoc]
    rfl
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, collar]
  simp [Fin.sum_univ_three, alternatingFaceSum_eq, collarPoint, vertices, sign, Fin.succAbove]
  ring

def forgetCuff : Point → Inner ⊕ Fin 4 := Sum.map id Prod.snd

theorem isLeft_vertices : ∀ σ, (vertices σ 0).isLeft := by decide +kernel

theorem eq_of_forgetCuff_eq :
    ∀ σ σ', (∀ l, forgetCuff (vertices σ l) = forgetCuff (vertices σ' l)) → σ = σ' := by
  decide +kernel

def collapseOrder : Cell → ℕ
  | .inl j => j
  | .inr (_, t, j) => 2 * t + if j = 1 then 2 else 3

def freeFaceIndex : Cell → Fin 4
  | .inr (_, _, 0) => 1
  | .inr (_, _, 2) => 2
  | _ => 3

theorem eq_of_freeFaceIndex_eq :
    ∀ σ ≠ .inl 0, ∀ σ', collapseOrder σ ≤ collapseOrder σ' → ∀ i : Fin 4,
    (∀ l, forgetCuff (vertices σ' (i.succAbove l)) =
      forgetCuff (vertices σ ((freeFaceIndex σ).succAbove l))) →
    σ' = σ ∧ i = freeFaceIndex σ := by
  decide +kernel

theorem isLeft_freeFaceIndex :
    ∀ σ, (forgetCuff (vertices σ ((freeFaceIndex σ).succAbove 0))).isLeft := by
  decide +kernel

def IsRelativeCycle (f : Cell → k) : Prop :=
  ∀ c : (Fin 3 → Inner ⊕ Fin 4) → k, (∀ τ, (τ 0).isRight → c τ = 0) →
    ∑ σ, f σ * alternatingFaceSum c (forgetCuff ∘ vertices σ) = 0

theorem IsRelativeCycle.eq_zero {f : Cell → k} (h : IsRelativeCycle f) (first : f (.inl 0) = 0)
    (σ : Cell) : f σ = 0 := by
  induction σ using (measure collapseOrder).wf.induction with | _ σ earlier
  obtain rfl | later := eq_or_ne σ (.inl 0)
  · exact first
  have zero := h (Pi.single ((forgetCuff ∘ vertices σ) ∘ (freeFaceIndex σ).succAbove) 1)
    fun τ right => Pi.single_eq_of_ne
      (by rintro rfl; exact Sum.not_isRight.2 (isLeft_freeFaceIndex σ) right) _
  simp only [alternatingFaceSum, Finset.mul_sum] at zero
  rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (σ, freeFaceIndex σ)] at zero
  · simpa using zero
  rintro ⟨σ', i⟩ ne
  obtain lt | le := lt_or_ge (collapseOrder σ') (collapseOrder σ)
  · exact mul_eq_zero_of_left (earlier σ' lt) _
  · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Pi.single_eq_of_ne (fun e => ne ?_) _))
    exact Prod.ext_iff.2 (eq_of_freeFaceIndex_eq σ later σ' le i (congrFun e))

theorem IsRelativeCycle.eq_mul_sign {f : Cell → k} (h : IsRelativeCycle f) (σ : Cell) :
    f σ = f (.inl 0) * sign σ := by
  refine sub_eq_zero.1
    (eq_zero (f := fun σ => f σ - f (.inl 0) * sign σ) (fun c hc => ?_) (by simp [sign]) σ)
  have whole : ∑ σ, sign σ * alternatingFaceSum c (forgetCuff ∘ vertices σ) = 0 :=
    (sum_alternatingFaceSum fun τ => c (forgetCuff ∘ τ)).trans <| Finset.sum_eq_zero fun _ _ =>
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (hc _ rfl))
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h c hc, whole, mul_zero,
    sub_zero]

end PairOfPants

end B0096

