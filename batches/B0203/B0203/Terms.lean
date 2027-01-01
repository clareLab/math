module

public import B0203.Statements.Main
public import B0179.Gate.Reevaluation
public import Mathlib.Topology.Algebra.Monoid

@[expose] public noncomputable section

namespace B0203

open B0177 B0177.RankProfile B0179 B0179.RankProfile RingExpr TermSystem

variable {N : ℕ}

theorem evaluate_zsmul (c : ℤ) (a : Form N) (h : Profile N) :
    evaluate (c • a) h = c * evaluate a h := by
  simp only [evaluate, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem evaluate_nsmul (c : ℕ) (a : Form N) (h : Profile N) :
    evaluate (c • a) h = c * evaluate a h := by
  simp only [evaluate, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    Finset.mul_sum, mul_assoc]

theorem continuous_evaluate (a : Form N) : Continuous (evaluate a) := by
  unfold evaluate
  exact continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_apply S)

theorem evaluate_add_profile (a : Form N) (h k : Profile N) :
    evaluate a (h + k) = evaluate a h + evaluate a k := by
  simp only [evaluate, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem evaluate_smul_profile (a : Form N) (c : ℝ) (h : Profile N) :
    evaluate a (c • h) = c * evaluate a h := by
  simp only [evaluate, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem evaluate_zero_profile (a : Form N) : evaluate a 0 = 0 := by
  simp [evaluate]

theorem names_eq : names Term.equations = 18 := by
  decide

theorem size_eq : circuit.size = 75 := by
  simp only [Circuit.size, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, circuit,
    names_eq]

theorem mem_x : Term.x ∈ support Term.equations := left_mem_support Term.equations 0

theorem mem_square : Term.square ∈ support Term.equations := left_mem_support Term.equations 1

theorem mem_twistedCommutator_one : Term.twistedCommutator 1 ∈ support Term.equations :=
  left_mem_support Term.equations 2

theorem mem_twistedCommutator_two : Term.twistedCommutator 2 ∈ support Term.equations :=
  left_mem_support Term.equations 3

theorem mem_combination : Term.combination ∈ support Term.equations :=
  left_mem_support Term.equations 4

theorem cost_x : cost Term.x = 0 := rfl

theorem cost_square : cost Term.square = 1 := rfl

theorem cost_twistedCommutator (j : Fin 4) : cost (Term.twistedCommutator j) = 6 := rfl

theorem cost_combination : cost Term.combination = 4 := rfl

theorem evaluate_regularityForm (K : ℤ) (h : Profile circuit.size) :
    evaluate (regularityForm K) h = evaluate (termRankForm Term.x) h +
      evaluate (termRankForm Term.square) h +
      2 * evaluate (termRankForm (Term.twistedCommutator 1)) h +
      2 * evaluate (termRankForm (Term.twistedCommutator 2)) h -
      evaluate (termRankForm Term.combination) h + K * evaluate circuit.defect h := by
  simp only [regularityForm, evaluate_add, evaluate_sub, evaluate_nsmul, evaluate_zsmul]
  norm_num

variable {S : Type*} [Ring S] (v : Fin 4 → S)

theorem eval_x : eval v Term.x = v 0 := rfl

theorem eval_square : eval v Term.square = v 0 * v 0 := rfl

theorem eval_twistedCommutator (j : Fin 4) :
    eval v (Term.twistedCommutator j) = (v 0 + 1) * v j - v j * v 0 := by
  simp only [Term.twistedCommutator, Term.x, eval, sub_eq_add_neg]

theorem eval_combination : eval v Term.combination = v 1 * v 0 + v 2 * v 0 * v 3 := rfl

theorem cornerEval_twistedCommutator (p : S) (j : Fin 4) (hp : p * v j = v j) :
    cornerEval p v (Term.twistedCommutator j) = (v 0 + 1) * v j - v j * v 0 := by
  simp only [Term.twistedCommutator, Term.x, cornerEval, add_mul, hp, one_mul, sub_eq_add_neg]

theorem eval_map {T : Type*} [Ring T] (f : S →+* T) (t : RingExpr (Fin 4)) :
    eval (fun i => f (v i)) t = f (eval v t) := by
  induction t with
  | var i => rfl
  | one => exact (map_one f).symm
  | zero => exact (map_zero f).symm
  | neg t ih => simp only [eval, ih, map_neg]
  | add s t ihs iht => simp only [eval, ihs, iht, map_add]
  | mul s t ihs iht => simp only [eval, ihs, iht, map_mul]

end B0203
