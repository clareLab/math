module

public import B0183.Series.FiniteAction

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module
open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {X : Type w} (P Q : FiniteAction k X)

def tensorGenerator (x : X) : Module.End k (P.V ⊗[k] Q.V) :=
  TensorProduct.map (P.generator x) LinearMap.id +
    TensorProduct.map LinearMap.id (Q.generator x)

theorem tensorGenerator_apply (x : X) (v : P.V) (z : Q.V) :
    tensorGenerator P Q x (v ⊗ₜ[k] z) =
      P.generator x v ⊗ₜ[k] z + v ⊗ₜ[k] Q.generator x z := by
  simp [tensorGenerator]

theorem tensorGenerator_nilpotent (w : List X) (hw : P.length + Q.length ≤ w.length) :
    (w.map (tensorGenerator P Q)).prod = 0 := by
  have he : ∀ l a b : List X, P.length + Q.length ≤ l.length + a.length + b.length →
      ∀ (v : P.V) (z : Q.V), (l.map (tensorGenerator P Q)).prod
        ((a.map P.generator).prod v ⊗ₜ[k] (b.map Q.generator).prod z) = 0 := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro a b h v z
      simp only [List.length_nil] at h
      by_cases ha : P.length ≤ a.length
      · simp [P.nilpotent a ha]
      · simp [Q.nilpotent b (by omega)]
    | append_singleton l x ih =>
      intro a b h v z
      simp only [List.length_append, List.length_singleton] at h
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        mul_apply_eq_comp, tensorGenerator_apply, map_add]
      have h₁ := ih (x :: a) b (by simp only [List.length_cons]; omega) v z
      have h₂ := ih a (x :: b) (by simp only [List.length_cons]; omega) v z
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp] at h₁ h₂
      rw [h₁, h₂, add_zero]
  refine LinearMap.ext fun t => ?_
  induction t with
  | tmul v z => simpa using he w [] [] (by simpa) v z
  | add v z hv hz => rw [map_add, hv, hz, map_add]

variable [Fintype X]

def tensorFamily : NilpotentFamily (⊥ : Ideal k) (Module.End k (P.V ⊗[k] Q.V)) X where
  elem := tensorGenerator P Q
  support := Finset.univ
  eq_zero x hx := absurd (Finset.mem_univ x) hx
  nilpotent _ := ⟨P.length + Q.length, fun w hw => by
    rw [tensorGenerator_nilpotent P Q w hw]
    exact zero_mem _⟩

def tensor : FiniteAction k X where
  V := P.V ⊗[k] Q.V
  nontrivial := Module.nontrivial_of_finrank_pos (R := k)
    (by rw [Module.finrank_tensorProduct]; exact Nat.mul_pos P.dim_pos Q.dim_pos)
  action := (tensorFamily P Q).eval
  scalar s z := by rw [NilpotentFamily.eval_C]; rfl
  length := (tensorFamily P Q).bound 1
  vanish f hf := by
    let y := tensorFamily P Q
    have he := y.eval_sub_partialSum_mem (h := 1) le_rfl f
    rw [adicLevel, pow_one] at he
    have h : y.eval f = y.partialSum (y.bound 1) f := by
      refine sub_eq_zero.mp (Submodule.smul_induction_on he (fun r hr s _ => ?_)
        fun _ _ ha hb => by rw [ha, hb, add_zero])
      rw [Ideal.mem_bot.mp hr, zero_smul]
    refine h.trans (Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun w hw => ?_)
    rw [hf w ((mem_words.mp hw).1.trans_lt (Finset.mem_range.mp hn)), zero_smul]

theorem dim_tensor : (P.tensor Q).dim = P.dim * Q.dim :=
  Module.finrank_tensorProduct

theorem generator_tensor (x : X) :
    (P.tensor Q).generator x = tensorGenerator P Q x :=
  NilpotentFamily.eval_letter (tensorFamily P Q) x

end B0183.Series.FiniteAction
