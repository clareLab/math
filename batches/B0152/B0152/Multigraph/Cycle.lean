module

public import B0073.Statements.Main
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0152

open B0073

theorem IsCycle.comp {V A B : Type*} {ends : A → V × V} {ends' : B → V × V} {f : A → B}
    (hf : Function.Injective f) (hends : ∀ a, ends' (f a) = ends a) {n : ℕ}
    {c : Fin (n + 1) → A} {v : Fin (n + 1) → V} (h : IsCycle ends c v) :
    IsCycle ends' (f ∘ c) v :=
  ⟨hf.comp h.1, h.2.1, fun i => by
    simp only [Function.comp_apply, hends]
    exact h.2.2 i⟩

theorem not_isCycle_of_le {V A : Type*} {ends : A → V × V} {g : ℕ}
    (h : ∀ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V), IsCycle ends c v → g ≤ n + 1)
    (hg : 3 ≤ g) : (∀ a, (ends a).1 ≠ (ends a).2) ∧
      ∀ a b, ends a = ends b ∨ ends a = (ends b).swap → a = b := by
  refine ⟨fun a he => ?_, fun a b hab => ?_⟩
  · have hc : IsCycle ends (fun _ : Fin 1 => a) (fun _ => (ends a).1) :=
      ⟨fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
        fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
        fun _ => Or.inl (Prod.ext rfl he.symm)⟩
    have := h 0 _ _ hc
    omega
  · by_contra hne
    have hxy : (ends a).1 ≠ (ends a).2 := by
      intro he
      have hc : IsCycle ends (fun _ : Fin 1 => a) (fun _ => (ends a).1) :=
        ⟨fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
        fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
          fun _ => Or.inl (Prod.ext rfl he.symm)⟩
      have := h 0 _ _ hc
      omega
    have hc : IsCycle ends ![a, b] ![(ends a).1, (ends a).2] := by
      refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i
        · exact Or.inl rfl
        · rcases hab with e | e
          · exact Or.inr (by simp [← e])
          · exact Or.inl (by simp [e])
    have := h 1 _ _ hc
    omega

end B0152
