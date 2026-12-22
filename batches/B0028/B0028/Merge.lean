module

public import B0021.Statements.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0028
open Finset B0021.Statements
noncomputable section

abbrev Tensor4 (I K : Type*) := I → I → I → I → K
abbrev ModePerm := Equiv.Perm (Fin 4)

variable {I K : Type*}

def curryPerm (S : Tensor I K) (p : ModePerm) : Tensor4 I K :=
  fun a b c d => S (![a, b, c, d] ∘ p)

def Merged (S T : Tensor4 I K) :=
  ∃ (f g : I → I → I) (h k : I → I),
    ∀ a b c d, T a b c d = S (f a b) (g a b) (h c) (k d)

theorem grouped_symm {S T : Tensor I K}
    (h : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T) :
    ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c T S := by
  intro c hc
  obtain ⟨σ, eq⟩ := h c hc
  refine ⟨fun b => (σ b).symm, fun x => ?_⟩
  rw [eq]
  congr 1
  funext i
  let v : {j // c j = c i} → I := fun j => x j.val
  have e : (fun j : {j // c j = c i} =>
      (σ (c j.val)).symm (fun a => x a.val) ⟨j.val, rfl⟩) = (σ (c i)).symm v := by
    funext j
    unfold v
    generalize hb : c i = b at j ⊢
    obtain ⟨j, rfl⟩ := j
    rfl
  rw [e, Equiv.apply_symm_apply]

theorem grouped_at_pair {S T : Tensor I K}
    (h : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T)
    (p : ModePerm) :
    Merged (curryPerm S p) (curryPerm T p) := by
  let code : Fin 4 → Fin 4 := ![0, 0, 2, 3]
  let c := code ∘ p
  have hc : ¬Function.Injective c := by
    intro inj
    have eq : p.symm 0 = p.symm 1 := inj (by simp [c, code])
    exact (by decide : (0 : Fin 4) ≠ 1) (p.symm.injective eq)
  obtain ⟨σ, eq⟩ := h c hc
  let out (v : Fin 4 → I) (i : Fin 4) :=
    σ (c (p.symm i)) (fun j => v (p j.val)) ⟨p.symm i, rfl⟩
  have hloc (v w : Fin 4 → I) (i : Fin 4)
      (e : ∀ j, code j = code i → v j = w j) : out v i = out w i := by
    have hfun : (fun j : {j // c j = c (p.symm i)} => v (p j.val)) =
        fun j => w (p j.val) := by
      funext j
      exact e _ (by simpa only [c, Function.comp_apply, Equiv.apply_symm_apply] using j.property)
    unfold out
    rw [hfun]
  refine ⟨fun a b => out ![a, b, a, a] 0, fun a b => out ![a, b, a, a] 1,
    fun z => out (fun _ => z) 2, fun z => out (fun _ => z) 3, fun a b u v => ?_⟩
  rw [curryPerm, eq, curryPerm]
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := p.symm.surjective i
  change out ![a, b, u, v] j = ![out ![a, b, a, a] 0, out ![a, b, a, a] 1,
    out (fun _ => u) 2, out (fun _ => v) 3] (p (p.symm j))
  rw [Equiv.apply_symm_apply]
  fin_cases j
  · refine hloc ![a, b, u, v] ![a, b, a, a] 0 fun k hk => ?_
    fin_cases k <;> first | rfl | (unfold code at hk; exact absurd hk (by decide))
  · refine hloc ![a, b, u, v] ![a, b, a, a] 1 fun k hk => ?_
    fin_cases k <;> first | rfl | (unfold code at hk; exact absurd hk (by decide))
  · refine hloc ![a, b, u, v] (fun _ => u) 2 fun k hk => ?_
    fin_cases k <;> first | rfl | (unfold code at hk; exact absurd hk (by decide))
  · refine hloc ![a, b, u, v] (fun _ => v) 3 fun k hk => ?_
    fin_cases k <;> first | rfl | (unfold code at hk; exact absurd hk (by decide))

end
end B0028
