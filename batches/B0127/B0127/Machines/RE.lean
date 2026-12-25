module

public import B0127.Machines.Partrec
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.RE

@[expose] public section

namespace B0127.Machines

open Function

theorem exists_search_of_rePred {S : ℕ → Prop} (hS : REPred S) :
    ∃ G : ℕ → ℕ → ℕ, Primrec₂ G ∧ ∀ n, S n ↔ ∃ k, G n k = 0 := by
  have h₁ : Partrec fun n => (Part.assert (S n) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    hS.map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h₁)
  refine ⟨fun n k => bif (Nat.Partrec.Code.evaln k c n).isSome then 0 else 1, ?_, fun n => ?_⟩
  · exact (Primrec.cond (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const c)) Primrec.fst)))
      (Primrec.const 0) (Primrec.const 1)).to₂
  · have hd : S n ↔ (Nat.Partrec.Code.eval c n).Dom := by
      rw [hc]
      exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩
    rw [hd, Part.dom_iff_mem]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
      refine ⟨k, ?_⟩
      rw [Option.mem_def] at hk
      simp [hk]
    · rintro ⟨k, hk⟩
      cases h : Nat.Partrec.Code.evaln k c n with
      | none => simp [h] at hk
      | some x => exact ⟨x, Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr h)⟩

section Search

variable (G : ℕ → ℕ → ℕ) (pg : Prog) (n : ℕ)

def searchProg : Prog := .seq pg (.loop 2 (.seq (Prog.clear 2) (.seq (.inc 1) pg)))

def inputRegs : ℕ → ℕ := fun k => if k = 0 then n else 0

def searchStart (j : ℕ) : ℕ → ℕ := update (inputRegs n) 1 j

def searchState (j : ℕ) : ℕ → ℕ := update (searchStart n j) 2 (G n j)

variable {G pg n}

theorem eval_search_body (hpg : Computes pg (fun x : List.Vector ℕ 2 => G (x.get 0) (x.get 1))
    (fun i => (i : ℕ)) 2 3) (j : ℕ) : Eval pg (searchStart n j) (searchState G n j) := by
  have h := hpg (searchStart n j) (by rw [searchStart, update_of_ne (by omega)]; simp [inputRegs])
    (fun t ht => by
      rw [searchStart, update_of_ne (by omega)]
      simp only [inputRegs]
      rw [ite_eq_right_iff]; intro h; omega)
  have e₁ : (List.Vector.ofFn fun i : Fin 2 => searchStart n j (i : ℕ)).get 0 = n := by
    simp [searchStart, inputRegs, Function.update_apply]
  have e₂ : (List.Vector.ofFn fun i : Fin 2 => searchStart n j (i : ℕ)).get 1 = j := by
    simp [searchStart, inputRegs, Function.update_apply]
  simpa only [e₁, e₂, searchState] using h

theorem clear_searchState (j : ℕ) :
    update (searchState G n j) 2 0 = searchStart n j := by
  funext t
  by_cases ht : t = 2
  · subst ht
    simp [searchStart, inputRegs]
  · rw [update_of_ne ht, searchState, update_of_ne ht]

theorem inc_searchStart (j : ℕ) :
    update (searchStart n j) 1 (searchStart n j 1 + 1) = searchStart n (j + 1) := by
  simp [searchStart]

theorem eval_loop_step (hpg : Computes pg (fun x : List.Vector ℕ 2 => G (x.get 0) (x.get 1))
    (fun i => (i : ℕ)) 2 3) (j : ℕ) :
    Eval (.seq (Prog.clear 2) (.seq (.inc 1) pg)) (searchState G n j)
      (searchState G n (j + 1)) := by
  have h₁ := eval_clear 2 _ (searchState G n j) rfl
  rw [clear_searchState] at h₁
  have h₂ := Eval.inc 1 (searchStart n j)
  rw [inc_searchStart] at h₂
  exact Eval.seq h₁ (Eval.seq h₂ (eval_search_body hpg (j + 1)))

theorem searchState_two (j : ℕ) : searchState G n j 2 = G n j := by simp [searchState]

theorem eval_loop_of_eq_zero (hpg : Computes pg (fun x : List.Vector ℕ 2 => G (x.get 0) (x.get 1))
    (fun i => (i : ℕ)) 2 3) {k : ℕ} (hk : G n k = 0) : ∀ d j, j + d = k →
    ∃ w, Eval (.loop 2 (.seq (Prog.clear 2) (.seq (.inc 1) pg))) (searchState G n j) w := by
  intro d
  induction d with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    subst hj
    exact ⟨_, Eval.loopZero (by rw [searchState_two]; exact hk)⟩
  | succ d ih =>
    intro j hj
    by_cases h : G n j = 0
    · exact ⟨_, Eval.loopZero (by rw [searchState_two]; exact h)⟩
    · obtain ⟨w, hw⟩ := ih (j + 1) (by omega)
      exact ⟨w, Eval.loopStep (by rw [searchState_two]; exact h) (eval_loop_step hpg j) hw⟩

theorem exists_eq_zero_of_eval_loop
    (hpg : Computes pg (fun x : List.Vector ℕ 2 => G (x.get 0) (x.get 1))
    (fun i => (i : ℕ)) 2 3) {p : Prog} {u w : ℕ → ℕ} (h : Eval p u w) :
    ∀ j, p = .loop 2 (.seq (Prog.clear 2) (.seq (.inc 1) pg)) → u = searchState G n j →
      ∃ k, G n k = 0 := by
  induction h with
  | inc => intro j hp; cases hp
  | dec => intro j hp; cases hp
  | seq => intro j hp; cases hp
  | @loopZero r p v hv =>
    intro j hp hu
    cases hp
    subst hu
    exact ⟨j, (searchState_two j).symm.trans hv⟩
  | @loopStep r p u v w hu hb _ _ ih =>
    intro j hp hu'
    cases hp
    subst hu'
    have e := Eval.det hb (eval_loop_step hpg j)
    exact ih (j + 1) rfl e

theorem eval_searchProg_iff (hpg : Computes pg (fun x : List.Vector ℕ 2 => G (x.get 0) (x.get 1))
    (fun i => (i : ℕ)) 2 3) : (∃ w, Eval (searchProg pg) (inputRegs n) w) ↔ ∃ k, G n k = 0 := by
  have h₀ : inputRegs n = searchStart n 0 := by
    funext t
    by_cases ht : t = 1
    · subst ht
      simp [searchStart, inputRegs]
    · rw [searchStart, update_of_ne ht]
  rw [h₀]
  constructor
  · rintro ⟨w, hw⟩
    unfold searchProg at hw
    cases hw with
    | seq h₁ h₂ =>
      have e := Eval.det h₁ (eval_search_body hpg 0)
      subst e
      exact exists_eq_zero_of_eval_loop hpg h₂ 0 rfl rfl
  · rintro ⟨k, hk⟩
    obtain ⟨w, hw⟩ := eval_loop_of_eq_zero hpg hk k 0 (Nat.zero_add k)
    exact ⟨w, Eval.seq (eval_search_body hpg 0) hw⟩

end Search

theorem exists_program_of_rePred {S : ℕ → Prop} (hS : REPred S) :
    ∃ (P : Program) (K : ℕ), WellFormed P K ∧ 1 ≤ P.length ∧
      ∀ n, S n ↔ Halts P (1, fun k => if k = 0 then n else 0) := by
  obtain ⟨G, hG, hS'⟩ := exists_search_of_rePred hS
  have hv : Nat.Primrec' fun x : List.Vector ℕ 2 => G (x.get 0) (x.get 1) :=
    Nat.Primrec'.of_prim (hG.comp (Primrec.vector_get.comp Primrec.id (Primrec.const 0))
      (Primrec.vector_get.comp Primrec.id (Primrec.const 1)))
  obtain ⟨pg, hpg⟩ := exists_computes hv (fun i => (i : ℕ)) 2 3
    ⟨fun i => by dsimp only; have := i.2; omega, by omega,
      fun i => by dsimp only; have := i.2; omega⟩
  refine ⟨(searchProg pg).compile 1 0, (searchProg pg).maxReg + 1, wellFormed_compile_top _,
    by rw [Prog.length_compile]; exact Prog.size_pos _, fun n => ?_⟩
  rw [hS' n, halts_compile_iff]
  exact (eval_searchProg_iff hpg).symm

end B0127.Machines
