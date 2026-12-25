module

public import B0127.Machines.Primrec
public import Mathlib.Computability.PartrecBasis

@[expose] public section

namespace B0127.Machines

open Function

def loopState (v : ℕ → ℕ) (o b r c y : ℕ) : ℕ → ℕ := update (update (update v o r) b c) (b + 1) y

theorem loopState_apply_succ (v : ℕ → ℕ) (o b r c y : ℕ) : loopState v o b r c y (b + 1) = y :=
  update_self _ _ _

theorem loopState_apply_self (v : ℕ → ℕ) (o b r c y : ℕ) : loopState v o b r c y b = c := by
  rw [loopState, update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self b)), update_self]

theorem loopState_apply_out (v : ℕ → ℕ) {o b : ℕ} (h : o < b) (r c y : ℕ) :
    loopState v o b r c y o = r := by
  rw [loopState, update_of_ne (by omega), update_of_ne (by omega), update_self]

theorem loopState_apply_of_ne (v : ℕ → ℕ) {o b t : ℕ} (h₁ : t ≠ b + 1) (h₂ : t ≠ b) (h₃ : t ≠ o)
    (r c y : ℕ) : loopState v o b r c y t = v t := by
  rw [loopState, update_of_ne h₁, update_of_ne h₂, update_of_ne h₃]

namespace Prog

def precLoop (o b : ℕ) (pg : Prog) : Prog :=
  .loop b (.seq (.dec b) (.seq pg (.seq (clear o) (.seq (move (b + 2) o) (.inc (b + 1))))))

def prec (r o b : ℕ) (pf pg : Prog) : Prog :=
  .seq pf (.seq (copy r b (b + 2)) (.seq (precLoop o b pg) (clear (b + 1))))

end Prog

section Prec

variable {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}

def precIns (ins : Fin (n + 1) → ℕ) (o b : ℕ) : Fin (n + 2) → ℕ :=
  Fin.cons (b + 1) (Fin.cons o fun i => ins i.succ)

theorem fresh_precIns {ins : Fin (n + 1) → ℕ} {o b : ℕ} (hF : Fresh ins o b) :
    Fresh (precIns ins o b) (b + 2) (b + 3) := by
  have hob : o < b := hF.2.1
  refine ⟨fun i => ?_, by omega, fun i => ?_⟩
  · cases i using Fin.cases with
    | zero => simp only [precIns, Fin.cons_zero]; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [precIns, Fin.cons_zero, Fin.cons_succ]; omega
      | succ i => simp only [precIns, Fin.cons_succ]; have := hF.1 i.succ; omega
  · cases i using Fin.cases with
    | zero => simp only [precIns, Fin.cons_zero]; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [precIns, Fin.cons_zero, Fin.cons_succ]; omega
      | succ i => simp only [precIns, Fin.cons_succ]; have := hF.1 i.succ; omega

theorem eval_precLoop {ins : Fin (n + 1) → ℕ} {o b : ℕ} (hF : Fresh ins o b) {pg : Prog}
    (hpg : Computes pg g (precIns ins o b) (b + 2) (b + 3)) {v : ℕ → ℕ}
    (hb : ∀ t, b ≤ t → v t = 0) {R : ℕ → ℕ}
    (hR : ∀ j, R (j + 1) = g (List.Vector.cons j (List.Vector.cons (R j)
      (List.Vector.ofFn fun i => v (ins i.succ))))) (h : ℕ) :
    ∀ k j, j + k = h → Eval (Prog.precLoop o b pg) (loopState v o b (R j) k j)
      (loopState v o b (R h) 0 h) := by
  have hob : o < b := hF.2.1
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    subst hj
    exact Eval.loopZero (loopState_apply_self _ _ _ _ _ _)
  | succ k ih =>
    intro j hj
    set u₀ := loopState v o b (R j) (k + 1) j with hu₀
    set u₁ := update u₀ b (u₀ b - 1) with hu₁
    have hu₀b : u₀ b = k + 1 := loopState_apply_self _ _ _ _ _ _
    have hu₁b : u₁ b = k := by rw [hu₁, update_self, hu₀b, Nat.add_sub_cancel]
    have hu₁s : u₁ (b + 1) = j := by
      rw [hu₁, update_of_ne (by omega), hu₀, loopState_apply_succ]
    have hu₁o : u₁ o = R j := by
      rw [hu₁, update_of_ne (by omega), hu₀, loopState_apply_out _ hob]
    have hu₁t : ∀ t, t ≠ b + 1 → t ≠ b → t ≠ o → u₁ t = v t := fun t h₁ h₂ h₃ => by
      rw [hu₁, update_of_ne h₂, hu₀, loopState_apply_of_ne _ h₁ h₂ h₃]
    have hvec : (List.Vector.ofFn fun i => u₁ (precIns ins o b i)) =
        List.Vector.cons j (List.Vector.cons (R j) (List.Vector.ofFn fun i => v (ins i.succ))) := by
      refine List.Vector.ext fun i => ?_
      rw [List.Vector.get_ofFn]
      cases i using Fin.cases with
      | zero => simpa [precIns] using hu₁s
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          simp only [precIns, Fin.cons_succ, Fin.cons_zero, List.Vector.get_cons_succ,
            List.Vector.get_cons_zero]
          exact hu₁o
        | succ i =>
          have h₁ := hF.1 i.succ
          have h₂ := hF.2.2 i.succ
          simp only [precIns, Fin.cons_succ, List.Vector.get_cons_succ, List.Vector.get_ofFn]
          exact hu₁t _ (by omega) (by omega) h₂
    have hpg' : Eval pg u₁ (update u₁ (b + 2) (R (j + 1))) := by
      have e := hpg u₁
        (by rw [hu₁t (b + 2) (by omega) (by omega) (by omega)]; exact hb (b + 2) (by omega))
        (fun t ht => by rw [hu₁t t (by omega) (by omega) (by omega)]; exact hb t (by omega))
      rwa [hvec, ← hR] at e
    set u₂ := update u₁ (b + 2) (R (j + 1)) with hu₂
    have hc := eval_clear o (u₂ o) u₂ rfl
    set u₃ := update u₂ o 0 with hu₃
    have hm := eval_move (show b + 2 ≠ o by omega) (u₃ (b + 2)) u₃ rfl
    set u₄ := update (update u₃ o (u₃ o + u₃ (b + 2))) (b + 2) 0 with hu₄
    have hi := Eval.inc (b + 1) u₄
    have e : update u₄ (b + 1) (u₄ (b + 1) + 1) = loopState v o b (R (j + 1)) k (j + 1) := by
      have h₃ : u₃ (b + 2) = R (j + 1) := by
        rw [hu₃, update_of_ne (by omega), hu₂, update_self]
      funext t
      by_cases ht₁ : t = b + 1
      · rw [ht₁, update_self, loopState_apply_succ, hu₄, update_of_ne (by omega),
          update_of_ne (by omega), hu₃, update_of_ne (by omega), hu₂, update_of_ne (by omega), hu₁s]
      rw [update_of_ne ht₁]
      by_cases ht₂ : t = b
      · rw [ht₂, loopState_apply_self, hu₄, update_of_ne (by omega), update_of_ne (by omega), hu₃,
          update_of_ne (by omega), hu₂, update_of_ne (by omega), hu₁b]
      by_cases ht₃ : t = o
      · rw [ht₃, loopState_apply_out _ hob, hu₄, update_of_ne (by omega), update_self, h₃, hu₃,
          update_self, Nat.zero_add]
      rw [loopState_apply_of_ne _ ht₁ ht₂ ht₃]
      by_cases ht₄ : t = b + 2
      · rw [ht₄, hu₄, update_self, hb (b + 2) (by omega)]
      rw [hu₄, update_of_ne ht₄, update_of_ne ht₃, hu₃, update_of_ne ht₃, hu₂, update_of_ne ht₄,
        hu₁t _ ht₁ ht₂ ht₃]
    have body := Eval.seq (Eval.dec b u₀) (Eval.seq hpg' (Eval.seq hc (Eval.seq hm hi)))
    rw [e] at body
    exact Eval.loopStep (by rw [hu₀b]; omega) body (ih (j + 1) (by omega))

theorem computes_prec {ins : Fin (n + 1) → ℕ} {o b : ℕ} (hF : Fresh ins o b) {pf pg : Prog}
    (hpf : Computes pf f (fun i => ins i.succ) o (b + 2))
    (hpg : Computes pg g (precIns ins o b) (b + 2) (b + 3)) :
    Computes (Prog.prec (ins 0) o b pf pg) (fun x : List.Vector ℕ (n + 1) =>
      Nat.rec (motive := fun _ => ℕ) (f x.tail)
      (fun y IH => g (List.Vector.cons y (List.Vector.cons IH x.tail))) x.head) ins o b := by
  intro v hv hb
  have hob : o < b := hF.2.1
  have h0 : ins 0 < b := hF.1 0
  have h0o : ins 0 ≠ o := hF.2.2 0
  simp only [List.Vector.tail_ofFn, List.Vector.head_ofFn]
  set R : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ)
    (f (List.Vector.ofFn fun i => v (ins i.succ)))
    (fun y IH => g (List.Vector.cons y (List.Vector.cons IH
      (List.Vector.ofFn fun i => v (ins i.succ))))) j with hRdef
  have hR : ∀ j, R (j + 1) = g (List.Vector.cons j (List.Vector.cons (R j)
      (List.Vector.ofFn fun i => v (ins i.succ)))) := fun j => rfl
  show Eval _ v (update v o (R (v (ins 0))))
  have h₁ : Eval pf v (update v o (R 0)) := hpf v hv fun t ht => hb t (by omega)
  have h₂ := eval_copy (v := update v o (R 0)) (Nat.ne_of_lt h0) (show ins 0 ≠ b + 2 by omega)
    (show b ≠ b + 2 by omega) (by rw [update_of_ne (by omega)]; exact hb (b + 2) (by omega))
  have e₂ : update (update v o (R 0)) b (update v o (R 0) b + update v o (R 0) (ins 0)) =
      loopState v o b (R 0) (v (ins 0)) 0 := by
    rw [update_of_ne (by omega : b ≠ o), update_of_ne h0o, hb b le_rfl, Nat.zero_add]
    funext t
    by_cases ht₁ : t = b + 1
    · rw [ht₁, loopState_apply_succ, update_of_ne (by omega), update_of_ne (by omega),
        hb (b + 1) (by omega)]
    rw [loopState, update_of_ne ht₁]
  rw [e₂] at h₂
  have h₃ := eval_precLoop hF hpg hb hR (v (ins 0)) (v (ins 0)) 0 (Nat.zero_add _)
  have h₄ := eval_clear (b + 1) _ (loopState v o b (R (v (ins 0))) 0 (v (ins 0))) rfl
  have e₄ : update (loopState v o b (R (v (ins 0))) 0 (v (ins 0))) (b + 1) 0 =
      update v o (R (v (ins 0))) := by
    funext t
    by_cases ht₁ : t = b + 1
    · rw [ht₁, update_self, update_of_ne (by omega), hb (b + 1) (by omega)]
    rw [update_of_ne ht₁]
    by_cases ht₂ : t = b
    · rw [ht₂, loopState_apply_self, update_of_ne (by omega), hb b le_rfl]
    by_cases ht₃ : t = o
    · rw [ht₃, loopState_apply_out _ hob, update_self]
    rw [loopState_apply_of_ne _ ht₁ ht₂ ht₃, update_of_ne ht₃]
  rw [e₄] at h₄
  exact Eval.seq h₁ (Eval.seq h₂ (Eval.seq h₃ h₄))

end Prec

theorem exists_computes {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∀ (ins : Fin n → ℕ) (o b : ℕ), Fresh ins o b → ∃ p, Computes p f ins o b := by
  induction hf with
  | zero => exact fun ins o b _ => ⟨_, computes_zero ins o b⟩
  | succ => exact fun ins o b hF => ⟨_, computes_succ hF⟩
  | get i => exact fun ins o b hF => ⟨_, computes_get hF i⟩
  | @comp m k f g _ _ ihf ihg =>
    intro ins o b hF
    have hob : o < b := hF.2.1
    choose pg hpg using fun i : Fin k => ihg i ins (b + i) (b + k)
      ⟨fun j => by have := hF.1 j; omega, by have := i.2; omega,
        fun j => by have := hF.1 j; omega⟩
    obtain ⟨pf, hpf⟩ := ihf (fun i => b + i) o (b + k)
      ⟨fun i => by dsimp only; have := i.2; omega, by omega, fun i => by dsimp only; omega⟩
    exact ⟨_, computes_comp hF hpg hpf⟩
  | prec _ _ ihf ihg =>
    intro ins o b hF
    have hob : o < b := hF.2.1
    obtain ⟨pf, hpf⟩ := ihf (fun i => ins i.succ) o (b + 2)
      ⟨fun i => by dsimp only; have := hF.1 i.succ; omega, by omega, fun i => hF.2.2 i.succ⟩
    obtain ⟨pg, hpg⟩ := ihg (precIns ins o b) (b + 2) (b + 3) (fresh_precIns hF)
    exact ⟨_, computes_prec hF hpf hpg⟩

end B0127.Machines
