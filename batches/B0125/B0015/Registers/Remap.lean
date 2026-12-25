module

public import B0015.Registers.Lang

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Cmd

namespace Cmd

variable {R Q R' Q' : Type}

def remap (f : R → R') (g : Q → Q') : Cmd R Q → Cmd R' Q'
  | .emit bs => .emit bs
  | .put r => .put (f r)
  | .clr r => .clr (f r)
  | .addC r c => .addC (f r) c
  | .subC r c => .subC (f r) c
  | .add r r' => .add (f r) (f r')
  | .sub r r' => .sub (f r) (f r')
  | .push q r => .push (g q) (f r)
  | .pop r q => .pop (f r) (g q)
  | .wipe q => .wipe (g q)
  | .copy q q' => .copy (g q) (g q')
  | .app q q' => .app (g q) (g q')
  | .outL q => .outL (g q)
  | .seq c₁ c₂ => .seq (remap f g c₁) (remap f g c₂)
  | .rep r b => .rep (f r) (remap f g b)
  | .each r q b => .each (f r) (g q) (remap f g b)
  | .ifZ r c₁ c₂ => .ifZ (f r) (remap f g c₁) (remap f g c₂)
  | .ifNil q c₁ c₂ => .ifNil (g q) (remap f g c₁) (remap f g c₂)
  | .eachBit c₀ c₁ => .eachBit (remap f g c₀) (remap f g c₁)

def pull (f : R → R') (g : Q → Q') (s : St R' Q') : St R Q :=
  ⟨s.regs ∘ f, s.lists ∘ g, s.inp, s.outr⟩

theorem remap_remap {R'' Q'' : Type} (f : R → R') (g : Q → Q') (f' : R' → R'') (g' : Q' → Q'') :
    ∀ c : Cmd R Q, remap f' g' (remap f g c) = remap (f' ∘ f) (g' ∘ g) c
  | .emit _ | .put _ | .clr _ | .addC _ _ | .subC _ _ | .add _ _ | .sub _ _ | .push _ _
  | .pop _ _ | .wipe _ | .copy _ _ | .app _ _ | .outL _ => rfl
  | .seq c₁ c₂ => by simp only [remap, remap_remap f g f' g' c₁, remap_remap f g f' g' c₂]
  | .rep r b => by simp only [remap, remap_remap f g f' g' b, Function.comp]
  | .each r q b => by simp only [remap, remap_remap f g f' g' b, Function.comp]
  | .ifZ r c₁ c₂ => by
      simp only [remap, remap_remap f g f' g' c₁, remap_remap f g f' g' c₂, Function.comp]
  | .ifNil q c₁ c₂ => by
      simp only [remap, remap_remap f g f' g' c₁, remap_remap f g f' g' c₂, Function.comp]
  | .eachBit c₀ c₁ => by simp only [remap, remap_remap f g f' g' c₀, remap_remap f g f' g' c₁]

theorem touches_remap (f : R → R') (g : Q → Q') (r : R) :
    ∀ c : Cmd R Q, touches r c → touches (f r) (remap f g c)
  | .emit _, h | .wipe _, h | .copy _ _, h | .app _ _, h | .outL _, h => h.elim
  | .put _, h | .clr _, h | .addC _ _, h | .subC _ _, h | .push _ _, h | .pop _ _, h => by
      simp only [touches] at h
      simp [remap, touches, h]
  | .add _ _, h | .sub _ _, h => by
      simp only [touches] at h
      rcases h with h | h <;> simp [remap, touches, h]
  | .seq c₁ c₂, h => by
      rcases h with h | h
      · exact Or.inl (touches_remap f g r c₁ h)
      · exact Or.inr (touches_remap f g r c₂ h)
  | .rep _ b, h => by
      rcases h with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (touches_remap f g r b h)
  | .each _ _ b, h => by
      rcases h with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (touches_remap f g r b h)
  | .ifZ _ c₁ c₂, h => by
      rcases h with h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (touches_remap f g r c₁ h))
      · exact Or.inr (Or.inr (touches_remap f g r c₂ h))
  | .ifNil _ c₁ c₂, h => by
      rcases h with h | h
      · exact Or.inl (touches_remap f g r c₁ h)
      · exact Or.inr (touches_remap f g r c₂ h)
  | .eachBit c₀ c₁, h => by
      rcases h with h | h
      · exact Or.inl (touches_remap f g r c₀ h)
      · exact Or.inr (touches_remap f g r c₁ h)

theorem touchesL_remap (f : R → R') (g : Q → Q') (q : Q) :
    ∀ c : Cmd R Q, touchesL q c → touchesL (g q) (remap f g c)
  | .emit _, h | .put _, h | .clr _, h | .addC _ _, h | .subC _ _, h | .add _ _, h
  | .sub _ _, h => h.elim
  | .push _ _, h | .pop _ _, h | .wipe _, h | .outL _, h => by
      simp only [touchesL] at h
      simp [remap, touchesL, h]
  | .copy _ _, h | .app _ _, h => by
      simp only [touchesL] at h
      rcases h with h | h <;> simp [remap, touchesL, h]
  | .seq c₁ c₂, h => by
      rcases h with h | h
      · exact Or.inl (touchesL_remap f g q c₁ h)
      · exact Or.inr (touchesL_remap f g q c₂ h)
  | .rep _ b, h => touchesL_remap f g q b h
  | .each _ _ b, h => by
      rcases h with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (touchesL_remap f g q b h)
  | .ifZ _ c₁ c₂, h => by
      rcases h with h | h
      · exact Or.inl (touchesL_remap f g q c₁ h)
      · exact Or.inr (touchesL_remap f g q c₂ h)
  | .ifNil _ c₁ c₂, h => by
      rcases h with h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (touchesL_remap f g q c₁ h))
      · exact Or.inr (Or.inr (touchesL_remap f g q c₂ h))
  | .eachBit c₀ c₁, h => by
      rcases h with h | h
      · exact Or.inl (touchesL_remap f g q c₀ h)
      · exact Or.inr (touchesL_remap f g q c₁ h)

theorem rdInp_to_remap (f : R → R') (g : Q → Q') : ∀ c : Cmd R Q, rdInp c → rdInp (remap f g c)
  | .emit _, h | .put _, h | .clr _, h | .addC _ _, h | .subC _ _, h | .add _ _, h
  | .sub _ _, h | .push _ _, h | .pop _ _, h | .wipe _, h | .copy _ _, h | .app _ _, h
  | .outL _, h => h.elim
  | .seq c₁ c₂, h => by
      rcases h with h | h
      · exact Or.inl (rdInp_to_remap f g c₁ h)
      · exact Or.inr (rdInp_to_remap f g c₂ h)
  | .rep _ b, h => rdInp_to_remap f g b h
  | .each _ _ b, h => rdInp_to_remap f g b h
  | .ifZ _ c₁ c₂, h | .ifNil _ c₁ c₂, h => by
      rcases h with h | h
      · exact Or.inl (rdInp_to_remap f g c₁ h)
      · exact Or.inr (rdInp_to_remap f g c₂ h)
  | .eachBit _ _, _ => trivial

theorem WF_of_remap (f : R → R') (g : Q → Q') : ∀ c : Cmd R Q, WF (remap f g c) → WF c
  | .emit _, _ | .put _, _ | .clr _, _ | .addC _ _, _ | .subC _ _, _ | .push _ _, _
  | .pop _ _, _ | .wipe _, _ | .outL _, _ => trivial
  | .add _ _, h | .sub _ _, h | .copy _ _, h | .app _ _, h => fun e => h (by rw [e])
  | .seq c₁ c₂, h => ⟨WF_of_remap f g c₁ h.1, WF_of_remap f g c₂ h.2⟩
  | .rep r b, h => ⟨WF_of_remap f g b h.1, fun t => h.2 (touches_remap f g r b t)⟩
  | .each _ q b, h => ⟨WF_of_remap f g b h.1, fun t => h.2 (touchesL_remap f g q b t)⟩
  | .ifZ _ c₁ c₂, h | .ifNil _ c₁ c₂, h => ⟨WF_of_remap f g c₁ h.1, WF_of_remap f g c₂ h.2⟩
  | .eachBit c₀ c₁, h => ⟨WF_of_remap f g c₀ h.1, WF_of_remap f g c₁ h.2.1,
      fun t => h.2.2.1 (rdInp_to_remap f g c₀ t), fun t => h.2.2.2 (rdInp_to_remap f g c₁ t)⟩

section Pull

variable [DecidableEq R] [DecidableEq Q] [DecidableEq R'] [DecidableEq Q']
variable (f : R → R') (g : Q → Q') (hf : Function.Injective f) (hg : Function.Injective g)

omit [DecidableEq Q] [DecidableEq Q'] in
include hf in
theorem pull_regs (s : St R' Q') (r : R) (v : ℕ) :
    pull f g { s with regs := Function.update s.regs (f r) v } =
      { pull f g s with regs := Function.update (pull f g s).regs r v } := by
  simp only [pull, Function.update_comp_eq_of_injective _ hf]

omit [DecidableEq R] [DecidableEq R'] in
include hg in
theorem pull_lists (s : St R' Q') (q : Q) (l : List ℕ) :
    pull f g { s with lists := Function.update s.lists (g q) l } =
      { pull f g s with lists := Function.update (pull f g s).lists q l } := by
  simp only [pull, Function.update_comp_eq_of_injective _ hg]

include hf hg in
theorem pull_both (s : St R' Q') (r : R) (v : ℕ) (q : Q) (l : List ℕ) :
    pull f g { s with
      regs := Function.update s.regs (f r) v
      lists := Function.update s.lists (g q) l } =
      { pull f g s with
        regs := Function.update (pull f g s).regs r v
        lists := Function.update (pull f g s).lists q l } := by
  simp only [pull, Function.update_comp_eq_of_injective _ hf,
    Function.update_comp_eq_of_injective _ hg]

include hf hg in
theorem eval_remap : ∀ (c : Cmd R Q) (s : St R' Q'),
    pull f g (eval (remap f g c) s) = eval c (pull f g s)
  | .emit _, _ | .put _, _ => rfl
  | .clr r, s | .addC r _, s | .subC r _, s | .add r _, s | .sub r _, s =>
      pull_regs f g hf s r _
  | .push q r, s | .wipe q, s | .copy _ q, s => pull_lists f g hg s q _
  | .pop r q, s => pull_both f g hf hg s r _ q _
  | .app q q', s => by
      simp only [remap, eval, pull, Function.update_comp_eq_of_injective _ hg]
      rfl
  | .outL q, s => by
      simp only [remap, eval, pull, Function.update_comp_eq_of_injective _ hg]
      rfl
  | .seq c₁ c₂, s => by
      simp only [remap, eval]
      rw [eval_remap c₂, eval_remap c₁]
  | .rep r b, s => by
      simp only [remap, eval]
      have key : ∀ n s, pull f g (repSem (eval (remap f g b)) (f r) n s) =
          repSem (eval b) r n (pull f g s) := by
        intro n
        induction n with
        | zero => intro s; rfl
        | succ n ih =>
            intro s
            simp only [repSem]
            rw [ih, eval_remap b, pull_regs f g hf]
      exact key _ s
  | .each r q b, s => by
      simp only [remap, eval]
      have key : ∀ (l : List ℕ) s, pull f g (eachSem (eval (remap f g b)) (f r) (g q) l s) =
          eachSem (eval b) r q l (pull f g s) := by
        intro l
        induction l with
        | nil => intro s; rfl
        | cons n ns ih =>
            intro s
            simp only [eachSem]
            rw [ih, eval_remap b, pull_both f g hf hg]
      exact key _ s
  | .ifZ r c₁ c₂, s => by
      simp only [remap, eval]
      split_ifs with h1 h2 h2
      · exact eval_remap c₁ s
      · exact absurd h1 h2
      · exact absurd h2 h1
      · exact eval_remap c₂ s
  | .ifNil q c₁ c₂, s => by
      simp only [remap, eval]
      split_ifs with h1 h2 h2
      · exact eval_remap c₁ s
      · exact absurd h1 h2
      · exact absurd h2 h1
      · exact eval_remap c₂ s
  | .eachBit c₀ c₁, s => by
      simp only [remap, eval]
      have key : ∀ (l : List Bool) s,
          pull f g (bitSem (eval (remap f g c₀)) (eval (remap f g c₁)) l s) =
            bitSem (eval c₀) (eval c₁) l (pull f g s) := by
        intro l
        induction l with
        | nil => intro s; rfl
        | cons b bs ih =>
            intro s
            simp only [bitSem]
            rw [ih]
            cases b
            · simp only [Bool.false_eq_true, ite_false]
              exact congrArg _ (eval_remap c₀ _)
            · simp only [ite_true]
              exact congrArg _ (eval_remap c₁ _)
      exact key _ s

include hf hg in
theorem cost_remap : ∀ (c : Cmd R Q) (s : St R' Q'), cost (remap f g c) s = cost c (pull f g s)
  | .emit _, _ | .put _, _ | .clr _, _ | .addC _ _, _ | .subC _ _, _ | .add _ _, _
  | .sub _ _, _ | .push _ _, _ | .pop _ _, _ | .wipe _, _ | .copy _ _, _ | .app _ _, _
  | .outL _, _ => rfl
  | .seq c₁ c₂, s => by
      simp only [remap, cost]
      rw [cost_remap c₁, cost_remap c₂, eval_remap f g hf hg c₁]
  | .rep r b, s => by
      simp only [remap, cost]
      have key : ∀ n s, repCost (eval (remap f g b)) (cost (remap f g b)) (f r) n s =
          repCost (eval b) (cost b) r n (pull f g s) := by
        intro n
        induction n with
        | zero => intro s; rfl
        | succ n ih =>
            intro s
            simp only [repCost]
            rw [ih, eval_remap f g hf hg b, cost_remap b, pull_regs f g hf]
      exact key _ s
  | .each r q b, s => by
      simp only [remap, cost]
      have key : ∀ (l : List ℕ) s,
          eachCost (eval (remap f g b)) (cost (remap f g b)) (f r) (g q) l s =
            eachCost (eval b) (cost b) r q l (pull f g s) := by
        intro l
        induction l with
        | nil => intro s; rfl
        | cons n ns ih =>
            intro s
            simp only [eachCost]
            rw [ih, eval_remap f g hf hg b, cost_remap b, pull_both f g hf hg]
            rfl
      exact key _ s
  | .ifZ r c₁ c₂, s => by
      simp only [remap, cost]
      rw [cost_remap c₁, cost_remap c₂]
      rfl
  | .ifNil q c₁ c₂, s => by
      simp only [remap, cost]
      rw [cost_remap c₁, cost_remap c₂]
      rfl
  | .eachBit c₀ c₁, s => by
      simp only [remap, cost]
      have key : ∀ (l : List Bool) s, bitCost (eval (remap f g c₀)) (eval (remap f g c₁))
          (cost (remap f g c₀)) (cost (remap f g c₁)) l s =
          bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) l (pull f g s) := by
        intro l
        induction l with
        | nil => intro s; rfl
        | cons b bs ih =>
            intro s
            simp only [bitCost]
            cases b
            · simp only [Bool.false_eq_true, ite_false]
              rw [ih, eval_remap f g hf hg c₀, cost_remap c₀]
              rfl
            · simp only [ite_true]
              rw [ih, eval_remap f g hf hg c₁, cost_remap c₁]
              rfl
      exact key _ s

end Pull

end Cmd

end B0015.Poly
