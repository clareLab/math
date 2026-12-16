import B0001.Machine.Spec
import B0001.TM2.Comp

noncomputable section

namespace B0001.Univ

open Turing B0001.FragLib

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

theorem uc_getD_ofFn {α : Type} {n : ℕ} (g : Fin n → α) (i : ℕ) (h : i < n) (d : α) :
    (List.ofFn g).getD i d = g ⟨i, h⟩ := by simp_all

theorem uc_iter_trans {α : Type} {f : α → α} {a b c : α} {m n : ℕ} (h1 : f^[m] a = b)
    (h2 : f^[n] b = c) : f^[n + m] a = c := by
  rw [Function.iterate_add_apply, h1, h2]

theorem uc_iter_one {α : Type} {f : α → α} {a b : α} (h : f a = b) : f^[1] a = b := h

theorem uc_step_jump {P : Prog} {n m : ℕ} {stk : ℕ → List ℕ} (h : P.getD n .halt = .jump m) :
    step P ⟨some n, stk⟩ = ⟨some m, stk⟩ := by
  simp only [step, h]

theorem uc_step_push {P : Prog} {n k s m : ℕ} {stk : ℕ → List ℕ}
    (h : P.getD n .halt = .push k s m) :
    step P ⟨some n, stk⟩ = ⟨some m, Function.update stk k (s :: stk k)⟩ := by
  simp only [step, h]

theorem uc_step_pop_nil {P : Prog} {n k e : ℕ} {tbl : List ℕ} {stk : ℕ → List ℕ}
    (h : P.getD n .halt = .pop k e tbl) (hk : stk k = []) :
    step P ⟨some n, stk⟩ = ⟨some e, stk⟩ := by
  simp only [step, h, hk]

theorem uc_step_pop_cons {P : Prog} {n k e : ℕ} {tbl : List ℕ} {stk : ℕ → List ℕ} {s : ℕ}
    {r : List ℕ} (h : P.getD n .halt = .pop k e tbl) (hk : stk k = s :: r) :
    step P ⟨some n, stk⟩ = ⟨some (tbl.getD s 0), Function.update stk k r⟩ := by
  simp only [step, h, hk]

theorem uc_step_halt {P : Prog} {n : ℕ} {stk : ℕ → List ℕ} (h : P.getD n .halt = .halt) :
    step P ⟨some n, stk⟩ = ⟨none, stk⟩ := by
  simp only [step, h]

theorem uc_toWord_replicate (n : ℕ) : (toWord (List.replicate n Instr.halt)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h1 : (wInstr Instr.halt).length = 1 := rfl
      rw [List.replicate_succ]
      simp only [toWord, List.flatMap_cons, List.length_append] at ih ⊢
      omega

def uc_syms (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → Set (Sigma tm.Γ)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Sigma tm.Γ)) ∪ uc_syms tm q
  | .peek _ _ q => uc_syms tm q
  | .pop _ _ q => uc_syms tm q
  | .load _ q => uc_syms tm q
  | .branch _ q₁ q₂ => uc_syms tm q₁ ∪ uc_syms tm q₂
  | .goto _ => ∅
  | .halt => ∅

theorem uc_syms_push (tm : FinTM2) (k : tm.K) (f : tm.σ → tm.Γ k)
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    uc_syms tm (.push k f q) = Set.range (fun v => (⟨k, f v⟩ : Sigma tm.Γ)) ∪ uc_syms tm q :=
  rfl

theorem uc_syms_branch (tm : FinTM2) (p : tm.σ → Bool) (q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    uc_syms tm (.branch p q₁ q₂) = uc_syms tm q₁ ∪ uc_syms tm q₂ :=
  rfl

def uc_allSyms (tm : FinTM2) : Set (Sigma tm.Γ) := ⋃ l, uc_syms tm (tm.m l)

theorem uc_syms_finite (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) : (uc_syms tm q).Finite := by
  induction q with
  | push k f q ih => rw [uc_syms_push]; exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch p q₁ q₂ ih₁ ih₂ => rw [uc_syms_branch]; exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

theorem uc_allSyms_finite (tm : FinTM2) : (uc_allSyms tm).Finite :=
  Set.finite_iUnion fun l => uc_syms_finite tm (tm.m l)

open Classical in
def uc_idx (tm : FinTM2) (p : Sigma tm.Γ) : ℕ :=
  if h : p ∈ uc_allSyms tm then
    (@Finite.equivFin (uc_allSyms tm) (uc_allSyms_finite tm).to_subtype ⟨p, h⟩ : ℕ)
  else 0

theorem uc_idx_inj (tm : FinTM2) {p p' : Sigma tm.Γ} (hp : p ∈ uc_allSyms tm)
    (hp' : p' ∈ uc_allSyms tm) (h : uc_idx tm p = uc_idx tm p') : p = p' := by
  unfold uc_idx at h
  rw [dif_pos hp, dif_pos hp'] at h
  exact congrArg Subtype.val
    ((@Finite.equivFin (uc_allSyms tm) (uc_allSyms_finite tm).to_subtype).injective (Fin.ext h))

theorem uc_idx_lt (tm : FinTM2) {p : Sigma tm.Γ} (hp : p ∈ uc_allSyms tm) :
    uc_idx tm p < Nat.card (uc_allSyms tm) := by
  unfold uc_idx
  simp_all

def uc_cost {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => uc_cost q + 1
  | .peek _ _ q => uc_cost q + 2
  | .pop _ _ q => uc_cost q + 1
  | .load _ q => uc_cost q + 1
  | .branch _ q₁ q₂ => max (uc_cost q₁) (uc_cost q₂) + 1
  | .goto _ => 1
  | .halt => 1

def uc_B (tm : FinTM2) : ℕ := Finset.univ.sup fun l : tm.Λ => uc_cost (tm.m l)

def uc_c (tm : FinTM2) : ℕ := uc_B tm + 4 * TMComp.maxPush tm + 4

open Classical in
def uc_Ss (tm : FinTM2) : Finset (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  Finset.univ.biUnion fun l => TM2.stmts₁ (tm.m l)

theorem uc_Ss_m (tm : FinTM2) (l : tm.Λ) : tm.m l ∈ uc_Ss tm := by
  classical
  unfold uc_Ss
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_self⟩

theorem uc_Ss_sub (tm : FinTM2) {q q' : TM2.Stmt tm.Γ tm.Λ tm.σ} (hq : q ∈ uc_Ss tm)
    (h : q' ∈ TM2.stmts₁ q) : q' ∈ uc_Ss tm := by
  classical
  unfold uc_Ss at *
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 hq
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_trans hl h⟩

structure uc_Data (tm : FinTM2) where
  N : ℕ
  κ : tm.K → ℕ
  code : ∀ k, tm.Γ k → ℕ
  dec : ∀ k, ℕ → Option (tm.Γ k)
  tr : ℕ → ℕ
  good : ∀ k, tm.Γ k → Prop

structure uc_Ok {tm : FinTM2} (D : uc_Data tm) : Prop where
  inj : Function.Injective D.κ
  ne1 : ∀ k, D.κ k ≠ 1
  ne2 : ∀ k, D.κ k ≠ 2
  dec_code : ∀ k γ, D.good k γ → D.dec k (D.code k γ) = some γ
  lt : ∀ k γ, D.good k γ → D.code k γ < D.N
  syms : ∀ p ∈ uc_allSyms tm, D.good p.1 p.2

abbrev uc_V {tm : FinTM2} (D : uc_Data tm) : Type :=
  ({q // q ∈ uc_Ss tm} × tm.σ × Option (Fin D.N)) ⊕
    (Option (Fin D.N) ⊕ (Option (Fin D.N) ⊕ Unit))

section Prog

variable {tm : FinTM2} (D : uc_Data tm)

def uc_addrW (w : uc_V D) : ℕ := (Fintype.equivFin (uc_V D) w : ℕ) + 1

open Classical in
def uc_addr (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) : ℕ :=
  if h : q ∈ uc_Ss tm then uc_addrW D (.inl (⟨q, h⟩, v, none)) else 0

open Classical in
def uc_addrR (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (s : Fin D.N) : ℕ :=
  if h : q ∈ uc_Ss tm then uc_addrW D (.inl (⟨q, h⟩, v, some s)) else 0

def uc_aA : ℕ := uc_addrW D (.inr (.inl none))

def uc_aB : ℕ := uc_addrW D (.inr (.inr (.inl none)))

def uc_aH : ℕ := uc_addrW D (.inr (.inr (.inr ())))

def uc_main (v : tm.σ) : TM2.Stmt tm.Γ tm.Λ tm.σ → Instr
  | .push k f q => .push (D.κ k) (D.code k (f v)) (uc_addr D q v)
  | .peek k f q => .pop (D.κ k) (uc_addr D q (f v none))
      (List.ofFn fun s : Fin D.N => uc_addrR D (.peek k f q) v s)
  | .pop k f q => .pop (D.κ k) (uc_addr D q (f v none))
      (List.ofFn fun s : Fin D.N => uc_addr D q (f v (D.dec k s)))
  | .load a q => .jump (uc_addr D q (a v))
  | .branch p q₁ q₂ => .jump (uc_addr D (cond (p v) q₁ q₂) v)
  | .goto g => .jump (uc_addr D (tm.m (g v)) v)
  | .halt => .jump (uc_aA D)

def uc_repush (v : tm.σ) (s : Fin D.N) : TM2.Stmt tm.Γ tm.Λ tm.σ → Instr
  | .peek k f q => .push (D.κ k) s (uc_addr D q (f v (D.dec k s)))
  | _ => .halt

def uc_instr : uc_V D → Instr
  | .inl (q, v, none) => uc_main D v q.1
  | .inl (q, v, some s) => uc_repush D v s q.1
  | .inr (.inl none) =>
      .pop (D.κ tm.k₁) (uc_aB D) (List.ofFn fun s : Fin D.N => uc_addrW D (.inr (.inl (some s))))
  | .inr (.inl (some s)) => .push 2 s (uc_aA D)
  | .inr (.inr (.inl none)) =>
      .pop 2 (uc_aH D) (List.ofFn fun s : Fin D.N => uc_addrW D (.inr (.inr (.inl (some s)))))
  | .inr (.inr (.inl (some s))) => .push 1 (D.tr s) (uc_aB D)
  | .inr (.inr (.inr _)) => .halt

def uc_core : List Instr :=
  List.ofFn fun i : Fin (Fintype.card (uc_V D)) => uc_instr D ((Fintype.equivFin (uc_V D)).symm i)

def uc_prog (pad : ℕ) : Prog :=
  .jump (uc_addr D (tm.m tm.main) tm.initialState) :: (uc_core D ++ List.replicate pad .halt)

theorem uc_prog_getD (pad : ℕ) (w : uc_V D) :
    (uc_prog D pad).getD (uc_addrW D w) .halt = uc_instr D w := by
  have hlt : ((Fintype.equivFin (uc_V D)) w : ℕ) < (uc_core D).length := by
    rw [uc_core, List.length_ofFn]
    exact Fin.is_lt _
  rw [uc_addrW, uc_prog, List.getD_cons_succ, List.getD_append _ _ _ _ hlt,
    List.getD_eq_getElem _ _ hlt]
  simp only [uc_core, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

theorem uc_prog_getD0 (pad : ℕ) :
    (uc_prog D pad).getD 0 .halt = .jump (uc_addr D (tm.m tm.main) tm.initialState) := by rfl

theorem uc_getD_main (pad : ℕ) {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (hq : q ∈ uc_Ss tm) (v : tm.σ) :
    (uc_prog D pad).getD (uc_addr D q v) .halt = uc_main D v q := by
  have e : uc_addr D q v = uc_addrW D (.inl (⟨q, hq⟩, v, none)) := dif_pos hq
  rw [e]
  exact uc_prog_getD D pad _

theorem uc_getD_repush (pad : ℕ) {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (hq : q ∈ uc_Ss tm) (v : tm.σ)
    (s : Fin D.N) : (uc_prog D pad).getD (uc_addrR D q v s) .halt = uc_repush D v s q := by
  have e : uc_addrR D q v s = uc_addrW D (.inl (⟨q, hq⟩, v, some s)) := dif_pos hq
  rw [e]
  exact uc_prog_getD D pad _

theorem uc_getD_aA (pad : ℕ) : (uc_prog D pad).getD (uc_aA D) .halt =
    .pop (D.κ tm.k₁) (uc_aB D) (List.ofFn fun s : Fin D.N => uc_addrW D (.inr (.inl (some s)))) :=
  uc_prog_getD D pad _

theorem uc_getD_A (pad : ℕ) (s : Fin D.N) :
    (uc_prog D pad).getD (uc_addrW D (.inr (.inl (some s)))) .halt = .push 2 s (uc_aA D) :=
  uc_prog_getD D pad _

theorem uc_getD_aB (pad : ℕ) : (uc_prog D pad).getD (uc_aB D) .halt =
    .pop 2 (uc_aH D)
      (List.ofFn fun s : Fin D.N => uc_addrW D (.inr (.inr (.inl (some s))))) :=
  uc_prog_getD D pad _

theorem uc_getD_B (pad : ℕ) (s : Fin D.N) :
    (uc_prog D pad).getD (uc_addrW D (.inr (.inr (.inl (some s))))) .halt =
      .push 1 (D.tr s) (uc_aB D) :=
  uc_prog_getD D pad _

theorem uc_getD_aH (pad : ℕ) : (uc_prog D pad).getD (uc_aH D) .halt = .halt :=
  uc_prog_getD D pad _

def uc_rel (S : ∀ k, List (tm.Γ k)) (stk : ℕ → List ℕ) : Prop :=
  (∀ k, stk (D.κ k) = (S k).map (D.code k)) ∧ (∀ k, ∀ γ ∈ S k, D.good k γ) ∧ stk 1 = [] ∧
    stk 2 = []

def uc_pc (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : Option ℕ :=
  match c.l with
  | some l => some (uc_addr D (tm.m l) c.var)
  | none => some (uc_aA D)

end Prog

section Sim

variable {tm : FinTM2} {D : uc_Data tm}

theorem uc_rel_update (hD : uc_Ok D) {S : ∀ k, List (tm.Γ k)} {stk : ℕ → List ℕ}
    (hR : uc_rel D S stk) (k : tm.K) (l : List (tm.Γ k)) (hl : ∀ γ ∈ l, D.good k γ) :
    uc_rel D (Function.update S k l) (Function.update stk (D.κ k) (l.map (D.code k))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hR
  refine ⟨fun k' => ?_, fun k' γ hγ => ?_, ?_, ?_⟩
  · by_cases h : k' = k
    · grind
    · rw [Function.update_of_ne (fun e => h (hD.inj e)), Function.update_of_ne h]
      exact h1 k'
  · grind
  · rw [Function.update_of_ne (Ne.symm (hD.ne1 k))]
    exact h3
  · rw [Function.update_of_ne (Ne.symm (hD.ne2 k))]
    exact h4

theorem uc_sim (hD : uc_Ok D) (pad : ℕ) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    q ∈ uc_Ss tm → uc_syms tm q ⊆ uc_allSyms tm →
    ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (stk : ℕ → List ℕ), uc_rel D S stk →
    ∃ n stk', n ≤ uc_cost q ∧
      (step (uc_prog D pad))^[n] ⟨some (uc_addr D q v), stk⟩ =
        ⟨uc_pc D (TM2.stepAux q v S), stk'⟩ ∧
      uc_rel D (TM2.stepAux q v S).stk stk' := by
  induction q with
  | push k f q ih =>
      intro hq hs v S stk hR
      have hq' : q ∈ uc_Ss tm := uc_Ss_sub tm hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      rw [uc_syms_push] at hs
      have hs' : uc_syms tm q ⊆ uc_allSyms tm := fun p hp => hs (Or.inr hp)
      have hg : D.good k (f v) := hD.syms ⟨k, f v⟩ (hs (Or.inl ⟨v, rfl⟩))
      have hR' := uc_rel_update hD hR k (f v :: S k) (by
        intro γ hγ
        rcases List.mem_cons.1 hγ with h | h
        · rw [h]; exact hg
        · exact hR.2.1 k γ h)
      obtain ⟨n, stk', hn, hrun, hrel⟩ := ih hq' hs' v _ _ hR'
      refine ⟨n + 1, stk', by show n + 1 ≤ uc_cost q + 1; omega, ?_, hrel⟩
      rw [Function.iterate_succ_apply, uc_step_push (uc_getD_main D pad hq v)]
      have e : D.code k (f v) :: stk (D.κ k) = (f v :: S k).map (D.code k) := by
        rw [hR.1 k, List.map_cons]
      simp_all
  | peek k f q ih =>
      intro hq hs v S stk hR
      have hq' : q ∈ uc_Ss tm := uc_Ss_sub tm hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      have hs' : uc_syms tm q ⊆ uc_allSyms tm := hs
      have hmain := uc_getD_main D pad hq v
      cases hSk : S k with
      | nil =>
          have hstk : stk (D.κ k) = [] := by rw [hR.1 k, hSk, List.map_nil]
          obtain ⟨n, stk', hn, hrun, hrel⟩ := ih hq' hs' (f v none) S stk hR
          have e : TM2.stepAux (.peek k f q) v S = TM2.stepAux q (f v none) S := by simp_all
          refine ⟨n + 1, stk', by show n + 1 ≤ uc_cost q + 2; omega, ?_, by rw [e]; exact hrel⟩
          rw [Function.iterate_succ_apply, uc_step_pop_nil hmain hstk, e]
          exact hrun
      | cons γ r =>
          have hstk : stk (D.κ k) = D.code k γ :: r.map (D.code k) := by
            rw [hR.1 k, hSk, List.map_cons]
          have hgγ : D.good k γ := hR.2.1 k γ (by rw [hSk]; simp)
          have hlt := hD.lt k γ hgγ
          obtain ⟨n, stk', hn, hrun, hrel⟩ := ih hq' hs' (f v (some γ)) S stk hR
          have e : TM2.stepAux (.peek k f q) v S = TM2.stepAux q (f v (some γ)) S := by simp_all
          have h1 : step (uc_prog D pad) ⟨some (uc_addr D (.peek k f q) v), stk⟩ =
              ⟨some (uc_addrR D (.peek k f q) v ⟨D.code k γ, hlt⟩),
                Function.update stk (D.κ k) (r.map (D.code k))⟩ := by
            rw [uc_step_pop_cons hmain hstk, uc_getD_ofFn _ _ hlt]
          have h2 : step (uc_prog D pad) ⟨some (uc_addrR D (.peek k f q) v ⟨D.code k γ, hlt⟩),
                Function.update stk (D.κ k) (r.map (D.code k))⟩ =
              ⟨some (uc_addr D q (f v (some γ))), stk⟩ := by
            rw [uc_step_push (uc_getD_repush D pad hq v _)]
            simp only [Function.update_self, Function.update_idem, hD.dec_code k γ hgγ]
            rw [← hstk, Function.update_eq_self]
          refine ⟨n + 2, stk', by show n + 2 ≤ uc_cost q + 2; omega, ?_, by rw [e]; exact hrel⟩
          simp_all
  | pop k f q ih =>
      intro hq hs v S stk hR
      have hq' : q ∈ uc_Ss tm := uc_Ss_sub tm hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      have hs' : uc_syms tm q ⊆ uc_allSyms tm := hs
      have hmain := uc_getD_main D pad hq v
      cases hSk : S k with
      | nil =>
          have hstk : stk (D.κ k) = [] := by rw [hR.1 k, hSk, List.map_nil]
          obtain ⟨n, stk', hn, hrun, hrel⟩ := ih hq' hs' (f v none) S stk hR
          have hS : Function.update S k [] = S := Function.update_eq_self_iff.2 hSk.symm
          have e : TM2.stepAux (.pop k f q) v S = TM2.stepAux q (f v none) S := by
            rw [show TM2.stepAux (.pop k f q) v S =
                TM2.stepAux q (f v (S k).head?) (Function.update S k (S k).tail) from rfl,
              hSk, List.head?_nil, List.tail_nil, hS]
          refine ⟨n + 1, stk', by show n + 1 ≤ uc_cost q + 1; omega, ?_, by rw [e]; exact hrel⟩
          rw [Function.iterate_succ_apply, uc_step_pop_nil hmain hstk, e]
          exact hrun
      | cons γ r =>
          have hstk : stk (D.κ k) = D.code k γ :: r.map (D.code k) := by
            rw [hR.1 k, hSk, List.map_cons]
          have hgγ : D.good k γ := hR.2.1 k γ (by rw [hSk]; simp)
          have hlt := hD.lt k γ hgγ
          have hR' := uc_rel_update hD hR k r (fun γ' hγ' =>
            hR.2.1 k γ' (by rw [hSk]; exact List.mem_cons.2 (Or.inr hγ')))
          obtain ⟨n, stk', hn, hrun, hrel⟩ := ih hq' hs' (f v (some γ)) _ _ hR'
          have e : TM2.stepAux (.pop k f q) v S =
              TM2.stepAux q (f v (some γ)) (Function.update S k r) := by simp_all
          refine ⟨n + 1, stk', by show n + 1 ≤ uc_cost q + 1; omega, ?_, by rw [e]; exact hrel⟩
          rw [Function.iterate_succ_apply, uc_step_pop_cons hmain hstk, uc_getD_ofFn _ _ hlt]
          simp only [hD.dec_code k γ hgγ]
          simp_all
  | load a q ih =>
      intro hq hs v S stk hR
      have hq' : q ∈ uc_Ss tm := uc_Ss_sub tm hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      have hs' : uc_syms tm q ⊆ uc_allSyms tm := hs
      obtain ⟨n, stk', hn, hrun, hrel⟩ := ih hq' hs' (a v) S stk hR
      refine ⟨n + 1, stk', by show n + 1 ≤ uc_cost q + 1; omega, ?_, hrel⟩
      rw [Function.iterate_succ_apply, uc_step_jump (uc_getD_main D pad hq v)]
      exact hrun
  | branch p q₁ q₂ ih₁ ih₂ =>
      intro hq hs v S stk hR
      have hq₁ : q₁ ∈ uc_Ss tm := uc_Ss_sub tm hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      have hq₂ : q₂ ∈ uc_Ss tm := uc_Ss_sub tm hq (by simp [TM2.stmts₁, TM2.stmts₁_self])
      rw [uc_syms_branch] at hs
      have hs₁ : uc_syms tm q₁ ⊆ uc_allSyms tm := fun x hx => hs (Or.inl hx)
      have hs₂ : uc_syms tm q₂ ⊆ uc_allSyms tm := fun x hx => hs (Or.inr hx)
      have hmain := uc_getD_main D pad hq v
      have hm₁ := le_max_left (uc_cost q₁) (uc_cost q₂)
      have hm₂ := le_max_right (uc_cost q₁) (uc_cost q₂)
      cases hp : p v with
      | false =>
          obtain ⟨n, stk', hn, hrun, hrel⟩ := ih₂ hq₂ hs₂ v S stk hR
          have e : TM2.stepAux (.branch p q₁ q₂) v S = TM2.stepAux q₂ v S := by
            rw [show TM2.stepAux (.branch p q₁ q₂) v S =
                cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S) from rfl, hp, cond_false]
          refine ⟨n + 1, stk',
            by show n + 1 ≤ max (uc_cost q₁) (uc_cost q₂) + 1; omega, ?_, by rw [e]; exact hrel⟩
          rw [Function.iterate_succ_apply, uc_step_jump hmain, hp, cond_false, e]
          exact hrun
      | true =>
          obtain ⟨n, stk', hn, hrun, hrel⟩ := ih₁ hq₁ hs₁ v S stk hR
          have e : TM2.stepAux (.branch p q₁ q₂) v S = TM2.stepAux q₁ v S := by
            rw [show TM2.stepAux (.branch p q₁ q₂) v S =
                cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S) from rfl, hp, cond_true]
          refine ⟨n + 1, stk',
            by show n + 1 ≤ max (uc_cost q₁) (uc_cost q₂) + 1; omega, ?_, by rw [e]; exact hrel⟩
          rw [Function.iterate_succ_apply, uc_step_jump hmain, hp, cond_true, e]
          exact hrun
  | goto g =>
      intro hq _ v S stk hR
      refine ⟨1, stk, le_refl _, ?_, hR⟩
      exact uc_iter_one (uc_step_jump (uc_getD_main D pad hq v))
  | halt =>
      intro hq _ v S stk hR
      refine ⟨1, stk, le_refl _, ?_, hR⟩
      exact uc_iter_one (uc_step_jump (uc_getD_main D pad hq v))

theorem uc_run (hD : uc_Ok D) (pad : ℕ) (c₀ : TM2.Cfg tm.Γ tm.Λ tm.σ) (stk₀ : ℕ → List ℕ)
    (h₀ : uc_rel D c₀.stk stk₀) (s : ℕ) : ∀ (c : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[s] (some c₀) = some c →
      ∃ n stk', n ≤ uc_B tm * s ∧
        (step (uc_prog D pad))^[n] ⟨uc_pc D c₀, stk₀⟩ = ⟨uc_pc D c, stk'⟩ ∧
        uc_rel D c.stk stk' := by
  induction s with
  | zero =>
      simp_all
  | succ s ih =>
      intro c h
      rw [Function.iterate_succ_apply'] at h
      cases hc : (flip bind (TM2.step tm.m))^[s] (some c₀) with
      | none =>
          rw [hc] at h
          exact absurd h (by simp [flip])
      | some c' =>
          rw [hc] at h
          obtain ⟨n, stk', hn, hrun, hrel⟩ := ih c' hc
          obtain ⟨l', v', S'⟩ := c'
          cases l' with
          | none => exact absurd h (by simp [flip, TM2.step])
          | some l =>
              have hc2 : TM2.stepAux (tm.m l) v' S' = c := Option.some.inj h
              subst hc2
              obtain ⟨n₂, stk'', hn₂, hrun₂, hrel₂⟩ := uc_sim hD pad (tm.m l) (uc_Ss_m tm l)
                (Set.subset_iUnion (fun l => uc_syms tm (tm.m l)) l) v' S' stk' hrel
              have hB : uc_cost (tm.m l) ≤ uc_B tm :=
                Finset.le_sup (f := fun l => uc_cost (tm.m l)) (Finset.mem_univ l)
              refine ⟨n₂ + n, stk'', ?_, uc_iter_trans hrun hrun₂, hrel₂⟩
              grind

theorem uc_loopA (hD : uc_Ok D) (pad : ℕ) : ∀ (l acc : List ℕ) (stk : ℕ → List ℕ),
    stk (D.κ tm.k₁) = l → stk 2 = acc → (∀ s ∈ l, s < D.N) →
    ∃ stk', (step (uc_prog D pad))^[2 * l.length] ⟨some (uc_aA D), stk⟩ =
        ⟨some (uc_aA D), stk'⟩ ∧
      stk' (D.κ tm.k₁) = [] ∧ stk' 2 = l.reverse ++ acc ∧ stk' 1 = stk 1
  | [], acc, stk, h1, h2, _ => ⟨stk, rfl, h1, by rw [h2]; rfl, rfl⟩
  | s :: r, acc, stk, h1, h2, hlt => by
      have hs : s < D.N := hlt s (by simp)
      have e1 : step (uc_prog D pad) ⟨some (uc_aA D), stk⟩ =
          ⟨some (uc_addrW D (.inr (.inl (some ⟨s, hs⟩)))), Function.update stk (D.κ tm.k₁) r⟩ := by
        rw [uc_step_pop_cons (uc_getD_aA D pad) h1, uc_getD_ofFn _ _ hs]
      have e2 : step (uc_prog D pad) ⟨some (uc_addrW D (.inr (.inl (some ⟨s, hs⟩)))),
            Function.update stk (D.κ tm.k₁) r⟩ =
          ⟨some (uc_aA D), Function.update (Function.update stk (D.κ tm.k₁) r) 2 (s :: acc)⟩ := by
        rw [uc_step_push (uc_getD_A D pad _), Function.update_of_ne (hD.ne2 tm.k₁).symm, h2]
      obtain ⟨stk', hrun, h1', h2', h3'⟩ := uc_loopA hD pad r (s :: acc)
        (Function.update (Function.update stk (D.κ tm.k₁) r) 2 (s :: acc))
        (by rw [Function.update_of_ne (hD.ne2 tm.k₁), Function.update_self])
        (by rw [Function.update_self])
        (fun s' hs' => hlt s' (List.mem_cons.2 (Or.inr hs')))
      refine ⟨stk', ?_, h1', ?_, ?_⟩
      · have e : 2 * (s :: r).length = 2 * r.length + 1 + 1 := by rfl
        rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply, e1, e2, hrun]
      · simp_all
      · rw [h3', Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
          Function.update_of_ne (hD.ne1 tm.k₁).symm]

theorem uc_loopB (pad : ℕ) : ∀ (l acc : List ℕ) (stk : ℕ → List ℕ),
    stk 2 = l → stk 1 = acc → (∀ s ∈ l, s < D.N) →
    ∃ stk', (step (uc_prog D pad))^[2 * l.length] ⟨some (uc_aB D), stk⟩ =
        ⟨some (uc_aB D), stk'⟩ ∧
      stk' 2 = [] ∧ stk' 1 = (l.map D.tr).reverse ++ acc
  | [], acc, stk, h1, h2, _ => ⟨stk, rfl, h1, by rw [h2]; rfl⟩
  | s :: r, acc, stk, h1, h2, hlt => by
      have hs : s < D.N := hlt s (by simp)
      have e1 : step (uc_prog D pad) ⟨some (uc_aB D), stk⟩ =
          ⟨some (uc_addrW D (.inr (.inr (.inl (some ⟨s, hs⟩))))), Function.update stk 2 r⟩ := by
        rw [uc_step_pop_cons (uc_getD_aB D pad) h1, uc_getD_ofFn _ _ hs]
      have e2 : step (uc_prog D pad) ⟨some (uc_addrW D (.inr (.inr (.inl (some ⟨s, hs⟩))))),
            Function.update stk 2 r⟩ =
          ⟨some (uc_aB D), Function.update (Function.update stk 2 r) 1 (D.tr s :: acc)⟩ := by
        rw [uc_step_push (uc_getD_B D pad _), Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), h2]
      obtain ⟨stk', hrun, h1', h2'⟩ := uc_loopB pad r (D.tr s :: acc)
        (Function.update (Function.update stk 2 r) 1 (D.tr s :: acc))
        (by rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 1), Function.update_self])
        (by rw [Function.update_self])
        (fun s' hs' => hlt s' (List.mem_cons.2 (Or.inr hs')))
      refine ⟨stk', ?_, h1', ?_⟩
      · have e : 2 * (s :: r).length = 2 * r.length + 1 + 1 := by rfl
        rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply, e1, e2, hrun]
      simp_all

theorem uc_out (hD : uc_Ok D) (pad : ℕ) (l : List ℕ) (stk : ℕ → List ℕ)
    (h1 : stk (D.κ tm.k₁) = l) (h2 : stk 2 = []) (h3 : stk 1 = []) (hlt : ∀ s ∈ l, s < D.N) :
    ∃ stk', (step (uc_prog D pad))^[4 * l.length + 3] ⟨some (uc_aA D), stk⟩ = ⟨none, stk'⟩ ∧
      stk' 1 = l.map D.tr := by
  obtain ⟨sA, hA, hA1, hA2, hA3⟩ := uc_loopA hD pad l [] stk h1 h2 hlt
  have hB0 : step (uc_prog D pad) ⟨some (uc_aA D), sA⟩ = ⟨some (uc_aB D), sA⟩ :=
    uc_step_pop_nil (uc_getD_aA D pad) hA1
  obtain ⟨sB, hB, hB2, hB1⟩ := uc_loopB pad l.reverse [] sA (by rw [hA2, List.append_nil])
    (by rw [hA3, h3]) (fun s hs => hlt s (List.mem_reverse.1 hs))
  have hH0 : step (uc_prog D pad) ⟨some (uc_aB D), sB⟩ = ⟨some (uc_aH D), sB⟩ :=
    uc_step_pop_nil (uc_getD_aB D pad) hB2
  have hH1 : step (uc_prog D pad) ⟨some (uc_aH D), sB⟩ = ⟨none, sB⟩ :=
    uc_step_halt (uc_getD_aH D pad)
  rw [List.length_reverse] at hB
  refine ⟨sB, ?_, ?_⟩
  · have e : 4 * l.length + 3 = 1 + (1 + (2 * l.length + (1 + 2 * l.length))) := by omega
    rw [e]
    exact uc_iter_trans (uc_iter_trans (uc_iter_trans (uc_iter_trans hA (uc_iter_one hB0)) hB)
      (uc_iter_one hH0)) (uc_iter_one hH1)
  · rw [hB1, List.append_nil, List.map_reverse, List.reverse_reverse]

end Sim

def uc_stk0 (e : List ℕ) : ℕ → List ℕ := fun k => if k = 0 then e else []

theorem uc_init_eq (e : List ℕ) : init e = ⟨some 0, uc_stk0 e⟩ := rfl

theorem uc_initStk_k0 (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (TMComp.initCfg tm s).stk tm.k₀ = s := by
  simp [TMComp.initCfg, initList]

theorem uc_initStk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₀)) {k : tm.K} (h : k ≠ tm.k₀) :
    (TMComp.initCfg tm s).stk k = [] := by
  simp [TMComp.initCfg, initList, h]

theorem uc_correct_gen {tm : FinTM2} {D : uc_Data tm} (hD : uc_Ok D) {E F : Type} (ei : E → ℕ)
    (fi : F → ℕ) (eIn : tm.Γ tm.k₀ ≃ E) (eOut : tm.Γ tm.k₁ ≃ F) (hκ0 : D.κ tm.k₀ = 0)
    (hcode0 : ∀ γ, D.code tm.k₀ γ = ei (eIn γ)) (hgood0 : ∀ γ, D.good tm.k₀ γ)
    (htr : ∀ γ, D.good tm.k₁ γ → D.tr (D.code tm.k₁ γ) = fi (eOut γ))
    (x : List E) (y : List F) (t : ℕ)
    (h : TM2OutputsInTime tm (x.map eIn.symm) (some (y.map eOut.symm)) t) :
    HaltsWithin (uc_prog D (uc_c tm)) (x.map ei) (uc_c tm * (t + x.length + 1)) (y.map fi) := by
  have h0 : uc_rel D (TMComp.initCfg tm (x.map eIn.symm)).stk (uc_stk0 (x.map ei)) := by
    refine ⟨fun k => ?_, fun k γ hγ => ?_, by simp [uc_stk0], by simp [uc_stk0]⟩
    · by_cases hk : k = tm.k₀
      · subst hk
        rw [uc_initStk_k0, hκ0]
        simp [uc_stk0, List.map_map, Function.comp_def, hcode0]
      · have hne : D.κ k ≠ 0 := fun e => hk (hD.inj (e.trans hκ0.symm))
        rw [uc_initStk_ne tm _ hk]
        simp [uc_stk0, hne]
    · by_cases hk : k = tm.k₀
      · grind
      · rw [uc_initStk_ne tm _ hk] at hγ
        simp at hγ
  have hs0 : step (uc_prog D (uc_c tm)) (init (x.map ei)) =
      ⟨uc_pc D (TMComp.initCfg tm (x.map eIn.symm)), uc_stk0 (x.map ei)⟩ := by rfl
  have hev : (flip bind (TM2.step tm.m))^[h.steps] (some (TMComp.initCfg tm (x.map eIn.symm))) =
      some (TMComp.haltCfg tm (y.map eOut.symm)) := h.evals_in_steps
  obtain ⟨n₁, stk₁, hn₁, hrun₁, hrel₁⟩ := uc_run hD (uc_c tm) _ _ h0 h.steps _ hev
  have hk1 : stk₁ (D.κ tm.k₁) = (y.map eOut.symm).map (D.code tm.k₁) := by
    rw [hrel₁.1, TMComp.halt₁_out]
  have hg1 : ∀ γ ∈ y.map eOut.symm, D.good tm.k₁ γ := fun γ hγ =>
    hrel₁.2.1 tm.k₁ γ (by rw [TMComp.halt₁_out]; exact hγ)
  obtain ⟨stk₂, hrun₂, hout⟩ := uc_out hD (uc_c tm) ((y.map eOut.symm).map (D.code tm.k₁)) stk₁
    hk1 hrel₁.2.2.2 hrel₁.2.2.1 (fun s hs => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hs
      exact hD.lt _ γ (hg1 γ hγ))
  have htot := uc_iter_trans (uc_iter_trans (uc_iter_one hs0) hrun₁) hrun₂
  have hy : stk₂ 1 = y.map fi := by simp_all
  have hHW : HaltsWithin (uc_prog D (uc_c tm)) (x.map ei)
      (4 * ((y.map eOut.symm).map (D.code tm.k₁)).length + 3 + (n₁ + 1)) (y.map fi) := by
    unfold HaltsWithin runFor
    simp_all
  refine hHW.mono ?_
  have hlen := TMComp.iter_len tm h.steps _ _ hev tm.k₁
  rw [TMComp.halt₁_out] at hlen
  have hin := TMComp.init_len tm (x.map eIn.symm) tm.k₁
  have hst : h.steps ≤ t := h.steps_le_m
  have hmp := Nat.mul_le_mul_left (TMComp.maxPush tm) hst
  have hBt := Nat.mul_le_mul_left (uc_B tm) hst
  simp only [List.length_map] at hlen hin ⊢
  have expand : uc_c tm * (t + x.length + 1) = uc_B tm * t + 4 * (TMComp.maxPush tm * t) +
      (uc_B tm * (x.length + 1) + 4 * TMComp.maxPush tm * (x.length + 1) + 4 * t +
        4 * x.length + 4) := by
    unfold uc_c
    ring
  omega

section Numbering

variable (tm : FinTM2) {E F : Type} (ei : E → ℕ) (eIn : tm.Γ tm.k₀ ≃ E) (fi : F → ℕ)
  (eOut : tm.Γ tm.k₁ ≃ F)

def uc_κ (k : tm.K) : ℕ := if k = tm.k₀ then 0 else (Fintype.equivFin tm.K k : ℕ) + 3

def uc_code (k : tm.K) (γ : tm.Γ k) : ℕ :=
  if h : k = tm.k₀ then ei (eIn (cast (congrArg tm.Γ h) γ)) else uc_idx tm ⟨k, γ⟩

def uc_good (k : tm.K) (γ : tm.Γ k) : Prop := k = tm.k₀ ∨ (⟨k, γ⟩ : Sigma tm.Γ) ∈ uc_allSyms tm

def uc_N : ℕ := (Finset.univ.sup fun γ : tm.Γ tm.k₀ => ei (eIn γ)) + Nat.card (uc_allSyms tm) + 1

open Classical in
def uc_dec (k : tm.K) (s : ℕ) : Option (tm.Γ k) :=
  if h : ∃ γ, uc_good tm k γ ∧ uc_code tm ei eIn k γ = s then some h.choose else none

def uc_tr (s : ℕ) : ℕ :=
  match uc_dec tm ei eIn tm.k₁ s with
  | some γ => fi (eOut γ)
  | none => 0

def uc_D : uc_Data tm where
  N := uc_N tm ei eIn
  κ := uc_κ tm
  code := uc_code tm ei eIn
  dec := uc_dec tm ei eIn
  tr := uc_tr tm ei eIn fi eOut
  good := uc_good tm

theorem uc_κ_k0 : uc_κ tm tm.k₀ = 0 := by simp [uc_κ]

theorem uc_κ_ne1 (k : tm.K) : uc_κ tm k ≠ 1 := by
  unfold uc_κ
  split_ifs <;> omega

theorem uc_κ_ne2 (k : tm.K) : uc_κ tm k ≠ 2 := by
  unfold uc_κ
  split_ifs <;> omega

theorem uc_κ_inj : Function.Injective (uc_κ tm) := by
  intro a b h
  unfold uc_κ at h
  by_cases ha : a = tm.k₀ <;> by_cases hb : b = tm.k₀
  · rw [ha, hb]
  · simp_all
  · simp_all
  · rw [if_neg ha, if_neg hb] at h
    exact (Fintype.equivFin tm.K).injective (Fin.ext (by omega))

theorem uc_code_k0 (γ : tm.Γ tm.k₀) : uc_code tm ei eIn tm.k₀ γ = ei (eIn γ) := by
  simp [uc_code]

theorem uc_code_inj (hei : Function.Injective ei) {k : tm.K} {γ γ' : tm.Γ k}
    (hg : uc_good tm k γ) (hg' : uc_good tm k γ')
    (h : uc_code tm ei eIn k γ = uc_code tm ei eIn k γ') : γ = γ' := by
  by_cases hk : k = tm.k₀
  · subst hk
    rw [uc_code_k0, uc_code_k0] at h
    exact eIn.injective (hei h)
  · simp only [uc_code, dif_neg hk] at h
    have := uc_idx_inj tm (hg.resolve_left hk) (hg'.resolve_left hk) h
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2

theorem uc_dec_code (hei : Function.Injective ei) {k : tm.K} {γ : tm.Γ k} (hg : uc_good tm k γ) :
    uc_dec tm ei eIn k (uc_code tm ei eIn k γ) = some γ := by
  have hex : ∃ γ', uc_good tm k γ' ∧ uc_code tm ei eIn k γ' = uc_code tm ei eIn k γ :=
    ⟨γ, hg, rfl⟩
  rw [uc_dec, dif_pos hex]
  exact congrArg some (uc_code_inj tm ei eIn hei hex.choose_spec.1 hg hex.choose_spec.2)

theorem uc_code_lt {k : tm.K} {γ : tm.Γ k} (hg : uc_good tm k γ) :
    uc_code tm ei eIn k γ < uc_N tm ei eIn := by
  unfold uc_N
  by_cases hk : k = tm.k₀
  · subst hk
    rw [uc_code_k0]
    have : ei (eIn γ) ≤ Finset.univ.sup fun γ : tm.Γ tm.k₀ => ei (eIn γ) :=
      Finset.le_sup (f := fun γ : tm.Γ tm.k₀ => ei (eIn γ)) (Finset.mem_univ γ)
    omega
  · simp only [uc_code, dif_neg hk]
    have := uc_idx_lt tm (hg.resolve_left hk)
    omega

theorem uc_tr_code (hei : Function.Injective ei) {γ : tm.Γ tm.k₁} (hg : uc_good tm tm.k₁ γ) :
    uc_tr tm ei eIn fi eOut (uc_code tm ei eIn tm.k₁ γ) = fi (eOut γ) := by
  unfold uc_tr
  rw [uc_dec_code tm ei eIn hei hg]

theorem uc_D_ok (hei : Function.Injective ei) : uc_Ok (uc_D tm ei eIn fi eOut) where
  inj := uc_κ_inj tm
  ne1 := uc_κ_ne1 tm
  ne2 := uc_κ_ne2 tm
  dec_code := fun _ _ hg => uc_dec_code tm ei eIn hei hg
  lt := fun _ _ hg => uc_code_lt tm ei eIn hg
  syms := fun _ hp => Or.inr hp

end Numbering

theorem uc_c_le {tm : FinTM2} (D : uc_Data tm) :
    uc_c tm ≤ (toWord (uc_prog D (uc_c tm))).length := by
  have h := uc_toWord_replicate (uc_c tm)
  simp only [uc_prog, toWord, List.flatMap_cons, List.flatMap_append, List.length_append] at h ⊢
  omega

theorem compileSpec : CompileSpec := by
  intro tm E F ei fi hei _ eIn eOut
  refine ⟨uc_prog (uc_D tm ei eIn fi eOut) (uc_c tm), uc_c tm, uc_c_le _, ?_⟩
  rintro x y t ⟨h⟩
  exact uc_correct_gen (uc_D_ok tm ei eIn fi eOut hei) ei fi eIn eOut (uc_κ_k0 tm)
    (uc_code_k0 tm ei eIn) (fun _ => Or.inl rfl)
    (fun _ hg => uc_tr_code tm ei eIn fi eOut hei hg) x y t h

end B0001.Univ
