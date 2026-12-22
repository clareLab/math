import B0004.Bounds
import B0004.Solutions

namespace B0004

open Finset Statements

section Moments

variable {S : Type} [DecidableEq S] [Fintype S] (sys : System S)

omit [Fintype S] in
lemma compile_holds (x : sys.Var → Bool) :
    sys.compile.Holds x ↔ CycleEqs sys.cycles x ∧ GadgetClauses (fun b => x (.inl b)) := by
  simp only [CNF.Holds, System.compile, forall_mem_union]
  apply and_congr
  · simp only [cycleCNF, mem_biUnion, mem_univ, true_and]
    constructor
    · intro h p
      exact (xorCNF_holds _ _ _ _ x).1 (fun cl hcl => h cl ⟨p, hcl⟩)
    · rintro h cl ⟨p, hcl⟩
      exact (xorCNF_holds _ _ _ _ x).2 (h p) cl hcl
  · simp only [System.condCNF, mem_biUnion, mem_univ, true_and]
    constructor
    · intro h g j
      have h1 := h {(Sum.inl (condBit g j 0), true), (Sum.inl (condBit g j 1), false),
        (Sum.inl (condBit g j 2), true)} ⟨(g, j), by simp⟩
      have h2 := h {(Sum.inl (condBit g j 0), false), (Sum.inl (condBit g j 1), true),
        (Sum.inl (condBit g j 2), true)} ⟨(g, j), by simp⟩
      rw [clause3_holds] at h1 h2
      exact ⟨h1, h2⟩
    · rintro h cl ⟨⟨g, j⟩, hcl⟩
      simp only [mem_insert, mem_singleton] at hcl
      rcases hcl with rfl | rfl
      · rw [clause3_holds]
        exact (h g j).1
      · rw [clause3_holds]
        exact (h g j).2

lemma sol_compile :
    Sol sys.compile =
      univ.filter (fun x => CycleEqs sys.cycles x ∧ GadgetClauses (fun b => x (.inl b))) := by
  ext x
  simp [Sol, compile_holds]

lemma sum_sol_split (hsys : SysOK sys) (f : (sys.Var → Bool) → ℝ) :
    ∑ x ∈ Sol sys.compile, f x =
      ∑ y ∈ BSol sys, ∑ c : Fin sys.cycles.length → Bool, f (lift sys.cycles y c) := by
  rw [sol_compile]
  exact sum_lift sys.cycles (cycles_ne sys hsys) GadgetClauses f

lemma sum_sol_base (hsys : SysOK sys) (g : (Base S sys.conds.length → Bool) → ℝ) :
    ∑ x ∈ Sol sys.compile, g (fun b => x (.inl b)) =
      (2 ^ sys.cycles.length : ℝ) * ∑ y ∈ BSol sys, g y := by
  rw [sum_sol_split sys hsys, mul_sum]
  apply sum_congr rfl
  intro y _
  have : ∀ c, (fun b => lift sys.cycles y c (.inl b)) = y := fun c => rfl
  simp only [this, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

lemma card_sol_compile (hsys : SysOK sys) :
    ((Sol sys.compile).card : ℝ) = (2 ^ sys.cycles.length : ℝ) * (BSol sys).card := by
  have := sum_sol_base sys hsys (fun _ => 1)
  simpa using this

lemma sum_flip_zero {R : ℕ} (r : Fin R) (F : (Fin R → Bool) → ℝ)
    (hF : ∀ c, F (Function.update c r (!c r)) = - F c) : ∑ c, F c = 0 := by
  apply sum_eq_zero_of_flip univ F (fun c => Function.update c r (!c r))
  · intro c _; exact mem_univ _
  · intro c _
    rw [Function.update_idem, Function.update_self, Bool.not_not, Function.update_eq_self]
  · intro c _; exact hF c

lemma lift_update_ne {B : Type} [DecidableEq B] (rs : List (XorCycle B)) (y : B → Bool)
    (c : Fin rs.length → Bool) (r : Fin rs.length) (v : B ⊕ CyclePos rs)
    (hv : ∀ j, v ≠ .inr ⟨r, j⟩) :
    lift rs y (Function.update c r (!c r)) v = lift rs y c v := by
  rcases v with b | ⟨r', j'⟩
  · rfl
  · have hr : r' ≠ r := by
      rintro rfl
      exact hv j' rfl
    simp only [lift, Sum.elim_inr]
    rw [Function.update_of_ne hr]

lemma lift_update_self {B : Type} [DecidableEq B] (rs : List (XorCycle B)) (y : B → Bool)
    (c : Fin rs.length → Bool) (r : Fin rs.length) (j : Fin (rs.get r).len) :
    sgn (lift rs y (Function.update c r (!c r)) (.inr ⟨r, j⟩)) =
      - sgn (lift rs y c (.inr ⟨r, j⟩)) := by
  simp only [lift, Sum.elim_inr, Function.update_self]
  rw [← sgn_not]
  cases c r <;> cases pfx (rs.get r) y j <;> rfl

lemma cyclePos_sum_zero (hsys : SysOK sys) (r : Fin sys.cycles.length)
    (j : Fin (sys.cycles.get r).len)
    (h : (sys.Var → Bool) → ℝ) (hh : ∀ y c, h (lift sys.cycles y (Function.update c r (!c r))) =
      h (lift sys.cycles y c)) :
    ∑ x ∈ Sol sys.compile, sgn (x (.inr ⟨r, j⟩)) * h x = 0 := by
  rw [sum_sol_split sys hsys]
  apply sum_eq_zero
  intro y _
  apply sum_flip_zero r
  intro c
  rw [lift_update_self, hh]
  ring

theorem system_moments (hsys : SysOK sys) {β₀ : ℝ} (hβ : 0 ≤ β₀) (hb : CondBound sys β₀) :
    (∀ v : sys.Var, |∑ x ∈ Sol sys.compile, sgn (x v)| ≤ β₀ * (Sol sys.compile).card) ∧
    (∀ v v' : sys.Var, v ≠ v' →
      |∑ x ∈ Sol sys.compile, sgn (x v) * sgn (x v')| ≤ β₀ * (Sol sys.compile).card) := by
  have hC : (0 : ℝ) ≤ 2 ^ sys.cycles.length := by positivity
  have hbase : ∀ T : Finset (Base S sys.conds.length),
      |∑ y ∈ BSol sys, chi T y| ≤ β₀ * (BSol sys).card →
      |∑ x ∈ Sol sys.compile, chi T (fun b => x (.inl b))| ≤ β₀ * (Sol sys.compile).card := by
    intro T hT
    rw [sum_sol_base sys hsys (chi T), card_sol_compile sys hsys, abs_mul, abs_of_nonneg hC]
    calc (2 ^ sys.cycles.length : ℝ) * |∑ y ∈ BSol sys, chi T y|
        ≤ 2 ^ sys.cycles.length * (β₀ * (BSol sys).card) := mul_le_mul_of_nonneg_left hT hC
      _ = β₀ * (2 ^ sys.cycles.length * (BSol sys).card) := by ring
  have hzero : ∀ (r : Fin sys.cycles.length) (j : Fin (sys.cycles.get r).len)
      (h : (sys.Var → Bool) → ℝ), (∀ y c, h (lift sys.cycles y (Function.update c r (!c r))) =
        h (lift sys.cycles y c)) →
      |∑ x ∈ Sol sys.compile, sgn (x (.inr ⟨r, j⟩)) * h x| ≤ β₀ * (Sol sys.compile).card := by
    intro r j h hh
    rw [cyclePos_sum_zero sys hsys r j h hh, abs_zero]
    positivity
  constructor
  · intro v
    rcases v with b | ⟨r, j⟩
    · have e : ∀ x : sys.Var → Bool, sgn (x (.inl b)) = chi {b} (fun b => x (.inl b)) := by
        intro x; simp [chi]
      simp only [e]
      exact hbase _ (small_bound sys hβ hb _ (by simp) (by simp))
    · have := hzero r j (fun _ => 1) (fun _ _ => rfl)
      simpa using this
  · intro v v' hvv
    rcases v with b | ⟨r, j⟩ <;> rcases v' with b' | ⟨r', j'⟩
    · have hne : b ≠ b' := fun h => hvv (by rw [h])
      have e : ∀ x : sys.Var → Bool, sgn (x (.inl b)) * sgn (x (.inl b')) =
          chi {b, b'} (fun b => x (.inl b)) := by
        intro x; simp [chi, prod_pair hne]
      simp only [e]
      refine hbase _ (small_bound sys hβ hb _ (by simp) ?_)
      exact (card_pair hne).le
    · rw [show (∑ x ∈ Sol sys.compile, sgn (x (.inl b)) * sgn (x (.inr ⟨r', j'⟩))) =
        ∑ x ∈ Sol sys.compile, sgn (x (.inr ⟨r', j'⟩)) * sgn (x (.inl b)) from
          sum_congr rfl (fun x _ => mul_comm _ _)]
      exact hzero r' j' (fun x => sgn (x (.inl b))) (fun y c => rfl)
    · exact hzero r j (fun x => sgn (x (.inl b'))) (fun y c => rfl)
    · by_cases hr : r = r'
      · subst hr
        have hjj : j ≠ j' := fun h => hvv (by rw [h])
        have e : ∀ (a b : Fin (sys.cycles.get r).len) y c, sgn (lift sys.cycles y c (.inr ⟨r, a⟩)) *
            sgn (lift sys.cycles y c (.inr ⟨r, b⟩)) =
            sgn (pfx (sys.cycles.get r) y a) * sgn (pfx (sys.cycles.get r) y b) := by
          intro a b y c
          simp only [lift, Sum.elim_inr, sgn_xor]
          have := sgn_mul_self (c r)
          linear_combination (sgn (pfx (sys.cycles.get r) y a) *
            sgn (pfx (sys.cycles.get r) y b)) * this
        have hρ := cycles_ok sys hsys _ (List.get_mem _ r)
        have key : ∀ (a b : Fin (sys.cycles.get r).len), (a : ℕ) < b →
            |∑ x ∈ Sol sys.compile, sgn (x (.inr ⟨r, a⟩)) * sgn (x (.inr ⟨r, b⟩))| ≤
              β₀ * (Sol sys.compile).card := by
          intro a b hab
          rw [sum_sol_split sys hsys]
          simp only [e a b]
          have e2 : ∀ y : Base S sys.conds.length → Bool,
              ∑ _c : Fin sys.cycles.length → Bool,
                sgn (pfx (sys.cycles.get r) y a) * sgn (pfx (sys.cycles.get r) y b) =
              (2 ^ sys.cycles.length : ℝ) * ∏ i ∈ Ico (a : ℕ) b,
                sgn (uAt (sys.cycles.get r) y i) := by
            intro y
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, sgn_pfx_pair _ _ hab.le]
            push_cast
            ring
          simp only [e2]
          rw [← mul_sum, card_sol_compile sys hsys, abs_mul, abs_of_nonneg hC]
          have hI := interval_bound sys hβ hb (sys.cycles.get r) hρ a b hab b.isLt
          calc (2 ^ sys.cycles.length : ℝ) *
                |∑ y ∈ BSol sys, ∏ i ∈ Ico (a : ℕ) b, sgn (uAt (sys.cycles.get r) y i)|
              ≤ 2 ^ sys.cycles.length * (β₀ * (BSol sys).card) := mul_le_mul_of_nonneg_left hI hC
            _ = β₀ * (2 ^ sys.cycles.length * (BSol sys).card) := by ring
        rcases lt_or_gt_of_ne (fun h : (j : ℕ) = j' => hjj (Fin.ext h)) with hlt | hlt
        · exact key j j' hlt
        · rw [show (∑ x ∈ Sol sys.compile, sgn (x (.inr ⟨r, j⟩)) * sgn (x (.inr ⟨r, j'⟩))) =
            ∑ x ∈ Sol sys.compile, sgn (x (.inr ⟨r, j'⟩)) * sgn (x (.inr ⟨r, j⟩)) from
              sum_congr rfl (fun x _ => mul_comm _ _)]
          exact key j' j hlt
      · apply hzero r j (fun x => sgn (x (.inr ⟨r', j'⟩)))
        intro y c
        show sgn (lift sys.cycles y (Function.update c r (!c r)) (.inr ⟨r', j'⟩)) =
          sgn (lift sys.cycles y c (.inr ⟨r', j'⟩))
        rw [lift_update_ne]
        intro j'' h
        simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
        exact hr h.1.symm

end Moments

end B0004
