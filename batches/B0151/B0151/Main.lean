module

public import B0151.Machine.Universal
public import B0151.Presentation.MachineGroup
public import B0151.Reduction.Transfer
public import B0151.Reduction.EveryModulus
public import Mathlib.Computability.PartrecCode

@[expose] public section

namespace B0151

open B0040 RegisterProgram Nat.Partrec

theorem exists_first_nonzero {F : ℕ → ℕ} (h : ∃ k, F k ≠ 0) :
    ∃ k, F k ≠ 0 ∧ ∀ j < k, F j = 0 := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj => not_not.mp (Nat.find_min h hj)⟩

theorem exists_search_presentation (F : ℕ → ℕ → ℕ) (hF : Primrec₂ F) :
    ∃ (P : FinPres) (κ : ℕ → Word P.n), Primrec κ ∧ ∀ n,
      ((∃ k, F k n = 1 ∧ ∀ j < k, F j n = 0) → P.word (κ n) = 1) ∧
      ((∀ k, F k n = 0) → P.word (κ n) ≠ 1) ∧
      ((∃ k, F k n = 2 ∧ ∀ j < k, F j n = 0) → NontrivialInFiniteQuotient (P.word (κ n))) := by
  have hG : Primrec₂ fun k n => 1 - F k n := Primrec.nat_sub.comp (Primrec.const 1) hF
  obtain ⟨bF, sF, hbF⟩ := exists_totalComputes
    (Nat.Primrec'.prim_iff₂.mpr hF : Nat.Primrec' fun v : List.Vector ℕ 2 => F v.head v.tail.head)
  obtain ⟨bG, sG, hbG⟩ := exists_totalComputes
    (Nat.Primrec'.prim_iff₂.mpr hG :
      Nat.Primrec' fun v : List.Vector ℕ 2 => 1 - F v.head v.tail.head)
  let p := searchProgram bG bF 0 1 2
  have hK : 0 < registerBound p + 1 := Nat.succ_pos _
  have hN : 1 ≤ p.size + 4 := by omega
  refine ⟨machinePresentation (registerBound p + 1) (p.size + 4) (searchMachine p),
    machineWord (registerBound p + 1) (p.size + 4) hK hN, primrec_machineWord hK hN,
    fun n => ?_⟩
  have hexec : ∀ τ, p.Exec (Function.update (0 : ℕ → ℕ) 0 n) τ ↔
      ∃ k, 1 - F k n = 0 ∧ (∀ j < k, 1 - F j n ≠ 0) ∧
        τ = Function.update (Function.update (0 : ℕ → ℕ) 0 n) 1 (F k n) := by
    intro τ
    have := exec_searchProgram hbG hbF (i := 0) (o := 1) (b := 2) (by omega) (by omega)
      (by omega) (σ := Function.update (0 : ℕ → ℕ) 0 n) (by simp)
      (fun r hr _ => by simp only [Function.update_apply, Pi.zero_apply]; split_ifs <;> omega) τ
    simpa only [Function.update_self, List.Vector.head_cons, List.Vector.tail_cons] using this
  have hfirst : ∀ k, F k n ≠ 0 → (∀ j < k, F j n = 0) →
      p.Exec (Function.update (0 : ℕ → ℕ) 0 n)
        (Function.update (Function.update (0 : ℕ → ℕ) 0 n) 1 (F k n)) :=
    fun k hk hmin => (hexec _).mpr ⟨k, by omega, fun j hj => by have := hmin j hj; omega, rfl⟩
  refine ⟨fun ⟨k, hk, hmin⟩ => ?_, fun h => ?_, fun ⟨k, hk, hmin⟩ => ?_⟩
  · exact machineWord_eq_one hK hN searchMachine_valid
      (searchMachine_accepts (hfirst k (by omega) hmin) (by simp [hk]))
  · refine machineWord_ne_one hK hN searchMachine_valid searchMachine_bound
      (searchMachine_rejects fun τ hτ => ?_)
    obtain ⟨k, hk, -, -⟩ := (hexec τ).mp hτ
    have := h k
    omega
  · obtain ⟨h1, h2⟩ := searchMachine_finite (hfirst k (by omega) hmin) (by simp [hk])
    exact nontrivialInFiniteQuotient_machineWord hK hN searchMachine_valid searchMachine_bound h1 h2

def valueCode (o : Option ℕ) : ℕ :=
  bif o.isSome then (o.getD 0 + 1) * (2 - o.getD 0) - (1 - o.getD 0) else 0

theorem valueCode_some_zero : valueCode (some 0) = 1 := rfl

theorem valueCode_some_one : valueCode (some 1) = 2 := rfl

theorem valueCode_some {y : ℕ} (h : valueCode (some y) ≠ 0) : y = 0 ∨ y = 1 := by
  simp only [valueCode, Option.isSome_some, Bool.cond_true, Option.getD_some] at h
  rcases Nat.lt_or_ge y 2 with hy | hy
  · omega
  · rw [show 2 - y = 0 by omega, mul_zero, Nat.zero_sub] at h
    exact absurd rfl h

theorem valueCode_none : valueCode none = 0 := rfl

theorem primrec_valueCode : Primrec valueCode := by
  have hg : Primrec fun o : Option ℕ => o.getD 0 :=
    Primrec.option_getD.comp Primrec.id (Primrec.const 0)
  exact Primrec.cond Primrec.option_isSome
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.succ.comp hg)
      (Primrec.nat_sub.comp (Primrec.const 2) hg)) (Primrec.nat_sub.comp (Primrec.const 1) hg))
    (Primrec.const 0)

def haltingIndicator (k n : ℕ) : ℕ :=
  bif (Code.evaln k (Denumerable.ofNat Code n) 0).isSome then 1 else 0

def valueIndicator (k n : ℕ) : ℕ := valueCode (Code.evaln k (Denumerable.ofNat Code n) n)

theorem primrec_haltingIndicator : Primrec₂ haltingIndicator :=
  Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.fst.pair ((Primrec.ofNat Code).comp Primrec.snd)).pair (Primrec.const 0))))
    (Primrec.const 1) (Primrec.const 0)

theorem primrec_valueIndicator : Primrec₂ valueIndicator :=
  primrec_valueCode.comp (Code.primrec_evaln.comp
    ((Primrec.fst.pair ((Primrec.ofNat Code).comp Primrec.snd)).pair Primrec.snd))

theorem manyOneCompleteWordProblem : ManyOneCompleteWordProblem := by
  obtain ⟨P, κ, hκ, hP⟩ := exists_search_presentation haltingIndicator primrec_haltingIndicator
  refine ⟨P, fun c => κ (Encodable.encode c), hκ.to_comp.comp Computable.encode, fun c => ?_⟩
  have hval : ∀ k, haltingIndicator k (Encodable.encode c) = 0 ∨
      haltingIndicator k (Encodable.encode c) = 1 := fun k => by
    unfold haltingIndicator
    cases (Code.evaln k (Denumerable.ofNat Code (Encodable.encode c)) 0).isSome <;> simp
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp (Part.get_mem hd)
    obtain ⟨k₀, hk₀, hmin⟩ := exists_first_nonzero (F := fun k =>
      haltingIndicator k (Encodable.encode c)) ⟨k, by
        simp only [haltingIndicator, Denumerable.ofNat_encode, Option.mem_def.mp hk,
          Option.isSome_some, Bool.cond_true]
        exact one_ne_zero⟩
    refine (hP _).1 ⟨k₀, ?_, hmin⟩
    rcases hval k₀ with h | h
    · exact absurd h hk₀
    · exact h
  · intro h
    by_contra hd
    refine (hP _).2.1 (fun k => ?_) h
    rcases hval k with h0 | h1
    · exact h0
    · exfalso
      simp only [haltingIndicator, Denumerable.ofNat_encode] at h1
      have hsome : (Code.evaln k c 0).isSome = true := by
        revert h1
        cases (Code.evaln k c 0).isSome <;> simp
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      exact hd (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩)

theorem inseparableWordProblem : InseparableWordProblem := by
  obtain ⟨P, κ, hκ, hP⟩ := exists_search_presentation valueIndicator primrec_valueIndicator
  refine ⟨P, fun q hc hsep => ?_⟩
  by_contra hne
  obtain ⟨D, hD⟩ := hc
  let _ : DecidablePred q := D
  let s : Code → Bool := fun c => decide (q (κ (Encodable.encode c)))
  have hs : Computable s := hD.comp (hκ.to_comp.comp Computable.encode)
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (Computable₂.partrec₂
    (f := fun (c : Code) (_ : ℕ) => bif s c then 0 else 1)
    (Computable.cond (hs.comp Computable.fst) (Computable.const 0) (Computable.const 1)))
  have key : ∀ y, y ∈ Code.eval c (Encodable.encode c) → y = (bif s c then 0 else 1) := by
    intro y hy
    rw [hc] at hy
    exact Part.mem_some_iff.mp hy
  have hmem : (bif s c then 0 else 1) ∈ Code.eval c (Encodable.encode c) := by
    rw [hc]
    exact Part.mem_some _
  obtain ⟨k, hk⟩ := Code.evaln_complete.mp hmem
  obtain ⟨k₀, hk₀, hmin⟩ := exists_first_nonzero (F := fun k =>
    valueIndicator k (Encodable.encode c)) ⟨k, by
      simp only [valueIndicator, Denumerable.ofNat_encode, Option.mem_def.mp hk]
      cases s c
      · exact two_ne_zero
      · exact one_ne_zero⟩
  have hk₀' : valueIndicator k₀ (Encodable.encode c) ≠ 0 := hk₀
  simp only [valueIndicator, Denumerable.ofNat_encode] at hk₀'
  obtain ⟨y, hy⟩ : ∃ y, Code.evaln k₀ c (Encodable.encode c) = some y := by
    cases h : Code.evaln k₀ c (Encodable.encode c) with
    | none =>
      rw [h, valueCode_none] at hk₀'
      exact absurd rfl hk₀'
    | some y => exact ⟨y, rfl⟩
  have hyv := key y (Code.evaln_sound hy)
  have hval : valueIndicator k₀ (Encodable.encode c) = valueCode (some y) := by
    simp only [valueIndicator, Denumerable.ofNat_encode, hy]
  cases hsc : s c
  · rw [hsc] at hyv
    simp only [Bool.cond_false] at hyv
    subst hyv
    have h2 := (hP _).2.2 ⟨k₀, by rw [hval]; rfl, hmin⟩
    have : s c = true := decide_eq_true (hsep _ h2)
    rw [hsc] at this
    exact absurd this Bool.false_ne_true
  · rw [hsc] at hyv
    simp only [Bool.cond_true] at hyv
    subst hyv
    have h1 := (hP _).1 ⟨k₀, by rw [hval]; rfl, hmin⟩
    have : s c = false := decide_eq_false fun hqw => hne ⟨_, hqw, h1⟩
    rw [hsc] at this
    exact absurd this (by decide)

theorem finDimStrategiesUndecidable : Statements.FinDimStrategiesUndecidable :=
  finDimStrategiesUndecidable_of computableReductionEveryModulus inseparableWordProblem

theorem commutingStrategiesCoREComplete : Statements.CommutingStrategiesCoREComplete :=
  commutingStrategiesCoREComplete_of computableReductionEveryModulus manyOneCompleteWordProblem

end B0151
