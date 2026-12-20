import B0004.Statements.Algorithm
import B0004.Bridge
import B0004.Local

namespace B0004

open Finset Statements

section Algorithm

variable {V : Type} [DecidableEq V]

def ntrue (x : V → Bool) (c : Clause V) : ℕ := (c.filter fun l => x l.1 = l.2).card

lemma card_filter_three {α : Type} [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (P : α → Prop) [DecidablePred P] :
    (({x, y, z} : Finset α).filter P).card =
      (if P x then 1 else 0) + (if P y then 1 else 0) + (if P z then 1 else 0) := by
  rw [card_filter, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
  ring

lemma exact_triple {c : Clause V} (h : c.card = 3 ∧ (c.image Prod.fst).card = 3) :
    ∃ a b d : V, ∃ α β γ : Bool, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c = {(a, α), (b, β), (d, γ)} := by
  obtain ⟨l1, l2, l3, -, -, -, rfl⟩ := card_eq_three.1 h.1
  have himg : (({l1, l2, l3} : Clause V).image Prod.fst) = {l1.1, l2.1, l3.1} := by
    simp [image_insert]
  have h2 := h.2
  rw [himg] at h2
  refine ⟨l1.1, l2.1, l3.1, l1.2, l2.2, l3.2, ?_, ?_, ?_, rfl⟩
  · intro he
    rw [he, insert_eq_of_mem (mem_insert_self _ _)] at h2
    have := card_le_two (a := l2.1) (b := l3.1)
    omega
  · intro he
    rw [he, insert_eq_of_mem (by simp)] at h2
    have := card_le_two (a := l2.1) (b := l3.1)
    omega
  · intro he
    rw [he, show ({l1.1, l3.1, l3.1} : Finset V) = {l1.1, l3.1} by simp] at h2
    have := card_le_two (a := l1.1) (b := l3.1)
    omega

section Triple

variable {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (α β γ : Bool)
include hab had hbd

omit [DecidableEq V] in
lemma lits_ne : (a, α) ≠ (b, β) ∧ (a, α) ≠ (d, γ) ∧ (b, β) ≠ (d, γ) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp_all

lemma ntrue_triple (x : V → Bool) :
    ntrue x {(a, α), (b, β), (d, γ)} = (if x a = α then 1 else 0) + (if x b = β then 1 else 0) +
      (if x d = γ then 1 else 0) := by
  obtain ⟨h1, h2, h3⟩ := lits_ne hab had hbd α β γ
  rw [ntrue, card_filter_three h1 h2 h3]

lemma parity_triple (x : V → Bool) :
    EqHolds x (({(a, α), (b, β), (d, γ)} : Clause V).image Prod.fst,
      parityRHS ({(a, α), (b, β), (d, γ)} : Clause V)) ↔
      Odd (ntrue x {(a, α), (b, β), (d, γ)}) := by
  obtain ⟨h1, h2, h3⟩ := lits_ne hab had hbd α β γ
  have himg : (({(a, α), (b, β), (d, γ)} : Clause V).image Prod.fst) = {a, b, d} := by
    simp [image_insert]
  rw [EqHolds, himg, parityRHS, card_filter_three hab had hbd, card_filter_three h1 h2 h3,
    ntrue_triple hab had hbd]
  dsimp only
  cases x a <;> cases x b <;> cases x d <;> cases α <;> cases β <;> cases γ <;>
    norm_num [Nat.odd_iff]

lemma identity_triple (x : V → Bool) (hsat : x a = α ∨ x b = β ∨ x d = γ) :
    2 * (if ntrue x {(a, α), (b, β), (d, γ)} = 2 then (1 : ℝ) else 0) =
      sgn (x a) * sgn α + sgn (x b) * sgn β + sgn (x d) * sgn γ -
        (sgn (x a) * sgn α * (sgn (x b) * sgn β) + sgn (x a) * sgn α * (sgn (x d) * sgn γ) +
          sgn (x b) * sgn β * (sgn (x d) * sgn γ)) := by
  rw [ntrue_triple hab had hbd]
  revert hsat
  cases x a <;> cases x b <;> cases x d <;> cases α <;> cases β <;> cases γ <;> norm_num [sgn]

end Triple

omit [DecidableEq V] in
lemma eqHolds_single (x : V → Bool) (v : V) (b : Bool) : EqHolds x ({v}, b) ↔ x v = b := by
  rw [EqHolds]
  cases h : x v <;> cases b <;> simp [filter_singleton, h]

lemma solveA_sound (F : CNF V) (K : ℕ) (oracle : Finset (Finset V × Bool) → Option (V → Bool)) :
    ∀ z ∈ solveA F K oracle, z ∈ F.models := by
  intro z hz
  simp only [solveA, mem_biUnion] at hz
  obtain ⟨T, _, hz⟩ := hz
  split at hz
  · rename_i y _
    split_ifs at hz with hy
    · rw [mem_singleton] at hz
      subst hz
      simp only [CNF.models, mem_filter, mem_univ, true_and]
      refine (holds_congr F (fun v hv => ?_)).2 hy
      simp [CNF.ext, hv]
    · simp at hz
  · simp at hz

lemma exceptionPairs_card (F : CNF V) (hF : F.Exact3) : (exceptionPairs F).card ≤ 3 * F.card := by
  refine card_biUnion_le.trans ?_
  calc ∑ c ∈ F, (c.image fun l => (c, l)).card ≤ ∑ _c ∈ F, 3 :=
        sum_le_sum fun c hc => card_image_le.trans (hF c hc).1.le
    _ = 3 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma mem_candidates {F : CNF V} {K : ℕ} {T : Finset (Clause V × Lit V)} :
    T ∈ candidates F K ↔ T ⊆ exceptionPairs F ∧ T.card ≤ K ∧
      ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q := by
  constructor
  · intro h
    obtain ⟨mem, unique⟩ := mem_filter.mp h
    obtain ⟨j, hj, hT⟩ := mem_disjiUnion.mp mem
    obtain ⟨sub, eq⟩ := mem_powersetCard.mp hT
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨sub, eq.le.trans (le.trans (min_le_left _ _)), unique⟩
  · rintro ⟨sub, le, unique⟩
    refine mem_filter.mpr ⟨mem_disjiUnion.mpr ⟨T.card, ?_, mem_powersetCard.mpr ⟨sub, rfl⟩⟩, unique⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (le_min le (card_le_card sub)))

lemma candidates_card (F : CNF V) (K : ℕ) (hF : F.Exact3) :
    (candidates F K).card ≤ ∑ j ∈ range (K + 1), (3 * F.card).choose j := by
  have h1 : candidates F K ⊆ (range (K + 1)).biUnion
      (fun j => (exceptionPairs F).powersetCard j) := by
    intro T hT
    rw [mem_candidates] at hT
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨T.card, by omega, hT.1, rfl⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro j _
  rw [card_powersetCard]
  exact Nat.choose_le_choose j (exceptionPairs_card F hF)

lemma moment1_le (F : CNF V) (μ : (F.vars → Bool) → ℝ) (i : F.vars) :
    |∑ z, μ z * sgn (z i)| ≤ F.lawBeta μ :=
  le_trans (le_ciSup (Finite.bddAbove_range (fun i : F.vars => |∑ z, μ z * sgn (z i)|)) i)
    (le_max_left _ _)

lemma moment2_le (F : CNF V) (μ : (F.vars → Bool) → ℝ) (i j : F.vars) (h : i ≠ j) :
    |∑ z, μ z * (sgn (z i) * sgn (z j))| ≤ F.lawBeta μ :=
  le_trans (le_ciSup (Finite.bddAbove_range (fun p : {p : F.vars × F.vars // p.1 ≠ p.2} =>
    |∑ z, μ z * (sgn (z p.1.1) * sgn (z p.1.2))|)) ⟨(i, j), h⟩) (le_max_right _ _)

lemma ext_val (F : CNF V) (z : F.vars → Bool) (i : F.vars) : F.ext z i = z i := by
  simp [CNF.ext, i.2]

lemma model_holds (F : CNF V) {z : F.vars → Bool} (hz : z ∈ F.models) : F.Holds (F.ext z) := by
  simp only [CNF.models, mem_filter, mem_univ, true_and] at hz
  exact hz

lemma exc_expect (F : CNF V) (μ : (F.vars → Bool) → ℝ) (hμ : F.IsLaw μ) (c : Clause V)
    (hc : c ∈ F) (hex : c.card = 3 ∧ (c.image Prod.fst).card = 3) :
    ∑ z, μ z * (if ntrue (F.ext z) c = 2 then (1 : ℝ) else 0) ≤ 3 * F.lawBeta μ := by
  obtain ⟨a, b, d, α, β, γ, hab, had, hbd, rfl⟩ := exact_triple hex
  have ha : a ∈ F.vars := mem_vars_of hc (l := (a, α)) (by simp)
  have hb : b ∈ F.vars := mem_vars_of hc (l := (b, β)) (by simp)
  have hd : d ∈ F.vars := mem_vars_of hc (l := (d, γ)) (by simp)
  set ia : F.vars := ⟨a, ha⟩
  set ib : F.vars := ⟨b, hb⟩
  set id' : F.vars := ⟨d, hd⟩
  have hiab : ia ≠ ib := fun h => hab (congrArg Subtype.val h)
  have hiad : ia ≠ id' := fun h => had (congrArg Subtype.val h)
  have hibd : ib ≠ id' := fun h => hbd (congrArg Subtype.val h)
  have key : ∀ z,
      μ z * (2 * (if ntrue (F.ext z) {(a, α), (b, β), (d, γ)} = 2 then (1 : ℝ) else 0)) =
      μ z * (sgn (z ia) * sgn α + sgn (z ib) * sgn β + sgn (z id') * sgn γ -
        (sgn (z ia) * sgn α * (sgn (z ib) * sgn β) + sgn (z ia) * sgn α * (sgn (z id') * sgn γ) +
          sgn (z ib) * sgn β * (sgn (z id') * sgn γ))) := by
    intro z
    by_cases hz : μ z = 0
    · rw [hz, zero_mul, zero_mul]
    · have hmod : z ∈ F.models := by
        by_contra hn
        exact hz (hμ.2.1 z hn)
      have hh := model_holds F hmod _ hc
      obtain ⟨l, hl, hlv⟩ := hh
      have hsat : F.ext z a = α ∨ F.ext z b = β ∨ F.ext z d = γ := by
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · exact Or.inl hlv
        · exact Or.inr (Or.inl hlv)
        · exact Or.inr (Or.inr hlv)
      rw [identity_triple hab had hbd α β γ (F.ext z) hsat]
      rw [show F.ext z a = z ia from ext_val F z ia, show F.ext z b = z ib from ext_val F z ib,
        show F.ext z d = z id' from ext_val F z id']
  have hsum : 2 * ∑ z, μ z * (if ntrue (F.ext z) {(a, α), (b, β), (d, γ)} = 2 then (1 : ℝ) else 0) =
      sgn α * ∑ z, μ z * sgn (z ia) + sgn β * ∑ z, μ z * sgn (z ib) +
        sgn γ * ∑ z, μ z * sgn (z id') -
      (sgn α * sgn β * ∑ z, μ z * (sgn (z ia) * sgn (z ib)) +
        sgn α * sgn γ * ∑ z, μ z * (sgn (z ia) * sgn (z id')) +
        sgn β * sgn γ * ∑ z, μ z * (sgn (z ib) * sgn (z id'))) := by
    rw [mul_sum]
    have h2 : ∀ z, 2 * (μ z * (if ntrue (F.ext z) {(a, α), (b, β), (d, γ)} = 2 then (1 : ℝ)
        else 0)) = μ z * (2 * (if ntrue (F.ext z) {(a, α), (b, β), (d, γ)} = 2 then (1 : ℝ)
        else 0)) := fun z => by ring
    simp only [h2, key]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    ring
  have hβ1 := moment1_le F μ ia
  have hβ2 := moment1_le F μ ib
  have hβ3 := moment1_le F μ id'
  have hβ4 := moment2_le F μ ia ib hiab
  have hβ5 := moment2_le F μ ia id' hiad
  have hβ6 := moment2_le F μ ib id' hibd
  have habs : ∀ (s t : ℝ), |s| = 1 → |s * t| ≤ |t| := by
    intro s t hs; rw [abs_mul, hs, one_mul]
  have e1 := habs (sgn α) (∑ z, μ z * sgn (z ia)) (abs_sgn α)
  have e2 := habs (sgn β) (∑ z, μ z * sgn (z ib)) (abs_sgn β)
  have e3 := habs (sgn γ) (∑ z, μ z * sgn (z id')) (abs_sgn γ)
  have e4 := habs (sgn α * sgn β) (∑ z, μ z * (sgn (z ia) * sgn (z ib)))
    (by rw [abs_mul, abs_sgn, abs_sgn, one_mul])
  have e5 := habs (sgn α * sgn γ) (∑ z, μ z * (sgn (z ia) * sgn (z id')))
    (by rw [abs_mul, abs_sgn, abs_sgn, one_mul])
  have e6 := habs (sgn β * sgn γ) (∑ z, μ z * (sgn (z ib) * sgn (z id')))
    (by rw [abs_mul, abs_sgn, abs_sgn, one_mul])
  have hle : 2 * ∑ z, μ z * (if ntrue (F.ext z) {(a, α), (b, β), (d, γ)} = 2 then (1 : ℝ) else 0) ≤
      6 * F.lawBeta μ := by
    rw [hsum]
    have t1 := abs_le.1 (le_trans e1 hβ1)
    have t2 := abs_le.1 (le_trans e2 hβ2)
    have t3 := abs_le.1 (le_trans e3 hβ3)
    have t4 := abs_le.1 (le_trans e4 hβ4)
    have t5 := abs_le.1 (le_trans e5 hβ5)
    have t6 := abs_le.1 (le_trans e6 hβ6)
    linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]
  linarith

lemma exist_good (F : CNF V) (hF : F.Exact3) (C : ℕ) (μ : (F.vars → Bool) → ℝ) (hμ : F.IsLaw μ)
    (hβ : F.lawBeta μ ≤ (C : ℝ) / F.card) :
    ∃ z ∈ F.models, (F.filter fun c => ntrue (F.ext z) c = 2).card ≤ 3 * C := by
  have htot : ∑ z, μ z * ((F.filter fun c => ntrue (F.ext z) c = 2).card : ℝ) ≤ 3 * C := by
    have e1 : ∀ z, μ z * ((F.filter fun c => ntrue (F.ext z) c = 2).card : ℝ) =
        ∑ c ∈ F, μ z * (if ntrue (F.ext z) c = 2 then (1 : ℝ) else 0) := by
      intro z
      rw [card_filter, Nat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro c _
      split_ifs <;> simp
    simp only [e1]
    rw [sum_comm]
    calc ∑ c ∈ F, ∑ z, μ z * (if ntrue (F.ext z) c = 2 then (1 : ℝ) else 0)
        ≤ ∑ _c ∈ F, 3 * F.lawBeta μ := sum_le_sum fun c hc => exc_expect F μ hμ c hc (hF c hc)
      _ = 3 * F.lawBeta μ * F.card := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 3 * C := by
          rcases Nat.eq_zero_or_pos F.card with h0 | h0
          · rw [h0]; simp
          · have hM : (0 : ℝ) < F.card := by exact_mod_cast h0
            rw [le_div_iff₀ hM] at hβ
            nlinarith
  by_contra hno
  push Not at hno
  have hpos : ∃ z, 0 < μ z := by
    by_contra h
    push Not at h
    have := sum_nonpos (s := univ) (f := μ) (fun z _ => h z)
    rw [hμ.2.2] at this
    linarith
  obtain ⟨z0, hz0⟩ := hpos
  have hlt : ∑ z, μ z * (3 * (C : ℝ)) <
      ∑ z, μ z * ((F.filter fun c => ntrue (F.ext z) c = 2).card : ℝ) := by
    apply sum_lt_sum
    · intro z _
      by_cases hz : μ z = 0
      · rw [hz, zero_mul, zero_mul]
      · have hmod : z ∈ F.models := by
          by_contra hn
          exact hz (hμ.2.1 z hn)
        have := hno z hmod
        have h3 : (3 * C : ℝ) < ((F.filter fun c => ntrue (F.ext z) c = 2).card : ℝ) := by
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_left h3.le (hμ.1 z)
    · refine ⟨z0, mem_univ _, ?_⟩
      have hmod : z0 ∈ F.models := by
        by_contra hn
        rw [hμ.2.1 z0 hn] at hz0
        exact lt_irrefl _ hz0
      have h3 : (3 * C : ℝ) < ((F.filter fun c => ntrue (F.ext z0) c = 2).card : ℝ) := by
        exact_mod_cast hno z0 hmod
      exact mul_lt_mul_of_pos_left h3 hz0
  rw [← sum_mul, hμ.2.2, one_mul] at hlt
  linarith

lemma ntrue_le (x : V → Bool) (c : Clause V) (hex : c.card = 3 ∧ (c.image Prod.fst).card = 3) :
    ntrue x c ≤ 3 := by
  rw [ntrue, ← hex.1]
  exact card_filter_le _ _

omit [DecidableEq V] in
lemma ntrue_pos_iff (x : V → Bool) (c : Clause V) : 0 < ntrue x c ↔ ∃ l ∈ c, x l.1 = l.2 := by
  rw [ntrue, card_pos]
  constructor
  · rintro ⟨l, hl⟩
    rw [mem_filter] at hl
    exact ⟨l, hl.1, hl.2⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, mem_filter.2 ⟨hl, hv⟩⟩

lemma false_unique (x : V → Bool) (c : Clause V) (hex : c.card = 3 ∧ (c.image Prod.fst).card = 3)
    (h2 : ntrue x c = 2) : ∃ l0 ∈ c, x l0.1 ≠ l0.2 ∧ ∀ l ∈ c, x l.1 ≠ l.2 → l = l0 := by
  obtain ⟨a, b, d, α, β, γ, hab, had, hbd, rfl⟩ := exact_triple hex
  rw [ntrue_triple hab had hbd] at h2
  have key : ∀ l ∈ ({(a, α), (b, β), (d, γ)} : Clause V), x l.1 ≠ l.2 →
      l = (a, α) ∨ l = (b, β) ∨ l = (d, γ) := by
    intro l hl _
    simpa using hl
  by_cases ha : x a = α
  · by_cases hb : x b = β
    · by_cases hd : x d = γ
      · rw [if_pos ha, if_pos hb, if_pos hd] at h2
        norm_num at h2
      · refine ⟨(d, γ), by simp, hd, fun l hl hlf => ?_⟩
        rcases key l hl hlf with rfl | rfl | rfl
        · exact absurd ha hlf
        · exact absurd hb hlf
        · rfl
    · by_cases hd : x d = γ
      · refine ⟨(b, β), by simp, hb, fun l hl hlf => ?_⟩
        rcases key l hl hlf with rfl | rfl | rfl
        · exact absurd ha hlf
        · rfl
        · exact absurd hd hlf
      · rw [if_pos ha, if_neg hb, if_neg hd] at h2
        norm_num at h2
  · by_cases hb : x b = β
    · by_cases hd : x d = γ
      · refine ⟨(a, α), by simp, ha, fun l hl hlf => ?_⟩
        rcases key l hl hlf with rfl | rfl | rfl
        · rfl
        · exact absurd hb hlf
        · exact absurd hd hlf
      · rw [if_neg ha, if_pos hb, if_neg hd] at h2
        norm_num at h2
    · rw [if_neg ha, if_neg hb] at h2
      split_ifs at h2 <;> norm_num at h2

lemma parity_iff (y : V → Bool) (c : Clause V) (hex : c.card = 3 ∧ (c.image Prod.fst).card = 3) :
    EqHolds y (c.image Prod.fst, parityRHS c) ↔ Odd (ntrue y c) := by
  obtain ⟨a, b, d, α, β, γ, hab, had, hbd, rfl⟩ := exact_triple hex
  exact parity_triple hab had hbd α β γ y

lemma other_lit (c : Clause V) (hex : c.card = 3 ∧ (c.image Prod.fst).card = 3) (l0 : Lit V) :
    ∃ l ∈ c, l ≠ l0 := by
  by_contra h
  push Not at h
  have : c ⊆ {l0} := fun l hl => mem_singleton.2 (h l hl)
  have := card_le_card this
  rw [hex.1, card_singleton] at this
  omega

theorem smallBiasSearch : SmallBiasSearch := by
  intro V _ F C oracle
  refine ⟨solveA_sound F (3 * C) oracle, fun hF => ⟨candidates_card F (3 * C) hF,
    fun hNY hadm => ?_⟩⟩
  obtain ⟨μ, hμ, hβ⟩ := hNY
  obtain ⟨z, hz, hcnt⟩ := exist_good F hF C μ hμ hβ
  have hxF := model_holds F hz
  set x := F.ext z with hx
  let T : Finset (Clause V × Lit V) := (F.filter fun c => ntrue x c = 2).biUnion
    fun c => (c.filter fun l => x l.1 ≠ l.2).image fun l => (c, l)
  have memT : ∀ p, p ∈ T ↔ p.1 ∈ F ∧ ntrue x p.1 = 2 ∧ p.2 ∈ p.1 ∧ x p.2.1 ≠ p.2.2 := by
    intro p
    constructor
    · intro hp
      simp only [T, mem_biUnion, mem_filter, mem_image] at hp
      obtain ⟨c, ⟨hc, h2⟩, l, ⟨hl, hlv⟩, rfl⟩ := hp
      exact ⟨hc, h2, hl, hlv⟩
    · rintro ⟨hc, h2, hl, hlv⟩
      simp only [T, mem_biUnion, mem_filter, mem_image]
      exact ⟨p.1, ⟨hc, h2⟩, p.2, ⟨hl, hlv⟩, rfl⟩
  have hfun : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q := by
    intro p hp q hq h
    obtain ⟨hc, h2, hl, hlv⟩ := (memT p).1 hp
    obtain ⟨-, -, hl', hlv'⟩ := (memT q).1 hq
    obtain ⟨l0, -, -, huniq⟩ := false_unique x p.1 (hF _ hc) h2
    have e1 := huniq p.2 hl hlv
    have e2 := huniq q.2 (h ▸ hl') hlv'
    exact Prod.ext h (e1.trans e2.symm)
  have hcard : T.card ≤ 3 * C := by
    refine card_biUnion_le.trans ?_
    calc ∑ c ∈ F.filter (fun c => ntrue x c = 2),
          ((c.filter fun l => x l.1 ≠ l.2).image fun l => (c, l)).card
        ≤ ∑ _c ∈ F.filter (fun c => ntrue x c = 2), 1 := by
          apply sum_le_sum
          intro c hc
          rw [mem_filter] at hc
          refine card_image_le.trans (card_le_one.2 ?_)
          intro l hl l' hl'
          rw [mem_filter] at hl hl'
          obtain ⟨l0, -, -, huniq⟩ := false_unique x c (hF c hc.1) hc.2
          exact (huniq l hl.1 hl.2).trans (huniq l' hl'.1 hl'.2).symm
      _ = (F.filter fun c => ntrue x c = 2).card := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ 3 * C := hcnt
  have hTc : T ∈ candidates F (3 * C) := by
    rw [mem_candidates]
    refine ⟨?_, hcard, hfun⟩
    intro p hp
    obtain ⟨hc, -, hl, -⟩ := (memT p).1 hp
    simp only [exceptionPairs, mem_biUnion, mem_image]
    exact ⟨p.1, hc, p.2, hl, rfl⟩
  have hsys : ∀ q ∈ system F T, EqHolds x q := by
    intro q hq
    simp only [system, mem_union, mem_biUnion, mem_image, mem_filter] at hq
    rcases hq with ⟨p, hp, l, hl, rfl⟩ | ⟨c, ⟨hc, hnot⟩, rfl⟩
    · rw [eqHolds_single]
      obtain ⟨hc, h2, hl0, hlv0⟩ := (memT p).1 hp
      obtain ⟨l0, -, -, huniq⟩ := false_unique x p.1 (hF _ hc) h2
      split_ifs with he
      · rw [he]
        revert hlv0
        cases x p.2.1 <;> cases p.2.2 <;> simp
      · by_contra hne
        have e1 := huniq l hl hne
        have e2 := huniq p.2 hl0 hlv0
        exact he (e1.trans e2.symm)
    · rw [parity_iff x c (hF c hc)]
      have hpos : 0 < ntrue x c := (ntrue_pos_iff x c).2 (hxF c hc)
      have hle := ntrue_le x c (hF c hc)
      have hne2 : ntrue x c ≠ 2 := by
        intro h2
        obtain ⟨l0, hl0, hlv0, -⟩ := false_unique x c (hF c hc) h2
        exact hnot (c, l0) ((memT (c, l0)).2 ⟨hc, h2, hl0, hlv0⟩) rfl
      have : ntrue x c = 1 ∨ ntrue x c = 3 := by omega
      rcases this with h | h <;> rw [h] <;> decide
  obtain ⟨y, hy, hysys⟩ := hadm _ ⟨x, hsys⟩
  have hFy : F.Holds y := by
    intro c hc
    by_cases hex : ∃ p ∈ T, p.1 = c
    · obtain ⟨p, hp, rfl⟩ := hex
      obtain ⟨l, hl, hne⟩ := other_lit p.1 (hF _ hc) p.2
      have hq : (({l.1}, if l = p.2 then !l.2 else l.2) : Finset V × Bool) ∈ system F T := by
        simp only [system, mem_union, mem_biUnion, mem_image]
        exact Or.inl ⟨p, hp, l, hl, rfl⟩
      have := hysys _ hq
      rw [if_neg hne, eqHolds_single] at this
      exact ⟨l, hl, this⟩
    · push Not at hex
      have hq : (c.image Prod.fst, parityRHS c) ∈ system F T := by
        simp only [system, mem_union, mem_image, mem_filter]
        exact Or.inr ⟨c, ⟨hc, fun p hp => hex p hp⟩, rfl⟩
      have hodd := (parity_iff y c (hF c hc)).1 (hysys _ hq)
      have hpos : 0 < ntrue y c := by
        obtain ⟨k, hk⟩ := hodd
        omega
      exact (ntrue_pos_iff y c).1 hpos
  refine ⟨fun i => y i, ?_⟩
  simp only [solveA, mem_biUnion]
  refine ⟨T, hTc, ?_⟩
  rw [hy]
  simp [hFy]

end Algorithm

end B0004
