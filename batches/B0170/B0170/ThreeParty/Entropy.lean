module

public import B0047.Quantum.States
public import B0170.Statements.Main

@[expose] public section

namespace B0170

open B0047

theorem card_filter_curry_prod {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] {q : ℕ} (R : ι → (β → Fin q) → Prop) [∀ j, DecidablePred (R j)] :
    (Finset.univ.filter fun x : ι × β → Fin q => ∀ j, R j fun s => x (j, s)).card =
      ∏ j, (Finset.univ.filter (R j)).card := by
  rw [← Fintype.card_subtype]
  let e : {x : ι × β → Fin q // ∀ j, R j fun s => x (j, s)} ≃
      ((j : ι) → {y : β → Fin q // R j y}) :=
    { toFun := fun x j => ⟨fun s => x.1 (j, s), x.2 j⟩
      invFun := fun y => ⟨fun p => (y p.1).1 p.2, fun j => (y j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => Fintype.card_subtype (R j)

theorem card_vanish_curry_prod {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] {q : ℕ} [NeZero q] (Q : ι → (β → Fin q) → Prop)
    [∀ j, DecidablePred (Q j)] (Z : ι × β → Prop) [DecidablePred Z]
    (p : (ι × β → Fin q) → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ (∀ j, Q j fun s => x (j, s)) ∧ ∀ i, Z i → x i = 0) :
    (Finset.univ.filter p).card =
      ∏ j, (Finset.univ.filter fun y : β → Fin q => Q j y ∧ ∀ s, Z (j, s) → y s = 0).card := by
  rw [← card_filter_curry_prod]
  refine card_filter_iff fun x => ?_
  rw [hp]
  constructor
  · rintro ⟨h1, h2⟩ j
    exact ⟨h1 j, fun s hs => h2 (j, s) hs⟩
  · intro h
    exact ⟨fun j => (h j).1, fun i hi => (h i.1).2 i.2 hi⟩

theorem ghz22_vanish : ∀ K' : Finset (Fin 2),
    (Finset.univ.filter fun y : Fin 2 → Fin 2 => ghzCode y ∧ ∀ s ∈ K', y s = 0).card =
      2 ^ expoG K' := by
  decide +kernel

abbrev Reg3 := (Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 3 × Fin 2)

def code3 (x : Reg3 → Fin 2) : Prop :=
  (∀ j, ghzCode fun s => x (.inl (j, s))) ∧ ∀ j y, ghzCode fun s => x (.inr (j, y, s))

instance decCode3 : DecidablePred code3 := fun x =>
  inferInstanceAs (Decidable ((∀ j, ghzCode fun s => x (.inl (j, s))) ∧
    ∀ j y, ghzCode fun s => x (.inr (j, y, s))))

theorem code3_zero : code3 0 := ⟨fun _ => ghzCode_zero, fun _ _ => ghzCode_zero⟩

theorem code3_sub (x y : Reg3 → Fin 2) (hx : code3 x) (hy : code3 y) : code3 (x - y) :=
  ⟨fun j => ghzCode_sub (hx.1 j) (hy.1 j), fun j z => ghzCode_sub (hx.2 j z) (hy.2 j z)⟩

noncomputable def α3 : ℝ := (Real.sqrt 2)⁻¹ ^ 8

theorem state3_eq : state3 = codeState code3 α3 := by
  funext x
  unfold state3 codeState
  rw [← Fintype.prod_prod_type' (fun j y => ghzAmp fun s => x (.inr (j, y, s))), prod_ghzAmp,
    prod_ghzAmp]
  simp only [Fintype.card_prod, Fintype.card_fin]
  by_cases hA : ∀ j : Fin 2, ghzCode fun s => x (.inl (j, s))
  · by_cases hB : ∀ p : Fin 2 × Fin 3, ghzCode fun s => x (.inr (p.1, p.2, s))
    · have hP : code3 x := ⟨hA, fun j y => hB (j, y)⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB),
        ite_eq_left_of_eq_true _ _ (eq_true hP), α3]
      push_cast
      ring
    · have hP : ¬ code3 x := fun h => hB fun p => h.2 p.1 p.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_right_of_eq_false _ _ (eq_false hB),
        ite_eq_right_of_eq_false _ _ (eq_false hP), mul_zero]
  · have hP : ¬ code3 x := fun h => hA h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_right_of_eq_false _ _ (eq_false hP),
      zero_mul]

theorem count3 (Z : Reg3 → Prop) [DecidablePred Z] (p : (Reg3 → Fin 2) → Prop)
    [DecidablePred p] (hp : ∀ x, p x ↔ code3 x ∧ ∀ i, Z i → x i = 0) :
    (Finset.univ.filter p).card =
      2 ^ ((∑ j : Fin 2, expoG (Finset.univ.filter fun s => Z (.inl (j, s)))) +
        ∑ j : Fin 2, ∑ y : Fin 3, expoG (Finset.univ.filter fun s => Z (.inr (j, y, s)))) := by
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    card_vanish_sum (fun y : Fin 2 × Fin 4 → Fin 2 => ∀ j, ghzCode fun s => y (j, s))
      (fun z : Fin 2 × (Fin 3 × Fin 2) → Fin 2 => ∀ j y, ghzCode fun s => z (j, y, s)) Z p
      (fun x => by rw [hp]; rfl)]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (card_vanish_curry (fun _ => ghzCode) (fun a => Z (.inl a)) _
      fun _ => Iff.rfl).trans (Finset.prod_congr rfl fun j _ => ?_)
    rw [← ghz42_vanish]
    exact card_filter_iff fun y => by simp
  · refine (card_vanish_curry_prod
      (fun _ (z : Fin 3 × Fin 2 → Fin 2) => ∀ y, ghzCode fun s => z (y, s))
      (fun a => Z (.inr a)) _ fun _ => Iff.rfl).trans (Finset.prod_congr rfl fun j _ => ?_)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (card_vanish_curry (fun _ => ghzCode) (fun b => Z (.inr (j, b))) _
      fun _ => Iff.rfl).trans (Finset.prod_congr rfl fun y _ => ?_)
    rw [← ghz22_vanish]
    exact card_filter_iff fun z => by simp

theorem N3_card : (Finset.univ.filter code3).card = 2 ^ 8 := by
  have h := count3 (fun _ => False) code3 fun x => by simp
  have e4 : (Finset.univ.filter fun _ : Fin 4 => False) = ∅ := by simp
  have e2 : (Finset.univ.filter fun _ : Fin 2 => False) = ∅ := by simp
  simp only [e4, e2, expoG_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  exact h

def regs3a (U : Finset Site3) : Finset (Fin 4) :=
  Finset.univ.filter fun s => ![Site3.a, .b, .c, .d] s ∈ U

def regs3b (U : Finset Site3) (y : Fin 3) : Finset (Fin 2) :=
  Finset.univ.filter fun s => (if s = 0 then ![Site3.a, .b, .c] y else .e) ∈ U

def g3 (U : Finset Site3) : ℕ := 2 * ghzI (regs3a U) + 2 * ∑ y, ghzI (regs3b U y)

theorem bulk3_eq (U : Finset Site3) : bulk3 U = g3 U := by
  have hα : α3 ^ 2 * ((Finset.univ.filter code3).card : ℝ) = 1 := by
    rw [N3_card, Nat.cast_pow, Nat.cast_ofNat]
    exact inv_sqrt_two_pow_sq 8
  have ha : ∀ j : Fin 2, (Finset.univ.filter fun s =>
      Sum.inl (j, s) ∈ Finset.univ.filter fun r => place3 r ∈ U) = regs3a U :=
    fun j => filter_mem_filter _ _
  have hac : ∀ j : Fin 2, (Finset.univ.filter fun s =>
      Sum.inl (j, s) ∉ Finset.univ.filter fun r => place3 r ∈ U) = (regs3a U)ᶜ :=
    fun j => filter_not_mem_filter _ _
  have hb : ∀ (j : Fin 2) (y : Fin 3), (Finset.univ.filter fun s =>
      Sum.inr (j, y, s) ∈ Finset.univ.filter fun r => place3 r ∈ U) = regs3b U y :=
    fun j y => filter_mem_filter _ _
  have hbc : ∀ (j : Fin 2) (y : Fin 3), (Finset.univ.filter fun s =>
      Sum.inr (j, y, s) ∉ Finset.univ.filter fun r => place3 r ∈ U) = (regs3b U y)ᶜ :=
    fun j y => filter_not_mem_filter _ _
  have hIn := count3 (fun i => i ∉ Finset.univ.filter fun r => place3 r ∈ U)
    (fun x => code3 x ∧ ∀ i, i ∉ (Finset.univ.filter fun r => place3 r ∈ U) → x i = 0)
    fun _ => Iff.rfl
  have hOut := count3 (fun i => i ∈ Finset.univ.filter fun r => place3 r ∈ U)
    (fun x => code3 x ∧ ∀ i ∈ (Finset.univ.filter fun r => place3 r ∈ U), x i = 0)
    fun _ => Iff.rfl
  have h := entropy_div_log code3_zero code3_sub α3 hα
    (Finset.univ.filter fun r => place3 r ∈ U) (by norm_num) N3_card hIn hOut
  simp only [ha, hac, hb, hbc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_ofNat] at h
  rw [bulk3, state3_eq, h, g3]
  have eA := expoG_ghzI (regs3a U)
  have eB := fun y => expoG_ghzI (regs3b U y)
  push_cast
  simp only [Fin.sum_univ_three]
  linarith [eB 0, eB 1, eB 2]

end B0170
