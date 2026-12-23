module

public import B0067.Realisation.Code

@[expose] public section

namespace B0067

open Matrix B0047

def outerExponent (S : Finset Party5) : ℕ :=
  ∑ j : Fin 9, if j = 0 then expoG (Finset.univ.filter fun s => outerParty j s ∈ S)
    else 2 - min (Finset.univ.filter fun s => outerParty j s ∈ S).card 2

def unconstrainedInner (S : Finset Party5) : ℕ :=
  (Finset.univ.filter fun i : Fin 10 => ∀ s, ¬ innerParty i s ∈ S).card

theorem card_outer (S : Finset Party5) :
    (Finset.univ.filter fun u : Fin 9 × Fin 4 → ZMod 3 =>
      (∀ j, outerCode j fun s => u (j, s)) ∧ ∀ r, outerParty r.1 r.2 ∈ S → u r = 0).card =
      3 ^ outerExponent S := by
  have key : ∀ u : Fin 9 × Fin 4 → ZMod 3,
      ((∀ j, outerCode j fun s => u (j, s)) ∧ ∀ r, outerParty r.1 r.2 ∈ S → u r = 0) ↔
        ∀ j, (outerCode j fun s => u (j, s)) ∧ ∀ s, outerParty j s ∈ S → u (j, s) = 0 :=
    fun u => ⟨fun h j => ⟨h.1 j, fun s hs => h.2 (j, s) hs⟩,
      fun h => ⟨fun j => (h j).1, fun r hr => (h r.1).2 r.2 hr⟩⟩
  rw [outerExponent, ← Finset.prod_pow_eq_pow_sum]
  refine ((card_filter_iff key).trans (card_filter_curry fun j z =>
    outerCode j z ∧ ∀ s, outerParty j s ∈ S → z s = 0)).trans
    (Finset.prod_congr rfl fun j _ => ?_)
  by_cases hj : j = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), ← ghz43_vanish]
    exact card_filter_iff fun z => by simp [outerCode, hj]; exact fun _ => Iff.rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ← mds_vanish]
    exact card_filter_iff fun z => by simp [outerCode, hj]; exact fun _ => Iff.rfl

theorem card_blockCode {E : Type} [Fintype E] [DecidableEq E] (e₀ : E → Party5) {k : ℕ}
    (G : Matrix (Fin k) (Fin 10 ⊕ E) (ZMod 3))
    (hG : Function.Injective fun l : Fin k → ZMod 3 => l ᵥ* G) (S : Finset Party5)
    {U V : Matrix (Fin k) (Fin k) (ZMod 3)} {r : ℕ} {p : Fin k → Fin 10 ⊕ E}
    (h : IsRowReduction G (vanishingCoord fun c => innerPlace e₀ c ∈ S) U V r p) :
    (Finset.univ.filter fun y : BlockRegister E → ZMod 3 =>
      BlockCode G y ∧ ∀ c, blockPlace e₀ c ∈ S → y c = 0).card =
      3 ^ (outerExponent S + (unconstrainedInner S + (k - r))) := by
  have key : ∀ y : BlockRegister E → ZMod 3,
      (BlockCode G y ∧ ∀ c, blockPlace e₀ c ∈ S → y c = 0) ↔
      (((∀ j, outerCode j fun s => y (.inl (j, s))) ∧
          ∀ r, outerParty r.1 r.2 ∈ S → y (.inl r) = 0) ∧
        (PreimageCode (IsCodeword G) (fun c => y (.inr c)) ∧
          ∀ c, innerPlace e₀ c ∈ S → y (.inr c) = 0)) := by
    intro y
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun r hr => h3 (.inl r) hr⟩, h2, fun c hc => h3 (.inr c) hc⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      refine ⟨⟨h1, h2⟩, fun c hc => ?_⟩
      cases c with
      | inl r => exact h3 r hc
      | inr c => exact h4 c hc
  have e1 := card_filter_sum
    (fun u : Fin 9 × Fin 4 → ZMod 3 =>
      (∀ j, outerCode j fun s => u (j, s)) ∧ ∀ r, outerParty r.1 r.2 ∈ S → u r = 0)
    (fun x : (Fin 10 × Fin 3) ⊕ E → ZMod 3 =>
      PreimageCode (IsCodeword G) x ∧ ∀ c, innerPlace e₀ c ∈ S → x c = 0)
  have e2 := card_outer S
  have e3 := card_preimageCode (IsCodeword G) fun c => innerPlace e₀ c ∈ S
  have e4 := card_codeword_vanish G hG (vanishingCoord fun c => innerPlace e₀ c ∈ S)
  have e5 := card_vecMul_vanish G _ h
  refine (card_filter_iff key).trans (e1.trans ?_)
  rw [pow_add]
  refine congrArg₂ (· * ·) ((card_filter_iff fun _ => Iff.rfl).trans e2) ?_
  refine (card_filter_iff fun _ => Iff.rfl).trans (e3.trans ?_)
  rw [pow_add]
  refine congrArg₂ (· * ·) rfl ?_
  exact (card_filter_iff fun _ => Iff.rfl).trans
    (e4.trans ((card_filter_iff fun _ => Iff.rfl).trans e5))

def exponent (S : Finset Party5) : ℕ :=
  9 * (outerExponent S + (unconstrainedInner S + (5 - (entry reductionsBlock S).rank))) +
    (outerExponent S + (unconstrainedInner S + (8 - (entry reductionsLast S).rank)))

theorem card_registerCode (S : Finset Party5) :
    (Finset.univ.filter fun x : Register → ZMod 3 =>
      RegisterCode x ∧ ∀ c, place c ∈ S → x c = 0).card = 3 ^ exponent S := by
  have key : ∀ x : Register → ZMod 3, (RegisterCode x ∧ ∀ c, place c ∈ S → x c = 0) ↔
      ((∀ c, BlockCode generatorBlock (fun y => x (.inl (c, y))) ∧
          ∀ y, blockPlace Empty.elim y ∈ S → x (.inl (c, y)) = 0) ∧
        (BlockCode generatorLast (fun y => x (.inr y)) ∧
          ∀ y, blockPlace id y ∈ S → x (.inr y) = 0)) := by
    intro x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun c => ⟨h1 c, fun y hy => h3 (.inl (c, y)) hy⟩, h2, fun y hy => h3 (.inr y) hy⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun c => (h1 c).1, h2⟩, fun c hc => ?_⟩
      cases c with
      | inl r => exact (h1 r.1).2 r.2 hc
      | inr y => exact h3 y hc
  have e1 := card_filter_sum
    (fun u : Fin 9 × BlockRegister Empty → ZMod 3 => ∀ c,
      BlockCode generatorBlock (fun y => u (c, y)) ∧
        ∀ y, blockPlace Empty.elim y ∈ S → u (c, y) = 0)
    (fun z : BlockRegister Party5 → ZMod 3 =>
      BlockCode generatorLast z ∧ ∀ y, blockPlace id y ∈ S → z y = 0)
  have e2 := card_filter_curry fun (_ : Fin 9) (y : BlockRegister Empty → ZMod 3) =>
    BlockCode generatorBlock y ∧ ∀ c', blockPlace Empty.elim c' ∈ S → y c' = 0
  have e3 := card_blockCode Empty.elim generatorBlock
    (vecMul_injective generatorBlock reductionsBlock_full.1 reductionsBlock_full.2) S
    (reductionsBlock_valid S)
  have e4 := card_blockCode id generatorLast
    (vecMul_injective generatorLast reductionsLast_full.1 reductionsLast_full.2) S
    (reductionsLast_valid S)
  refine (card_filter_iff key).trans (e1.trans ?_)
  have he : exponent S =
      (outerExponent S + (unconstrainedInner S + (5 - (entry reductionsBlock S).rank))) * 9 +
        (outerExponent S + (unconstrainedInner S + (8 - (entry reductionsLast S).rank))) := by
    rw [exponent]
    ring
  rw [he, pow_add, pow_mul]
  refine congrArg₂ (· * ·) ?_ ((card_filter_iff fun _ => Iff.rfl).trans e4)
  refine (card_filter_iff fun _ => Iff.rfl).trans (e2.trans ?_)
  rw [Finset.prod_const]
  exact congrArg (· ^ (Finset.univ : Finset (Fin 9)).card)
    ((card_filter_iff fun _ => Iff.rfl).trans e3)

end B0067
