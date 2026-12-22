module

public import B0047.Quantum.States

@[expose] public section

namespace B0047

abbrev PBdyTail := @GhzPair 19 4 12 3

def PBdy (x : Fin 5 ⊕ (Fin 19 × Fin 4) ⊕ (Fin 12 × Fin 3) → Fin 2) : Prop :=
  ghzCode (fun s => x (.inl s)) ∧
    ((∀ j, ghzCode fun s => x (.inr (.inl (j, s)))) ∧ ∀ j, ghzCode fun s => x (.inr (.inr (j, s))))

instance decPBdy : DecidablePred PBdy := fun x =>
  @instDecidableAnd _ _ (decGhz _)
    (@instDecidableAnd _ _
      (@Fintype.decidableForallFintype (Fin 19) _
        (fun j => decGhz fun s => x (.inr (.inl (j, s)))) _)
      (@Fintype.decidableForallFintype (Fin 12) _
        (fun j => decGhz fun s => x (.inr (.inr (j, s)))) _))

theorem PBdy_zero : PBdy 0 := ⟨ghzCode_zero, fun _ => ghzCode_zero, fun _ => ghzCode_zero⟩

theorem PBdy_sub (x y : Fin 5 ⊕ (Fin 19 × Fin 4) ⊕ (Fin 12 × Fin 3) → Fin 2) (hx : PBdy x)
    (hy : PBdy y) : PBdy (x - y) :=
  ⟨ghzCode_sub hx.1 hy.1, fun j => ghzCode_sub (hx.2.1 j) (hy.2.1 j),
    fun j => ghzCode_sub (hx.2.2 j) (hy.2.2 j)⟩

noncomputable def αBdy : ℝ := (Real.sqrt 2)⁻¹ ^ 32

theorem stateBdy_eq : stateBdy = codeState PBdy αBdy := by
  funext x
  unfold stateBdy codeState
  rw [ghzAmp_eq, prod_ghzAmp, prod_ghzAmp]
  by_cases hP : PBdy x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hP.1), ite_eq_left_of_eq_true _ _ (eq_true hP.2.1),
      ite_eq_left_of_eq_true _ _ (eq_true hP.2.2), ite_eq_left_of_eq_true _ _ (eq_true hP), αBdy]
    push_cast
    simp only [Fintype.card_fin]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
    by_cases hA : ghzCode fun s => x (.inl s)
    · by_cases hB : ∀ j : Fin 19, ghzCode fun s => x (.inr (.inl (j, s)))
      · have hC : ¬ ∀ j : Fin 12, ghzCode fun s => x (.inr (.inr (j, s))) :=
          fun hC => hP ⟨hA, hB, hC⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hC), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hB), mul_zero, zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hA), zero_mul, zero_mul]

theorem countBdy (Z : Fin 5 ⊕ (Fin 19 × Fin 4) ⊕ (Fin 12 × Fin 3) → Prop) [DecidablePred Z]
    (p : (Fin 5 ⊕ (Fin 19 × Fin 4) ⊕ (Fin 12 × Fin 3) → Fin 2) → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ PBdy x ∧ ∀ i, Z i → x i = 0) :
    (Finset.univ.filter p).card =
      2 ^ (expoG (Finset.univ.filter fun s => Z (.inl s)) +
        ((∑ j : Fin 19, expoG (Finset.univ.filter fun s => Z (.inr (.inl (j, s))))) +
          ∑ j : Fin 12, expoG (Finset.univ.filter fun s => Z (.inr (.inr (j, s)))))) := by
  rw [pow_add, card_vanish_sum (fun y : Fin 5 → Fin 2 => ghzCode y) PBdyTail Z p hp]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (card_filter_iff fun y => by simp).trans (ghz52_vanish _)
  · exact count_ghzPair ghz42_vanish ghz32_vanish (fun b => Z (.inr b)) _ fun _ => Iff.rfl

theorem NBdy_card : (Finset.univ.filter PBdy).card = 2 ^ 32 := by
  have h := countBdy (fun _ => False) PBdy fun x => by simp
  have e5 : (Finset.univ.filter fun _ : Fin 5 => False) = ∅ := by simp
  have e4 : (Finset.univ.filter fun _ : Fin 4 => False) = ∅ := by simp
  have e3 : (Finset.univ.filter fun _ : Fin 3 => False) = ∅ := by simp
  simp only [e5, e4, e3, expoG_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  exact h

def regsBdyA (S : Finset Party4) : Finset (Fin 5) :=
  Finset.univ.filter fun s => ![Party4.A, .B, .C, .D, .E] s ∈ S

def regsBdyB (S : Finset Party4) : Finset (Fin 4) :=
  Finset.univ.filter fun s => ![Party4.B, .C, .D, .E] s ∈ S

def regsBdyC (S : Finset Party4) : Finset (Fin 3) :=
  Finset.univ.filter fun s => ![Party4.A, .B, .C] s ∈ S

def gBdy (S : Finset Party4) : ℕ :=
  ghzI (regsBdyA S) + 19 * ghzI (regsBdyB S) + 12 * ghzI (regsBdyC S)

theorem entropyBdy_eq (S : Finset Party4) :
    entropy (Finset.univ.filter fun r => placeBdy r ∈ S) stateBdy / Real.log 2 = gBdy S := by
  have hα : αBdy ^ 2 * ((Finset.univ.filter PBdy).card : ℝ) = 1 := by
    rw [NBdy_card, Nat.cast_pow, Nat.cast_ofNat]
    exact inv_sqrt_two_pow_sq 32
  have ha : (Finset.univ.filter fun s =>
      Sum.inl s ∈ Finset.univ.filter fun r => placeBdy r ∈ S) = regsBdyA S :=
    filter_mem_filter _ _
  have hac : (Finset.univ.filter fun s =>
      Sum.inl s ∉ Finset.univ.filter fun r => placeBdy r ∈ S) = (regsBdyA S)ᶜ :=
    filter_not_mem_filter _ _
  have hb : ∀ j : Fin 19, (Finset.univ.filter fun s =>
      Sum.inr (Sum.inl (j, s)) ∈ Finset.univ.filter fun r => placeBdy r ∈ S) = regsBdyB S :=
    fun j => filter_mem_filter _ _
  have hbc : ∀ j : Fin 19, (Finset.univ.filter fun s =>
      Sum.inr (Sum.inl (j, s)) ∉ Finset.univ.filter fun r => placeBdy r ∈ S) = (regsBdyB S)ᶜ :=
    fun j => filter_not_mem_filter _ _
  have hc : ∀ j : Fin 12, (Finset.univ.filter fun s =>
      Sum.inr (Sum.inr (j, s)) ∈ Finset.univ.filter fun r => placeBdy r ∈ S) = regsBdyC S :=
    fun j => filter_mem_filter _ _
  have hcc : ∀ j : Fin 12, (Finset.univ.filter fun s =>
      Sum.inr (Sum.inr (j, s)) ∉ Finset.univ.filter fun r => placeBdy r ∈ S) = (regsBdyC S)ᶜ :=
    fun j => filter_not_mem_filter _ _
  have h := entropy_div_log PBdy_zero PBdy_sub αBdy hα (Finset.univ.filter fun r => placeBdy r ∈ S)
    (by norm_num) NBdy_card
    ((card_filter_iff fun _ => Iff.rfl).trans (countBdy _ _ fun _ => Iff.rfl))
    ((card_filter_iff fun _ => Iff.rfl).trans (countBdy _ _ fun _ => Iff.rfl))
  simp only [ha, hac, hb, hbc, hc, hcc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.cast_ofNat] at h
  rw [stateBdy_eq, h, gBdy]
  have e5 := expoG_ghzI (regsBdyA S)
  have e4 := expoG_ghzI (regsBdyB S)
  have e3 := expoG_ghzI (regsBdyC S)
  push_cast
  linarith

end B0047
