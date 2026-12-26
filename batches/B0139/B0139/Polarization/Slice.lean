module

public import B0139.Polarization.Block

@[expose] public section

namespace B0139

open Finset Real Matrix B0061

section SplitAt

variable {J X β γ : Type*} [Fintype J] [DecidableEq J] [Fintype X] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

theorem entropyNats_prodLaw_splitAt {ν : J → X → ℝ} (hν : ∀ j, IsLaw (ν j)) (a : J)
    (f : X → β) (g : ({j // j ≠ a} → X) → γ) :
    entropyNats (prodLaw ν) (fun ω => (f (ω a), g fun j => ω j)) =
      entropyNats (ν a) f + entropyNats (prodLaw fun j : {j // j ≠ a} => ν j) g := by
  have hP : ∀ ω, prodLaw ν ω = (fun z : X × ({j // j ≠ a} → X) =>
      ν a z.1 * prodLaw (fun j : {j // j ≠ a} => ν j) z.2) (Equiv.piSplitAt a (fun _ => X) ω) := by
    intro ω
    simp only [prodLaw, Equiv.piSplitAt_apply]
    exact Fintype.prod_eq_mul_prod_subtype_ne _ a
  have hF : (fun ω : J → X => (f (ω a), g fun j => ω j)) =
      fun ω => (fun z : X × ({j // j ≠ a} → X) => (f z.1, g z.2))
        (Equiv.piSplitAt a (fun _ => X) ω) := rfl
  rw [hF, funext hP, entropyNats_comp_equiv (Equiv.piSplitAt a (fun _ => X))
    (fun z : X × ({j // j ≠ a} → X) => ν a z.1 * prodLaw (fun j : {j // j ≠ a} => ν j) z.2)
    (fun z => (f z.1, g z.2))]
  exact entropyNats_pair_prod (hν a) (isLaw_prodLaw fun j : {j // j ≠ a} => hν j) f g

end SplitAt

section Restrict

theorem option_restrict_eq_iff {κ X : Type*} (q : κ → Prop) [DecidablePred q] (f g : κ → X) :
    ((fun j => if q j then some (f j) else none) = fun j => if q j then some (g j) else none) ↔
      ∀ j, q j → f j = g j := by
  simp only [funext_iff]
  constructor
  · intro h j hj
    have := h j
    simpa [hj] using this
  · intro h j
    by_cases hj : q j
    · simp [hj, h j hj]
    · simp [hj]

end Restrict

section Slice

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
  {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem sideEntropy_eq_rows (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p)) (e : κ × κ ≃ ι)
    (T : Finset ι) :
    sideEntropy μ C T = entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
      (fun η => fun i : ↥(T.disjSum (univ : Finset ι)) =>
        sourceFamily C (blockEquiv e (ZMod p × 𝒴) η) i.1) := by
  unfold sideEntropy setEntropy
  rw [← entropyNats_comp_equiv (blockEquiv e (ZMod p × 𝒴)) (prodLaw fun _ : ι => μ)
    (fun ω => fun i : ↥(T.disjSum (univ : Finset ι)) => sourceFamily C ω i.1),
    funext (prodLaw_blockEquiv e μ)]

variable {Q : Matrix κ κ (ZMod p)} {C : Matrix ι ι (ZMod p)} {e : κ × κ ≃ ι}

def rowOutputs (Q : Matrix κ κ (ZMod p)) (r : κ → ZMod p × 𝒴) : κ → ZMod p :=
  Q *ᵥ fun y => (r y).1

theorem sideEntropy_rows_congr (μ : ZMod p × 𝒴 → ℝ)
    (hC : ∀ i j, C (e i) (e j) = Q i.1 j.1 * Q i.2 j.2) (S : Finset (κ × κ)) (t : Finset κ) :
    sideEntropy μ C ((S.filter fun z => z.1 ∈ t).map e.toEmbedding) =
      entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
        (fun η => ((fun z : ↥(S.filter fun z => z.1 ∈ t) =>
          ∑ j, Q z.1.1 j * rowOutputs Q (η j) z.1.2), fun i y => (η i y).2)) := by
  rw [sideEntropy_eq_rows μ C e]
  refine entropyNats_congr _ fun η η' => ?_
  rw [restrict_eq_iff, Prod.mk.injEq]
  simp only [funext_iff, Subtype.forall]
  constructor
  · intro h
    refine ⟨fun z hz => ?_, fun i y => ?_⟩
    · obtain ⟨a, x⟩ := z
      have := h (Sum.inl (e (a, x))) (by simpa using hz)
      simp only [sourceFamily_inl, Sum.inl.injEq, mulVec_blockEquiv e hC] at this
      exact this
    · have := h (Sum.inr (e (i, y))) (by simp)
      simpa [sourceFamily_inr, blockEquiv_apply] using this
  · rintro ⟨h1, h2⟩ i hi
    rcases i with i | i
    · simp only [inl_mem_disjSum, mem_map, Equiv.coe_toEmbedding] at hi
      obtain ⟨⟨a, x⟩, hz, rfl⟩ := hi
      simp only [sourceFamily_inl, mulVec_blockEquiv e hC]
      exact congrArg Sum.inl (h1 (a, x) hz)
    · obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective i
      simp only [sourceFamily_inr, blockEquiv_apply]
      exact congrArg Sum.inr (h2 a x)

theorem sideEntropy_eq_row (μ : ZMod p × 𝒴 → ℝ) (Q : Matrix κ κ (ZMod p)) (T : Finset κ) :
    sideEntropy μ Q T = entropyNats (prodLaw fun _ : κ => μ)
      (fun r => ((fun y : ↥T => rowOutputs Q r y.1), fun y => (r y).2)) := by
  unfold sideEntropy setEntropy
  refine entropyNats_congr _ fun r r' => ?_
  rw [restrict_eq_iff, Prod.mk.injEq]
  simp only [funext_iff, Subtype.forall]
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y => ?_⟩
    · have := h (Sum.inl y) (by simpa using hy)
      simpa [sourceFamily_inl, rowOutputs] using this
    · have := h (Sum.inr y) (by simp)
      simpa [sourceFamily_inr] using this
  · rintro ⟨h1, h2⟩ i hi
    rcases i with y | y
    · simp only [inl_mem_disjSum] at hi
      simp only [sourceFamily_inl]
      exact congrArg Sum.inl (h1 y hi)
    · simp only [sourceFamily_inr]
      exact congrArg Sum.inr (h2 y)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 1024 in
theorem sideEntropy_slice_step {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ) (val : κ → ℕ)
    (hval : Function.Injective val) (htri : ∀ i j, Q i j ≠ 0 → val j ≤ val i)
    (hdiag : ∀ i, Q i i ≠ 0) (hC : ∀ i j, C (e i) (e j) = Q i.1 j.1 * Q i.2 j.2)
    (S : Finset (κ × κ)) {a : κ} {s : Finset κ} (hs : ∀ x ∈ s, val x < val a) :
    sideEntropy μ Q (rowSlice S a) - sideEntropy μ Q ∅ ≤
      sideEntropy μ C ((S.filter fun z => z.1 ∈ insert a s).map e.toEmbedding) -
        sideEntropy μ C ((S.filter fun z => z.1 ∈ s).map e.toEmbedding) := by
  have hrow : ∀ j : κ, IsLaw (prodLaw fun _ : κ => μ) := fun _ => isLaw_prodLaw fun _ : κ => hμ
  have hP : IsLaw (prodLaw fun _ : κ => prodLaw fun _ : κ => μ) := isLaw_prodLaw hrow
  have hlow : ∀ i j, val i < val a → Q i j ≠ 0 → val j < val a := fun i j hi hij =>
    lt_of_le_of_lt (htri i j hij) hi
  have hlow' : ∀ j, Q a j ≠ 0 → j ≠ a → val j < val a := fun j hj hja =>
    lt_of_le_of_ne (htri a j hj) fun h => hja (hval h)
  rw [sideEntropy_rows_congr μ hC S (insert a s), sideEntropy_rows_congr μ hC S s,
    sideEntropy_eq_row μ Q, sideEntropy_eq_row μ Q]
  let Zf : (κ → κ → ZMod p × 𝒴) → κ × κ → ZMod p := fun η z =>
    ∑ j, Q z.1 j * rowOutputs Q (η j) z.2
  have hZf : ∀ η η' : κ → κ → ZMod p × 𝒴, ∀ i, val i < val a →
      (∀ j : κ, val j < val a → η j = η' j) → ∀ y, Zf η (i, y) = Zf η' (i, y) := by
    intro η η' i hi hw y
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : Q i j = 0
    · simp [hij]
    · rw [hw j (hlow i j hi hij)]
  have hZa : ∀ η η' : κ → κ → ZMod p × 𝒴, (∀ j : κ, val j < val a → η j = η' j) → ∀ y,
      (Zf η (a, y) = Zf η' (a, y) ↔ rowOutputs Q (η a) y = rowOutputs Q (η' a) y) := by
    intro η η' hw y
    have hsplit : ∀ η'' : κ → κ → ZMod p × 𝒴, Zf η'' (a, y) =
        Q a a * rowOutputs Q (η'' a) y + ∑ j ∈ univ.erase a, Q a j * rowOutputs Q (η'' j) y :=
      fun η'' => (add_sum_erase univ (fun j => Q a j * rowOutputs Q (η'' j) y) (mem_univ a)).symm
    have hrest : ∑ j ∈ univ.erase a, Q a j * rowOutputs Q (η j) y =
        ∑ j ∈ univ.erase a, Q a j * rowOutputs Q (η' j) y := by
      refine sum_congr rfl fun j hj => ?_
      by_cases hj0 : Q a j = 0
      · simp [hj0]
      · rw [hw j (hlow' j hj0 (ne_of_mem_erase hj))]
    rw [hsplit, hsplit, hrest, add_left_inj]
    exact ⟨fun h => mul_left_cancel₀ (hdiag a) h, fun h => by rw [h]⟩
  have e1 : entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
      (fun η => ((fun z : ↥(S.filter fun z => z.1 ∈ insert a s) => Zf η z.1),
      fun i y => (η i y).2)) = entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
          (fun η => ((fun y : ↥(rowSlice S a) => Zf η (a, y.1)),
        ((fun z : ↥(S.filter fun z => z.1 ∈ s) => Zf η z.1), fun i y => (η i y).2))) := by
    refine entropyNats_congr _ fun η η' => ?_
    simp only [Prod.mk.injEq, funext_iff, Subtype.forall, mem_filter, mem_insert, rowSlice,
      mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => h1 (a, y) ⟨hy, Or.inl rfl⟩, fun z hz => h1 z ⟨hz.1, Or.inr hz.2⟩, h2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun z hz => ?_, h3⟩
      rcases hz.2 with h | h
      · obtain ⟨z1, z2⟩ := z
        simp only at h
        subst h
        exact h1 z2 hz.1
      · exact h2 z ⟨hz.1, h⟩
  have h2 := entropyNats_triple_le hP (fun η => fun y : ↥(rowSlice S a) => Zf η (a, y.1))
    (fun η => fun j : κ => if j ≠ a ∧ val j < val a then some (η j) else none)
    (fun η => ((fun z : ↥(S.filter fun z => z.1 ∈ s) => Zf η z.1), fun i y => (η i y).2))
  have hW : ∀ η η' : κ → κ → ZMod p × 𝒴,
      ((fun j : κ => if j ≠ a ∧ val j < val a then some (η j) else none) =
        fun j : κ => if j ≠ a ∧ val j < val a then some (η' j) else none) ↔
      ∀ j : κ, val j < val a → η j = η' j := by
    intro η η'
    rw [option_restrict_eq_iff]
    exact ⟨fun h j hj => h j ⟨fun e => by rw [e] at hj; exact lt_irrefl _ hj, hj⟩,
      fun h j hj => h j hj.2⟩
  have hY : ∀ η η' : κ → κ → ZMod p × 𝒴,
      ((fun j : κ => if j ≠ a then some (fun y => (η j y).2) else none) =
        fun j : κ => if j ≠ a then some (fun y => (η' j y).2) else none) ↔
      ∀ j : κ, j ≠ a → ∀ y, (η j y).2 = (η' j y).2 := by
    intro η η'
    rw [option_restrict_eq_iff]
    simp only [funext_iff]
  have e3 : entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
      (fun η => ((fun y : ↥(rowSlice S a) => Zf η (a, y.1)),
        (fun j : κ => if j ≠ a ∧ val j < val a then some (η j) else none),
        ((fun z : ↥(S.filter fun z => z.1 ∈ s) => Zf η z.1), fun i y => (η i y).2))) =
      entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
        (fun η => (((fun y : ↥(rowSlice S a) => rowOutputs Q (η a) y.1), fun y => (η a y).2),
          ((fun j : κ => if j ≠ a ∧ val j < val a then some (η j) else none),
            fun j : κ => if j ≠ a then some (fun y => (η j y).2) else none))) := by
    refine entropyNats_congr _ fun η η' => ?_
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
      Prod.mk.injEq, hW, hY]
    simp only [funext_iff, Subtype.forall]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hw : ∀ j : κ, val j < val a → η j = η' j := fun j hj => funext (h2 j hj)
      exact ⟨⟨fun y hy => (hZa η η' hw y).1 (h1 y hy), fun y => h4 a y⟩, h2,
        fun j _ y => h4 j y⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h4' : ∀ i y, (η i y).2 = (η' i y).2 := fun i y => by
        by_cases hi : i = a
        · subst hi
          exact h2 y
        · exact h4 i hi y
      have hw : ∀ j : κ, val j < val a → η j = η' j := fun j hj => funext (h3 j hj)
      refine ⟨fun y hy => (hZa η η' hw y).2 (h1 y hy), h3, fun z hz => ?_, h4'⟩
      obtain ⟨i, y⟩ := z
      have hi : i ∈ s := (mem_filter.1 hz).2
      exact hZf η η' i (hs i hi) hw y
  have e4 : entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
      (fun η => ((fun j : κ => if j ≠ a ∧ val j < val a then some (η j) else none),
        ((fun z : ↥(S.filter fun z => z.1 ∈ s) => Zf η z.1), fun i y => (η i y).2))) =
      entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
        (fun η => ((fun y => (η a y).2),
          ((fun j : κ => if j ≠ a ∧ val j < val a then some (η j) else none),
            fun j : κ => if j ≠ a then some (fun y => (η j y).2) else none))) := by
    refine entropyNats_congr _ fun η η' => ?_
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, hW, hY]
    simp only [funext_iff, Subtype.forall]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun y => h3 a y, h1, fun j _ y => h3 j y⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, fun z hz => ?_, fun i y => ?_⟩
      · obtain ⟨i, y⟩ := z
        exact hZf η η' i (hs i (mem_filter.1 hz).2) (fun j hj => funext (h2 j hj)) y
      · by_cases hi : i = a
        · subst hi
          exact h1 y
        · exact h3 i hi y
  have hs1 : entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
      (fun η => (((fun y : ↥(rowSlice S a) => rowOutputs Q (η a) y.1), fun y => (η a y).2),
        ((fun j : κ => if j ≠ a ∧ val j < val a then some (η j) else none),
          fun j : κ => if j ≠ a then some (fun y => (η j y).2) else none))) =
      entropyNats (prodLaw fun _ : κ => μ)
        (fun r => ((fun y : ↥(rowSlice S a) => rowOutputs Q r y.1), fun y => (r y).2)) +
      entropyNats (prodLaw fun j : {j // j ≠ a} => prodLaw fun _ : κ => μ)
        (fun ρ => ((fun j : κ => if h : j ≠ a ∧ val j < val a then some (ρ ⟨j, h.1⟩) else none),
          fun j : κ => if h : j ≠ a then some (fun y => (ρ ⟨j, h⟩ y).2) else none)) :=
    entropyNats_prodLaw_splitAt hrow a
      (fun r => ((fun y : ↥(rowSlice S a) => rowOutputs Q r y.1), fun y => (r y).2))
      (fun ρ => ((fun j : κ => if h : j ≠ a ∧ val j < val a then some (ρ ⟨j, h.1⟩) else none),
        fun j : κ => if h : j ≠ a then some (fun y => (ρ ⟨j, h⟩ y).2) else none))
  have hs2 : entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
      (fun η => ((fun y => (η a y).2),
        ((fun j : κ => if j ≠ a ∧ val j < val a then some (η j) else none),
          fun j : κ => if j ≠ a then some (fun y => (η j y).2) else none))) =
      entropyNats (prodLaw fun _ : κ => μ) (fun r => fun y => (r y).2) +
      entropyNats (prodLaw fun j : {j // j ≠ a} => prodLaw fun _ : κ => μ)
        (fun ρ => ((fun j : κ => if h : j ≠ a ∧ val j < val a then some (ρ ⟨j, h.1⟩) else none),
          fun j : κ => if h : j ≠ a then some (fun y => (ρ ⟨j, h⟩ y).2) else none)) :=
    entropyNats_prodLaw_splitAt hrow a (fun r => fun y => (r y).2)
      (fun ρ => ((fun j : κ => if h : j ≠ a ∧ val j < val a then some (ρ ⟨j, h.1⟩) else none),
        fun j : κ => if h : j ≠ a then some (fun y => (ρ ⟨j, h⟩ y).2) else none))
  have hY0 : entropyNats (prodLaw fun _ : κ => μ)
      (fun r => ((fun y : ↥(∅ : Finset κ) => rowOutputs Q r y.1), fun y => (r y).2)) =
      entropyNats (prodLaw fun _ : κ => μ) (fun r => fun y => (r y).2) := by
    refine entropyNats_congr _ fun r r' => ?_
    simp only [Prod.mk.injEq, funext_iff, IsEmpty.forall_iff, true_and]
  rw [hY0]
  show _ ≤ entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
      (fun η => ((fun z : ↥(S.filter fun z => z.1 ∈ insert a s) => Zf η z.1),
        fun i y => (η i y).2)) - entropyNats (prodLaw fun _ : κ => prodLaw fun _ : κ => μ)
      (fun η => ((fun z : ↥(S.filter fun z => z.1 ∈ s) => Zf η z.1), fun i y => (η i y).2))
  rw [e1]
  linarith

theorem sideEntropy_slice {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ) (val : κ → ℕ)
    (hval : Function.Injective val) (htri : ∀ i j, Q i j ≠ 0 → val j ≤ val i)
    (hdiag : ∀ i, Q i i ≠ 0) (hC : ∀ i j, C (e i) (e j) = Q i.1 j.1 * Q i.2 j.2)
    (S : Finset (κ × κ)) :
    ∑ i, (sideEntropy μ Q (rowSlice S i) - sideEntropy μ Q ∅) ≤
      sideEntropy μ C (S.map e.toEmbedding) - sideEntropy μ C ∅ := by
  have key : ∀ t : Finset κ, ∑ i ∈ t, (sideEntropy μ Q (rowSlice S i) - sideEntropy μ Q ∅) ≤
      sideEntropy μ C ((S.filter fun z => z.1 ∈ t).map e.toEmbedding) - sideEntropy μ C ∅ := by
    intro t
    induction t using Finset.induction_on_max_value val with
    | empty => simp
    | insert a s ha hmax ih =>
      have hs : ∀ x ∈ s, val x < val a := fun x hx =>
        lt_of_le_of_ne (hmax x hx) fun h => ha (hval h ▸ hx)
      rw [sum_insert ha]
      have := sideEntropy_slice_step hμ val hval htri hdiag hC S hs
      linarith
  have h := key univ
  rw [Finset.filter_true_of_mem fun z _ => mem_univ z.1] at h
  exact h
end Slice

end B0139
