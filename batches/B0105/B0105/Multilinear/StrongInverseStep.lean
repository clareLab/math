module

public import B0105.Multilinear.DualPoints
public import B0105.Multilinear.Complement

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [Fintype V]

def formCombination {s : ℕ} (β : Fin s → (ι → V) → K) (v : Fin s → K) (x : ι → V) : K :=
  ∑ j, v j * β j x

omit [Fintype K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V] [Fintype V] in
theorem formCombination_add {s : ℕ} (β : Fin s → (ι → V) → K) (v w : Fin s → K) (x : ι → V) :
    formCombination β (v + w) x = formCombination β v x + formCombination β w x := by
  simp only [formCombination, Pi.add_apply, add_mul, sum_add_distrib]

omit [Fintype K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V] [Fintype V] in
theorem formCombination_sub {s : ℕ} (β : Fin s → (ι → V) → K) (v w : Fin s → K) (x : ι → V) :
    formCombination β (v - w) x = formCombination β v x - formCombination β w x := by
  simp only [formCombination, Pi.sub_apply, sub_mul, sum_sub_distrib]

omit [Fintype K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V] [Fintype V] in
theorem formCombination_smul {s : ℕ} (β : Fin s → (ι → V) → K) (a : K) (v : Fin s → K)
    (x : ι → V) : formCombination β (a • v) x = a * formCombination β v x := by
  simp only [formCombination, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

omit [Fintype K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V] [Fintype V] in
theorem formCombination_sum {s : ℕ} (β : Fin s → (ι → V) → K) {α : Type*} (t : Finset α)
    (w : α → Fin s → K) (x : ι → V) :
    formCombination β (∑ a ∈ t, w a) x = ∑ a ∈ t, formCombination β (w a) x := by
  simp only [formCombination, Finset.sum_apply, sum_mul]
  exact sum_comm

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem isMultilinear_formCombination {S : Finset ι} {s : ℕ} {β : Fin s → (ι → V) → K}
    (hβ : ∀ j, IsMultilinear K S (β j)) (v : Fin s → K) :
    IsMultilinear K S (formCombination β v) :=
  IsMultilinear.sum univ fun j _ => (hβ j).const_smul (v j)

omit [Fintype K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V] [Fintype V] in
theorem sum_single_smul {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ} (a : Fin n)
    (w : Fin n → W) : ∑ k, (Pi.single a (1 : K) : Fin n → K) k • w k = w a := by
  rw [Fintype.sum_eq_single a fun k hk => by rw [Pi.single_eq_of_ne hk, zero_smul],
    Pi.single_eq_same, one_smul]

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem IsMultilinear.column {H : Type*} [AddCommGroup H] [Module K H] {S : Finset ι}
    {f : (ι → V) → H} (hf : IsMultilinear K S f) (c : ι) :
    IsMultilinear K (S.erase c) (fun x t => f (update x c t)) := by
  refine ⟨fun x x' h => funext fun t => hf.1 _ _ fun i hi => ?_, fun d hd x => ?_⟩
  · by_cases hic : i = c
    · subst hic
      simp
    · rw [update_of_ne hic, update_of_ne hic]
      exact h i (mem_erase.2 ⟨hic, hi⟩)
  · obtain ⟨hdc, hdS⟩ := mem_erase.1 hd
    choose φ hφ using fun t => hf.2 d hdS (update x c t)
    refine ⟨LinearMap.pi fun t => φ t, fun t' => funext fun t => ?_⟩
    simp only [LinearMap.pi_apply]
    rw [update_comm hdc, hφ t t']

theorem card_le_pow_mul_card_column {S : Finset ι} {f : (ι → V) → K}
    (hf : IsMultilinear K S f) {c : ι} (hc : c ∈ S) {Q : ℕ}
    (h : 1 ≤ ‖𝔼 x, addCharacter K (f x)‖ * (Q : ℝ)) :
    Fintype.card (ι → V) ≤ Q * Nat.card {x // (fun t => f (update x c t)) = 0} := by
  rw [expect_addCharacter_of_isMultilinear hf hc, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (expect_nonneg fun x _ => by split_ifs <;> norm_num),
    Fintype.expect_eq_sum_div_card, sum_boole] at h
  have hN : (0 : ℝ) < Fintype.card (ι → V) := by exact_mod_cast Fintype.card_pos
  have key : (Fintype.card (ι → V) : ℝ) ≤ Q * #{x | ∀ t, f (update x c t) = 0} := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hN, one_mul] at h
    linarith
  have hcard : Nat.card {x // (fun t => f (update x c t)) = 0} =
      #{x | ∀ t, f (update x c t) = 0} := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => funext_iff), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    simp only [Pi.zero_apply]
  rw [hcard]
  exact_mod_cast key

omit [Fintype K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V] [Fintype V] in
theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [add_mul, one_mul]
    linarith

theorem exists_strong_step {H : Type*} [AddCommGroup H] [Module K H] {I S : Finset ι}
    (hSI : S ⊆ I) (hS : S.Nonempty) {A : (ι → V) → H} (hA : IsMultilinear K I A)
    (cond : List (Finset ι × ((ι → V) → K)))
    (hcond : ∀ p ∈ cond, IsMultilinear K p.1 p.2 ∧ p.1.card ≤ S.card)
    (hZ : ∀ x, (∀ p ∈ cond, p.2 x = 0) → A x = 0) {E Rw : ℕ}
    (hE : regularityExponent S.card (3 * cond.length) ≤ E)
    (hW : ∀ c ∈ S, ∀ Γ : (ι → V) → V → K, IsMultilinear K (S.erase c) Γ →
      Fintype.card (ι → V) ≤ Fintype.card K ^ E * Nat.card {x // Γ x = 0} →
      ∃ (R : ℕ) (J : Fin R → Finset ι) (δ : Fin R → (ι → V) → K), R ≤ Rw ∧
        (∀ i, (J i).Nonempty ∧ J i ⊆ S.erase c ∧ IsMultilinear K (J i) (δ i)) ∧
        ∀ x, (∀ i, δ i x = 0) → Γ x = 0) :
    ∃ (s : ℕ) (ρ : Fin s → (ι → V) → K) (y : Fin s → ι → V)
      (cond' : List (Finset ι × ((ι → V) → K))),
      s ≤ cond.length ∧
      cond'.length ≤ cond.length + cond.length * Rw + cond.length * cond.length ∧
      (∀ i, IsMultilinear K S (ρ i)) ∧
      (∀ p ∈ cond', IsMultilinear K p.1 p.2 ∧ ((∃ q ∈ cond, q.1 ≠ S ∧ p.1 = q.1) ∨
        (∃ q ∈ cond, ¬q.1 ⊆ S ∧ p.1 = q.1 \ S) ∨ (p.1.Nonempty ∧ p.1 ⊂ S))) ∧
      ∀ x, (∀ p ∈ cond', p.2 x = 0) → A x = ∑ i, ρ i x • A (S.piecewise (y i) x) := by
  obtain ⟨c, hc⟩ := hS
  let condS := cond.filter fun p => p.1 = S
  let s := condS.length
  have hsM : s ≤ cond.length := List.length_filter_le _ _
  let β : Fin s → (ι → V) → K := fun j => (condS.get j).2
  have hβ : ∀ j, IsMultilinear K S (β j) := fun j => by
    obtain ⟨hm1, hm2⟩ := List.mem_filter.1 (List.mem_iff_get.2 ⟨j, rfl⟩ : condS.get j ∈ condS)
    have hm2' : (condS.get j).1 = S := by simpa using hm2
    have h := (hcond _ hm1).1
    rwa [hm2'] at h
  have hβmem : ∀ p ∈ cond, p.1 = S → ∃ j, condS.get j = p := fun p hp hpS =>
    List.mem_iff_get.1 (List.mem_filter.2 ⟨hp, by simpa using hpS⟩)
  let P : (Fin s → K) → Prop := fun v =>
    1 ≤ ‖𝔼 x, addCharacter K (formCombination β v x)‖ * ((Fintype.card K ^ E : ℕ) : ℝ)
  obtain ⟨d, d', Λ, Mv, hd, hd', hΛP, hnotP, hspan⟩ := exists_span_complement P
  let γ : Fin d → (ι → V) → K := fun i => formCombination β (Λ i)
  let ρ : Fin d' → (ι → V) → K := fun k => formCombination β (Mv k)
  have hγ : ∀ i, IsMultilinear K S (γ i) := fun i => isMultilinear_formCombination hβ _
  have hρ : ∀ k, IsMultilinear K S (ρ k) := fun k => isMultilinear_formCombination hβ _
  let Ω : Set (ι → V) := {x | (∀ i, γ i x = 0) ∧ ∀ p ∈ cond, p.1 ≠ S → p.1 ⊆ S → p.2 x = 0}
  have hΩ : ∀ x ∈ Ω, ∀ c ∈ S, ∀ a : K, update x c (a • x c) ∈ Ω := by
    rintro x ⟨hx1, hx2⟩ c' hc' a
    refine ⟨fun i => ?_, fun p hp hpS hpS' => ?_⟩
    · rw [(hγ i).apply_update_smul_self hc', hx1 i, smul_zero]
    · by_cases hcp : c' ∈ p.1
      · rw [(hcond p hp).1.apply_update_smul_self hcp, hx2 p hp hpS hpS', smul_zero]
      · rw [(hcond p hp).1.1.update_of_notMem hcp, hx2 p hp hpS hpS']
  obtain ⟨T, hT1, hT2⟩ := exists_dual_points ⟨c, hc⟩ hρ Ω hΩ
  choose! yT hyTΩ hyT using hT2
  let s' := T.card
  let e : Fin s' ↪o Fin d' := T.orderEmbOfFin rfl
  have heT : ∀ i, e i ∈ T := fun i => T.orderEmbOfFin_mem rfl i
  let ρ' : Fin s' → (ι → V) → K := fun i => ρ (e i)
  let y : Fin s' → ι → V := fun i => yT (e i)
  have hyΩ : ∀ i, y i ∈ Ω := fun i => hyTΩ _ (heT i)
  have hy : ∀ i i', ρ' i' (y i) = if i = i' then 1 else 0 := fun i i' => by
    rw [show ρ' i' (y i) = ρ (e i') (yT (e i)) from rfl, hyT _ (heT i) _ (heT i')]
    exact if_congr e.injective.eq_iff rfl rfl
  have hs'd' : s' ≤ d' := by simpa using card_le_univ T
  have hall : ∀ x ∈ Ω, (∀ i, ρ' i x = 0) → ∀ p ∈ cond, p.1 = S → p.2 x = 0 := by
    intro x hx hρx p hp hpS
    have hρall := hT1 x hx fun k hk => by
      have hk' : k ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨i, rfl⟩ := hk'
      exact hρx i
    obtain ⟨j, rfl⟩ := hβmem p hp hpS
    obtain ⟨ν, τ, hv⟩ := hspan (Pi.single j 1)
    have h1 : formCombination β (Pi.single j 1) x = β j x := by
      simp only [formCombination]
      rw [Fintype.sum_eq_single j fun k hk => by rw [Pi.single_eq_of_ne hk, zero_mul],
        Pi.single_eq_same, one_mul]
    rw [show (condS.get j).2 x = β j x from rfl, ← h1, hv, formCombination_add,
      formCombination_sum, formCombination_sum]
    simp only [formCombination_smul]
    rw [sum_eq_zero fun i _ => by
        rw [show formCombination β (Λ i) x = γ i x from rfl, hx.1 i, mul_zero],
      sum_eq_zero fun k _ => by
        rw [show formCombination β (Mv k) x = ρ k x from rfl, hρall k, mul_zero], add_zero]
  have hWi : ∀ i : Fin d, ∃ (R : ℕ) (J : Fin R → Finset ι) (δ : Fin R → (ι → V) → K),
      R ≤ Rw ∧ (∀ j, (J j).Nonempty ∧ J j ⊆ S.erase c ∧ IsMultilinear K (J j) (δ j)) ∧
      ∀ x, (∀ j, δ j x = 0) → γ i x = 0 := fun i => by
    obtain ⟨R, J, δ, hR, hJ, hδ⟩ := hW c hc _ ((hγ i).column c)
      (card_le_pow_mul_card_column (hγ i) hc (hΛP i))
    refine ⟨R, J, δ, hR, hJ, fun x hx => ?_⟩
    have h := congrFun (hδ x hx) (x c)
    simpa using h
  choose Rb Jb δb hRb hJb hδb using hWi
  let condA := cond.filter fun p => p.1 ≠ S
  let condB : List (Finset ι × ((ι → V) → K)) :=
    (List.finRange d).flatMap fun i => List.ofFn fun j : Fin (Rb i) => (Jb i j, δb i j)
  let condC : List (Finset ι × ((ι → V) → K)) :=
    (List.finRange s').flatMap fun i => (cond.filter fun p => ¬p.1 ⊆ S).map
      fun p => (p.1 \ S, fun x => p.2 (S.piecewise (y i) x))
  refine ⟨s', ρ', y, condA ++ condB ++ condC, ?_, ?_, fun i => hρ (e i), ?_, ?_⟩
  · omega
  · have hA' : condA.length ≤ cond.length := List.length_filter_le _ _
    have hB' : condB.length ≤ d * Rw := by
      have h := length_flatMap_le (List.finRange d)
        (fun i => List.ofFn fun j : Fin (Rb i) => (Jb i j, δb i j)) Rw
        fun i _ => by rw [List.length_ofFn]; exact hRb i
      rwa [List.length_finRange] at h
    have hC' : condC.length ≤ s' * cond.length := by
      have h := length_flatMap_le (List.finRange s')
        (fun i => (cond.filter fun p => ¬p.1 ⊆ S).map
          fun p => (p.1 \ S, fun x => p.2 (S.piecewise (y i) x))) cond.length
        fun i _ => by rw [List.length_map]; exact List.length_filter_le _ _
      rwa [List.length_finRange] at h
    have h1 : d * Rw ≤ cond.length * Rw := Nat.mul_le_mul_right _ (by omega)
    have h2 : s' * cond.length ≤ cond.length * cond.length :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [List.length_append]
    omega
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
      have hpS : p.1 ≠ S := by simpa using hp2
      exact ⟨(hcond p hp1).1, Or.inl ⟨p, hp1, hpS, rfl⟩⟩
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi
      obtain ⟨h1, h2, h3⟩ := hJb i j
      exact ⟨h3, Or.inr (Or.inr ⟨h1, h2.trans_ssubset (erase_ssubset hc)⟩)⟩
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hi
      obtain ⟨hp'1, hp'2⟩ := List.mem_filter.1 hp'
      have hp'S : ¬p'.1 ⊆ S := by simpa using hp'2
      exact ⟨(hcond p' hp'1).1.piecewise (y i), Or.inr (Or.inl ⟨p', hp'1, hp'S, rfl⟩)⟩
  · intro x hx
    have hxA : ∀ p ∈ cond, p.1 ≠ S → p.2 x = 0 := fun p hp hpS =>
      hx p (List.mem_append_left _ (List.mem_append_left _
        (List.mem_filter.2 ⟨hp, by simpa using hpS⟩)))
    have hxB : ∀ i, γ i x = 0 := fun i => hδb i x fun j =>
      hx _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_ofFn.2 ⟨j, rfl⟩⟩)))
    have hxC : ∀ i, ∀ p ∈ cond, ¬p.1 ⊆ S → p.2 (S.piecewise (y i) x) = 0 :=
      fun i p hp hpS => hx _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
          List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using hpS⟩, rfl⟩⟩))
    let α := Fin d ⊕ {l : Fin cond.length // (cond.get l).1 ≠ S}
    let g : α → (ι → V) → K := Sum.elim γ fun l => (cond.get l.1).2
    have hmem : ∀ l : Fin cond.length, cond.get l ∈ cond := fun l =>
      List.mem_iff_get.2 ⟨l, rfl⟩
    have hg : ∀ a, ∃ J, IsMultilinear K J (g a) ∧ (S ⊆ J → J = S) := by
      rintro (i | l)
      · exact ⟨S, hγ i, fun _ => rfl⟩
      · have hm := hcond _ (hmem l.1)
        exact ⟨_, hm.1, fun h => (eq_of_subset_of_card_le h hm.2).symm⟩
    have hgcond : ∀ w, (∀ a, g a w = 0) → ∀ p ∈ cond, p.1 ≠ S → p.2 w = 0 := by
      intro w hgw p hp hpS
      obtain ⟨l, rfl⟩ := List.mem_iff_get.1 hp
      exact hgw (Sum.inr ⟨l, hpS⟩)
    have hcardα : s' + Fintype.card α ≤ 3 * cond.length := by
      have h1 : Fintype.card {l : Fin cond.length // (cond.get l).1 ≠ S} ≤ cond.length := by
        exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
      simp only [α, Fintype.card_sum, Fintype.card_fin]
      omega
    have hpow : ((Fintype.card K ^ regularityExponent S.card (s' + Fintype.card α) : ℕ) : ℝ) ≤
        ((Fintype.card K ^ E : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos
        ((regularityExponent_mono hcardα).trans hE)
    have hU : ∀ (i₀ : Fin s') (μ : {i : Fin s' // i₀ < i} → K) (ν : α → K),
        ‖𝔼 x, addCharacter K (ρ' i₀ x - (∑ i, μ i * ρ' i.1 x + ∑ a, ν a * part S (g a) x))‖ *
          ((Fintype.card K ^ regularityExponent S.card (s' + Fintype.card α) : ℕ) : ℝ) ≤ 1 := by
      intro i₀ μ ν
      let τ : Fin d' → K :=
        Pi.single (e i₀) 1 - ∑ i : {i : Fin s' // i₀ < i}, μ i • Pi.single (e i.1) 1
      let ν' : Fin d → K := fun i => -ν (Sum.inl i)
      have hτ : τ ≠ 0 := by
        intro h
        have h1 := congrFun h (e i₀)
        simp only [τ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.zero_apply, smul_eq_mul] at h1
        rw [sum_eq_zero fun i _ => by
          rw [Pi.single_eq_of_ne (e.injective.ne (ne_of_lt i.2)), mul_zero], sub_zero] at h1
        exact one_ne_zero h1
      have hnP := hnotP ν' τ hτ
      have h2 : ∀ k, (∑ i : {i : Fin s' // i₀ < i},
          μ i * (Pi.single (e i.1) (1 : K) : Fin d' → K) k) • Mv k =
          ∑ i : {i : Fin s' // i₀ < i},
            μ i • ((Pi.single (e i.1) (1 : K) : Fin d' → K) k • Mv k) := fun k => by
        rw [sum_smul]
        simp only [mul_smul]
      have hτM : ∑ k, τ k • Mv k = Mv (e i₀) - ∑ i : {i : Fin s' // i₀ < i}, μ i • Mv (e i.1) := by
        calc ∑ k, τ k • Mv k = ∑ k, ((Pi.single (e i₀) (1 : K) : Fin d' → K) k • Mv k -
              (∑ i : {i : Fin s' // i₀ < i},
                μ i * (Pi.single (e i.1) (1 : K) : Fin d' → K) k) • Mv k) := by
              refine sum_congr rfl fun k _ => ?_
              simp only [τ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_smul]
          _ = Mv (e i₀) - ∑ i : {i : Fin s' // i₀ < i}, μ i • Mv (e i.1) := by
              rw [sum_sub_distrib, sum_single_smul, sum_congr rfl fun k _ => h2 k, sum_comm]
              simp only [← smul_sum, sum_single_smul]
      have hpart : ∀ x, ∑ a, ν a * part S (g a) x = ∑ i, ν (Sum.inl i) * γ i x := by
        intro x
        rw [Fintype.sum_sum_type, Fintype.sum_eq_zero
          (fun l => ν (Sum.inr l) * part S (g (Sum.inr l)) x) (fun l => ?_), add_zero]
        · exact sum_congr rfl fun i _ => by
            simp only [g, Sum.elim_inl]
            rw [part_self_of_isMultilinear (hγ i)]
        · show ν (Sum.inr l) * part S (cond.get l.1).2 x = 0
          have hm := hcond _ (hmem l.1)
          have hnS : ¬S ⊆ (cond.get l.1).1 := fun h =>
            l.2 (eq_of_subset_of_card_le h hm.2).symm
          obtain ⟨c', hc'S, hc'J⟩ := not_subset.1 hnS
          rw [part_eq_zero_of_dependsOn hm.1.1 hc'S hc'J, mul_zero]
      have hform : ∀ x, ρ' i₀ x - (∑ i, μ i * ρ' i.1 x + ∑ a, ν a * part S (g a) x) =
          formCombination β (∑ i, ν' i • Λ i + ∑ k, τ k • Mv k) x := by
        intro x
        rw [hpart, formCombination_add, formCombination_sum, hτM, formCombination_sub,
          formCombination_sum]
        simp only [formCombination_smul, ν', neg_mul, sum_neg_distrib, ρ', ρ, γ]
        ring
      have hE' : 𝔼 x, addCharacter K (ρ' i₀ x - (∑ i, μ i * ρ' i.1 x +
          ∑ a, ν a * part S (g a) x)) =
          𝔼 x, addCharacter K (formCombination β (∑ i, ν' i • Λ i + ∑ k, τ k • Mv k) x) :=
        Finset.expect_congr rfl fun x _ => by rw [hform x]
      rw [hE']
      have hlt := not_le.1 hnP
      exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans hlt.le
    have hZ' : ∀ w, (∀ i, ρ' i w = 0) → (∀ a, g a w = 0) →
        (∀ l : Empty, (l.elim : (ι → V) → K) w = 0) → A w = 0 := by
      intro w hρw hgw _
      have hwΩ : w ∈ Ω := ⟨fun i => hgw (Sum.inl i), fun p hp hpS _ => hgcond w hgw p hp hpS⟩
      refine hZ w fun p hp => ?_
      by_cases hpS : p.1 = S
      · exact hall w hwΩ hρw p hp hpS
      · exact hgcond w hgw p hp hpS
    have hV : ∀ a i, g a (S.piecewise (y i) x) = 0 := by
      rintro (j | l) i
      · show γ j (S.piecewise (y i) x) = 0
        rw [(hγ j).1 _ (y i) fun c' hc' => piecewise_eq_of_mem _ _ _ hc']
        exact (hyΩ i).1 j
      · show (cond.get l.1).2 (S.piecewise (y i) x) = 0
        have hm := hcond _ (hmem l.1)
        by_cases hJS : (cond.get l.1).1 ⊆ S
        · rw [hm.1.1 _ (y i) fun c' hc' => piecewise_eq_of_mem _ _ _ (hJS hc')]
          exact (hyΩ i).2 _ (hmem l.1) l.2 hJS
        · exact hxC i _ (hmem l.1) hJS
    have hgx : ∀ a, g a x = 0 := by
      rintro (j | l)
      · exact hxB j
      · exact hxA _ (hmem l.1) l.2
    exact eq_sum_of_uniform hSI hA (ρ := ρ') (fun i => hρ (e i)) hg
      (δ := fun l : Empty => l.elim) (fun l => l.elim) y hy hU hZ' (x₀ := x)
      (fun l => l.elim) hV s' x (fun _ _ => rfl) hgx fun i hi => absurd i.2 (by omega)

end

end B0105
