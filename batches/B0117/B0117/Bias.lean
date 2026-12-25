module

public import B0117.PartitionRank
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.SuccPred

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

def signTwo (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem signTwo_add_one (a : ZMod 2) : signTwo (a + 1) = -signTwo a := by
  rcases zmod_two_cases a with rfl | rfl <;> decide

theorem card_le_two_mul_card_filter {W : Type} [Fintype W] [AddCommGroup W] [Module (ZMod 2) W]
    (P : W → Prop) [DecidablePred P] (hadd : ∀ a b, P a → P b → P (a + b))
    (ℓ : W →ₗ[ZMod 2] ZMod 2) :
    (univ.filter P).card ≤ 2 * (univ.filter fun w => P w ∧ ℓ w = 0).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter P)
    (fun w => ℓ w = 0)
  simp only [filter_filter] at hsplit
  by_cases h : ∃ w₀, P w₀ ∧ ℓ w₀ = 1
  · obtain ⟨w₀, hP₀, hℓ₀⟩ := h
    have hle : (univ.filter fun w => P w ∧ ¬ℓ w = 0).card ≤
        (univ.filter fun w => P w ∧ ℓ w = 0).card := by
      refine Finset.card_le_card_of_injOn (fun w => w + w₀) (fun w hw => ?_)
        (fun a _ b _ hab => add_right_cancel hab)
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
      refine ⟨hadd _ _ hw.1 hP₀, ?_⟩
      rw [map_add, hℓ₀]
      rcases zmod_two_cases (ℓ w) with h0 | h1
      · exact absurd h0 hw.2
      · rw [h1]; decide
    omega
  · have h0 : (univ.filter fun w => P w ∧ ¬ℓ w = 0).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ hw
      rcases zmod_two_cases (ℓ w) with h0 | h1
      · exact hw.2 h0
      · exact h ⟨w, hw.1, h1⟩
    omega

theorem pow_le_card_kernel (n : ℕ) : ∀ (r : ℕ) (ℓ : Fin r → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2),
    2 ^ n ≤ 2 ^ r * (univ.filter fun v => ∀ i, ℓ i v = 0).card := by
  intro r
  induction r with
  | zero =>
    intro ℓ
    simp [ZMod.card]
  | succ r ih =>
    intro ℓ
    have h := card_le_two_mul_card_filter (fun v => ∀ i : Fin r, ℓ i.castSucc v = 0)
      (fun a b ha hb i => by rw [map_add, ha i, hb i, add_zero]) (ℓ (Fin.last r))
    have e : (univ.filter fun v : Fin n → ZMod 2 =>
        (∀ i : Fin r, ℓ i.castSucc v = 0) ∧ ℓ (Fin.last r) v = 0) =
        univ.filter fun v => ∀ i, ℓ i v = 0 := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      exact (Fin.forall_fin_succ' (P := fun i => ℓ i v = 0)).symm
    rw [e] at h
    calc 2 ^ n ≤ 2 ^ r * (univ.filter fun v => ∀ i : Fin r, ℓ i.castSucc v = 0).card :=
          ih fun i => ℓ i.castSucc
      _ ≤ 2 ^ r * (2 * (univ.filter fun v => ∀ i, ℓ i v = 0).card) := Nat.mul_le_mul_left _ h
      _ = 2 ^ (r + 1) * (univ.filter fun v => ∀ i, ℓ i v = 0).card := by ring

theorem sum_signTwo_linear {n : ℕ} (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∑ v, signTwo (ℓ v) = if ∀ v, ℓ v = 0 then (2 : ℤ) ^ n else 0 := by
  split_ifs with h
  · simp [h, signTwo, ZMod.card]
  · obtain ⟨v₀, hv₀⟩ := not_forall.1 h
    have h1 : ℓ v₀ = 1 := (zmod_two_cases _).resolve_left hv₀
    have e : ∑ v, signTwo (ℓ v) = ∑ v, signTwo (ℓ (v + v₀)) :=
      (Equiv.sum_comp (Equiv.addRight v₀) fun v => signTwo (ℓ v)).symm
    simp only [map_add, h1, signTwo_add_one, Finset.sum_neg_distrib] at e
    linarith

theorem sum_snoc {M : Type} [AddCommMonoid M] {n m : ℕ}
    (F : (Fin (m + 1) → Fin n → ZMod 2) → M) :
    ∑ x, F x = ∑ x' : Fin m → Fin n → ZMod 2, ∑ v, F (Fin.snoc x' v) := by
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n → ZMod 2).sum_comp F,
    Fintype.sum_prod_type, sum_comm]
  rfl

theorem card_filter_snoc {n m : ℕ} (P : (Fin (m + 1) → Fin n → ZMod 2) → Prop)
    [DecidablePred P] : (univ.filter P).card =
      ∑ x' : Fin m → Fin n → ZMod 2, (univ.filter fun v => P (Fin.snoc x' v)).card := by
  rw [card_eq_sum_ones, sum_filter, sum_snoc]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [card_eq_sum_ones, sum_filter]

theorem isMultilinearOn_snoc {n m : ℕ} {S : Finset (Fin (m + 1))}
    {f : (Fin (m + 1) → Fin n → ZMod 2) → ZMod 2} (hf : IsMultilinearOn S f)
    (hS : Fin.last m ∉ S) :
    IsMultilinearOn (univ.filter fun i : Fin m => i.castSucc ∈ S)
      (fun x' => f (Fin.snoc x' 0)) where
  eq_of_eqOn x y hxy := hf.eq_of_eqOn _ _ fun i hi => by
    induction i using Fin.lastCases with
    | last => exact absurd hi hS
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hxy i (by simp [hi])
  map_add x i hi a b := by
    simp only [Fin.snoc_update]
    exact hf.map_add _ _ (by simpa using hi) a b
  map_smul x i hi c a := by
    simp only [Fin.snoc_update]
    exact hf.map_smul _ _ (by simpa using hi) c a

theorem snoc_eq_of_last_notMem {n m : ℕ} {S : Finset (Fin (m + 1))}
    {f : (Fin (m + 1) → Fin n → ZMod 2) → ZMod 2} (hf : IsMultilinearOn S f)
    (hS : Fin.last m ∉ S) (x' : Fin m → Fin n → ZMod 2) (v : Fin n → ZMod 2) :
    f (Fin.snoc x' v) = f (Fin.snoc x' 0) := by
  refine hf.eq_of_eqOn _ _ fun i hi => ?_
  induction i using Fin.lastCases with
  | last => exact absurd hi hS
  | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

noncomputable def lastLinear {n m : ℕ} {S : Finset (Fin (m + 1))}
    {f : (Fin (m + 1) → Fin n → ZMod 2) → ZMod 2} (hf : IsMultilinearOn S f)
    (hS : Fin.last m ∈ S) (x' : Fin m → Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := f (Fin.snoc x' v)
  map_add' a b := by
    have := hf.map_add (Fin.snoc x' 0) (Fin.last m) hS a b
    simpa only [Fin.update_snoc_last] using this
  map_smul' c a := by
    have := hf.map_smul (Fin.snoc x' 0) (Fin.last m) hS c a
    simpa only [Fin.update_snoc_last, smul_eq_mul, RingHom.id_apply] using this

theorem pow_le_card_common_zeros (n : ℕ) : ∀ (m : ℕ) (ι : Type) [Fintype ι]
    (S : ι → Finset (Fin m)) (f : ι → (Fin m → Fin n → ZMod 2) → ZMod 2),
    (∀ t, (S t).Nonempty) → (∀ t, IsMultilinearOn (S t) (f t)) →
    2 ^ (n * m) ≤ 2 ^ Fintype.card ι * (univ.filter fun x => ∀ t, f t x = 0).card := by
  intro m
  induction m with
  | zero =>
    intro ι _ S f hS _
    have hι : IsEmpty ι := ⟨fun t => by obtain ⟨i, _⟩ := hS t; exact i.elim0⟩
    rw [Fintype.card_eq_zero, pow_zero, one_mul, mul_zero, pow_zero]
    refine card_pos.2 ⟨0, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    intro t; exact hι.elim t
  | succ m ih =>
    intro ι _ S f hS hf
    let Lt := univ.filter fun t : ι => Fin.last m ∈ S t
    let Nt := univ.filter fun t : ι => Fin.last m ∉ S t
    have hcardι : Lt.card + Nt.card = Fintype.card ι :=
      Finset.card_filter_add_card_filter_not _
    let S' : Nt → Finset (Fin m) := fun t => univ.filter fun i => i.castSucc ∈ S t.1
    let f' : Nt → (Fin m → Fin n → ZMod 2) → ZMod 2 := fun t x' => f t.1 (Fin.snoc x' 0)
    have hNt : ∀ t : Nt, Fin.last m ∉ S t.1 := fun t => (mem_filter.1 t.2).2
    have hLt : ∀ t : Lt, Fin.last m ∈ S t.1 := fun t => (mem_filter.1 t.2).2
    have hS' : ∀ t, (S' t).Nonempty := by
      intro t
      obtain ⟨i, hi⟩ := hS t.1
      induction i using Fin.lastCases with
      | last => exact absurd hi (hNt t)
      | cast i => exact ⟨i, by simp [S', hi]⟩
    have hf' : ∀ t, IsMultilinearOn (S' t) (f' t) := fun t => isMultilinearOn_snoc (hf t.1) (hNt t)
    have hIH := ih Nt S' f' hS' hf'
    rw [Fintype.card_coe] at hIH
    let good := univ.filter fun x' : Fin m → Fin n → ZMod 2 => ∀ t, f' t x' = 0
    let lin : (Fin m → Fin n → ZMod 2) → Lt → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      fun x' t => lastLinear (hf t.1) (hLt t) x'
    have hfib : ∀ x' ∈ good, 2 ^ n ≤ 2 ^ Lt.card *
        (univ.filter fun v => ∀ t, f t (Fin.snoc x' v) = 0).card := by
      intro x' hx'
      let eL := (Fintype.equivFin Lt).symm
      have h := pow_le_card_kernel n (Fintype.card Lt) fun i => lin x' (eL i)
      have hsub : (univ.filter fun v => ∀ i, lin x' (eL i) v = 0) ⊆
          univ.filter fun v => ∀ t, f t (Fin.snoc x' v) = 0 := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        intro t
        by_cases ht : Fin.last m ∈ S t
        · have := hv ((Fintype.equivFin Lt) ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩)
          simp only [eL, Equiv.symm_apply_apply] at this
          exact this
        · rw [snoc_eq_of_last_notMem (hf t) ht]
          exact (mem_filter.1 hx').2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩
      refine (h.trans (Nat.mul_le_mul_left _ (card_le_card hsub))).trans_eq ?_
      rw [Fintype.card_coe]
    rw [card_filter_snoc, ← hcardι, pow_add, mul_assoc]
    calc 2 ^ (n * (m + 1)) = 2 ^ (n * m) * 2 ^ n := by rw [mul_add, mul_one, pow_add]
      _ ≤ 2 ^ Nt.card * good.card * 2 ^ n := Nat.mul_le_mul_right _ hIH
      _ = 2 ^ Nt.card * ∑ x' ∈ good, 2 ^ n := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ 2 ^ Nt.card * ∑ x' ∈ good, 2 ^ Lt.card *
            (univ.filter fun v => ∀ t, f t (Fin.snoc x' v) = 0).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hfib)
      _ ≤ 2 ^ Nt.card * ∑ x', 2 ^ Lt.card *
            (univ.filter fun v => ∀ t, f t (Fin.snoc x' v) = 0).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (subset_univ _))
      _ = 2 ^ Lt.card * (2 ^ Nt.card * ∑ x',
            (univ.filter fun v => ∀ t, f t (Fin.snoc x' v) = 0).card) := by
          rw [← Finset.mul_sum]; ring

theorem pow_le_bias {n j s : ℕ} (T : (Fin (j + 1) → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2)
    (hT : Statements.PartitionRankLE (⇑T) s) :
    (2 : ℤ) ^ (n * (j + 1)) ≤ 2 ^ s * ∑ x, signTwo (T x) := by
  obtain ⟨A, a, b, hA, hT⟩ := hT
  let S : Fin s → Finset (Fin (j + 1)) := fun t =>
    if Fin.last j ∈ A t then (A t)ᶜ else A t
  let g : Fin s → (Fin (j + 1) → Fin n → ZMod 2) → ZMod 2 := fun t x =>
    if Fin.last j ∈ A t then b t (fun i => x i) else a t (fun i => x i)
  have hSlast : ∀ t, Fin.last j ∉ S t := by
    intro t
    by_cases h : Fin.last j ∈ A t
    · simp [S, h]
    · simp [S, h]
  have hSne : ∀ t, (S t).Nonempty := by
    intro t
    by_cases h : Fin.last j ∈ A t
    · simp only [S, h, ↓reduceIte]; exact (hA t).2
    · simp only [S, h, ↓reduceIte]; exact (hA t).1
  have hg : ∀ t, IsMultilinearOn (S t) (g t) := by
    intro t
    by_cases h : Fin.last j ∈ A t
    · simp only [S, g, h, ↓reduceIte]
      exact IsMultilinearOn.of_multilinearMap _ (b t)
    · simp only [S, g, h, ↓reduceIte]
      exact IsMultilinearOn.of_multilinearMap _ (a t)
  have hzero : ∀ x, (∀ t, g t x = 0) → T x = 0 := by
    intro x hx
    rw [hT x]
    refine Finset.sum_eq_zero fun t _ => ?_
    have := hx t
    by_cases h : Fin.last j ∈ A t
    · simp only [g, h, ↓reduceIte] at this; rw [this, mul_zero]
    · simp only [g, h, ↓reduceIte] at this; rw [this, zero_mul]
  let S' : Fin s → Finset (Fin j) := fun t => univ.filter fun i => i.castSucc ∈ S t
  let g' : Fin s → (Fin j → Fin n → ZMod 2) → ZMod 2 := fun t x' => g t (Fin.snoc x' 0)
  have hS' : ∀ t, (S' t).Nonempty := by
    intro t
    obtain ⟨i, hi⟩ := hSne t
    induction i using Fin.lastCases with
    | last => exact absurd hi (hSlast t)
    | cast i => exact ⟨i, by simp [S', hi]⟩
  have hcount := pow_le_card_common_zeros n j (Fin s) S' g' hS'
    (fun t => isMultilinearOn_snoc (hg t) (hSlast t))
  rw [Fintype.card_fin] at hcount
  let good := univ.filter fun x' : Fin j → Fin n → ZMod 2 => ∀ t, g' t x' = 0
  let lin : (Fin j → Fin n → ZMod 2) → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun x' =>
    { toFun := fun v => T (Fin.snoc x' v)
      map_add' := fun u v => by
        have := T.map_update_add (Fin.snoc x' 0) (Fin.last j) u v
        simpa only [Fin.update_snoc_last] using this
      map_smul' := fun c u => by
        have := T.map_update_smul (Fin.snoc x' 0) (Fin.last j) c u
        simpa only [Fin.update_snoc_last] using this }
  have hsum : ∑ x, signTwo (T x) = ∑ x' : Fin j → Fin n → ZMod 2, ∑ v, signTwo (lin x' v) := by
    rw [sum_snoc]
    rfl
  have hinner : ∀ x', (0 : ℤ) ≤ ∑ v, signTwo (lin x' v) := by
    intro x'
    rw [sum_signTwo_linear]
    split_ifs <;> positivity
  have hgood : ∀ x' ∈ good, ∑ v, signTwo (lin x' v) = 2 ^ n := by
    intro x' hx'
    have hall : ∀ v, lin x' v = 0 := fun v => by
      show T (Fin.snoc x' v) = 0
      refine hzero _ fun t => ?_
      rw [snoc_eq_of_last_notMem (hg t) (hSlast t)]
      exact (mem_filter.1 hx').2 t
    rw [sum_signTwo_linear]
    split_ifs
    rfl
  have hge : (2 : ℤ) ^ n * good.card ≤ ∑ x, signTwo (T x) := by
    rw [hsum]
    calc (2 : ℤ) ^ n * good.card = ∑ x' ∈ good, ∑ v, signTwo (lin x' v) := by
          rw [Finset.sum_congr rfl hgood, sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x' _ _ => hinner x'
  have hcount' : (2 : ℤ) ^ (n * j) ≤ 2 ^ s * good.card := by exact_mod_cast hcount
  calc (2 : ℤ) ^ (n * (j + 1)) = 2 ^ n * 2 ^ (n * j) := by rw [mul_add, mul_one, pow_add]; ring
    _ ≤ 2 ^ n * (2 ^ s * good.card) := by gcongr
    _ = 2 ^ s * (2 ^ n * good.card) := by ring
    _ ≤ 2 ^ s * ∑ x, signTwo (T x) := by gcongr

end B0117
