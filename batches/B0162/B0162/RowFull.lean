module

public import B0162.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

universe u

namespace B0162

open Finset Matrix Module

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F] {r n : ℕ}

omit [Fintype F] [DecidableEq F] in
theorem eq_zero_of_vecMul_eq_zero {M : Matrix (Fin r) (Fin n) F} (hM : M.rank = r)
    {α : Fin r → F} (h : α ᵥ* M = 0) : α = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have h2 : Mᵀ.rank = r := (rank_transpose M).trans hM
  rw [Module.finrank_fin_fun] at h1
  have h3 : finrank F (LinearMap.ker Mᵀ.mulVecLin) = 0 := by
    have : Mᵀ.rank = finrank F (LinearMap.range Mᵀ.mulVecLin) := rfl
    omega
  have h4 : α ∈ LinearMap.ker Mᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose, h]
  rw [Submodule.finrank_eq_zero.1 h3] at h4
  exact (Submodule.mem_bot F).1 h4

omit [Fintype F] in
theorem exists_column {A : PartialMatrix F (Fin r) (Fin n)}
    (hA : ∀ M, IsCompletion A M → M.rank = r) {α : Fin r → F} (hα : α ≠ 0) :
    ∃ j, (∀ i, α i ≠ 0 → A i j ≠ none) ∧ ∑ i, α i * canonicalCompletion A i j ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  let M' : Matrix (Fin r) (Fin n) F := fun i j =>
    if h : ∃ i', α i' ≠ 0 ∧ A i' j = none then
      if i = h.choose then -(∑ i' ∈ univ.erase i, α i' * canonicalCompletion A i' j) / α i
      else canonicalCompletion A i j
    else canonicalCompletion A i j
  have hM' : IsCompletion A M' := by
    intro i j a hij
    simp only [M']
    split_ifs with h hi
    · subst hi
      rw [h.choose_spec.2] at hij
      simp at hij
    · simp [canonicalCompletion, hij]
    · simp [canonicalCompletion, hij]
  have hv : α ᵥ* M' = 0 := by
    funext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    by_cases h : ∃ i', α i' ≠ 0 ∧ A i' j = none
    · set c := h.choose
      have hc : α c ≠ 0 := h.choose_spec.1
      rw [← add_sum_erase univ _ (mem_univ c)]
      have hrest : ∑ x ∈ univ.erase c, α x * M' x j =
          ∑ x ∈ univ.erase c, α x * canonicalCompletion A x j := by
        refine sum_congr rfl fun x hx => ?_
        have hxc : x ≠ c := ne_of_mem_erase hx
        simp only [M', dite_eq_left h]
        rw [ite_eq_right hxc]
      rw [hrest]
      simp only [M', dite_eq_left h]
      rw [ite_eq_left (rfl : c = h.choose)]
      have e : ∀ S : F, α c * (-S / α c) + S = 0 := fun S => by
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hc, neg_add_cancel]
      exact e _
    · have h' := h
      push Not at h'
      have hs := hne j fun i hi => h' i hi
      rw [← hs]
      refine sum_congr rfl fun i _ => ?_
      simp only [M', dite_eq_right h]
  exact hα (eq_zero_of_vecMul_eq_zero (hA M' hM') hv)

theorem card_level_mul {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F V]
    (g : V → F) (e : V) (β : F) (hβ : β ≠ 0) (hg : ∀ x (t : F), g (x + t • e) = g x + t * β)
    (c : F) : Fintype.card F * (univ.filter fun x => g x = c).card = Fintype.card V := by
  have heq : ∀ c', (univ.filter fun x => g x = c').card =
      (univ.filter fun x => g x = c).card := by
    intro c'
    refine card_nbij' (fun x => x + ((c - c') / β) • e) (fun x => x + (-((c - c') / β)) • e)
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      rw [hg, hx, div_mul_cancel₀ _ hβ]
      ring
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      rw [hg, hx, neg_mul, div_mul_cancel₀ _ hβ]
      ring
    · intro x _
      simp only
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    · intro x _
      simp only
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := g) (fun _ _ => mem_univ _)
  rw [card_univ] at h
  rw [h, sum_congr rfl fun c' _ => heq c', sum_const, card_univ, smul_eq_mul]

theorem card_dotProduct_level {A : PartialMatrix F (Fin r) (Fin n)}
    (hA : ∀ M, IsCompletion A M → M.rank = r) {M : Matrix (Fin r) (Fin n) F}
    (hM : IsCompletion A M) {f : Fin r → (Fin n → F) → F} (hf : Consistent A f)
    {α : Fin r → F} (hα : α ≠ 0) (c : F) :
    Fintype.card F * (univ.filter fun x => α ⬝ᵥ (M *ᵥ x + fun i => f i x) = c).card =
      Fintype.card F ^ n := by
  classical
  obtain ⟨j, hj, hβ⟩ := exists_column hA hα
  have h := card_level_mul (fun x => α ⬝ᵥ (M *ᵥ x + fun i => f i x)) (Pi.single j 1) _ hβ
    ?_ c
  · simpa using h
  · intro x t
    simp only [dotProduct, Pi.add_apply]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : α i = 0
    · simp [hi]
    · have hAij := hj i hi
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hAij
      have hMij : M i j = canonicalCompletion A i j := by
        rw [hM i j a ha]
        simp [canonicalCompletion, ha]
      have hfi : f i (x + t • Pi.single j 1) = f i x := hf i _ _ fun j' hj' => by
        have : j' ≠ j := by rintro rfl; exact hAij hj'
        simp [this]
      have hMx : (M *ᵥ (x + t • Pi.single j 1)) i = (M *ᵥ x) i + t * M i j := by
        simp [mulVec_add, mulVec_smul]
      rw [hfi, hMx, hMij]
      ring

theorem card_dotProduct_eq_zero {v : Fin r → F} (hv : v ≠ 0) :
    Fintype.card F * (univ.filter fun α : Fin r → F => α ⬝ᵥ v = 0).card =
      Fintype.card F ^ r := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  simp only [Pi.zero_apply] at hk
  have h := card_level_mul (fun α : Fin r → F => α ⬝ᵥ v) (Pi.single k 1) (v k) hk
    (fun α t => by simp [add_dotProduct, smul_dotProduct, single_dotProduct]) 0
  simpa using h

theorem card_fiber_eq {A : PartialMatrix F (Fin r) (Fin n)}
    (hA : ∀ M, IsCompletion A M → M.rank = r) {M : Matrix (Fin r) (Fin n) F}
    (hM : IsCompletion A M) {f : Fin r → (Fin n → F) → F} (hf : Consistent A f)
    (b : Fin r → F) :
    (univ.filter fun x : Fin n → F => M *ᵥ x + (fun i => f i x) = b).card =
      Fintype.card F ^ (n - r) := by
  classical
  set q := Fintype.card F with hq
  set P : (Fin n → F) → (Fin r → F) := fun x => M *ᵥ x + fun i => f i x with hP
  have hrn : r ≤ n := by
    have := rank_le_card_width M
    rw [hA M hM, Fintype.card_fin] at this
    exact this
  have hq1 : 1 < q := Fintype.one_lt_card
  have hT1 : q * ∑ α : Fin r → F, (univ.filter fun x => α ⬝ᵥ (P x - b) = 0).card =
      q * q ^ n + (univ.filter fun α : Fin r → F => α ≠ 0).card * q ^ n := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun α : Fin r → F => α ≠ 0), add_comm]
    congr 1
    · have : (univ.filter fun α : Fin r → F => ¬ α ≠ 0) = {0} := by
        ext α
        simp
      rw [this, sum_singleton]
      congr 1
      have : (univ.filter fun x : Fin n → F => (0 : Fin r → F) ⬝ᵥ (P x - b) = 0) = univ := by
        ext x
        simp
      rw [this, card_univ]
      simp [hq]
    · rw [sum_congr rfl fun α hα => ?_, sum_const, smul_eq_mul]
      have hα' : α ≠ 0 := (mem_filter.1 hα).2
      have e : (univ.filter fun x => α ⬝ᵥ (P x - b) = 0) =
          (univ.filter fun x => α ⬝ᵥ (M *ᵥ x + fun i => f i x) = α ⬝ᵥ b) := by
        ext x
        simp [hP, dotProduct_sub, sub_eq_zero]
      rw [e]
      exact card_dotProduct_level hA hM hf hα' _
  have hswap : ∑ α : Fin r → F, (univ.filter fun x => α ⬝ᵥ (P x - b) = 0).card =
      ∑ x : Fin n → F, (univ.filter fun α : Fin r → F => α ⬝ᵥ (P x - b) = 0).card := by
    simp only [card_filter]
    exact sum_comm
  have hT3 : q * ∑ x : Fin n → F, (univ.filter fun α : Fin r → F => α ⬝ᵥ (P x - b) = 0).card =
      (univ.filter fun x => P x = b).card * (q * q ^ r) +
        (univ.filter fun x => ¬ P x = b).card * q ^ r := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun x => P x = b)]
    congr 1
    · rw [sum_congr rfl fun x hx => ?_, sum_const, smul_eq_mul]
      have hx' : P x = b := (mem_filter.1 hx).2
      have : (univ.filter fun α : Fin r → F => α ⬝ᵥ (P x - b) = 0) = univ := by
        ext α
        simp [hx']
      rw [this, card_univ]
      simp [hq]
    · rw [sum_congr rfl fun x hx => ?_, sum_const, smul_eq_mul]
      have hx' : P x - b ≠ 0 := sub_ne_zero.2 (mem_filter.1 hx).2
      exact card_dotProduct_eq_zero hx'
  have hNK : (univ.filter fun x => P x = b).card + (univ.filter fun x => ¬ P x = b).card =
      q ^ n := by
    rw [card_filter_add_card_filter_not, card_univ]
    simp [hq]
  have hZ : (univ.filter fun α : Fin r → F => α ≠ 0).card + 1 = q ^ r := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r → F)))
      (fun α : Fin r → F => α ≠ 0)
    have h2 : (univ.filter fun α : Fin r → F => ¬ α ≠ 0) = {0} := by
      ext α
      simp
    rw [h2, card_singleton, card_univ] at h1
    simpa [hq] using h1
  rw [hswap, hT3] at hT1
  set N := (univ.filter fun x => P x = b).card
  set K := (univ.filter fun x => ¬ P x = b).card
  set Z := (univ.filter fun α : Fin r → F => α ≠ 0).card
  have key : N * q ^ r = q ^ n := by
    have hz : ((N : ℤ) * q ^ r - q ^ n) * (q - 1) = 0 := by
      have E1 : (N : ℤ) * (q * q ^ r) + K * q ^ r = q * q ^ n + Z * q ^ n := by exact_mod_cast hT1
      have E2 : (N : ℤ) + K = q ^ n := by exact_mod_cast hNK
      have E3 : (Z : ℤ) + 1 = q ^ r := by exact_mod_cast hZ
      linear_combination E1 - (q : ℤ) ^ r * E2 + (q : ℤ) ^ n * E3
    have hq0 : ((q : ℤ) - 1) ≠ 0 := by
      have : (1 : ℤ) < q := by exact_mod_cast hq1
      omega
    have := (mul_eq_zero.1 hz).resolve_right hq0
    exact_mod_cast sub_eq_zero.1 this
  have hpow : q ^ n = q ^ (n - r) * q ^ r := by rw [← pow_add, Nat.sub_add_cancel hrn]
  rw [hpow] at key
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) r) key

theorem row_full_equidistribution : ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] (r n : ℕ)
    (A : PartialMatrix F (Fin r) (Fin n)),
    (∀ M, IsCompletion A M → M.rank = r) ↔
      ∀ M f, IsCompletion A M → Consistent A f → ∀ b : Fin r → F,
        (univ.filter fun x : Fin n → F => M *ᵥ x + (fun i => f i x) = b).card =
          Fintype.card F ^ (n - r) := by
  intro F _ _ _ r n A
  constructor
  · intro hA M f hM hf b
    exact card_fiber_eq hA hM hf b
  · intro h M hM
    by_contra hne
    have hle : M.rank ≤ r := by
      have := rank_le_card_height M
      rwa [Fintype.card_fin] at this
    have hlt : M.rank < r := lt_of_le_of_ne hle hne
    have hne_top : LinearMap.range M.mulVecLin ≠ ⊤ := by
      intro htop
      have : M.rank = r := by
        show finrank F (LinearMap.range M.mulVecLin) = r
        rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    obtain ⟨b, -, hb⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hne_top)
    have h0 := h M (fun _ _ => 0) hM (fun _ _ _ _ => rfl) b
    have hempty : (univ.filter fun x : Fin n → F =>
        M *ᵥ x + (fun i => (fun (_ : Fin r) (_ : Fin n → F) => (0 : F)) i x) = b) = ∅ := by
      refine filter_eq_empty_iff.2 fun x _ hx => hb (LinearMap.mem_range.2 ⟨x, ?_⟩)
      rw [mulVecLin_apply, ← hx]
      funext i
      simp
    rw [hempty, card_empty] at h0
    exact absurd h0.symm (pow_ne_zero _ Fintype.card_ne_zero)

theorem submatrix_bound : ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] (m n r p : ℕ)
    (A : PartialMatrix F (Fin m) (Fin n)) (ρ : Fin r ↪ Fin m) (κ : Fin p ↪ Fin n),
    (∀ M, IsCompletion (fun i j => A (ρ i) (κ j)) M → M.rank = r) →
    ∀ M f, IsCompletion A M → Consistent A f → (solutions M f).card ≤ Fintype.card F ^ (n - r) := by
  intro F _ _ _ m n r p A ρ κ hB M f hM hf
  classical
  set q := Fintype.card F with hq
  let zero : (Fin n → F) → (Fin n → F) := fun x j => if ∃ k, κ k = j then 0 else x j
  let glue : (Fin n → F) → (Fin p → F) → (Fin n → F) := fun y x' j =>
    y j + ∑ k, if κ k = j then x' k else 0
  have glue_κ : ∀ y x' k, glue y x' (κ k) = y (κ k) + x' k := by
    intro y x' k
    simp only [glue, κ.injective.eq_iff, sum_ite_eq', mem_univ, ite_true]
  have glue_not : ∀ y x' j, (¬ ∃ k, κ k = j) → glue y x' j = y j := by
    intro y x' j h
    push Not at h
    simp [glue, h]
  have zero_κ : ∀ x k, zero x (κ k) = 0 := fun x k => by simp [zero]
  have zero_not : ∀ x j, (¬ ∃ k, κ k = j) → zero x j = x j := fun x j h => by simp [zero, h]
  have hrecon : ∀ x, glue (zero x) (x ∘ κ) = x := by
    intro x
    funext j
    by_cases h : ∃ k, κ k = j
    · obtain ⟨k, rfl⟩ := h
      rw [glue_κ, zero_κ, zero_add, Function.comp_apply]
    · rw [glue_not _ _ _ h, zero_not _ _ h]
  set Y := univ.filter fun y : Fin n → F => ∀ k, y (κ k) = 0 with hYdef
  have hzeroY : ∀ x, zero x ∈ Y := fun x => by simp [hYdef, zero_κ]
  have hY : Y.card * q ^ p = q ^ n := by
    have h : (Y ×ˢ (univ : Finset (Fin p → F))).card = (univ : Finset (Fin n → F)).card := by
      refine card_nbij' (fun yx => glue yx.1 yx.2) (fun x => (zero x, x ∘ κ)) ?_ ?_ ?_ ?_
      · intro _ _
        simp
      · intro x _
        simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, and_true]
        exact hzeroY x
      · rintro ⟨y, x'⟩ hyx
        simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, and_true, hYdef, mem_filter,
          true_and] at hyx
        simp only [Prod.mk.injEq]
        constructor
        · funext j
          by_cases h : ∃ k, κ k = j
          · obtain ⟨k, rfl⟩ := h
            rw [zero_κ, hyx k]
          · rw [zero_not _ _ h, glue_not _ _ _ h]
        · funext k
          rw [Function.comp_apply, glue_κ, hyx k, zero_add]
      · intro x _
        exact hrecon x
    rw [card_product, card_univ, card_univ] at h
    simpa [hq] using h
  let B : PartialMatrix F (Fin r) (Fin p) := fun i j => A (ρ i) (κ j)
  let MB : Matrix (Fin r) (Fin p) F := fun i j => M (ρ i) (κ j)
  have hMB : IsCompletion B MB := fun i j a h => hM _ _ a h
  have hrp : r ≤ p := by
    have := rank_le_card_width MB
    rw [hB MB hMB, Fintype.card_fin] at this
    exact this
  have hpn : p ≤ n := by simpa using Fintype.card_le_of_embedding κ
  have hsplit : ∀ y x' i, (M *ᵥ glue y x') (ρ i) = (M *ᵥ y) (ρ i) + (MB *ᵥ x') i := by
    intro y x' i
    simp only [mulVec, dotProduct, glue, mul_add, sum_add_distrib, mul_sum, MB]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp [mul_ite]
  have hfib : ∀ y ∈ Y, ((solutions M f).filter fun x => zero x = y).card ≤ q ^ (p - r) := by
    intro y _
    let g : Fin r → (Fin p → F) → F := fun i x' => (M *ᵥ y) (ρ i) - f (ρ i) (glue y x')
    have hg : Consistent B g := by
      intro i x' x'' hagree
      simp only [g]
      rw [hf (ρ i) (glue y x') (glue y x'') fun j hj => ?_]
      by_cases h : ∃ k, κ k = j
      · obtain ⟨k, rfl⟩ := h
        rw [glue_κ, glue_κ, hagree k hj]
      · rw [glue_not _ _ _ h, glue_not _ _ _ h]
    have hcount := card_fiber_eq hB hMB hg 0
    rw [← hcount]
    refine card_le_card_of_injOn (fun x => x ∘ κ) ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_filter, solutions, mem_univ, true_and] at hx ⊢
      obtain ⟨hsol, hzx⟩ := hx
      funext i
      have hx' : glue y (x ∘ κ) = x := hzx ▸ hrecon x
      have hrow : (M *ᵥ x) (ρ i) = f (ρ i) x := congrFun hsol (ρ i)
      have hs : (M *ᵥ x) (ρ i) = (M *ᵥ y) (ρ i) + (MB *ᵥ (x ∘ κ)) i := by
        calc (M *ᵥ x) (ρ i) = (M *ᵥ glue y (x ∘ κ)) (ρ i) := by rw [hx']
          _ = _ := hsplit y (x ∘ κ) i
      simp only [g, hx', Pi.add_apply, Pi.zero_apply]
      linear_combination hrow - hs
    · intro x hx x' hx' hxx
      simp only [mem_coe, mem_filter] at hx hx'
      have e1 : glue y (x ∘ κ) = x := hx.2 ▸ hrecon x
      have e2 : glue y (x' ∘ κ) = x' := hx'.2 ▸ hrecon x'
      simp only at hxx
      rw [← e1, ← e2, hxx]
  have htot := card_eq_sum_card_fiberwise (s := solutions M f) (t := Y) (f := zero)
    fun x _ => hzeroY x
  have hle : (solutions M f).card ≤ Y.card * q ^ (p - r) := by
    rw [htot]
    exact (sum_le_card_nsmul _ _ _ hfib).trans (by rw [smul_eq_mul])
  have hfinal : Y.card * q ^ (p - r) = q ^ (n - r) := by
    have hq0 : 0 < q ^ r := pow_pos Fintype.card_pos r
    refine Nat.eq_of_mul_eq_mul_right hq0 ?_
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrp, hY, ← pow_add, Nat.sub_add_cancel
      (hrp.trans hpn)]
  exact hle.trans hfinal.le

end B0162
