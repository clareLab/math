module

public import B0198.Moment.Means.LabelExpansion
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open Finset

theorem lift_sum_eq {L : Type} [DecidableEq L] (Lifts M : Finset L) (hM : M ⊆ Lifts) (m : ℕ)
    (hcard : M.card = 0 ∨ ∃ e ≤ m, M.card = 2 ^ e) :
    ∑ s ∈ (range (m + 1)).powerset.erase ∅, ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin s.card => Lifts),
      expansionCoefficient s * (if ∀ x ∈ List.ofFn ℓ, x ∈ M then (1 : ℂ) else 0) =
    if M.Nonempty then 1 else 0 := by
  have h1 : ∀ s : Finset ℕ, ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin s.card => Lifts),
      expansionCoefficient s * (if ∀ x ∈ List.ofFn ℓ, x ∈ M then (1 : ℂ) else 0) =
      expansionCoefficient s * ((M.card : ℕ) : ℂ) ^ s.card := by
    intro s
    rw [← Finset.mul_sum, card_pow_eq_sum Lifts M hM s.card]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.prod_boole]
    congr 1
    apply propext
    simp only [List.mem_ofFn', Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      Finset.mem_univ, true_imp_iff]
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← indicator_eq_sum_powerset m M.card hcard]
  simp only [Finset.card_pos]

theorem label_sum_eq {ι L₂ L₃ L : Type} [DecidableEq ι] [DecidableEq L₂] [DecidableEq L₃]
    [DecidableEq L] (C : Finset ι) (lab₂ : ι → L₂) (lab₃ : ι → L₃) (lift : ι → Finset L)
    (hinj : Set.InjOn lab₃ C) (Cols : Finset L₂) (Labs : Finset L₃) (Lifts : Finset L) (m : ℕ)
    (hsub : ∀ c ∈ C, lift c ⊆ Lifts)
    (hcard : ∀ c ∈ C, (lift c).card = 0 ∨ ∃ e ≤ m, (lift c).card = 2 ^ e) (f : L₃ → ℂ)
    (Sat : L₂ → L₃ → List L → Prop) [∀ a b l, Decidable (Sat a b l)]
    (hSat : ∀ ℓ₂ ℓ₃ l, Sat ℓ₂ ℓ₃ l ↔ ∃ c ∈ C, lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃ ∧ ∀ x ∈ l, x ∈ lift c) :
    ∑ ℓ₂ ∈ Cols, ∑ ℓ₃ ∈ Labs, ∑ s ∈ (range (m + 1)).powerset.erase ∅,
      ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin s.card => Lifts),
        expansionCoefficient s * (if Sat ℓ₂ ℓ₃ (List.ofFn ℓ) then f ℓ₃ else 0) =
    ∑ c ∈ C.filter (fun c => lab₂ c ∈ Cols ∧ lab₃ c ∈ Labs),
      (if (lift c).Nonempty then f (lab₃ c) else 0) := by
  have hstep : ∀ ℓ₂ ℓ₃, ∑ s ∈ (range (m + 1)).powerset.erase ∅,
      ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin s.card => Lifts),
        expansionCoefficient s * (if Sat ℓ₂ ℓ₃ (List.ofFn ℓ) then f ℓ₃ else 0) =
      ∑ c ∈ C.filter (fun c => lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃),
        (if (lift c).Nonempty then f (lab₃ c) else 0) := by
    intro ℓ₂ ℓ₃
    by_cases hex : ∃ c ∈ C, lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃
    · obtain ⟨c, hc, h2, h3⟩ := hex
      have hfilt : C.filter (fun c => lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃) = {c} := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hc', -, h3'⟩
          exact hinj hc' hc (h3'.trans h3.symm)
        · rintro rfl
          exact ⟨hc, h2, h3⟩
      have hS : ∀ l, Sat ℓ₂ ℓ₃ l ↔ ∀ x ∈ l, x ∈ lift c := by
        intro l
        rw [hSat]
        constructor
        · rintro ⟨c', hc', -, h3', hl⟩
          rw [hinj hc' hc (h3'.trans h3.symm)] at hl
          exact hl
        · intro hl
          exact ⟨c, hc, h2, h3, hl⟩
      rw [hfilt, Finset.sum_singleton, h3]
      have e : ∀ s : Finset ℕ, ∀ ℓ : Fin s.card → L,
          expansionCoefficient s * (if Sat ℓ₂ ℓ₃ (List.ofFn ℓ) then f ℓ₃ else 0) =
          (expansionCoefficient s * (if ∀ x ∈ List.ofFn ℓ, x ∈ lift c then (1 : ℂ) else 0)) *
            f ℓ₃ := by
        intro s ℓ
        by_cases h : ∀ x ∈ List.ofFn ℓ, x ∈ lift c
        · have h' := (hS (List.ofFn ℓ)).mpr h
          rw [ite_eq_left h', ite_eq_left h]
          ring
        · have h' : ¬ Sat ℓ₂ ℓ₃ (List.ofFn ℓ) := fun h' => h ((hS _).mp h')
          rw [ite_eq_right h', ite_eq_right h]
          ring
      simp_rw [e, ← Finset.sum_mul]
      rw [lift_sum_eq Lifts (lift c) (hsub c hc) m (hcard c hc)]
      split_ifs <;> ring
    · have hfilt : C.filter (fun c => lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃) = ∅ := by
        ext c'
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hc' h2 h3 => hex ⟨c', hc', h2, h3⟩
      rw [hfilt, Finset.sum_empty]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ => ?_
      have hn : ¬ Sat ℓ₂ ℓ₃ (List.ofFn ℓ) := by
        rw [hSat]
        rintro ⟨c', hc', h2, h3, -⟩
        exact hex ⟨c', hc', h2, h3⟩
      simp only [hn, ↓reduceIte, mul_zero]
  set g : ι → ℂ := fun c => if (lift c).Nonempty then f (lab₃ c) else 0 with hg
  have hswap : ∀ c, ∑ ℓ₂ ∈ Cols, ∑ ℓ₃ ∈ Labs,
      (if lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃ then g c else 0) =
      if lab₂ c ∈ Cols ∧ lab₃ c ∈ Labs then g c else 0 := by
    intro c
    calc ∑ ℓ₂ ∈ Cols, ∑ ℓ₃ ∈ Labs, (if lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃ then g c else 0)
        = ∑ ℓ₂ ∈ Cols, (if lab₂ c = ℓ₂ then (if lab₃ c ∈ Labs then g c else 0) else 0) := by
          refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
          by_cases h : lab₂ c = ℓ₂
          · simp only [h, true_and, ↓reduceIte]
            exact Finset.sum_ite_eq Labs (lab₃ c) (fun _ => g c)
          · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
      _ = if lab₂ c ∈ Cols then (if lab₃ c ∈ Labs then g c else 0) else 0 :=
          Finset.sum_ite_eq Cols (lab₂ c) (fun _ => if lab₃ c ∈ Labs then g c else 0)
      _ = if lab₂ c ∈ Cols ∧ lab₃ c ∈ Labs then g c else 0 := by
          by_cases h2 : lab₂ c ∈ Cols <;> by_cases h3 : lab₃ c ∈ Labs <;> simp [h2, h3]
  calc ∑ ℓ₂ ∈ Cols, ∑ ℓ₃ ∈ Labs, ∑ s ∈ (range (m + 1)).powerset.erase ∅,
        ∑ ℓ ∈ Fintype.piFinset (fun _ : Fin s.card => Lifts),
          expansionCoefficient s * (if Sat ℓ₂ ℓ₃ (List.ofFn ℓ) then f ℓ₃ else 0)
      = ∑ ℓ₂ ∈ Cols, ∑ ℓ₃ ∈ Labs, ∑ c ∈ C, (if lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃ then g c else 0) := by
        refine Finset.sum_congr rfl fun ℓ₂ _ => Finset.sum_congr rfl fun ℓ₃ _ => ?_
        rw [hstep, Finset.sum_filter]
    _ = ∑ ℓ₂ ∈ Cols, ∑ c ∈ C, ∑ ℓ₃ ∈ Labs,
          (if lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃ then g c else 0) :=
        Finset.sum_congr rfl fun ℓ₂ _ => Finset.sum_comm
    _ = ∑ c ∈ C, ∑ ℓ₂ ∈ Cols, ∑ ℓ₃ ∈ Labs,
          (if lab₂ c = ℓ₂ ∧ lab₃ c = ℓ₃ then g c else 0) := Finset.sum_comm
    _ = ∑ c ∈ C, (if lab₂ c ∈ Cols ∧ lab₃ c ∈ Labs then g c else 0) :=
        Finset.sum_congr rfl fun c _ => hswap c
    _ = _ := (Finset.sum_filter _ _).symm

end B0198.Moment.Means
