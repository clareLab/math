module

public import B0103.Basic.Degree
public import Mathlib.Data.Nat.Multiplicity

@[expose] public section

namespace B0103

open Finset

variable {p n : ℕ} {e : Fin n → ℕ}

theorem fwdDiff_comp_hom {A B B' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B']
    (φ : B →+ B') (h : A) (F : A → B) : fwdDiff h (φ ∘ F) = φ ∘ fwdDiff h F := by
  funext x
  simp [fwdDiff]

theorem iterate_fwdDiff_comp_hom {A B B' : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup B'] (φ : B →+ B') (h : A) (m : ℕ) (F : A → B) :
    (fwdDiff h)^[m] (φ ∘ F) = φ ∘ (fwdDiff h)^[m] F := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, fwdDiff_comp_hom,
      Function.iterate_succ_apply']

theorem multiFwdDiff_comp_hom {B B' : Type*} [AddCommGroup B] [AddCommGroup B'] (φ : B →+ B')
    (α : Fin n → ℕ) (F : CyclicProduct p e → B) :
    multiFwdDiff p e α (φ ∘ F) = φ ∘ multiFwdDiff p e α F := by
  simp only [multiFwdDiff_eq]
  induction (List.finRange n) with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, ih, iterate_fwdDiff_comp_hom]

def binomialResidue (p : ℕ) (e r : Fin n → ℕ) (x : CyclicProduct p e) : ZMod p :=
  ∏ i, (((x i).val.choose (r i) : ℕ) : ZMod p)

theorem binomialMap_eq [NeZero p] (r : Fin n → ℕ) :
    binomialMap p e r = ZMod.toAddCircle ∘ binomialResidue p e r := by
  funext x
  show _ = ZMod.toAddCircle (∏ i, (((x i).val.choose (r i) : ℕ) : ZMod p))
  rw [← Nat.cast_prod, ZMod.toAddCircle_natCast]
  rfl

theorem choose_val_succ (hp : p.Prime) {m r : ℕ} (hr : r + 1 < p ^ m) (t : ZMod (p ^ m)) :
    (((t + 1).val.choose (r + 1) : ℕ) : ZMod p) =
      ((t.val.choose (r + 1) : ℕ) : ZMod p) + ((t.val.choose r : ℕ) : ZMod p) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hN : 1 < p ^ m := by omega
  have ht := ZMod.val_lt t
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN]
  rcases Nat.lt_or_ge (t.val + 1) (p ^ m) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.choose_succ_succ, Nat.cast_add, add_comm]
  · have h1 : t.val + 1 = p ^ m := by omega
    rw [h1, Nat.mod_self, Nat.choose_eq_zero_of_lt (Nat.succ_pos r), Nat.cast_zero, add_comm,
      ← Nat.cast_add, ← Nat.choose_succ_succ', h1, eq_comm, ZMod.natCast_eq_zero_iff]
    exact Nat.Prime.dvd_choose_pow hp (by omega) (by omega)

theorem generator_apply_self (i : Fin n) : generator p e i i = 1 := by
  simp [generator]

theorem generator_apply_ne {i j : Fin n} (h : j ≠ i) : generator p e i j = 0 := by
  simp [generator, Pi.single_eq_of_ne h]

theorem binomialResidue_split (i : Fin n) (x : CyclicProduct p e) {r s : Fin n → ℕ}
    (hs : ∀ j, j ≠ i → s j = r j) :
    binomialResidue p e s x = (((x i).val.choose (s i) : ℕ) : ZMod p) *
      ∏ j ∈ univ \ {i}, (((x j).val.choose (r j) : ℕ) : ZMod p) := by
  unfold binomialResidue
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [hs j (by simpa using hj)]

theorem binomialResidue_add_generator (hp : p.Prime) {r : Fin n → ℕ} (hr : ∀ i, r i < p ^ e i)
    (i : Fin n) (x : CyclicProduct p e) :
    binomialResidue p e r (x + generator p e i) = binomialResidue p e r x +
      if r i = 0 then 0 else binomialResidue p e (r - Pi.single i 1) x := by
  have key2 : binomialResidue p e r (x + generator p e i) =
      (((x i + 1).val.choose (r i) : ℕ) : ZMod p) *
        ∏ j ∈ univ \ {i}, (((x j).val.choose (r j) : ℕ) : ZMod p) := by
    unfold binomialResidue
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
    congr 1
    · rw [Pi.add_apply, generator_apply_self]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Pi.add_apply, generator_apply_ne (by simpa using hj), add_zero]
  rw [key2, binomialResidue_split i x (r := r) (s := r) fun _ _ => rfl]
  by_cases h0 : r i = 0
  · simp [h0]
  · rw [ite_eq_right h0, binomialResidue_split i x (r := r) ?side]
    · simp only [Pi.sub_apply, Pi.single_eq_same]
      obtain ⟨s, hs⟩ : ∃ s, r i = s + 1 := ⟨r i - 1, by omega⟩
      rw [hs, Nat.add_sub_cancel, choose_val_succ hp (hs ▸ hr i) (x i)]
      ring
    · intro j hj
      simp [Pi.single_eq_of_ne hj]


theorem fwdDiff_binomialResidue (hp : p.Prime) {r : Fin n → ℕ} (hr : ∀ i, r i < p ^ e i)
    (i : Fin n) :
    fwdDiff (generator p e i) (binomialResidue p e r) =
      if r i = 0 then 0 else binomialResidue p e (r - Pi.single i 1) := by
  funext x
  have := binomialResidue_add_generator hp hr i x
  by_cases h0 : r i = 0
  · simp only [h0, ite_true, add_zero] at this ⊢
    simp [fwdDiff, this]
  · simp only [h0, ite_false] at this ⊢
    simp [fwdDiff, this]

theorem multiFwdDiff_binomialResidue (hp : p.Prime) {r : Fin n → ℕ} (hr : ∀ i, r i < p ^ e i)
    (α : Fin n → ℕ) :
    multiFwdDiff p e α (binomialResidue p e r) =
      if α ≤ r then binomialResidue p e (r - α) else 0 := by
  suffices h : ∀ m (α : Fin n → ℕ), ∑ i, α i = m →
      multiFwdDiff p e α (binomialResidue p e r) =
        if α ≤ r then binomialResidue p e (r - α) else 0 from h _ α rfl
  intro m
  induction m with
  | zero =>
    intro α hα
    have : α = 0 := funext fun i => (Finset.sum_eq_zero_iff.1 hα) i (mem_univ _)
    subst this
    rw [multiFwdDiff_zero_index, ite_eq_left (show (0 : Fin n → ℕ) ≤ r from fun i => Nat.zero_le _)]
    rfl
  | succ m ih =>
    intro α hα
    obtain ⟨i, β, rfl, hβ⟩ := exists_single_add hα
    rw [multiFwdDiff_add_index, ih β hβ, multiFwdDiff_single]
    by_cases hb : β ≤ r
    · have hr' : ∀ j, (r - β) j < p ^ e j := fun j => lt_of_le_of_lt (Nat.sub_le _ _) (hr j)
      rw [ite_eq_left hb, fwdDiff_binomialResidue hp hr' i]
      by_cases hri : (r - β) i = 0
      · rw [ite_eq_left hri, ite_eq_right]
        intro hle
        have h1 := hle i
        have h2 := hb i
        simp only [Pi.sub_apply] at hri
        simp only [Pi.add_apply, Pi.single_eq_same] at h1
        omega
      · rw [ite_eq_right hri, ite_eq_left]
        · congr 1
          funext j
          by_cases hj : j = i
          · subst hj
            simp
            omega
          · simp [Pi.single_eq_of_ne hj]
        · intro j
          by_cases hj : j = i
          · subst hj
            have h2 := hb j
            simp only [Pi.sub_apply] at hri
            simp only [Pi.add_apply, Pi.single_eq_same]
            omega
          · simpa [Pi.single_eq_of_ne hj] using hb j
    · rw [ite_eq_right hb, fwdDiff_zero_fun, ite_eq_right]
      intro hle
      exact hb fun j => le_trans (by simp) (hle j)

theorem binomialResidue_zero (s : Fin n → ℕ) :
    binomialResidue p e s 0 = if s = 0 then 1 else 0 := by
  by_cases hs : s = 0
  · subst hs
    simp [binomialResidue]
  · rw [ite_eq_right hs]
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hs (funext h)
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]

theorem multiFwdDiff_binomialMap (hp : p.Prime) {r : Fin n → ℕ} (hr : ∀ i, r i < p ^ e i)
    (α : Fin n → ℕ) :
    multiFwdDiff p e α (binomialMap p e r) =
      if α ≤ r then binomialMap p e (r - α) else 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [binomialMap_eq, multiFwdDiff_comp_hom, multiFwdDiff_binomialResidue hp hr]
  split_ifs
  · rw [binomialMap_eq]
  · funext x
    simp

theorem multiFwdDiff_binomialMap_zero [NeZero p] (hp : p.Prime) {r : Fin n → ℕ}
    (hr : ∀ i, r i < p ^ e i)
    (α : Fin n → ℕ) :
    multiFwdDiff p e α (binomialMap p e r) 0 =
      if α = r then ZMod.toAddCircle (1 : ZMod p) else 0 := by
  rw [multiFwdDiff_binomialMap hp hr]
  by_cases har : α = r
  · subst har
    have hzero : α - α = 0 := funext fun i => Nat.sub_self _
    simp [binomialMap_eq, binomialResidue_zero, hzero]
  · rw [ite_eq_right har]
    split_ifs with hle
    · rw [binomialMap_eq, Function.comp_apply, binomialResidue_zero, ite_eq_right]
      · simp
      · intro h0
        apply har
        funext j
        have h1 := congrFun h0 j
        have h2 : α j ≤ r j := hle j
        simp only [Pi.sub_apply, Pi.zero_apply] at h1
        omega
    · rfl

theorem hasDegreeAtMost_binomialMap (hp : p.Prime) {r : Fin n → ℕ} (hr : ∀ i, r i < p ^ e i) :
    HasDegreeAtMost (∑ i, r i) (binomialMap p e r) := by
  rw [hasDegreeAtMost_iff_basisDiffsVanish hp.ne_zero]
  intro α hα
  rw [multiFwdDiff_binomialMap hp hr, ite_eq_right]
  intro hle
  have := Finset.sum_le_sum fun i (_ : i ∈ univ) => hle i
  omega

theorem binomialMap_zero_point (hp : p.Prime) {r : Fin n → ℕ} (hr : r ≠ 0) :
    binomialMap p e r 0 = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simp [binomialMap_eq, binomialResidue_zero, hr]

theorem mem_binomialIndices {p : ℕ} {e r : Fin n → ℕ} :
    r ∈ binomialIndices p e ↔ r ≠ 0 ∧ ∀ i, r i < p ^ e i := by
  simp [binomialIndices, Fintype.mem_piFinset]

theorem multiFwdDiff_sum_binomialMap_zero [NeZero p] (hp : p.Prime) (c : (Fin n → ℕ) → ℕ)
    {s : Fin n → ℕ}
    (hs : s ∈ binomialIndices p e) :
    multiFwdDiff p e s (∑ r ∈ binomialIndices p e, c r • binomialMap p e r) 0 =
      ZMod.toAddCircle ((c s : ℕ) : ZMod p) := by
  rw [← multiFwdDiffHom_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single s]
  · rw [map_nsmul, Pi.smul_apply, multiFwdDiffHom_apply,
      multiFwdDiff_binomialMap_zero hp (mem_binomialIndices.1 hs).2, ite_eq_left rfl, ← map_nsmul,
      nsmul_eq_mul, mul_one]
  · intro r hr hrs
    rw [map_nsmul, Pi.smul_apply, multiFwdDiffHom_apply,
      multiFwdDiff_binomialMap_zero hp (mem_binomialIndices.1 hr).2, ite_eq_right (Ne.symm hrs),
      smul_zero]
  · intro h
    exact absurd hs h

end B0103
