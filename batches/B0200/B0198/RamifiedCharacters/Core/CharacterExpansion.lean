module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

public section

namespace B0198.Moment

theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

theorem zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem sign_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [zmod_two_one_add_one]

theorem sign_add_one (a : ZMod 2) :
    (if a + 1 = 0 then (1 : ℝ) else -1) = -(if a = 0 then (1 : ℝ) else -1) := by
  rcases zmod_two_cases a with rfl | rfl <;> simp [zmod_two_one_add_one]

theorem sum_eq_zero_of_shift {G : Type} [AddCommGroup G] (s : Finset G)
    (f : G → ℝ) (g : G) (hs : ∀ l, l ∈ s ↔ l + g ∈ s) (hf : ∀ l, f (l + g) = -f l) :
    ∑ l ∈ s, f l = 0 := by
  have hmap : s.map (addRightEmbedding g) = s := by
    ext l
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hs a).mp ha
    · intro hl
      refine ⟨l - g, ?_, ?_⟩
      · rw [hs (l - g), sub_add_cancel]
        exact hl
      · simp
  have h := Finset.sum_map s (addRightEmbedding g) f
  rw [hmap] at h
  simp only [addRightEmbedding_apply, hf, Finset.sum_neg_distrib] at h
  linarith

theorem exists_functional_of_not_mem {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (H : AddSubgroup V) (x : V) (hx : x ∉ H) :
    ∃ l : V →+ ZMod 2, (∀ h ∈ H, l h = 0) ∧ l x = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := AddSubgroup.toZModSubmodule 2 H) (x := x) hx inferInstance
  refine ⟨f.toAddMonoidHom, fun h hh => ?_, ?_⟩
  · have hm : f h ∈ (AddSubgroup.toZModSubmodule 2 H).map f := Submodule.mem_map_of_mem hh
    rw [hmap] at hm
    exact (Submodule.mem_bot _).mp hm
  · rcases zmod_two_cases (f x) with h | h
    · exact absurd h hf
    · exact h

theorem exists_value_one {V : Type} [AddCommGroup V] (l : V →+ ZMod 2) (hl : l ≠ 0) :
    ∃ x, l x = 1 := by
  by_contra h
  apply hl
  ext x
  rcases zmod_two_cases (l x) with e | e
  · exact e
  · exact absurd ⟨x, e⟩ h

open scoped Classical in
theorem sum_sign_annihilator {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype (V →+ ZMod 2)] (H : AddSubgroup V) (x : V) :
    ∑ l ∈ Finset.univ.filter (fun l : V →+ ZMod 2 => ∀ h ∈ H, l h = 0),
      (if l x = 0 then (1 : ℝ) else -1) =
    if x ∈ H then
      ((Finset.univ.filter (fun l : V →+ ZMod 2 => ∀ h ∈ H, l h = 0)).card : ℝ) else 0 := by
  by_cases hx : x ∈ H
  · rw [ite_eq_left hx, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.mp hl).2 x hx, ite_eq_left rfl, Nat.cast_one]
  · rw [ite_eq_right hx]
    obtain ⟨l₀, hl₀, hl₀x⟩ := exists_functional_of_not_mem H x hx
    apply sum_eq_zero_of_shift _ _ l₀
    · intro l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.add_apply]
      constructor
      · intro h h' hh
        rw [h h' hh, hl₀ h' hh, add_zero]
      · intro h h' hh
        have e := h h' hh
        rwa [hl₀ h' hh, add_zero] at e
    · intro l
      rw [AddMonoidHom.add_apply, hl₀x]
      exact sign_add_one (l x)

theorem sum_sign_of_ne_zero {P : Type} [AddCommGroup P] [Fintype P]
    (l : P →+ ZMod 2) (hl : l ≠ 0) (c : ZMod 2) :
    ∑ q, (if l q + c = 0 then (1 : ℝ) else -1) = 0 := by
  obtain ⟨q₀, hq₀⟩ := exists_value_one l hl
  apply sum_eq_zero_of_shift _ _ q₀
  · intro q
    simp
  · intro q
    rw [map_add, hq₀, add_right_comm]
    exact sign_add_one (l q + c)

open scoped Classical in
theorem card_solutions_mul_card_annihilator {P W : Type} [AddCommGroup P] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype P] [Fintype (W →+ ZMod 2)] (A : P →+ W) (H : AddSubgroup W)
    (hrank : ∀ l : W →+ ZMod 2, (∀ h ∈ H, l h = 0) → (∀ q, l (A q) = 0) → l = 0) (κ : W) :
    (Finset.univ.filter (fun q => A q - κ ∈ H)).card *
      (Finset.univ.filter (fun l : W →+ ZMod 2 => ∀ h ∈ H, l h = 0)).card =
    Fintype.card P := by
  set Ann := Finset.univ.filter (fun l : W →+ ZMod 2 => ∀ h ∈ H, l h = 0)
  have hleft : ∑ q, ∑ l ∈ Ann, (if l (A q - κ) = 0 then (1 : ℝ) else -1) =
      ((Finset.univ.filter (fun q => A q - κ ∈ H)).card : ℝ) * (Ann.card : ℝ) := by
    have e₁ : ∑ q, ∑ l ∈ Ann, (if l (A q - κ) = 0 then (1 : ℝ) else -1) =
        ∑ q, (if A q - κ ∈ H then (Ann.card : ℝ) else 0) :=
      Finset.sum_congr rfl fun q _ => sum_sign_annihilator H (A q - κ)
    rw [e₁, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hright : ∑ l ∈ Ann, ∑ q, (if l (A q - κ) = 0 then (1 : ℝ) else -1) =
      (Fintype.card P : ℝ) := by
    have h0 : (0 : W →+ ZMod 2) ∈ Ann := by simp [Ann]
    rw [← Finset.add_sum_erase _ _ h0]
    have hz : ∑ l ∈ Ann.erase 0, ∑ q, (if l (A q - κ) = 0 then (1 : ℝ) else -1) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      obtain ⟨hl0, hlA⟩ := Finset.mem_erase.mp hl
      have hne : l.comp A ≠ 0 := by
        intro e
        exact hl0 (hrank l (Finset.mem_filter.mp hlA).2 fun q => by
          simpa using DFunLike.congr_fun e q)
      have := sum_sign_of_ne_zero (l.comp A) hne (-l κ)
      simpa [sub_eq_add_neg] using this
    rw [hz, add_zero]
    simp
  rw [Finset.sum_comm] at hleft
  have h := hleft.symm.trans hright
  exact_mod_cast h

open scoped Classical in
theorem card_annihilator_mul_card {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [Fintype (V →+ ZMod 2)] (H : AddSubgroup V) :
    (Finset.univ.filter (fun l : V →+ ZMod 2 => ∀ h ∈ H, l h = 0)).card *
      (Finset.univ.filter (fun x => x ∈ H)).card = Fintype.card V := by
  have h := card_solutions_mul_card_annihilator (AddMonoidHom.id V) H
    (fun l _ hl => AddMonoidHom.ext hl) 0
  simp only [AddMonoidHom.id_apply, sub_zero] at h
  rw [mul_comm]
  convert h

open scoped Classical in
theorem card_missing_value_le {ι V : Type} [Fintype ι] [Fintype V] :
    (Finset.univ.filter (fun f : ι → V => ∃ s, ∀ i, f i ≠ s)).card ≤
      Fintype.card V * (Fintype.card V - 1) ^ Fintype.card ι := by
  have hsub : Finset.univ.filter (fun f : ι → V => ∃ s, ∀ i, f i ≠ s) ⊆
      Finset.univ.biUnion fun s => Fintype.piFinset fun _ : ι => Finset.univ.erase s := by
    intro f hf
    obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_biUnion]
    exact ⟨s, Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i => by simpa using hs i⟩
  have hc : ∀ s : V, (Fintype.piFinset fun _ : ι => Finset.univ.erase s).card =
      (Fintype.card V - 1) ^ Fintype.card ι := by
    intro s
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s),
      Finset.card_univ, Finset.card_univ]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ = Fintype.card V * (Fintype.card V - 1) ^ Fintype.card ι := by
      rw [Finset.sum_congr rfl fun s _ => hc s, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end B0198.Moment
