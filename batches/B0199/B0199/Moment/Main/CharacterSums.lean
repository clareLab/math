module

public import B0199.Moment.Main.AffineCounts
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace B0199.Moment

open scoped BigOperators

section Characters

variable {p : ℕ} [Fact p.Prime]

theorem stdAddChar_ne_one {x : ZMod p} (hx : x ≠ 0) : ZMod.stdAddChar x ≠ (1 : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro h
  rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at h
  exact hx h

theorem stdAddChar_sum {κ : Type} (s : Finset κ) (g : κ → ZMod p) :
    (ZMod.stdAddChar (∑ i ∈ s, g i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (g i) : ℂ) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

theorem re_stdAddChar_le (x : ZMod p) : (ZMod.stdAddChar x : ℂ).re ≤ 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.stdAddChar_apply]
  exact (Complex.re_le_norm _).trans (by simp)

theorem sum_eq_zero_of_shift {G : Type} [AddCommGroup G] (s : Finset G) (g₀ : G)
    (hs : ∀ g, g ∈ s ↔ g + g₀ ∈ s) (F : G → ℂ) (c : ℂ) (hF : ∀ g, F (g + g₀) = c * F g)
    (hc : c ≠ 1) : ∑ g ∈ s, F g = 0 := by
  have e : ∑ g ∈ s, F g = ∑ g ∈ s, F (g + g₀) :=
    (Finset.sum_equiv (Equiv.addRight g₀) (fun g => hs g) (fun g _ => rfl)).symm
  simp only [hF, ← Finset.mul_sum] at e
  have h : (1 - c) * ∑ g ∈ s, F g = 0 := by
    rw [sub_mul, one_mul, ← e, sub_self]
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (Ne.symm hc))

variable {V : Type} [AddCommGroup V] [Fintype (V →+ ZMod p)]

open scoped Classical in
def annFinset (p : ℕ) {V : Type} [AddCommGroup V] [Fintype (V →+ ZMod p)] (H : AddSubgroup V) :
    Finset (V →+ ZMod p) :=
  Finset.univ.filter fun l => ∀ h ∈ H, l h = 0

open scoped Classical in
theorem mem_annFinset {H : AddSubgroup V} {l : V →+ ZMod p} :
    l ∈ annFinset p H ↔ ∀ h ∈ H, l h = 0 := by
  simp [annFinset]

omit [Fintype (V →+ ZMod p)] in
theorem exists_annihilator_aux [Module (ZMod p) V] {H : AddSubgroup V} {v : V} (hv : v ∉ H) :
    ∃ l : V →+ ZMod p, (∀ h ∈ H, l h = 0) ∧ l v ≠ 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let H' : Submodule (ZMod p) V :=
    { carrier := H
      add_mem' := H.add_mem
      zero_mem' := H.zero_mem
      smul_mem' := fun c y hy => by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact H.nsmul_mem hy _ }
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := H') hv inferInstance
  refine ⟨f.toAddMonoidHom, fun h hh => ?_, hf⟩
  have : f h ∈ H'.map f := ⟨h, hh, rfl⟩
  rw [hmap] at this
  exact (Submodule.mem_bot _).1 this

omit [Fintype (V →+ ZMod p)] in
theorem exists_annihilator_ne_zero (hpV : ∀ x : V, p • x = 0) {H : AddSubgroup V} {v : V}
    (hv : v ∉ H) : ∃ l : V →+ ZMod p, (∀ h ∈ H, l h = 0) ∧ l v ≠ 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : Module (ZMod p) V := AddCommGroup.zmodModule hpV
  exact exists_annihilator_aux hv

open scoped Classical in
theorem sum_annihilator (hpV : ∀ x : V, p • x = 0) (H : AddSubgroup V) (v : V) :
    ∑ l ∈ annFinset p H, (ZMod.stdAddChar (l v) : ℂ) =
      if v ∈ H then ((annFinset p H).card : ℂ) else 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  split_ifs with hv
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(mem_annFinset.1 hl) v hv, AddChar.map_zero_eq_one]
  · obtain ⟨l₀, hl₀, hv₀⟩ := exists_annihilator_ne_zero hpV hv
    refine sum_eq_zero_of_shift _ l₀ (fun l => ?_) (fun l => (ZMod.stdAddChar (l v) : ℂ))
      (ZMod.stdAddChar (l₀ v)) (fun l => ?_) (stdAddChar_ne_one hv₀)
    · simp only [mem_annFinset, AddMonoidHom.add_apply]
      constructor
      · intro h x hx
        rw [h x hx, hl₀ x hx, add_zero]
      · intro h x hx
        have := h x hx
        rwa [hl₀ x hx, add_zero] at this
    · rw [AddMonoidHom.add_apply, AddChar.map_add_eq_mul, mul_comm]

open scoped Classical in
theorem card_annFinset_mul [Fintype V] (hpV : ∀ x : V, p • x = 0) (H : AddSubgroup V) :
    (annFinset p H).card * Nat.card H = Fintype.card V := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 : ∑ v : V, ∑ l ∈ annFinset p H, (ZMod.stdAddChar (l v) : ℂ) =
      ((annFinset p H).card : ℂ) * Nat.card H := by
    simp only [sum_annihilator hpV]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : ∑ v : V, ∑ l ∈ annFinset p H, (ZMod.stdAddChar (l v) : ℂ) = Fintype.card V := by
    rw [Finset.sum_comm, Finset.sum_eq_single (0 : V →+ ZMod p)]
    · simp
    · intro l _ hl0
      obtain ⟨v₀, hv₀⟩ : ∃ v₀, l v₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hl0 (AddMonoidHom.ext h)
      refine sum_eq_zero_of_shift _ v₀ (fun v => by simp) (fun v => (ZMod.stdAddChar (l v) : ℂ))
        (ZMod.stdAddChar (l v₀)) (fun v => ?_) (stdAddChar_ne_one hv₀)
      rw [map_add, AddChar.map_add_eq_mul, mul_comm]
    · intro h
      exact absurd (mem_annFinset.2 fun _ _ => rfl) h
  have h3 := h1.symm.trans h2
  exact_mod_cast h3

open scoped Classical in
theorem card_annFinset_range [Fintype V] (hpV : ∀ x : V, p • x = 0) (f : V →+ V) :
    (annFinset p f.range).card = Nat.card f.ker := by
  have h1 := card_annFinset_mul hpV f.range
  have h2 := AddSubgroup.card_ker_mul_card_range f
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [← Nat.card_eq_fintype_card] at h1
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)

set_option linter.deprecated false in
open scoped Classical in
theorem card_conditions_le_matching_p {κ α : Type} [Fintype κ] (hpV : ∀ x : V, p • x = 0)
    (A : Finset α) (H : κ → AddSubgroup V) (f : κ → α → V)
    (Λ : α → Set (κ → (V →+ ZMod p))) :
    ((A.filter fun m => ∀ i, f i m ∈ H i).card : ℝ) * ∏ i, ((annFinset p (H i)).card : ℝ) ≤
      ∑ m ∈ A, (((Fintype.piFinset fun i => annFinset p (H i)).filter fun l => l ∈ Λ m).card : ℝ) +
      ∑ m ∈ A, ∑ l ∈ (Fintype.piFinset fun i => annFinset p (H i)).filter (fun l => l ∉ Λ m),
        (ZMod.stdAddChar (∑ i, l i (f i m)) : ℂ).re := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hterm : ∀ m, (∏ i, (if f i m ∈ H i then ((annFinset p (H i)).card : ℂ) else 0)) =
      ∑ l ∈ Fintype.piFinset fun i => annFinset p (H i),
        (ZMod.stdAddChar (∑ i, l i (f i m)) : ℂ) := by
    intro m
    simp only [← sum_annihilator hpV]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [stdAddChar_sum]
  have hreal : ∀ m, ((∏ i, (if f i m ∈ H i then ((annFinset p (H i)).card : ℝ) else 0) : ℝ) : ℂ) =
      ∏ i, (if f i m ∈ H i then ((annFinset p (H i)).card : ℂ) else 0) := by
    intro m
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hlhs : ((A.filter fun m => ∀ i, f i m ∈ H i).card : ℝ) *
      ∏ i, ((annFinset p (H i)).card : ℝ) =
      ∑ m ∈ A, ∏ i, (if f i m ∈ H i then ((annFinset p (H i)).card : ℝ) else 0) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · rw [Nat.cast_one, one_mul]
      exact Finset.prod_congr rfl fun i _ => by rw [if_pos (h i)]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  rw [hlhs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have e := congrArg Complex.re ((hreal m).trans (hterm m))
  rw [Complex.ofReal_re] at e
  rw [e, ← Finset.sum_filter_add_sum_filter_not _ (fun l => l ∈ Λ m), Complex.add_re,
    Complex.re_sum, Complex.re_sum]
  refine add_le_add ?_ le_rfl
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Finset.sum_le_sum fun l _ => re_stdAddChar_le _

end Characters

end B0199.Moment
