module

public import B0198.Corollaries
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.ZMod.Basic

@[expose] public section

noncomputable section

namespace B0198.Criteria

def halfClass : PruferGroup := QuotientAddGroup.mk (2⁻¹ : ℚ_[2])

theorem mk_eq_zero_iff (q : ℚ_[2]) :
    (QuotientAddGroup.mk q : PruferGroup) = 0 ↔ ‖q‖ ≤ 1 := by
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  have h := Padic.norm_p (p := 2)
  simpa using h

theorem halfClass_ne_zero : halfClass ≠ 0 := by
  rw [halfClass, Ne, mk_eq_zero_iff, norm_inv, norm_two, inv_inv]
  norm_num

theorem two_nsmul_halfClass : 2 • halfClass = 0 := by
  rw [halfClass, ← QuotientAddGroup.mk_nsmul, mk_eq_zero_iff, two_nsmul, ← two_mul,
    mul_inv_cancel₀ two_ne_zero, norm_one]

theorem eq_zero_or_eq_halfClass (y : PruferGroup) (hy : 2 • y = 0) : y = 0 ∨ y = halfClass := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, mk_eq_zero_iff, two_nsmul, ← two_mul] at hy
  by_cases hq : ‖q‖ ≤ 1
  · exact Or.inl ((mk_eq_zero_iff q).2 hq)
  right
  let x : ℤ_[2] := ⟨2 * q, hy⟩
  have hx : ¬ ‖x‖ < 1 := by
    intro h
    apply hq
    obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 h
    have e : (x : ℚ_[2]) = 2 * (t : ℚ_[2]) := by
      have := congrArg ((↑) : ℤ_[2] → ℚ_[2]) ht
      push_cast at this
      exact this
    have e2 : q = t := mul_left_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0) e
    rw [e2]
    exact t.2
  have h1 : PadicInt.toZMod x ≠ 0 := by
    intro h0
    apply hx
    have : x ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h0
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at this
    exact this
  have h2 : PadicInt.toZMod (x - 1) = 0 := by
    rw [map_sub, map_one]
    generalize PadicInt.toZMod x = t at h1 ⊢
    fin_cases t
    · exact absurd rfl h1
    · rfl
  have h3 : ‖x - 1‖ < 1 := by
    have : x - 1 ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h2
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at this
    exact this
  obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 h3
  have ht' : (x : ℚ_[2]) - 1 = 2 * (t : ℚ_[2]) := by
    have := congrArg ((↑) : ℤ_[2] → ℚ_[2]) ht
    push_cast at this
    exact this
  change (2 * q : ℚ_[2]) - 1 = 2 * (t : ℚ_[2]) at ht'
  rw [halfClass, QuotientAddGroup.eq]
  show ‖-q + 2⁻¹‖ ≤ 1
  have e : -q + 2⁻¹ = -(t : ℚ_[2]) := by linear_combination (-(1 : ℚ_[2]) / 2) * ht'
  rw [e, norm_neg]
  exact t.2

def torsionVector {r : ℕ} (c : Fin r → ZMod 2) : Fin r → PruferGroup :=
  fun i => (c i).val • halfClass

theorem torsionVector_injective {r : ℕ} : Function.Injective (torsionVector (r := r)) := by
  intro c c' h
  funext i
  have key : ∀ s s' : ZMod 2, s.val • halfClass = s'.val • halfClass → s = s' := by
    intro s s' hs
    fin_cases s <;> fin_cases s'
    · rfl
    · have hs' : (0 : ℕ) • halfClass = (1 : ℕ) • halfClass := hs
      rw [zero_nsmul, one_nsmul] at hs'
      exact absurd hs'.symm halfClass_ne_zero
    · have hs' : (1 : ℕ) • halfClass = (0 : ℕ) • halfClass := hs
      rw [zero_nsmul, one_nsmul] at hs'
      exact absurd hs' halfClass_ne_zero
    · rfl
  exact key _ _ (congr_fun h i)

theorem two_nsmul_torsionVector {r : ℕ} (c : Fin r → ZMod 2) : 2 • torsionVector c = 0 := by
  funext i
  simp only [torsionVector, Pi.smul_apply, Pi.zero_apply, smul_comm 2 (c i).val,
    two_nsmul_halfClass, smul_zero]

theorem exists_torsionVector {r : ℕ} (y : Fin r → PruferGroup) (hy : 2 • y = 0) :
    ∃ c, torsionVector c = y := by
  classical
  refine ⟨fun i => if y i = 0 then 0 else 1, funext fun i => ?_⟩
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases eq_zero_or_eq_halfClass (y i) (congr_fun hy i) with h | h
  · simp [torsionVector, h, h0]
  · simp [torsionVector, h, h1, halfClass_ne_zero]

theorem le_of_injective {r n : ℕ} (g : (Fin r → PruferGroup) →+ (Fin n → PruferGroup))
    (hg : Function.Injective g) : r ≤ n := by
  classical
  have hm : ∀ c, ∃ c', torsionVector c' = g (torsionVector c) := fun c =>
    exists_torsionVector _ (by rw [← map_nsmul, two_nsmul_torsionVector, map_zero])
  choose h hh using hm
  have hinj : Function.Injective h := fun c c' e =>
    torsionVector_injective (hg (by rw [← hh, ← hh, e]))
  have := Fintype.card_le_of_injective h hinj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

theorem corank_eq {M : Type} [AddCommGroup M] {n : ℕ} (f : (Fin n → PruferGroup) →+ M)
    (hf : Function.Injective f)
    (hr : ∀ r (g : (Fin r → PruferGroup) →+ M), Function.Injective g → ∀ e, g e ∈ f.range) :
    corank M = n := by
  refine IsGreatest.csSup_eq ⟨⟨f, hf⟩, ?_⟩
  rintro r ⟨g, hg⟩
  let e := AddMonoidHom.ofInjective hf
  refine le_of_injective (e.symm.toAddMonoidHom.comp (g.codRestrict f.range (hr r g hg))) ?_
  exact e.symm.injective.comp fun x y hxy => hg (congrArg Subtype.val hxy)

end B0198.Criteria
