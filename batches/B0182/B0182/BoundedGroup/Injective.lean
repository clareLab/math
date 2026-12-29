module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Lattice

@[expose] public section

namespace B0182

theorem dvd_val_of_not_isUnit {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 2)} (hx : ¬ IsUnit x) :
    p ∣ x.val := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  by_contra h
  apply hx
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm

theorem eq_mul_of_dvd_val {n p : ℕ} [NeZero n] {x : ZMod n} (h : p ∣ x.val) :
    x = ((x.val / p : ℕ) : ZMod n) * p := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, Nat.div_mul_cancel h]

theorem baer_finsupp_zmod_prime_sq {p : ℕ} (hp : p.Prime) (ι : Type*) :
    Module.Baer (ZMod (p ^ 2)) (ι →₀ ZMod (p ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  intro I g
  by_cases h1 : (1 : ZMod (p ^ 2)) ∈ I
  · refine ⟨LinearMap.toSpanSingleton _ _ (g ⟨1, h1⟩), fun x hx => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, ← map_smul]
    congr 1
    apply Subtype.ext
    simp
  have hnu : ∀ x ∈ I, p ∣ x.val := fun x hx => dvd_val_of_not_isUnit hp fun hu =>
    h1 (by rw [Ideal.eq_top_of_isUnit_mem I hx hu]; exact Submodule.mem_top)
  by_cases hpI : (p : ZMod (p ^ 2)) ∈ I
  · set v := g ⟨p, hpI⟩ with hvdef
    have hv : ∀ i, p ∣ (v i).val := by
      have h0 : (p : ZMod (p ^ 2)) • v = 0 := by
        have e : (p : ZMod (p ^ 2)) • (⟨p, hpI⟩ : I) = 0 := by
          apply Subtype.ext
          simp only [SetLike.val_smul, smul_eq_mul, ZeroMemClass.coe_zero]
          rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
        rw [hvdef, ← map_smul, e, map_zero]
      intro i
      have h := congrArg (fun w => w i) h0
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h
      rw [← ZMod.natCast_zmod_val (v i), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos (dvd_trans (dvd_of_eq (pow_two p).symm) h)
    set q := Finsupp.mapRange (fun z : ZMod (p ^ 2) => ((z.val / p : ℕ) : ZMod (p ^ 2)))
      (by simp) v with hqdef
    have hq : (p : ZMod (p ^ 2)) • q = v := by
      ext i
      simp only [Finsupp.smul_apply, smul_eq_mul, hqdef, Finsupp.mapRange_apply]
      rw [mul_comm]
      exact (eq_mul_of_dvd_val (hv i)).symm
    refine ⟨LinearMap.toSpanSingleton _ _ q, fun x hx => ?_⟩
    rw [LinearMap.toSpanSingleton_apply]
    have hx' := eq_mul_of_dvd_val (hnu x hx)
    have e : (⟨x, hx⟩ : I) = ((x.val / p : ℕ) : ZMod (p ^ 2)) • (⟨p, hpI⟩ : I) := by
      apply Subtype.ext
      simp only [SetLike.val_smul, smul_eq_mul]
      exact hx'
    rw [e, map_smul, ← hvdef, ← hq, smul_smul, ← hx']
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      obtain ⟨c, hc⟩ := hnu x hx
      have hcp : c < p := by
        have := ZMod.val_lt x
        rw [hc, pow_two] at this
        exact Nat.lt_of_mul_lt_mul_left this
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [← ZMod.natCast_zmod_val x, hc, h0, mul_zero, Nat.cast_zero]
      · exfalso
        apply hpI
        have hcu : IsUnit (c : ZMod (p ^ 2)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact Nat.Coprime.pow_right 2 (Nat.Coprime.symm
            ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hpos hcp)))
        have hxe : x = (c : ZMod (p ^ 2)) * p := by
          rw [← ZMod.natCast_zmod_val x, hc, Nat.cast_mul, mul_comm]
        have e : ((hcu.unit⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * x = p := by
          rw [hxe, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
        rw [← e]
        exact I.mul_mem_left _ hx
    rw [LinearMap.zero_apply, show (⟨x, hx⟩ : I) = 0 from Subtype.ext hx0, map_zero]

end B0182
