module

public import SelbergDefinitions.Reflection.CharsP
public import SelbergOrthogonality.Reflection.Setup
public import SelbergDefinitions.Statement.Basic

@[expose] public section

noncomputable section

open Complex DirichletCharacter
open scoped ComplexConjugate

namespace Selberg.Reflection

lemma val_inv (i : PrimChar) (n : ℕ) : i.χ⁻¹ n = conj (i.χ n) := by
  have : NeZero i.q := ⟨i.pos.ne'⟩
  rw [← MulChar.star_apply', RCLike.star_def]

instance neZeroQQ (i j : PrimChar) : NeZero (i.q * j.q) := ⟨Nat.mul_ne_zero i.pos.ne' j.pos.ne'⟩

def psiC (i j : PrimChar) : DirichletCharacter ℂ (i.q * j.q) :=
  changeLevel (dvd_mul_right i.q j.q) i.χ * changeLevel (dvd_mul_left j.q i.q) j.χ⁻¹

lemma char_zero_of_not_coprime {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (h : ¬ n.Coprime q) :
    χ n = 0 :=
  MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])

lemma psiC_apply (i j : PrimChar) (n : ℕ) : psiC i j n = i.χ n * conj (j.χ n) := by
  have : NeZero i.q := ⟨i.pos.ne'⟩
  have : NeZero j.q := ⟨j.pos.ne'⟩
  rw [psiC, MulChar.mul_apply]
  by_cases h : n.Coprime (i.q * j.q)
  · have e1 := changeLevel_eq_cast_of_dvd' i.χ (dvd_mul_right i.q j.q)
      (Nat.isCoprime_iff_coprime.2 h)
    have e2 := changeLevel_eq_cast_of_dvd' j.χ⁻¹ (dvd_mul_left j.q i.q)
      (Nat.isCoprime_iff_coprime.2 h)
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2, val_inv]
  · rw [char_zero_of_not_coprime _ h, zero_mul]
    rw [Nat.coprime_mul_iff_right, not_and_or] at h
    rcases h with h | h
    · rw [char_zero_of_not_coprime _ h, zero_mul]
    · rw [char_zero_of_not_coprime _ h, _root_.map_zero, mul_zero]

lemma psiC_ne_one {i j : PrimChar} (h : i ≠ j) : psiC i j ≠ 1 := by
  intro h1
  apply h
  rw [psiC] at h1
  have e : changeLevel (dvd_mul_right i.q j.q) i.χ = changeLevel (dvd_mul_left j.q i.q) j.χ := by
    have := eq_inv_of_mul_eq_one_left h1
    rwa [map_inv, inv_inv] at this
  have hc : i.q = j.q := by
    have h2 := congrArg conductor e
    rwa [conductor_changeLevel, conductor_changeLevel, (isPrimitive_def _).1 i.prim,
      (isPrimitive_def _).1 j.prim] at h2
  obtain ⟨q, hq, χ, hχ⟩ := i
  obtain ⟨q', hq', ν, hν⟩ := j
  simp only at hc
  subst hc
  have : NeZero (q * q) := ⟨Nat.mul_ne_zero hq.ne' hq.ne'⟩
  have := changeLevel_injective (dvd_mul_right q q) e
  subst this
  rfl

lemma psiC_norm (i j : PrimChar) (n : ℕ) : ‖psiC i j n‖ ≤ 1 :=
  (psiC i j).norm_le_one _

end Selberg.Reflection
