module

public import B0067.Realisation.Count
public import B0047.Five.Boundary
public import B0067.Statements.Main
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0067

open B0047

theorem exponent_empty : exponent ∅ = 323 := by
  decide +kernel

theorem card_filter_registerCode : (Finset.univ.filter RegisterCode).card = 3 ^ 323 := by
  rw [← exponent_empty, ← card_registerCode ∅]
  exact card_filter_iff fun x => by simp

theorem natCard_code : Nat.card code = 3 ^ 323 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (p := (· ∈ code)) (q := RegisterCode)
      fun _ => Iff.rfl), Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter_registerCode]

theorem finrank_code : Module.finrank (ZMod 3) code = 323 := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := code)
  rw [natCard_code, Nat.card_zmod] at h
  exact (Nat.pow_right_injective (by norm_num) h).symm

instance decRegisterCodeFin : @DecidablePred (Register → Fin 3) RegisterCode := decRegisterCode

noncomputable def amplitude : ℝ := (Real.sqrt (Nat.card code))⁻¹

theorem amplitude_sq : amplitude ^ 2 * (Finset.univ.filter RegisterCode).card = 1 := by
  have h : (Nat.card code : ℝ) = (Finset.univ.filter RegisterCode).card := by
    rw [natCard_code, card_filter_registerCode]
  have hpos : (0 : ℝ) < (Finset.univ.filter RegisterCode).card := by
    rw [card_filter_registerCode]
    positivity
  rw [amplitude, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), h]
  exact inv_mul_cancel₀ hpos.ne'

theorem uniformSuperposition_code :
    uniformSuperposition code = codeState (q := 3) RegisterCode amplitude := by
  funext x
  unfold uniformSuperposition codeState amplitude
  by_cases hx : RegisterCode x
  · rw [Set.indicator_of_mem (show x ∈ (code : Set (Register → ZMod 3)) from hx),
      ite_eq_left_of_eq_true _ _ (eq_true hx), Complex.ofReal_inv]
  · rw [Set.indicator_of_notMem (show x ∉ (code : Set (Register → ZMod 3)) from hx),
      ite_eq_right_of_eq_false _ _ (eq_false hx)]

theorem entropy_code (S : Finset Party5) :
    entropy (q := 3) (Finset.univ.filter fun c => place c ∈ S) (uniformSuperposition code) /
      Real.log 3 = (exponent ∅ : ℝ) - exponent Sᶜ - exponent S := by
  have hN : (Finset.univ.filter RegisterCode).card = 3 ^ exponent ∅ := by
    rw [exponent_empty]
    exact card_filter_registerCode
  have hcard : ∀ (T : Finset Party5) (Q : Register → Prop) [DecidablePred Q],
      (∀ c, Q c ↔ place c ∈ T) →
      (Finset.univ.filter fun x : Register → ZMod 3 => RegisterCode x ∧ ∀ i, Q i → x i = 0).card =
        3 ^ exponent T := by
    intro T Q _ hQ
    rw [← card_registerCode T]
    exact card_filter_iff fun x => ⟨fun h => ⟨h.1, fun c hc => h.2 c ((hQ c).2 hc)⟩,
      fun h => ⟨h.1, fun c hc => h.2 c ((hQ c).1 hc)⟩⟩
  have h := entropy_div_log (q := 3) (P := RegisterCode) registerCode_zero
    registerCode_sub amplitude amplitude_sq (Finset.univ.filter fun c => place c ∈ S)
    (by norm_num) hN
    (hcard Sᶜ (fun i => i ∉ Finset.univ.filter fun c => place c ∈ S) fun c => by simp)
    (hcard S (fun i => i ∈ Finset.univ.filter fun c => place c ∈ S) fun c => by simp)
  simp only [Nat.cast_ofNat] at h
  rw [uniformSuperposition_code]
  exact h

theorem exponent_identity : ∀ S : Finset Party5,
    (exponent ∅ : ℤ) - exponent Sᶜ - exponent S = b5 S := by
  decide +kernel

theorem entropy_code_eq (S : Finset Party5) :
    entropy (q := 3) (Finset.univ.filter fun c => place c ∈ S) (uniformSuperposition code) /
      Real.log 3 = 10 * boundary5 S := by
  have h : (exponent ∅ : ℝ) - exponent Sᶜ - exponent S = b5 S := by
    exact_mod_cast exponent_identity S
  rw [entropy_code, h, boundary5_eq]
  ring

end B0067
