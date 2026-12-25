module

public import B0128.Statements.Main
public import B0082.Tensor.Certificate
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network B0082.Tensor

namespace Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

def powEquiv (p : Prop) [Decidable p] (a r : ℕ) :
    Fin (if p then a ^ r else 1) ≃ (Fin r → Fin (if p then a else 1)) :=
  if h : p then
    (finCongr (ite_eq_left h)).trans (finFunctionFinEquiv.symm.trans
      (Equiv.piCongrRight fun _ => finCongr (ite_eq_left h).symm))
  else
    (finCongr (ite_eq_right h)).trans ((Equiv.ofUnique (Fin 1) (Fin r → Fin 1)).trans
      (Equiv.piCongrRight fun _ => finCongr (ite_eq_right h).symm))

theorem powEquiv_val {p : Prop} [Decidable p] {a r : ℕ} (h : p)
    (u : Fin (if p then a ^ r else 1)) (c : Fin r) :
    Fin.val (powEquiv p a r u c) =
      Fin.val (finFunctionFinEquiv.symm (⟨Fin.val u, Tensor.val_lt_of h u⟩ : Fin (a ^ r)) c) := by
  simp only [powEquiv, dite_eq_left h]
  rfl

theorem powEquiv_val_eq_iff {p p' : Prop} [Decidable p] [Decidable p'] {a r : ℕ} (h : p)
    (h' : p') (u : Fin (if p then a ^ r else 1)) (w : Fin (if p' then a ^ r else 1)) :
    (∀ c, Fin.val (powEquiv p a r u c) = Fin.val (powEquiv p' a r w c)) ↔
      Fin.val u = Fin.val w := by
  simp only [powEquiv_val h, powEquiv_val h']
  constructor
  · intro hc
    have h2 := finFunctionFinEquiv.symm.injective (funext fun c => Fin.ext (hc c))
    exact congrArg Fin.val h2
  · intro hv c
    have h2 : (⟨Fin.val u, val_lt_of h u⟩ : Fin (a ^ r)) = ⟨Fin.val w, val_lt_of h' w⟩ :=
      Fin.ext hv
    rw [h2]

theorem isRestriction_of_map {S T : Tensor F ι} (f : ∀ i, S.index i → T.index i)
    (h : ∀ b, S.entry b = T.entry fun i => f i (b i)) : S.IsRestriction T :=
  ⟨fun i b a => if a = f i b then 1 else 0, fun b => by
    rw [sum_prod_indicator (fun i => f i (b i)) T.entry, h]⟩

theorem pairUnit_isRestriction_pairUnit {a b : ℕ} (hab : a ≤ b) (x y : ι) :
    (pairUnit F a x y).IsRestriction (pairUnit F b x y) :=
  isRestriction_of_map (S := pairUnit F a x y) (T := pairUnit F b x y)
    (fun i u => (⟨Fin.val u, lt_of_lt_of_le u.isLt (by split_ifs <;> omega)⟩ :
      Fin (if i = x ∨ i = y then b else 1))) fun _ => rfl

end Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IsSpectralPoint.pairUnit_pow {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) (a r : ℕ)
    (x y : ι) : φ (Tensor.pairUnit F (a ^ r) x y) = φ (Tensor.pairUnit F a x y) ^ r := by
  have h1 : φ (Tensor.familyProduct fun _ : Fin r => Tensor.pairUnit F a x y) =
      φ (Tensor.pairUnit F a x y) ^ r := by
    rw [hφ.familyProduct]
    simp
  rw [← h1]
  refine hφ.eq_of_equiv (fun i => Tensor.powEquiv (i = x ∨ i = y) a r) fun b => ?_
  show (if Fin.val (b x) = Fin.val (b y) then (1 : F) else 0) =
    ∏ c : Fin r, if Fin.val (Tensor.powEquiv (x = x ∨ x = y) a r (b x) c) =
      Fin.val (Tensor.powEquiv (y = x ∨ y = y) a r (b y) c) then 1 else 0
  have key := Tensor.powEquiv_val_eq_iff (a := a) (r := r) (Or.inl rfl : x = x ∨ x = y)
    (Or.inr rfl : y = x ∨ y = y) (b x) (b y)
  by_cases hv : Fin.val (b x) = Fin.val (b y)
  · rw [ite_eq_left hv]
    exact (Finset.prod_eq_one fun c _ => ite_eq_left (key.2 hv c)).symm
  · rw [ite_eq_right hv]
    obtain ⟨c, hc⟩ : ∃ c, ¬ Fin.val (Tensor.powEquiv (x = x ∨ x = y) a r (b x) c) =
        Fin.val (Tensor.powEquiv (y = x ∨ y = y) a r (b y) c) := by
      by_contra hne
      push Not at hne
      exact hv (key.1 hne)
    exact (Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)).symm

theorem IsSpectralPoint.pairUnit_mono {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) {a b : ℕ}
    (hab : a ≤ b) (x y : ι) : φ (Tensor.pairUnit F a x y) ≤ φ (Tensor.pairUnit F b x y) :=
  hφ.monotone _ _ (Tensor.pairUnit_isRestriction_pairUnit hab x y)

theorem IsSpectralPoint.logb_pairUnit {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) {a : ℕ}
    (ha : 1 ≤ a) (x y : ι) :
    Real.logb 2 (φ (Tensor.pairUnit F a x y)) =
      Real.logb 2 a * Real.logb 2 (φ (Tensor.pairUnit F 2 x y)) := by
  set u := Real.logb 2 (φ (Tensor.pairUnit F 2 x y)) with hudef
  set w := Real.logb 2 (φ (Tensor.pairUnit F a x y)) with hwdef
  set τ := Real.logb 2 (a : ℝ) with hτdef
  have h2 : 1 ≤ φ (Tensor.pairUnit F 2 x y) := hφ.one_le_pairUnit (by norm_num) x y
  have hu : 0 ≤ u := Real.logb_nonneg one_lt_two h2
  have h2p : 0 < φ (Tensor.pairUnit F 2 x y) := by linarith
  have hap : 0 < φ (Tensor.pairUnit F a x y) := by linarith [hφ.one_le_pairUnit ha x y]
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have key : ∀ M : ℕ, 1 ≤ M → |w - τ * u| ≤ u / M := by
    intro M hM
    set e := Nat.log 2 (a ^ M) with hedef
    have haM : a ^ M ≠ 0 := pow_ne_zero _ (by omega)
    have n1 : 2 ^ e ≤ a ^ M := Nat.pow_log_le_self 2 haM
    have n2 : a ^ M < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have m1 := IsSpectralPoint.pairUnit_mono hφ (F := F) n1 x y
    have m2 := IsSpectralPoint.pairUnit_mono hφ (F := F) n2.le x y
    rw [IsSpectralPoint.pairUnit_pow hφ, IsSpectralPoint.pairUnit_pow hφ] at m1 m2
    have l1 : (e : ℝ) * u ≤ M * w := by
      have h := Real.logb_le_logb_of_le one_lt_two (pow_pos h2p e) m1
      rwa [Real.logb_pow, Real.logb_pow] at h
    have l2 : (M : ℝ) * w ≤ ((e + 1 : ℕ) : ℝ) * u := by
      have h := Real.logb_le_logb_of_le one_lt_two (pow_pos hap M) m2
      rwa [Real.logb_pow, Real.logb_pow] at h
    have t1 : (e : ℝ) ≤ M * τ := by
      have h : ((2 ^ e : ℕ) : ℝ) ≤ ((a ^ M : ℕ) : ℝ) := by exact_mod_cast n1
      have h' := Real.logb_le_logb_of_le one_lt_two (by positivity) h
      push_cast at h'
      rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h'
    have t2 : (M : ℝ) * τ < e + 1 := by
      have h : ((a ^ M : ℕ) : ℝ) < ((2 ^ (e + 1) : ℕ) : ℝ) := by exact_mod_cast n2
      have h' := Real.logb_lt_logb one_lt_two (by positivity) h
      push_cast at h'
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h'
      push_cast at h'
      exact h'
    push_cast at l2
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have A : (M : ℝ) * (w - τ * u) ≤ u := by nlinarith
    have B : -u ≤ (M : ℝ) * (w - τ * u) := by nlinarith
    rw [abs_le]
    constructor
    · rw [show -(u / M) = -u / M by ring, div_le_iff₀ hMpos]
      linarith
    · rw [le_div_iff₀ hMpos]
      linarith
  by_contra hne
  have hδ : 0 < |w - τ * u| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨M, hM⟩ := exists_nat_gt (u / |w - τ * u|)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (div_nonneg hu hδ.le) hM
  have hM1 : 1 ≤ M := by
    have : 0 < M := by exact_mod_cast hM0
    omega
  have h1 := key M hM1
  rw [div_lt_iff₀ hδ] at hM
  rw [le_div_iff₀ hM0] at h1
  linarith

end B0128
