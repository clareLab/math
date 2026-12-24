module

public import B0048.Statements.Main
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace B0048

open Matrix B0031.Statements B0048.Statements
open scoped ComplexOrder

variable {n : ℕ} {α : Type*}

noncomputable section

def chi (b c : Fin 2) : ℂ := if b = 1 ∧ c = 1 then -1 else 1

def flipBit (b u : Fin 2) : Fin 2 := u + b

def flipPair (b : Fin 2) (p : Pair) : Pair := (p.1 + b, p.2 + b)

def flipWord (b : Fin 2) (w : Word) : Word := (w.1 + b, w.2.1 + b, w.2.2.1 + b, w.2.2.2 + b)

def parityPair (p : Pair) : Fin 2 := p.1 + p.2

def parityWord (w : Word) : Fin 2 := w.1 + w.2.1 + w.2.2.1 + w.2.2.2

def flipEach (f : Fin 2 → α → α) (s : Fin n → Fin 2) (x : Fin n → α) : Fin n → α :=
  fun i => f (s i) (x i)

def phase (p : α → Fin 2) (t : Fin n → Fin 2) (x : Fin n → α) : ℂ := ∏ i, chi (t i) (p (x i))

def pauliConj (f : Fin 2 → α → α) (p : α → Fin 2) (s t : Fin n → Fin 2)
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) : Matrix (Fin n → α) (Fin n → α) ℂ :=
  fun x y => phase p t x * M (flipEach f s x) (flipEach f s y) * phase p t y

def twirl (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    Matrix (Fin n → Word) (Fin n → Word) ℂ :=
  ((4 : ℝ) ^ n)⁻¹ •
    ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, pauliConj flipWord parityWord s t σ

def overlap (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) : ℂ :=
  star (statePow n) ⬝ᵥ (σ *ᵥ statePow n)

end

theorem chi_mul_self (b c : Fin 2) : chi b c * chi b c = 1 := by
  unfold chi
  split_ifs <;> norm_num

theorem star_chi (b c : Fin 2) : star (chi b c) = chi b c := by
  unfold chi
  split_ifs <;> simp

theorem chi_add (b c c' : Fin 2) : chi b (c + c') = chi b c * chi b c' := by
  fin_cases b <;> fin_cases c <;> fin_cases c' <;> simp [chi]

theorem sum_chi_mul_chi (c c' : Fin 2) :
    ∑ b : Fin 2, chi b c * chi b c' = 2 * if c = c' then 1 else 0 := by
  rw [Fin.sum_univ_two]
  fin_cases c <;> fin_cases c' <;> norm_num [chi]

theorem state_flipWord (b : Fin 2) (w : Word) : state (flipWord b w) = state w := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  fin_cases b <;> fin_cases w1 <;> fin_cases w2 <;> fin_cases w3 <;> fin_cases w4 <;>
    simp [state, flipWord]

theorem chi_parityWord_mul_state (b : Fin 2) (w : Word) :
    chi b (parityWord w) * state w = state w := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  fin_cases b <;> fin_cases w1 <;> fin_cases w2 <;> fin_cases w3 <;> fin_cases w4 <;>
    simp [chi, parityWord, state]

private theorem fin2_add_add (x b : Fin 2) : x + b + b = x := by
  revert x b
  decide

theorem flipBit_involutive (b : Fin 2) : Function.Involutive (flipBit b) := fun u =>
  fin2_add_add u b

theorem flipPair_involutive (b : Fin 2) : Function.Involutive (flipPair b) := fun p =>
  Prod.ext (fin2_add_add p.1 b) (fin2_add_add p.2 b)

theorem flipWord_involutive (b : Fin 2) : Function.Involutive (flipWord b) := fun w =>
  Prod.ext (fin2_add_add w.1 b) (Prod.ext (fin2_add_add w.2.1 b)
    (Prod.ext (fin2_add_add w.2.2.1 b) (fin2_add_add w.2.2.2 b)))

theorem flipEach_involutive {f : Fin 2 → α → α} (hf : ∀ b, Function.Involutive (f b))
    (s : Fin n → Fin 2) : Function.Involutive (flipEach f s) := fun x =>
  funext fun i => hf (s i) (x i)

theorem phase_mul_self (p : α → Fin 2) (t : Fin n → Fin 2) (x : Fin n → α) :
    phase p t x * phase p t x = 1 := by
  rw [phase, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => chi_mul_self (t i) (p (x i))

theorem star_phase (p : α → Fin 2) (t : Fin n → Fin 2) (x : Fin n → α) :
    star (phase p t x) = phase p t x := by
  unfold phase
  exact Finset.prod_induction _ (fun z : ℂ => star z = z)
    (fun a b ha hb => by rw [star_mul, ha, hb, mul_comm]) (by simp)
    fun i _ => star_chi (t i) (p (x i))

theorem pauliConj_posSemidef [Fintype α] [DecidableEq α] (f : Fin 2 → α → α) (p : α → Fin 2)
    (s t : Fin n → Fin 2) {M : Matrix (Fin n → α) (Fin n → α) ℂ} (hM : M.PosSemidef) :
    (pauliConj f p s t M).PosSemidef := by
  have h : pauliConj f p s t M =
      diagonal (phase p t) * M.submatrix (flipEach f s) (flipEach f s) *
        (diagonal (phase p t))ᴴ := by
    refine Matrix.ext fun x y => ?_
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.submatrix_apply, Pi.star_apply, star_phase]
    rfl
  rw [h]
  exact (hM.submatrix (flipEach f s)).mul_mul_conjTranspose_same _

theorem pauliConj_sub (f : Fin 2 → α → α) (p : α → Fin 2) (s t : Fin n → Fin 2)
    (M N : Matrix (Fin n → α) (Fin n → α) ℂ) :
    pauliConj f p s t (M - N) = pauliConj f p s t M - pauliConj f p s t N := by
  refine Matrix.ext fun x y => ?_
  simp only [pauliConj, Matrix.sub_apply]
  ring

theorem pauliConj_smul (f : Fin 2 → α → α) (p : α → Fin 2) (s t : Fin n → Fin 2) (c : ℝ)
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    pauliConj f p s t (c • M) = c • pauliConj f p s t M := by
  refine Matrix.ext fun x y => ?_
  simp only [pauliConj, Matrix.smul_apply, Complex.real_smul]
  ring

theorem trace_pauliConj (s t : Fin n → Fin 2) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    (pauliConj flipWord parityWord s t σ).trace = σ.trace := by
  have h : ∀ x, pauliConj flipWord parityWord s t σ x x =
      σ (flipEach flipWord s x) (flipEach flipWord s x) := fun x => by
    show phase parityWord t x * σ (flipEach flipWord s x) (flipEach flipWord s x) *
      phase parityWord t x = _
    rw [mul_comm (phase parityWord t x), mul_assoc, phase_mul_self, mul_one]
  show ∑ x, pauliConj flipWord parityWord s t σ x x = ∑ x, σ x x
  simp only [h]
  exact (flipEach_involutive flipWord_involutive s).bijective.sum_comp fun x => σ x x

theorem statePow_flipEach (s : Fin n → Fin 2) (x : Fin n → Word) :
    statePow n (flipEach flipWord s x) = statePow n x := by
  simp only [statePow, flipEach, state_flipWord]

theorem phase_mul_statePow (t : Fin n → Fin 2) (x : Fin n → Word) :
    phase parityWord t x * statePow n x = statePow n x := by
  rw [phase, statePow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => chi_parityWord_mul_state (t i) (x i)

theorem overlap_eq_sum (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    overlap σ = ∑ x, ∑ y, star (statePow n x) * σ x y * statePow n y := by
  show ∑ x, star (statePow n x) * ∑ y, σ x y * statePow n y = _
  simp only [Finset.mul_sum, mul_assoc]

theorem overlap_pauliConj (s t : Fin n → Fin 2) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    overlap (pauliConj flipWord parityWord s t σ) = overlap σ := by
  have h : ∀ x y, star (statePow n x) * pauliConj flipWord parityWord s t σ x y * statePow n y =
      star (statePow n (flipEach flipWord s x)) *
        σ (flipEach flipWord s x) (flipEach flipWord s y) * statePow n (flipEach flipWord s y) := by
    intro x y
    have e : star (statePow n x) * pauliConj flipWord parityWord s t σ x y * statePow n y =
        star (phase parityWord t x * statePow n x) *
          σ (flipEach flipWord s x) (flipEach flipWord s y) *
            (phase parityWord t y * statePow n y) := by
      rw [star_mul, star_phase]
      show star (statePow n x) * (phase parityWord t x *
          σ (flipEach flipWord s x) (flipEach flipWord s y) * phase parityWord t y) *
            statePow n y = _
      ring
    rw [e, phase_mul_statePow, phase_mul_statePow, statePow_flipEach, statePow_flipEach]
  have hb := (flipEach_involutive flipWord_involutive s).bijective
  rw [overlap_eq_sum, overlap_eq_sum]
  simp only [h]
  calc ∑ x, ∑ y, star (statePow n (flipEach flipWord s x)) *
        σ (flipEach flipWord s x) (flipEach flipWord s y) * statePow n (flipEach flipWord s y)
      = ∑ x, ∑ y, star (statePow n (flipEach flipWord s x)) * σ (flipEach flipWord s x) y *
          statePow n y :=
        Finset.sum_congr rfl fun x _ => hb.sum_comp fun y =>
          star (statePow n (flipEach flipWord s x)) * σ (flipEach flipWord s x) y * statePow n y
    _ = ∑ x, ∑ y, star (statePow n x) * σ x y * statePow n y :=
        hb.sum_comp fun x => ∑ y, star (statePow n x) * σ x y * statePow n y

theorem marginal_pauliConj {e : Pair → Pair → Word}
    (he : ∀ b p q, flipWord b (e p q) = e (flipPair b p) (flipPair b q))
    (hp : ∀ p q, parityWord (e p q) = parityPair p + parityPair q) (s t : Fin n → Fin 2)
    (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal e (pauliConj flipWord parityWord s t σ) =
      pauliConj flipPair parityPair s t (marginal e σ) := by
  refine Matrix.ext fun a a' => ?_
  have hf : ∀ x c : Fin n → Pair, flipEach flipWord s (fun i => e (x i) (c i)) =
      fun i => e (flipEach flipPair s x i) (flipEach flipPair s c i) := fun x c =>
    funext fun i => he (s i) (x i) (c i)
  have hs : ∀ x c : Fin n → Pair, phase parityWord t (fun i => e (x i) (c i)) =
      phase parityPair t x * phase parityPair t c := fun x c => by
    simp only [phase, hp, chi_add, Finset.prod_mul_distrib]
  calc ∑ c : Fin n → Pair, pauliConj flipWord parityWord s t σ (fun i => e (a i) (c i))
        (fun i => e (a' i) (c i))
      = ∑ c : Fin n → Pair, phase parityPair t a *
          σ (fun i => e (flipEach flipPair s a i) (flipEach flipPair s c i))
            (fun i => e (flipEach flipPair s a' i) (flipEach flipPair s c i)) *
          phase parityPair t a' * (phase parityPair t c * phase parityPair t c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        show phase parityWord t (fun i => e (a i) (c i)) *
            σ (flipEach flipWord s (fun i => e (a i) (c i)))
              (flipEach flipWord s (fun i => e (a' i) (c i))) *
            phase parityWord t (fun i => e (a' i) (c i)) = _
        rw [hf, hf, hs, hs]
        ring
    _ = ∑ c : Fin n → Pair, phase parityPair t a *
          σ (fun i => e (flipEach flipPair s a i) (flipEach flipPair s c i))
            (fun i => e (flipEach flipPair s a' i) (flipEach flipPair s c i)) *
          phase parityPair t a' := by
        simp only [phase_mul_self, mul_one]
    _ = ∑ c : Fin n → Pair, phase parityPair t a *
          σ (fun i => e (flipEach flipPair s a i) (c i))
            (fun i => e (flipEach flipPair s a' i) (c i)) * phase parityPair t a' :=
        (flipEach_involutive flipPair_involutive s).bijective.sum_comp fun c =>
          phase parityPair t a * σ (fun i => e (flipEach flipPair s a i) (c i))
            (fun i => e (flipEach flipPair s a' i) (c i)) * phase parityPair t a'
    _ = pauliConj flipPair parityPair s t (marginal e σ) a a' := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        rfl

theorem marginal_cutAB_pauliConj (s t : Fin n → Fin 2)
    (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal cutAB (pauliConj flipWord parityWord s t σ) =
      pauliConj flipPair parityPair s t (marginal cutAB σ) :=
  marginal_pauliConj (e := cutAB) (fun _ _ _ => rfl) (fun p q => add_assoc (p.1 + p.2) q.1 q.2)
    s t σ

theorem marginal_cutAC_pauliConj (s t : Fin n → Fin 2)
    (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal cutAC (pauliConj flipWord parityWord s t σ) =
      pauliConj flipPair parityPair s t (marginal cutAC σ) :=
  marginal_pauliConj (e := cutAC) (fun _ _ _ => rfl)
    (fun p q => show p.1 + q.1 + p.2 + q.2 = p.1 + p.2 + (q.1 + q.2) by abel) s t σ

theorem phase_parityPair (t : Fin n → Fin 2) (a : Fin n → Pair) :
    phase parityPair t a = phase id t (fun i => (a i).1) * phase id t (fun i => (a i).2) := by
  simp only [phase, parityPair, chi_add, Finset.prod_mul_distrib, id]

theorem pauliConj_tensorOne (s t : Fin n → Fin 2) (τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    pauliConj flipPair parityPair s t (tensorOne τ) = tensorOne (pauliConj flipBit id s t τ) := by
  refine Matrix.ext fun a a' => ?_
  have hu : ∀ x : Fin n → Pair,
      (fun i => (flipEach flipPair s x i).1) = flipEach flipBit s fun i => (x i).1 := fun _ => rfl
  simp only [pauliConj, tensorOne]
  rw [hu, hu]
  by_cases h : ∀ i, (a i).2 = (a' i).2
  · have h' : ∀ i, (flipEach flipPair s a i).2 = (flipEach flipPair s a' i).2 := fun i =>
      show (a i).2 + s i = (a' i).2 + s i by rw [h i]
    have hv : (fun i => (a' i).2) = fun i => (a i).2 := funext fun i => (h i).symm
    rw [ite_eq_left h', ite_eq_left h, phase_parityPair, phase_parityPair, hv]
    calc _ = phase id t (fun i => (a i).1) *
          τ (flipEach flipBit s fun i => (a i).1) (flipEach flipBit s fun i => (a' i).1) *
            phase id t (fun i => (a' i).1) *
              (phase id t (fun i => (a i).2) * phase id t (fun i => (a i).2)) := by ring
      _ = _ := by rw [phase_mul_self, mul_one]
  · rw [ite_eq_right (show ¬∀ i, (flipEach flipPair s a i).2 = (flipEach flipPair s a' i).2 from
      fun h' => h fun i => add_right_cancel (h' i)), ite_eq_right h, mul_zero, zero_mul]

theorem sum_phase_mul (u u' : Fin n → Fin 2) :
    ∑ t : Fin n → Fin 2, phase id t u * phase id t u' = if u = u' then (2 : ℂ) ^ n else 0 := by
  simp only [phase, id, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => chi b (u i) * chi b (u' i))]
  simp only [sum_chi_mul_chi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.prod_boole]
  by_cases h : u = u'
  · rw [ite_eq_left (congrFun h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (fun h' : ∀ i, u i = u' i => h (funext h')), ite_eq_right h, mul_zero]

theorem sum_diag_flipEach (τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (u : Fin n → Fin 2) :
    ∑ s : Fin n → Fin 2, τ (flipEach flipBit s u) (flipEach flipBit s u) = τ.trace := by
  have h : ∀ s : Fin n → Fin 2, flipEach flipBit s u = flipEach flipBit u s := fun s =>
    funext fun i => add_comm (u i) (s i)
  simp only [h]
  exact (flipEach_involutive flipBit_involutive u).bijective.sum_comp fun v => τ v v

theorem sum_pauliConj (τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hτ : τ.trace = (τ.trace.re : ℂ)) :
    ∑ s : Fin n → Fin 2, ∑ t : Fin n → Fin 2, pauliConj flipBit id s t τ =
      ((2 : ℝ) ^ n * τ.trace.re) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  refine Matrix.ext fun u u' => ?_
  have h1 : ∀ s t : Fin n → Fin 2, pauliConj flipBit id s t τ u u' =
      τ (flipEach flipBit s u) (flipEach flipBit s u') * (phase id t u * phase id t u') :=
    fun s t => by
      show phase id t u * τ (flipEach flipBit s u) (flipEach flipBit s u') * phase id t u' = _
      ring
  simp only [Matrix.sum_apply, h1, ← Finset.mul_sum, sum_phase_mul, Matrix.smul_apply,
    Matrix.one_apply, Complex.real_smul]
  by_cases h : u = u'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ← Finset.sum_mul, sum_diag_flipEach, mul_one,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, ← hτ, mul_comm]
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

theorem tensorOne_one : tensorOne (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 1 := by
  refine Matrix.ext fun a a' => ?_
  simp only [tensorOne, Matrix.one_apply]
  by_cases h : a = a'
  · rw [ite_eq_left h, ite_eq_left (show ∀ i, (a i).2 = (a' i).2 from fun i => by rw [h]),
      ite_eq_left (show (fun i => (a i).1) = fun i => (a' i).1 by rw [h])]
  · rw [ite_eq_right h]
    by_cases h2 : ∀ i, (a i).2 = (a' i).2
    · rw [ite_eq_left h2, ite_eq_right (show ¬(fun i => (a i).1) = fun i => (a' i).1 from
        fun h1 => h (funext fun i => Prod.ext (congrFun h1 i) (h2 i)))]
    · rw [ite_eq_right h2]

theorem tensorOne_smul (c : ℝ) (τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    tensorOne (c • τ) = c • tensorOne τ := by
  refine Matrix.ext fun a a' => ?_
  by_cases h : ∀ i, (a i).2 = (a' i).2
  · simp only [tensorOne, Matrix.smul_apply, ite_eq_left h]
  · simp only [tensorOne, Matrix.smul_apply, ite_eq_right h, smul_zero]

theorem tensorOne_sum {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    tensorOne (∑ i ∈ S, f i) = ∑ i ∈ S, tensorOne (f i) := by
  refine Matrix.ext fun a a' => ?_
  by_cases h : ∀ i, (a i).2 = (a' i).2
  · simp only [tensorOne, Matrix.sum_apply, ite_eq_left h]
  · simp only [tensorOne, Matrix.sum_apply, ite_eq_right h, Finset.sum_const_zero]

theorem marginal_smul (e : Pair → Pair → Word) (c : ℝ)
    (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal e (c • σ) = c • marginal e σ := by
  refine Matrix.ext fun a a' => ?_
  simp only [marginal, Matrix.smul_apply, Finset.smul_sum]

theorem marginal_sum (e : Pair → Pair → Word) {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    marginal e (∑ i ∈ S, f i) = ∑ i ∈ S, marginal e (f i) := by
  refine Matrix.ext fun a a' => ?_
  simp only [marginal, Matrix.sum_apply]
  exact Finset.sum_comm

theorem average_const (w : ℂ) :
    ((4 : ℝ) ^ n)⁻¹ • ∑ _s : Fin n → Fin 2, ∑ _t : Fin n → Fin 2, w = w := by
  have hcard : (Finset.univ : Finset (Fin n → Fin 2)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h4 : ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
    rw [mul_assoc, ← mul_pow, Complex.ofReal_inv, Complex.ofReal_pow,
      (show ((4 : ℝ) : ℂ) = 2 * 2 by norm_num)]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  rw [Finset.sum_const, Finset.sum_const, hcard, Complex.real_smul, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_assoc, h4, one_mul]

theorem twirl_posSemidef {σ : Matrix (Fin n → Word) (Fin n → Word) ℂ} (hσ : σ.PosSemidef) :
    (twirl σ).PosSemidef := by
  unfold twirl
  exact (Matrix.posSemidef_sum Finset.univ fun s _ => Matrix.posSemidef_sum Finset.univ fun t _ =>
    pauliConj_posSemidef flipWord parityWord s t hσ).smul
      (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n))

theorem trace_twirl (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    (twirl σ).trace = σ.trace := by
  simp only [twirl, Matrix.trace_smul, Matrix.trace_sum, trace_pauliConj]
  exact average_const σ.trace

theorem overlap_twirl (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    overlap (twirl σ) = overlap σ := by
  have h := fun s t => overlap_pauliConj s t σ
  simp only [overlap] at h ⊢
  simp only [twirl, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum, h]
  exact average_const _

end B0048
