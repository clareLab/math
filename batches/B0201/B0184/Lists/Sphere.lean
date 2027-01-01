module

public import B0184.Lists.Block
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

def sqNorm {s b : ℕ} (r : Fin s → Fin b) : ℕ := ∑ k, ((r k : ℕ)) ^ 2

theorem sqNorm_le {s b : ℕ} (r : Fin s → Fin b) : sqNorm r ≤ s * (b - 1) ^ 2 := by
  unfold sqNorm
  calc ∑ k, ((r k : ℕ)) ^ 2 ≤ ∑ _k : Fin s, (b - 1) ^ 2 :=
        sum_le_sum fun k _ => Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (r k).2) 2
    _ = s * (b - 1) ^ 2 := by simp

theorem exists_layer (s b : ℕ) (hb : 0 < b) : ∃ t : ℕ,
    (b : ℝ) ^ s / ((s : ℝ) * b ^ 2 + 1) ≤
      ((univ.filter fun r : Fin s → Fin b => sqNorm r = t).card : ℝ) := by
  set N := s * (b - 1) ^ 2 with hN
  have hmaps : ∀ r ∈ (univ : Finset (Fin s → Fin b)), sqNorm r ∈ range (N + 1) :=
    fun r _ => mem_range.2 (Nat.lt_succ_of_le (sqNorm_le r))
  have hcard : ((range (N + 1)).card • ((b : ℝ) ^ s / (N + 1)) : ℝ) ≤
      ((univ : Finset (Fin s → Fin b)).card : ℝ) := by
    rw [card_range, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    rw [mul_div_cancel₀]
    positivity
  obtain ⟨t, -, ht⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    ⟨0, mem_range.2 (Nat.succ_pos _)⟩ hcard
  refine ⟨t, le_trans ?_ ht⟩
  have hb1 : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
  have hle : (N : ℝ) + 1 ≤ (s : ℝ) * b ^ 2 + 1 := by
    rw [hN]
    push_cast
    have : ((b - 1 : ℕ) : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hb1 2
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle

theorem parallelogram_zero {s : ℕ} (d r : Fin s → ℤ)
    (h : ∑ k, (d k + r k) ^ 2 + ∑ k, (r k - d k) ^ 2 = 2 * ∑ k, r k ^ 2) : d = 0 := by
  have e : ∑ k, (d k + r k) ^ 2 + ∑ k, (r k - d k) ^ 2 =
      2 * ∑ k, r k ^ 2 + 2 * ∑ k, d k ^ 2 := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hz : ∑ k, d k ^ 2 = 0 := by linarith
  funext k
  have := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (d k)).1 hz k (mem_univ k)
  simpa using this

theorem entropy_uniform_injective {Ω α : Type} [Fintype Ω] {μ : Ω → ℝ} {c : ℝ}
    (hμ : ∀ ω, μ ω = c) (hc : c * Fintype.card Ω = 1) {f : Ω → α}
    (hf : Function.Injective f) : entropy μ f = log (Fintype.card Ω) := by
  have hc0 : 0 < c := by
    rcases lt_trichotomy c 0 with h | h | h
    · have : c * (Fintype.card Ω : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg _)
      linarith
    · rw [h, zero_mul] at hc
      exact absurd hc zero_ne_one
    · exact h
  have hμ0 : ∀ ω, 0 ≤ μ ω := fun ω => by rw [hμ]; exact hc0.le
  rw [entropy_eq hμ0]
  have hlaw : ∀ ω, law μ f (f ω) = c := by
    intro ω
    rw [law_def]
    rw [show (univ.filter fun ω' => f ω' = f ω) = {ω} by
      ext ω'
      simp [hf.eq_iff]]
    rw [sum_singleton, hμ]
  simp only [hlaw, hμ, sum_const, card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card Ω : ℝ) = 1 / c := by field_simp; linarith
  rw [hcard, one_div, Real.log_inv]
  field_simp

section Lists

variable {m s b : ℕ}

def sphereEmbedding (h : m ≤ b ^ s) (i : Fin m) : Fin s → Fin b :=
  (Fintype.equivFin (Fin s → Fin b)).symm (Fin.castLE (by simpa using h) i)

theorem sphereEmbedding_injective (h : m ≤ b ^ s) : Function.Injective (sphereEmbedding h) := by
  intro i j hij
  unfold sphereEmbedding at hij
  exact Fin.castLE_injective _ ((Fintype.equivFin _).symm.injective hij)

def intVec {s b : ℕ} (r : Fin s → Fin b) : Fin s → ℤ := fun k => ((r k : ℕ) : ℤ)

theorem intVec_injective {s b : ℕ} : Function.Injective (intVec (s := s) (b := b)) := by
  intro r r' h
  funext k
  have := congrFun h k
  simp only [intVec, Nat.cast_inj] at this
  exact Fin.ext this

def vecCode (s : ℕ) : (Fin s → ℤ) → ℕ := Classical.choose (Countable.exists_injective_nat _)

theorem vecCode_injective (s : ℕ) : Function.Injective (vecCode s) :=
  Classical.choose_spec (Countable.exists_injective_nat _)

theorem sum_sq_intVec {s b : ℕ} (r : Fin s → Fin b) :
    ∑ k, (intVec r k) ^ 2 = (sqNorm r : ℤ) := by
  simp [intVec, sqNorm]

def sphereLists (hm : 0 < m) (h : m ≤ b ^ s) (L : Finset (Fin s → Fin b)) (t : ℕ)
    (hL : ∀ r ∈ L, sqNorm r = t) (hne : L.Nonempty) : PositionLists m where
  Ω := Fin m × {r // r ∈ L}
  μ := fun _ => 1 / ((m : ℝ) * L.card)
  isLaw := by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      nsmul_eq_mul]
    have : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have : (0 : ℝ) < L.card := Nat.cast_pos.2 (card_pos.2 hne)
    push_cast
    field_simp
  S := fun ω => ω.1
  A := fun ω => vecCode s (intVec (sphereEmbedding h ω.1) + intVec ω.2.1)
  B := fun ω => vecCode s (intVec (sphereEmbedding h ω.1) - intVec ω.2.1)
  left := fun n => univ.filter fun c => ∃ r ∈ L, vecCode s (intVec (sphereEmbedding h c) +
    intVec r) = n
  right := fun n => univ.filter fun c => ∃ r ∈ L, vecCode s (intVec (sphereEmbedding h c) -
    intVec r) = n
  uniform := by
    intro i
    have : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have : (0 : ℝ) < L.card := Nat.cast_pos.2 (card_pos.2 hne)
    have hc : (univ.filter fun ω : Fin m × {r // r ∈ L} => ω.1 = i).card = L.card := by
      rw [show (univ.filter fun ω : Fin m × {r // r ∈ L} => ω.1 = i) =
        ({i} : Finset (Fin m)) ×ˢ univ by ext ⟨j, r⟩; simp [eq_comm]]
      rw [card_product, card_singleton, one_mul, card_univ, Fintype.card_coe]
    simp [law_def]
    field_simp
    convert congrArg (fun n : ℕ => (n : ℝ)) hc using 3
    ext ω
    simp
  unique := by
    intro ω _
    ext c
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨r₁, hr₁, e₁⟩, ⟨r₂, hr₂, e₂⟩⟩
      have e₁' := vecCode_injective s e₁
      have e₂' := vecCode_injective s e₂
      set d := intVec (sphereEmbedding h ω.1) - intVec (sphereEmbedding h c) with hd
      have h1 : intVec r₁ = d + intVec ω.2.1 := by
        rw [hd]
        funext k
        have := congrFun e₁' k
        simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
        linarith
      have h2 : intVec r₂ = intVec ω.2.1 - d := by
        rw [hd]
        funext k
        have := congrFun e₂' k
        simp only [Pi.sub_apply] at this ⊢
        linarith
      have n1 := sum_sq_intVec r₁
      have n2 := sum_sq_intVec r₂
      have n0 := sum_sq_intVec ω.2.1
      rw [hL r₁ hr₁] at n1
      rw [hL r₂ hr₂] at n2
      rw [hL ω.2.1 ω.2.2] at n0
      rw [h1] at n1
      rw [h2] at n2
      simp only [Pi.add_apply, Pi.sub_apply] at n1 n2
      have hd0 := parallelogram_zero d (intVec ω.2.1) (by rw [n1, n2, n0]; ring)
      have : intVec (sphereEmbedding h ω.1) = intVec (sphereEmbedding h c) := by
        have := congrArg (· + intVec (sphereEmbedding h c)) hd0
        simp only [hd, sub_add_cancel, zero_add] at this
        exact this
      exact (sphereEmbedding_injective h (intVec_injective this)).symm
    · rintro rfl
      exact ⟨⟨ω.2.1, ω.2.2, rfl⟩, ⟨ω.2.1, ω.2.2, rfl⟩⟩

end Lists

end B0184
