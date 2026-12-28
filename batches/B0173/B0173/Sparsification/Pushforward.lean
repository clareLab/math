module

public import B0173.Sparsification.WeightSum

@[expose] public section

namespace B0173

open Finset Matrix

noncomputable section

variable {n : ℕ}

theorem bipartiteEnergy_eq_sum_pairs (s : Fin n → ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (ψ : (Fin n → Fin 2) → ℂ) :
    bipartiteEnergy s w ψ = ∑ e : Fin n × Fin n, w e.1 e.2 * biasedEnergy s ψ e.1 e.2 :=
  (Fintype.sum_prod_type' (fun i j => w i j * biasedEnergy s ψ i j)).symm

def pushforwardWeight {ι : Type*} (S : Finset ι) (f : ι → Fin n × Fin n) (c : ι → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun a b => ∑ i ∈ S, if f i = (a, b) then c i else 0

theorem pushforwardWeight_apply {ι : Type*} (S : Finset ι) (f : ι → Fin n × Fin n) (c : ι → ℝ)
    (a b : Fin n) :
    pushforwardWeight S f c a b = ∑ i ∈ S, if f i = (a, b) then c i else 0 := rfl

theorem sum_pushforwardWeight_mul {ι : Type*} (S : Finset ι) (f : ι → Fin n × Fin n)
    (c : ι → ℝ) (g : Fin n × Fin n → ℝ) :
    ∑ e : Fin n × Fin n, pushforwardWeight S f c e.1 e.2 * g e = ∑ i ∈ S, c i * g (f i) := by
  simp only [pushforwardWeight_apply, sum_mul, Prod.mk.eta]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp

theorem bipartiteEnergy_pushforwardWeight {ι : Type*} (s : Fin n → ℝ) (S : Finset ι)
    (f : ι → Fin n × Fin n) (c : ι → ℝ) (ψ : (Fin n → Fin 2) → ℂ) :
    bipartiteEnergy s (pushforwardWeight S f c) ψ =
      ∑ i ∈ S, c i * biasedEnergy s ψ (f i).1 (f i).2 := by
  rw [bipartiteEnergy_eq_sum_pairs]
  exact sum_pushforwardWeight_mul S f c fun e => biasedEnergy s ψ e.1 e.2

theorem sum_pushforwardWeight {ι : Type*} (S : Finset ι) (f : ι → Fin n × Fin n)
    (c : ι → ℝ) :
    ∑ e : Fin n × Fin n, pushforwardWeight S f c e.1 e.2 = ∑ i ∈ S, c i := by
  have := sum_pushforwardWeight_mul S f c fun _ => 1
  simpa using this

theorem pushforwardWeight_nonneg {ι : Type*} {S : Finset ι} (f : ι → Fin n × Fin n)
    {c : ι → ℝ} (hc : ∀ i ∈ S, 0 ≤ c i) (a b : Fin n) : 0 ≤ pushforwardWeight S f c a b :=
  sum_nonneg fun i hi => by
    split_ifs
    · exact hc i hi
    · exact le_rfl

theorem exists_of_pushforwardWeight_ne_zero {ι : Type*} {S : Finset ι}
    {f : ι → Fin n × Fin n} {c : ι → ℝ} {a b : Fin n} (h : pushforwardWeight S f c a b ≠ 0) :
    ∃ i ∈ S, f i = (a, b) ∧ c i ≠ 0 := by
  obtain ⟨i, hi, h'⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hm : f i = (a, b)
  · rw [ite_eq_left hm] at h'
    exact ⟨i, hi, hm, h'⟩
  · rw [ite_eq_right hm] at h'
    exact absurd rfl h'

theorem le_pushforwardWeight {ι : Type*} {S : Finset ι} (f : ι → Fin n × Fin n)
    {c : ι → ℝ} (hc : ∀ i ∈ S, 0 ≤ c i) {i : ι} (hi : i ∈ S) :
    c i ≤ pushforwardWeight S f c (f i).1 (f i).2 := by
  have := single_le_sum (f := fun k => if f k = ((f i).1, (f i).2) then c k else 0)
    (fun k hk => by
      split_ifs
      · exact hc k hk
      · exact le_rfl) hi
  simpa [pushforwardWeight_apply] using this

theorem pushforwardWeight_le_sum {ι : Type*} {S : Finset ι} (f : ι → Fin n × Fin n)
    {c : ι → ℝ} (hc : ∀ i ∈ S, 0 ≤ c i) (a b : Fin n) :
    pushforwardWeight S f c a b ≤ ∑ i ∈ S, c i :=
  sum_le_sum fun i hi => by
    split_ifs
    · exact le_rfl
    · exact hc i hi

theorem supportCount_pushforwardWeight_le {ι : Type*} (S : Finset ι) (f : ι → Fin n × Fin n)
    (c : ι → ℝ) : supportCount (pushforwardWeight S f c) ≤ S.card := by
  classical
  unfold supportCount
  refine (card_le_card (t := S.image f) fun e he => ?_).trans card_image_le
  obtain ⟨i, hi, hfi, _⟩ := exists_of_pushforwardWeight_ne_zero (mem_filter.1 he).2.2
  exact mem_image.2 ⟨i, hi, hfi⟩

def sideConfiguration (L : Finset (Fin n)) : Fin n → Fin 2 := fun x => if x ∈ L then 1 else 0

open scoped Classical in
def sideState (L : Finset (Fin n)) : (Fin n → Fin 2) → ℂ :=
  fun c => if c = sideConfiguration L then 1 else 0

theorem biasedEnergy_sideState {L : Finset (Fin n)} (α β : ℝ) {i j : Fin n} (hi : i ∈ L)
    (hj : j ∉ L) : biasedEnergy (sideField L α β) (sideState L) i j = α ^ 2 := by
  classical
  have hc0i : sideConfiguration L i = 1 := by simp [sideConfiguration, hi]
  have hc0j : sideConfiguration L j = 0 := by simp [sideConfiguration, hj]
  have hsw : ∀ c : Fin n → Fin 2, c i = 1 → c ∘ Equiv.swap i j ≠ sideConfiguration L :=
    fun c hc h => by
      have := congrFun h j
      simp only [Function.comp_apply, Equiv.swap_apply_right] at this
      rw [hc, hc0j] at this
      exact absurd this (by decide)
  have hsi : sideField L α β i = α := by simp [sideField, hi]
  unfold biasedEnergy
  rw [sum_eq_single (sideConfiguration L)]
  · rw [ite_eq_left ⟨hc0i, hc0j⟩, hsi]
    have h1 : sideState L (sideConfiguration L) = 1 := by simp [sideState]
    have h2 : sideState L (sideConfiguration L ∘ Equiv.swap i j) = 0 := by
      simp only [sideState]
      rw [ite_eq_right (hsw _ hc0i)]
    rw [h1, h2]
    simp [sq_abs]
  · intro c _ hc
    split_ifs with h
    · have h1 : sideState L c = 0 := by
        simp only [sideState]
        rw [ite_eq_right hc]
      have h2 : sideState L (c ∘ Equiv.swap i j) = 0 := by
        simp only [sideState]
        rw [ite_eq_right (hsw c h.1)]
      rw [h1, h2]
      simp
    · rfl
  · intro h
    exact absurd (mem_univ _) h

theorem bipartiteEnergy_sideState {L : Finset (Fin n)} (α β : ℝ)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) :
    bipartiteEnergy (sideField L α β) w (sideState L) =
      α ^ 2 * ∑ e : Fin n × Fin n, w e.1 e.2 := by
  rw [bipartiteEnergy_eq_sum_pairs, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : w e.1 e.2 = 0
  · rw [h]
    ring
  · rw [biasedEnergy_sideState α β (hw _ _ h).1 (hw _ _ h).2]
    ring

end

end B0173
