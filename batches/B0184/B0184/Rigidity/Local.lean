module

public import B0184.Rigidity.Coordinate

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω γ A B V : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype V]
variable {ν : Ω → ℝ} {K : A × B → V → ℝ} (U : Ω → γ) (Z : Ω → A × B) (W : Ω → V)

theorem two_tv {α : Type} [Fintype α] (p q : α → ℝ) : ∑ a, |p a - q a| = 2 * tv p q := by
  unfold tv
  ring

omit [Fintype A] [Fintype B] in
theorem mean_side {α : Type} [Fintype α] (hν : IsLaw ν) (X : Ω → α)
    (hM : ∀ u z w, law ν (fun ω => (U ω, Z ω, W ω)) (u, z, w) =
      law ν (fun ω => (U ω, Z ω)) (u, z) * K z w)
    (s : α → V → ℝ) (hs : ∀ ω, 0 < ν ω → ∀ w, s (X ω) w = posterior ν W X ω w)
    (E : (A × B → ℝ) → ℝ)
    (hE : ∀ g : Ω → ℝ, IsLaw g → (∀ z w, law g (fun ω => (Z ω, W ω)) (z, w) =
      law g Z z * K z w) → E (law g Z) = ∑ ω, g ω * ∑ w, |posterior g W X ω w - s (X ω) w|) :
    ∑ ω, ν ω * E (posterior ν Z U ω) =
      ∑ ω, ν ω * (2 * tv (posterior ν W (fun ω => (X ω, U ω)) ω) (posterior ν W X ω)) := by
  have step : ∀ ω, ν ω * E (posterior ν Z U ω) = ν ω * ∑ ω', given ν U (U ω) ω' *
      (2 * tv (posterior ν W (fun ω => (X ω, U ω)) ω') (posterior ν W X ω')) := by
    intro ω
    rcases (hν.1 ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    have hg := isLaw_given hν (law_pos hν.1 U h0)
    congr 1
    rw [show posterior ν Z U ω = law (given ν U (U ω)) Z from rfl,
      hE _ hg (markov_given U Z W hM (U ω))]
    refine sum_congr rfl fun ω' _ => ?_
    rcases (hg.1 ω').eq_or_lt with g0 | g0
    · rw [← g0, zero_mul, zero_mul]
    obtain ⟨m0, e⟩ := given_support hν U g0
    rw [← e, posterior_given hν.1 W X U m0,
      posterior_congr W ω' (F := fun ω => (U ω, X ω)) (G := fun ω => (X ω, U ω)) fun i => by
        simp only [Prod.mk.injEq, and_comm]]
    congr 1
    rw [← two_tv]
    exact sum_congr rfl fun w _ => by rw [hs ω' m0 w]
  rw [sum_congr rfl fun ω _ => step ω, sum_given_tower hν.1 U]

theorem mean_product (hν : IsLaw ν)
    (hM : ∀ u z w, law ν (fun ω => (U ω, Z ω, W ω)) (u, z, w) =
      law ν (fun ω => (U ω, Z ω)) (u, z) * K z w) :
    ∑ ω, ν ω * productError K (posterior ν Z U ω) ≤
      ∑ ω, ν ω * (2 * tv (posterior ν Z (fun ω => (U ω, W ω)) ω)
        (prodWeight (posterior ν (fun ω => (Z ω).1) (fun ω => (U ω, W ω)) ω)
          (posterior ν (fun ω => (Z ω).2) (fun ω => (U ω, W ω)) ω))) := by
  have step : ∀ ω, ν ω * productError K (posterior ν Z U ω) ≤ ν ω * ∑ ω', given ν U (U ω) ω' *
      (2 * tv (posterior ν Z (fun ω => (U ω, W ω)) ω')
        (prodWeight (posterior ν (fun ω => (Z ω).1) (fun ω => (U ω, W ω)) ω')
          (posterior ν (fun ω => (Z ω).2) (fun ω => (U ω, W ω)) ω'))) := by
    intro ω
    rcases (hν.1 ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    have hg := isLaw_given hν (law_pos hν.1 U h0)
    refine mul_le_mul_of_nonneg_left ((productError_law Z W hg
      (markov_given U Z W hM (U ω))).trans (le_of_eq ?_)) h0.le
    refine sum_congr rfl fun ω' _ => ?_
    rcases (hg.1 ω').eq_or_lt with g0 | g0
    · rw [← g0, zero_mul, zero_mul]
    obtain ⟨m0, e⟩ := given_support hν U g0
    rw [← e, posterior_given hν.1 Z W U m0, posterior_given hν.1 (fun ω => (Z ω).1) W U m0,
      posterior_given hν.1 (fun ω => (Z ω).2) W U m0]
  exact (sum_le_sum fun ω _ => step ω).trans_eq (sum_given_tower hν.1 U _)

theorem coordinate_estimate (hν : IsLaw ν)
    (hM : ∀ u z w, law ν (fun ω => (U ω, Z ω, W ω)) (u, z, w) =
      law ν (fun ω => (U ω, Z ω)) (u, z) * K z w)
    (hK : ∀ z, IsLaw (K z)) {κ : ℝ} (hκ : 0 < κ) (hlow : ∀ z, 0 < law ν Z z → ∀ w, κ ≤ K z w)
    (s : A → V → ℝ) (t : B → V → ℝ) (hs0 : ∀ x w, 0 ≤ s x w) (hs1 : ∀ x w, s x w ≤ 1)
    (ht0 : ∀ y w, 0 ≤ t y w)
    (hN : ∀ z, 0 < law ν Z z → 0 < ∑ u, s z.1 u * t z.2 u / K z u)
    (hs : ∀ ω, 0 < ν ω → ∀ w, s (Z ω).1 w = posterior ν W (fun ω => (Z ω).1) ω w)
    (ht : ∀ ω, 0 < ν ω → ∀ w, t (Z ω).2 w = posterior ν W (fun ω => (Z ω).2) ω w) :
    ∑ ω, ν ω * ∑ w, |posterior ν W U ω w - labelVector K s t (Z ω) w| ≤
      2 / κ * (2 * √(condMutualInfo ν (fun ω => (Z ω).1) (fun ω => (Z ω).2)
          (fun ω => (U ω, W ω)) / 2) +
        2 * √(condMutualInfo ν W U (fun ω => (Z ω).1) / 2) +
        2 * √(condMutualInfo ν W U (fun ω => (Z ω).2) / 2)) := by
  rw [← mean_label U Z W hν hM (labelVector K s t)]
  have hest : ∀ ω, ν ω * ∑ z, posterior ν Z U ω z *
      ∑ w, |outputOf K (posterior ν Z U ω) w - labelVector K s t z w| ≤
      ν ω * (2 / κ * (productError K (posterior ν Z U ω) + rowError K s (posterior ν Z U ω) +
        colError K t (posterior ν Z U ω))) := by
    intro ω
    rcases (hν.1 ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left (posterior_estimate (posterior_law hν Z U h0) hK hκ
      (fun z hz => hlow z (posterior_support hν Z U ω z hz)) hs0 hs1 ht0
      (fun z hz => hN z (posterior_support hν Z U ω z hz))) h0.le
  refine (sum_le_sum fun ω _ => hest ω).trans ?_
  have e : ∑ ω, ν ω * (2 / κ * (productError K (posterior ν Z U ω) +
      rowError K s (posterior ν Z U ω) + colError K t (posterior ν Z U ω))) =
      2 / κ * (∑ ω, ν ω * productError K (posterior ν Z U ω) +
        ∑ ω, ν ω * rowError K s (posterior ν Z U ω) +
        ∑ ω, ν ω * colError K t (posterior ν Z U ω)) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two hκ.le)
  have m0 := mean_product U Z W hν hM
  have m1 := mean_side U Z W hν (fun ω => (Z ω).1) hM s hs (rowError K s)
    fun g hg hm => rowError_law Z W hg hm s
  have m2 := mean_side U Z W hν (fun ω => (Z ω).2) hM t ht (colError K t)
    fun g hg hm => colError_law Z W hg hm t
  have p0 := mean_le_sqrt hν (conditional_tv_le_product hν (fun ω => (Z ω).1)
    (fun ω => (Z ω).2) (fun ω => (U ω, W ω)))
  have p1 := mean_le_sqrt hν (conditional_tv_le hν W U (fun ω => (Z ω).1))
  have p2 := mean_le_sqrt hν (conditional_tv_le hν W U (fun ω => (Z ω).2))
  simp only [mul_left_comm (ν _) 2, ← mul_sum] at m0 m1 m2
  have q0 : posterior ν Z (fun ω => (U ω, W ω)) =
      posterior ν (fun ω => ((Z ω).1, (Z ω).2)) (fun ω => (U ω, W ω)) := rfl
  rw [q0] at m0
  linarith

end B0184
