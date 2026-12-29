module

public import B0188.ProP.RepresentationProduct
public import B0188.ProP.CocycleRelation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module

universe u v w z s y

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G]
  {Q : Type w} [Group Q] [Fintype Q] {V : Type z} [AddCommGroup V] [Module k V]
  {E : Type s} [AddCommGroup E] [Module k E] {D : Type y} [AddCommGroup D] [Module k D]
  {a b p : ℕ} [Fact p.Prime] [CharP k p] (π : G →* Q) (ρ : G →* Module.End k V)
  (c : E →ₗ[k] G → Q → V)
  (hc : ∀ e g h j, c e (g * h) j = c e g (π h * j) + ρ g (c e h j))
  (M : Mat (MonoidAlgebra k G) a b) (P : D →ₗ[k] Fin b → Q → k)
  [FiniteDimensional k V] [FiniteDimensional k D]

include hc in
theorem exists_cocycle_rank_bound (hg : IsPGroup p G) (n m : ℕ)
    (h : (regularMatrix M).rank * (n * finrank k V + m * Fintype.card Q) <
      Fintype.card G * (n * finrank k (range (modelMap ρ M)) + m * finrank k D)) :
    ∃ d ≠ (0 : D), modelMap (translationRepresentation k π) M (P d) = 0 ∧
      n * finrank k (range ((range (modelMap ρ M)).mkQ ∘ₗ (cocycleAction c M P).flip d)) ≤
        m * finrank k D := by
  let s := finrank k D * finrank k D + 1
  have hs : 0 < s := Nat.succ_pos _
  let ψ := productRepresentation ρ (s * n)
  let C := productCocycle c (s * n)
  have he (x : Fin (s * n) → E) (g h : G) (j : Q) :
      C x (g * h) j = C x g (π h * j) + ψ g (C x h j) :=
    funext fun i => hc (x i) g h j
  have hdim : finrank k (Fin (s * n) → V) = s * n * finrank k V := by
    simp [finrank_pi_fintype]
  have hr : (regularMatrix M).rank *
      (finrank k (Fin (s * n) → V) + s * m * Fintype.card Q) <
      Fintype.card G * (finrank k (range (modelMap ψ M)) + s * m * finrank k D) := by
    rw [hdim]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (finrank_productRepresentation ρ (s * n) M) _))
    simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left h hs
  obtain ⟨d, hd, hz, ht⟩ := exists_cocycle_relation π ψ C he M P hg (s * m) hr
  refine ⟨d, hd, hz, ?_⟩
  have hh := (finrank_productCocycle ρ c (s * n) M P d).trans ht
  rw [Nat.mul_assoc, Nat.mul_assoc s m] at hh
  by_contra! hbig
  have hle := Nat.mul_le_mul_left s hbig
  rw [Nat.mul_succ] at hle
  have : finrank k D * finrank k D < s := Nat.lt_succ_self _
  omega

theorem exists_rank_multiplicities {r g q v b l : ℕ} (h : r * q < g * l) :
    ∃ n m : ℕ, r * (n * v + m * q) < g * (n * b + m * l) ∧
      ∀ a : ℕ, n * a ≤ m * l → (g * l - r * q) * a ≤ (r * v - g * b) * l := by
  let x := g * l - r * q
  let y := r * v - g * b
  let s := l + 1
  let n := s * x
  let m := s * y + 1
  refine ⟨n, m, ?_, ?_⟩
  · have hh : n * y < m * x := by
      change s * x * y < (s * y + 1) * x
      rw [Nat.add_mul (s * y) 1 x, one_mul, Nat.mul_right_comm s x y]
      exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt h)
    have h₁ := Nat.mul_le_mul_left n (show r * v ≤ g * b + y by unfold y; omega)
    have h₂ : g * l = r * q + x := by unfold x; omega
    rw [Nat.mul_add] at h₁
    rw [Nat.mul_add, Nat.mul_add g, Nat.mul_left_comm r n, Nat.mul_left_comm r m,
      Nat.mul_left_comm g n, Nat.mul_left_comm g m, h₂, Nat.mul_add m]
    omega
  · intro a ha
    change s * x * a ≤ (s * y + 1) * l at ha
    rw [Nat.add_mul (s * y) 1 l, one_mul, Nat.mul_assoc, Nat.mul_assoc] at ha
    change x * a ≤ y * l
    by_contra! hbig
    have hh := Nat.mul_le_mul_left s hbig
    rw [Nat.mul_succ] at hh
    have : l < s := Nat.lt_succ_self _
    omega

include hc in
theorem exists_cocycle_dimension_bound (hg : IsPGroup p G)
    (h : (regularMatrix M).rank * Fintype.card Q < Fintype.card G * finrank k D) :
    ∃ d ≠ (0 : D), modelMap (translationRepresentation k π) M (P d) = 0 ∧
      (Fintype.card G * finrank k D - (regularMatrix M).rank * Fintype.card Q) *
        finrank k (range ((range (modelMap ρ M)).mkQ ∘ₗ (cocycleAction c M P).flip d)) ≤
        ((regularMatrix M).rank * finrank k V -
          Fintype.card G * finrank k (range (modelMap ρ M))) * finrank k D := by
  obtain ⟨n, m, hnm, hl⟩ := exists_rank_multiplicities (v := finrank k V)
    (b := finrank k (range (modelMap ρ M))) h
  obtain ⟨d, hd, hz, ht⟩ := exists_cocycle_rank_bound π ρ c hc M P hg n m hnm
  exact ⟨d, hd, hz, hl _ ht⟩

end B0188
