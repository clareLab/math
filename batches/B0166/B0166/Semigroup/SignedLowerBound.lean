module

public import B0166.Contracted.Frobenius
public import Mathlib.Data.ZMod.Basic

@[expose] public section

noncomputable section

namespace B0166

open Finset

variable {S : Type*} [SemigroupWithZero S]

theorem semigroupPower_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : S) :
    semigroupPower (a + b) x = semigroupPower a x * semigroupPower b x := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · have e : semigroupPower (b + 1) x = x * semigroupPower b x := positivePower_succ _ hb x
      rw [zero_add, add_comm, e]
      rfl
    · have e1 : semigroupPower (a + b + 1) x = x * semigroupPower (a + b) x :=
        positivePower_succ _ (by omega) x
      have e2 : semigroupPower (a + 1) x = x * semigroupPower a x := positivePower_succ _ ha' x
      rw [show a + 1 + b = a + b + 1 by ring, e1, e2, ih ha', mul_assoc]

open scoped Classical in
theorem contracted_coeff_product {K : Type*} [CommRing K] (g h : ContractedSemigroupAlgebra K S)
    (u : {s : S // s ≠ 0}) :
    contractedProduct K S g h u =
      ∑ p ∈ g.support ×ˢ h.support with p.1.val * p.2.val = u.val, g p.1 * h p.2 := by
  classical
  rw [contractedProduct_eq, contractedMul]
  have : (g.sum fun x a => h.sum fun y b => (a * b) • contractedOf K (x.val * y.val)) =
      ∑ p ∈ g.support ×ˢ h.support, (g p.1 * h p.2) • contractedOf K (p.1.val * p.2.val) := by
    rw [Finsupp.sum, sum_product]
    rfl
  rw [this, contracted_coeff_sum]

def IsNonnegative (f : ContractedSemigroupAlgebra ℤ S) : Prop := ∀ t, 0 ≤ f t

theorem product_nonneg {g h : ContractedSemigroupAlgebra ℤ S} (hg : IsNonnegative g)
    (hh : IsNonnegative h) : IsNonnegative (contractedProduct ℤ S g h) := by
  intro u
  rw [contracted_coeff_product]
  exact sum_nonneg fun p _ => mul_nonneg (hg _) (hh _)

theorem product_coeff_ge {g h : ContractedSemigroupAlgebra ℤ S} (hg : IsNonnegative g)
    (hh : IsNonnegative h) (s t : {s : S // s ≠ 0}) (hst : s.val * t.val ≠ 0) :
    g s * h t ≤ contractedProduct ℤ S g h ⟨s.val * t.val, hst⟩ := by
  classical
  rw [contracted_coeff_product]
  by_cases hs : s ∈ g.support
  · by_cases ht : t ∈ h.support
    · exact single_le_sum (f := fun p : {s : S // s ≠ 0} × {s : S // s ≠ 0} => g p.1 * h p.2)
        (fun p _ => mul_nonneg (hg _) (hh _)) (a := (s, t))
        (mem_filter.mpr ⟨mem_product.mpr ⟨hs, ht⟩, rfl⟩)
    · rw [Finsupp.notMem_support_iff.mp ht, mul_zero]
      exact sum_nonneg fun p _ => mul_nonneg (hg _) (hh _)
  · rw [Finsupp.notMem_support_iff.mp hs, zero_mul]
    exact sum_nonneg fun p _ => mul_nonneg (hg _) (hh _)

theorem sum_contractedOf_nonneg (X : Finset S) :
    IsNonnegative (∑ x ∈ X, contractedOf ℤ x) := by
  intro t
  have := contracted_coeff_sum X (fun _ => (1 : ℤ)) id t
  simp only [one_smul, id] at this
  rw [this]
  exact sum_nonneg fun _ _ => zero_le_one

theorem power_sum_coeff_pos (X : Finset S) {x₀ : S} (hx : x₀ ∈ X) :
    ∀ k : ℕ, 1 ≤ k → ∀ h : semigroupPower k x₀ ≠ 0,
      IsNonnegative (power (contractedProduct ℤ S) k (∑ x ∈ X, contractedOf ℤ x)) ∧
      1 ≤ power (contractedProduct ℤ S) k (∑ x ∈ X, contractedOf ℤ x)
        ⟨semigroupPower k x₀, h⟩ := by
  classical
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro h
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · refine ⟨sum_contractedOf_nonneg X, ?_⟩
      rw [power_one]
      have := contracted_coeff_sum X (fun _ => (1 : ℤ)) id ⟨semigroupPower 1 x₀, h⟩
      simp only [one_smul, id] at this
      rw [this, sum_const, nsmul_eq_mul, mul_one]
      have : x₀ ∈ X.filter (fun x => x = semigroupPower 1 x₀) := by simp [hx]; rfl
      exact_mod_cast card_pos.mpr ⟨x₀, this⟩
    · have hsplit : semigroupPower (k + 1) x₀ = x₀ * semigroupPower k x₀ := by
        rw [semigroupPower, positivePower_succ _ hk']
        rfl
      have hk0 : semigroupPower k x₀ ≠ 0 := by
        intro h0
        rw [hsplit, h0, mul_zero] at h
        exact h rfl
      have hx0 : x₀ ≠ 0 := by
        intro h0
        rw [hsplit, h0, zero_mul] at h
        exact h rfl
      obtain ⟨ihn, ihc⟩ := ih hk' hk0
      rw [power_succ _ hk']
      refine ⟨product_nonneg (sum_contractedOf_nonneg X) ihn, ?_⟩
      have hge := product_coeff_ge (sum_contractedOf_nonneg X) ihn ⟨x₀, hx0⟩
        ⟨semigroupPower k x₀, hk0⟩ (by rw [← hsplit]; exact h)
      have h1 : 1 ≤ (∑ x ∈ X, contractedOf ℤ x) ⟨x₀, hx0⟩ := by
        have := contracted_coeff_sum X (fun _ => (1 : ℤ)) id ⟨x₀, hx0⟩
        simp only [one_smul, id] at this
        rw [this, sum_const, nsmul_eq_mul, mul_one]
        have : x₀ ∈ X.filter (fun x => x = x₀) := by simp [hx]
        exact_mod_cast card_pos.mpr ⟨x₀, this⟩
      have : (⟨x₀ * semigroupPower k x₀, by rw [← hsplit]; exact h⟩ : {s : S // s ≠ 0}) =
          ⟨semigroupPower (k + 1) x₀, h⟩ := Subtype.ext hsplit.symm
      rw [this] at hge
      nlinarith

end B0166
