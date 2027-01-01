module

public import B0205.Permutation.PermutationMatrix
public import B0194.Rank.WindowMultiplicity
public import B0194.Rank.AmenableWindow

@[expose] public noncomputable section

namespace B0205

open B0194 Module Submodule
open scoped Classical

variable {ι κ E Q B : Type*} [DivisionRing E] [Fintype ι] [Fintype κ] [Fintype Q] [Fintype B]

omit [Fintype κ] [Fintype Q] in
theorem finrank_rowsOn_le (M : Matrix (ι × Q) (κ × Q) E) (Z : Finset Q) :
    finrank E (rowsOn M Z) ≤ Fintype.card ι * Z.card := by
  have he : rowsOn M Z = span E (Set.range fun p : ι × Z => M (p.1, p.2.1)) := by
    unfold rowsOn
    congr 1
    ext v
    constructor
    · rintro ⟨i, x, hx, rfl⟩
      exact ⟨(i, ⟨x, hx⟩), rfl⟩
    · rintro ⟨⟨i, x, hx⟩, rfl⟩
      exact ⟨i, x, hx, rfl⟩
  rw [he]
  refine (finrank_range_le_card _).trans ?_
  simp

omit [Fintype Q] in
theorem cover_count (S : B → Finset Q) (Z : Finset Q) (s : ℕ)
    (hS : ∀ x ∉ Z, (Finset.univ.filter fun b => x ∈ S b).card = s)
    (hZ : ∀ x ∈ Z, ∀ b, x ∉ S b) (x : Q) :
    (Finset.univ.filter fun i : B ⊕ Fin s => x ∈ Sum.elim S (fun _ => Z) i).card = s := by
  rw [Finset.card_filter, Fintype.sum_sum_type]
  by_cases hx : x ∈ Z
  · simp [hx, hZ x hx]
  · simp [hx]
    rw [← hS x hx, Finset.card_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr

theorem cover_bound (f : Finset Q → ℤ) (h0 : f ∅ = 0)
    (hf : ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t) (S : B → Finset Q) (Z : Finset Q) (s : ℕ)
    (hS : ∀ x ∉ Z, (Finset.univ.filter fun b => x ∈ S b).card = s)
    (hZ : ∀ x ∈ Z, ∀ b, x ∉ S b) :
    s * f Finset.univ ≤ ∑ b, f (S b) + s * f Z := by
  have h := submodular_cover f h0 hf (Sum.elim S fun _ => Z) s (cover_count S Z s hS hZ)
    Finset.univ
  simp only [Finset.univ_inter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem window_bounds (M : Matrix (ι × Q) (κ × Q) E) (S U : B → Finset Q) (Z : Finset Q)
    (s u : ℕ) (hS : ∀ x ∉ Z, (Finset.univ.filter fun b => x ∈ S b).card = s)
    (hSZ : ∀ x ∈ Z, ∀ b, x ∉ S b)
    (hU : ∀ x ∉ Z, (Finset.univ.filter fun b => x ∈ U b).card = u)
    (hUZ : ∀ x ∈ Z, ∀ b, x ∉ U b)
    (hz : ∀ b i j x y, x ∈ S b → y ∉ U b → M (i, x) (j, y) = 0) :
    (s * rowRank M : ℤ) ≤
        ∑ b, (finrank E (rowsOn M (S b)) : ℤ) + s * (Fintype.card ι * Z.card) ∧
      ∑ b, (finrank E (rowsOn M (S b)) : ℤ) ≤ u * rowRank M := by
  constructor
  · have h := cover_bound (fun T => (finrank E (rowsOn M T) : ℤ))
      (by simp [rowsOn_empty]) (submodular_rowsOn M) S Z s hS hSZ
    rw [rowsOn_univ] at h
    have hZ : (finrank E (rowsOn M Z) : ℤ) ≤ Fintype.card ι * Z.card := by
      exact_mod_cast finrank_rowsOn_le M Z
    have hm := mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α := ℤ) s)
    unfold rowRank
    linarith
  · have h := cover_bound (fun T => -(finrank E (rowsSupported M T) : ℤ))
      (by simp [rowsSupported_empty]) (supermodular_rowsSupported M) U Z u hU hUZ
    rw [rowsSupported_univ, Finset.sum_neg_distrib] at h
    have hl (b : B) : (finrank E (rowsOn M (S b)) : ℤ) ≤ finrank E (rowsSupported M (U b)) := by
      exact_mod_cast Submodule.finrank_mono
        (rowsOn_le_supported M (S b) (U b) fun i j x y hx hy => hz b i j x y hx hy)
    have hs := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hl b
    have hn : (0 : ℤ) ≤ u * finrank E (rowsSupported M Z) := by positivity
    unfold rowRank
    linarith

theorem twist_inequality {s u δ q c k z rM rN w : ℝ} (hs : 0 < s) (hq : 0 < q) (hc : 0 < c)
    (hδ : 0 ≤ δ) (hu : u ≤ (1 + δ) * s) (h₁ : s * rM ≤ w + s * z) (h₂ : w ≤ u * rM)
    (h₃ : s * rN ≤ c * w + s * (z * c)) (h₄ : c * w ≤ u * rN) (hM : rM ≤ k * q)
    (hN : rN ≤ k * (q * c)) (hM₀ : 0 ≤ rM) (hN₀ : 0 ≤ rN) :
    |rN / (q * c) - rM / q| ≤ δ * k + z / q := by
  have e₁ : s * (c * rM) ≤ s * ((1 + δ) * rN + c * z) := by
    have := mul_le_mul_of_nonneg_left h₁ hc.le
    have := mul_le_mul_of_nonneg_right hu hN₀
    nlinarith
  have e₂ : s * rN ≤ s * ((1 + δ) * (c * rM) + z * c) := by
    have := mul_le_mul_of_nonneg_left h₂ hc.le
    have := mul_le_mul_of_nonneg_right hu (mul_nonneg hc.le hM₀)
    nlinarith
  have f₁ := le_of_mul_le_mul_left e₁ hs
  have f₂ := le_of_mul_le_mul_left e₂ hs
  have g₁ : δ * rN ≤ δ * (k * (q * c)) := mul_le_mul_of_nonneg_left hN hδ
  have g₂ : δ * (c * rM) ≤ δ * (c * (k * q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hc.le) hδ
  have he : rN / (q * c) - rM / q = (rN - rM * c) / (q * c) := by
    rw [sub_div, mul_div_mul_right _ _ hc.ne']
  have hb : |rN - rM * c| ≤ (δ * k + z / q) * (q * c) := by
    have hd : z / q * (q * c) = z * c := by
      rw [div_mul_eq_mul_div, mul_comm q c, ← mul_assoc, mul_div_assoc, div_self hq.ne',
        mul_one]
    have hz : (δ * k + z / q) * (q * c) = δ * (k * (q * c)) + z * c := by
      rw [add_mul, hd]
      ring
    rw [hz, abs_le]
    constructor <;> linarith
  rw [he, abs_div, abs_of_pos (mul_pos hq hc), div_le_iff₀ (mul_pos hq hc)]
  exact hb

theorem twist_comparison {C : Type*} [Group C] [Fintype C] [Nonempty Q]
    (M : Matrix (ι × Q) (κ × Q) E) (N : Matrix (ι × (Q × C)) (κ × (Q × C)) E)
    (S U : B → Finset Q) (Z : Finset Q) (s u : ℕ) (γ : B → Q → C) {δ : ℝ}
    (hs : 0 < s) (hδ : 0 ≤ δ) (hu : (u : ℝ) ≤ (1 + δ) * s)
    (hS : ∀ x ∉ Z, (Finset.univ.filter fun b => x ∈ S b).card = s)
    (hSZ : ∀ x ∈ Z, ∀ b, x ∉ S b)
    (hU : ∀ x ∉ Z, (Finset.univ.filter fun b => x ∈ U b).card = u)
    (hUZ : ∀ x ∈ Z, ∀ b, x ∉ U b)
    (hz : ∀ b i j x y, x ∈ S b → y ∉ U b → M (i, x) (j, y) = 0)
    (hN : ∀ b i x, x ∈ S b → ∀ c, N (i, x, c) = singleRow (γ b) ((γ b x)⁻¹ * c) (M (i, x))) :
    |(rowRank N : ℝ) / (Fintype.card Q * Fintype.card C) - rowRank M / Fintype.card Q| ≤
      δ * Fintype.card κ + Fintype.card ι * Z.card / Fintype.card Q := by
  obtain ⟨a₁, a₂⟩ := window_bounds M S U Z s u hS hSZ hU hUZ hz
  obtain ⟨b₁, b₂⟩ := window_bounds N (fun b => S b ×ˢ Finset.univ)
    (fun b => U b ×ˢ Finset.univ) (Z ×ˢ Finset.univ) s u
    (fun x hx => by
      have hx' : x.1 ∉ Z := fun h => hx (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      convert hS x.1 hx' using 2
      ext b
      simp [Finset.mem_product])
    (fun x hx b h => hSZ x.1 (Finset.mem_product.mp hx).1 b (Finset.mem_product.mp h).1)
    (fun x hx => by
      have hx' : x.1 ∉ Z := fun h => hx (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      convert hU x.1 hx' using 2
      ext b
      simp [Finset.mem_product])
    (fun x hx b h => hUZ x.1 (Finset.mem_product.mp hx).1 b (Finset.mem_product.mp h).1)
    (by
      rintro b i j ⟨x, c⟩ ⟨y, d⟩ hx hy
      have hx' : x ∈ S b := (Finset.mem_product.mp hx).1
      have hy' : y ∉ U b := fun h => hy (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      rw [hN b i x hx' c]
      simp [singleRow, hz b i j x y hx' hy'])
  have hp (b : B) : finrank E (rowsOn N (S b ×ˢ Finset.univ)) =
      Fintype.card C * finrank E (rowsOn M (S b)) :=
    finrank_rowsOn_product M N (S b) (γ b) fun i x hx c => hN b i x hx c
  simp only [hp, Nat.cast_mul, Finset.card_product, Finset.card_univ] at b₁ b₂
  rw [← Finset.mul_sum] at b₁ b₂
  have hM := rowRank_le_card M
  have hN' := rowRank_le_card N
  simp only [Fintype.card_prod] at hM hN'
  have hq : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  apply twist_inequality (s := s) (u := u) (w := ∑ b, (finrank E (rowsOn M (S b)) : ℝ))
    (by exact_mod_cast hs) hq hc hδ hu
  · exact_mod_cast a₁
  · exact_mod_cast a₂
  · have h : (s : ℝ) * rowRank N ≤ Fintype.card C * ∑ b, (finrank E (rowsOn M (S b)) : ℝ) +
        s * (Fintype.card ι * (Z.card * Fintype.card C)) := by exact_mod_cast b₁
    linarith
  · exact_mod_cast b₂
  · exact_mod_cast hM
  · exact_mod_cast hN'
  · positivity
  · positivity

end B0205
