module

public import B0165.Spectral.Centered
public import B0165.Information.Uniform

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω L R S : Type} [Fintype Ω] [Fintype L] [Fintype R]

theorem abs_sum_centered_le {E : L → R → Prop} {d₁ d₂ : ℕ} (hb : IsBiregular E d₁ d₂)
    (a : L → ℝ) (b : R → ℝ) :
    |∑ x, ∑ y, centered E d₂ x y * a x * b y| ≤
      singularValue E 1 * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2) := by
  have h := norm_centered_bilinear_le hb (fun x => (a x : ℂ)) (fun y => (b y : ℂ))
  have e : (∑ x, ∑ y, (centered E d₂ x y : ℂ) * (a x : ℂ) * (b y : ℂ)) =
      ((∑ x, ∑ y, centered E d₂ x y * a x * b y : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

theorem sum_mul_comp_univ [Fintype S] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S)
    (φ : S → ℝ) : ∑ ω, μ ω * φ (f ω) = ∑ s, law μ f s * φ s := by
  rw [sum_mul_comp hμ f φ]
  apply sum_subset (subset_univ _)
  intro s _ hs
  rw [law_eq_zero_of_notMem hμ hs, zero_mul]

theorem exists_pos_of_isLaw {μ : Ω → ℝ} (hμ : IsLaw μ) : ∃ ω, 0 < μ ω := by
  by_contra hc
  simp only [not_exists, not_lt] at hc
  have : ∑ ω, μ ω ≤ 0 := sum_nonpos fun ω _ => hc ω
  linarith [hμ.2]

variable {E : L → R → Prop} {d₁ d₂ : ℕ} {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}

theorem IsUniformEdge.law_fst (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (x : L) : law μ X x = 1 / Fintype.card L := by
  obtain ⟨ω₀, -⟩ := exists_pos_of_isLaw hμ
  have : Nonempty L := ⟨X ω₀⟩
  have hm : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := hE.law_comp Prod.fst x
  rw [card_filter_fst, hb.1 x, edgeCount_of_isBiregular hb] at h
  have hpos : (0 : ℝ) < edgeCount E := by exact_mod_cast hE.edgeCount_pos hμ
  rw [edgeCount_of_isBiregular hb] at hpos
  have hd : (d₁ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  change law μ (fun ω => (X ω, Y ω).1) x = _
  rw [h]
  field_simp

theorem IsUniformEdge.law_snd (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (y : R) : law μ Y y = 1 / Fintype.card R := by
  obtain ⟨ω₀, -⟩ := exists_pos_of_isLaw hμ
  have : Nonempty R := ⟨Y ω₀⟩
  have hn : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := hE.law_comp Prod.snd y
  rw [card_filter_snd, hb.2 y, edgeCount_of_isBiregular' hb] at h
  have hpos : (0 : ℝ) < edgeCount E := by exact_mod_cast hE.edgeCount_pos hμ
  rw [edgeCount_of_isBiregular' hb] at hpos
  have hd : (d₂ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  change law μ (fun ω => (X ω, Y ω).2) y = _
  rw [h]
  field_simp

theorem IsUniformEdge.sum_mul_eq (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    (F : L → R → ℝ) :
    ∑ ω, μ ω * F (X ω) (Y ω) = (∑ x, ∑ y, biadjacency E x y * F x y) / edgeCount E := by
  have h := sum_mul_comp_univ hμ.1 (fun ω => (X ω, Y ω)) (fun p => F p.1 p.2)
  simp only at h
  rw [h, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [hE x y, biadjacency_apply]
  split_ifs <;> ring

theorem IsUniformEdge.sum_mul_mul_le (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {lam : ℝ}
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    (a : L → ℝ) (b : R → ℝ) :
    ∑ ω, μ ω * (a (X ω) * b (Y ω)) ≤ (∑ ω, μ ω * a (X ω)) * (∑ ω, μ ω * b (Y ω)) +
      lam / √((d₁ : ℝ) * d₂) * √(∑ ω, μ ω * a (X ω) ^ 2) * √(∑ ω, μ ω * b (Y ω) ^ 2) := by
  have hpos := hE.edgeCount_pos hμ
  have hm := edgeCount_of_isBiregular hb
  have hn := edgeCount_of_isBiregular' hb
  obtain ⟨ω₀, -⟩ := exists_pos_of_isLaw hμ
  have : Nonempty L := ⟨X ω₀⟩
  have : Nonempty R := ⟨Y ω₀⟩
  have hmpos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hnpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hepos : (0 : ℝ) < edgeCount E := by exact_mod_cast hpos
  have hd₁ : (0 : ℝ) < d₁ := by
    rw [hm] at hepos
    exact pos_of_mul_pos_right hepos hmpos.le
  have hd₂ : (0 : ℝ) < d₂ := by
    rw [hn] at hepos
    exact pos_of_mul_pos_right hepos hnpos.le
  have sX : ∀ φ : L → ℝ, ∑ ω, μ ω * φ (X ω) = (∑ x, φ x) / Fintype.card L := by
    intro φ
    rw [sum_mul_comp_univ hμ.1 X φ, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [hE.law_fst hb hμ x]
    ring
  have sY : ∀ φ : R → ℝ, ∑ ω, μ ω * φ (Y ω) = (∑ y, φ y) / Fintype.card R := by
    intro φ
    rw [sum_mul_comp_univ hμ.1 Y φ, sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [hE.law_snd hb hμ y]
    ring
  have sXY : ∑ ω, μ ω * (a (X ω) * b (Y ω)) =
      (∑ x, ∑ y, biadjacency E x y * (a x * b y)) / edgeCount E :=
    hE.sum_mul_eq hμ (fun x y => a x * b y)
  have sA : ∑ ω, μ ω * a (X ω) ^ 2 = (∑ x, a x ^ 2) / Fintype.card L := sX (fun x => a x ^ 2)
  have sB : ∑ ω, μ ω * b (Y ω) ^ 2 = (∑ y, b y ^ 2) / Fintype.card R := sY (fun y => b y ^ 2)
  have hm0 := hmpos.ne'
  have hn0 := hnpos.ne'
  have hd0 := hd₂.ne'
  have split : ∑ x, ∑ y, biadjacency E x y * (a x * b y) =
      ∑ x, ∑ y, centered E d₂ x y * a x * b y +
        d₂ / Fintype.card L * ((∑ x, a x) * ∑ y, b y) := by
    rw [sum_mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [centered]
    ring
  have key : √((d₁ : ℝ) * d₂) * √(Fintype.card L : ℝ) * √(Fintype.card R : ℝ) = edgeCount E := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have e2 : (d₁ : ℝ) * d₂ * Fintype.card L * Fintype.card R = (edgeCount E : ℝ) ^ 2 := by
      calc (d₁ : ℝ) * d₂ * Fintype.card L * Fintype.card R =
            (Fintype.card L * d₁) * (Fintype.card R * d₂) := by ring
        _ = (edgeCount E : ℝ) ^ 2 := by rw [← hm, ← hn, sq]
    rw [e2, Real.sqrt_sq hepos.le]
  have hC := (le_abs_self _).trans (hS a b)
  rw [sXY, split, sX a, sY b, sA, sB,
    Real.sqrt_div (sum_nonneg fun x _ => sq_nonneg (a x)),
    Real.sqrt_div (sum_nonneg fun y _ => sq_nonneg (b y))]
  have hs1 : 0 < √((d₁ : ℝ) * d₂) := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < √(Fintype.card L : ℝ) := Real.sqrt_pos.2 hmpos
  have hs3 : 0 < √(Fintype.card R : ℝ) := Real.sqrt_pos.2 hnpos
  have e1 : (∑ x, ∑ y, centered E d₂ x y * a x * b y +
      d₂ / Fintype.card L * ((∑ x, a x) * ∑ y, b y)) / edgeCount E =
      (∑ x, ∑ y, centered E d₂ x y * a x * b y) / edgeCount E +
        (∑ x, a x) / Fintype.card L * ((∑ y, b y) / Fintype.card R) := by
    rw [add_div]
    congr 1
    rw [hn]
    field_simp
  have e2 : lam / √((d₁ : ℝ) * d₂) * (√(∑ x, a x ^ 2) / √(Fintype.card L : ℝ)) *
      (√(∑ y, b y ^ 2) / √(Fintype.card R : ℝ)) =
      lam * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2) / edgeCount E := by
    rw [← key]
    field_simp
  rw [e1, e2]
  have := div_le_div_of_nonneg_right hC hepos.le
  linarith

end

end B0165
