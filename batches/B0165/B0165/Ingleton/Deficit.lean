module

public import B0165.Ingleton.Kernel

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω L R S T : Type} [Fintype Ω] [Fintype L] [Fintype R]

def deficitDensity (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S) (B : Ω → T) (ω : Ω) : ℝ :=
  pairDensity μ X Y (X ω) (Y ω) - condDensity μ X Y A (X ω) (Y ω) (A ω) -
    condDensity μ X Y B (X ω) (Y ω) (B ω) - pairDensity μ A B (A ω) (B ω)

def geometricRatio (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S) (lam : ℝ) (ω : Ω) : ℝ :=
  (log (law μ (fun ω => (X ω, A ω)) (X ω, A ω)) +
    log (law μ (fun ω => (Y ω, A ω)) (Y ω, A ω))) / 2 -
    log (law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω)) - log lam

omit [Fintype L] [Fintype R] in
theorem ingletonDeficit_eq_sum {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → L) (Y : Ω → R)
    (A : Ω → S) (B : Ω → T) :
    ingletonDeficit μ X Y A B = ∑ ω, μ ω * deficitDensity μ X Y A B ω := by
  rw [ingletonDeficit, mutualInfo_eq_sum_pairDensity hμ, condMutualInfo_eq_sum_condDensity hμ,
    condMutualInfo_eq_sum_condDensity hμ, mutualInfo_eq_sum_pairDensity hμ, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  unfold deficitDensity
  ring

omit [Fintype L] [Fintype R] in
theorem deficitDensity_comm (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S) (B : Ω → T)
    (ω : Ω) : deficitDensity μ X Y B A ω = deficitDensity μ X Y A B ω := by
  unfold deficitDensity
  rw [pairDensity_comm μ A B]
  ring

theorem excessDensity_comm {V : Type} (μ : Ω → ℝ) (A : Ω → S) (B : Ω → T) (Z : Ω → V) (α : S)
    (β : T) (z : V) : excessDensity μ B A Z β α z = excessDensity μ A B Z α β z := by
  unfold excessDensity
  rw [law_swap μ A B]
  ring

variable {E : L → R → Prop} {d₁ d₂ : ℕ} {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}

theorem IsUniformEdge.pos_facts (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    (0 : ℝ) < Fintype.card L ∧ (0 : ℝ) < Fintype.card R ∧ (0 : ℝ) < d₁ ∧ (0 : ℝ) < d₂ ∧
      (0 : ℝ) < edgeCount E := by
  obtain ⟨ω₀, -⟩ := exists_pos_of_isLaw hμ
  have : Nonempty L := ⟨X ω₀⟩
  have : Nonempty R := ⟨Y ω₀⟩
  have hmpos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hnpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hepos : (0 : ℝ) < edgeCount E := by exact_mod_cast hE.edgeCount_pos hμ
  refine ⟨hmpos, hnpos, ?_, ?_, hepos⟩
  · have h := hepos
    rw [edgeCount_of_isBiregular hb] at h
    exact pos_of_mul_pos_right h hmpos.le
  · have h := hepos
    rw [edgeCount_of_isBiregular' hb] at h
    exact pos_of_mul_pos_right h hnpos.le

theorem IsUniformEdge.log_identity (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {ω : Ω} (h0 : 0 < μ ω) :
    log (law μ (fun ω => (X ω, Y ω)) (X ω, Y ω)) -
      (log (law μ X (X ω)) + log (law μ Y (Y ω))) / 2 + log √((d₁ : ℝ) * d₂) = 0 := by
  obtain ⟨hm, hn, hd₁, hd₂, he⟩ := hE.pos_facts hb hμ
  rw [hE (X ω) (Y ω), ite_eq_left (hE.edge hμ.1 h0), hE.law_fst hb hμ, hE.law_snd hb hμ,
    Real.log_sqrt (by positivity), one_div, one_div, one_div, Real.log_inv, Real.log_inv,
    Real.log_inv, Real.log_mul hd₁.ne' hd₂.ne']
  have h1 : log (edgeCount E : ℝ) = log (Fintype.card L : ℝ) + log (d₁ : ℝ) := by
    rw [edgeCount_of_isBiregular hb, Real.log_mul hm.ne' hd₁.ne']
  have h2 : log (edgeCount E : ℝ) = log (Fintype.card R : ℝ) + log (d₂ : ℝ) := by
    rw [edgeCount_of_isBiregular' hb, Real.log_mul hn.ne' hd₂.ne']
  linarith

variable {A : Ω → S} {B : Ω → T}

theorem deficitDensity_eq (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    (lam : ℝ) {ω : Ω} (h0 : 0 < μ ω) :
    deficitDensity μ X Y A B ω = (2 * log lam - log √((d₁ : ℝ) * d₂)) +
      geometricRatio μ X Y A lam ω + geometricRatio μ X Y B lam ω -
      (excessDensity μ A B X (A ω) (B ω) (X ω) + excessDensity μ A B Y (A ω) (B ω) (Y ω)) / 2 := by
  have F := hE.log_identity hb hμ h0
  unfold deficitDensity geometricRatio excessDensity pairDensity condDensity
  rw [law_swap μ X A (X ω) (A ω), law_swap μ X B (X ω) (B ω), law_swap μ Y A (Y ω) (A ω),
    law_swap μ Y B (Y ω) (B ω)]
  linarith

theorem pairDensity_average_eq (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (lam : ℝ) {ω : Ω} (h0 : 0 < μ ω) :
    (pairDensity μ A X (A ω) (X ω) + pairDensity μ A Y (A ω) (Y ω)) / 2 -
      pairDensity μ A B (A ω) (B ω) = (log √((d₁ : ℝ) * d₂) - log lam) -
      geometricRatio μ X Y A lam ω + deficitDensity μ X Y A B ω +
      condDensity μ X Y B (X ω) (Y ω) (B ω) := by
  have F := hE.log_identity hb hμ h0
  unfold deficitDensity geometricRatio pairDensity condDensity
  rw [law_swap μ X A (X ω) (A ω), law_swap μ Y A (Y ω) (A ω)]
  linarith

theorem level_facts (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    {lam u : ℝ} (hu : 1 ≤ u) {k : ℕ} {ω : Ω} (h0 : 0 < μ ω)
    (hδ : max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) + 8 * u < deficitDensity μ X Y A B ω)
    (hLB : geometricRatio μ X Y B lam ω ≤ geometricRatio μ X Y A lam ω)
    (hk : ⌊geometricRatio μ X Y A lam ω⌋₊ = k)
    (hcX : -u ≤ condDensity μ A B X (A ω) (B ω) (X ω))
    (hcY : -u ≤ condDensity μ A B Y (A ω) (B ω) (Y ω))
    (hiB : -u ≤ condDensity μ X Y B (X ω) (Y ω) (B ω)) :
    3 ≤ k ∧ 5 / 2 * u ≤ k ∧ (k : ℝ) ≤ geometricRatio μ X Y A lam ω ∧
      -(4 * k : ℝ) ≤ excessDensity μ A B X (A ω) (B ω) (X ω) ∧
      excessDensity μ A B X (A ω) (B ω) (X ω) ≤ 4 * k ∧
      -(4 * k : ℝ) ≤ excessDensity μ A B Y (A ω) (B ω) (Y ω) ∧
      excessDensity μ A B Y (A ω) (B ω) (Y ω) ≤ 4 * k ∧
      log √((d₁ : ℝ) * d₂) - log lam - k + 6 * u ≤
        (pairDensity μ A X (A ω) (X ω) + pairDensity μ A Y (A ω) (Y ω)) / 2 -
          pairDensity μ A B (A ω) (B ω) := by
  have e1 := deficitDensity_eq hb hμ hE lam h0 (A := A) (B := B)
  have e2 := pairDensity_average_eq hb hμ hE lam h0 (A := A) (B := B)
  have sx := condDensity_le_excessDensity hμ.1 A B X
    (law_pos hμ.1 (fun ω => (A ω, B ω, X ω)) h0)
  have sy := condDensity_le_excessDensity hμ.1 A B Y
    (law_pos hμ.1 (fun ω => (A ω, B ω, Y ω)) h0)
  have hG1 := le_max_left 0 (2 * log lam - log √((d₁ : ℝ) * d₂))
  have hG2 := le_max_right 0 (2 * log lam - log √((d₁ : ℝ) * d₂))
  have hLA0 : 0 ≤ geometricRatio μ X Y A lam ω := by linarith
  have hfl1 : (k : ℝ) ≤ geometricRatio μ X Y A lam ω := by
    rw [← hk]
    exact Nat.floor_le hLA0
  have hfl2 : geometricRatio μ X Y A lam ω < k + 1 := by
    rw [← hk]
    exact Nat.lt_floor_add_one _
  have hk2 : (2 : ℝ) < k := by linarith
  have hk3 : 3 ≤ k := by
    have : 2 < k := by exact_mod_cast hk2
    omega
  refine ⟨hk3, by linarith, hfl1, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end

end B0165
