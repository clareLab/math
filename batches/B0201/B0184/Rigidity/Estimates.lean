module

public import B0184.Rigidity.Connected

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B} {m : ℕ}
variable (r : Extension (power P (m + 1))) {K : A × B → V → ℝ} {κ : ℝ}

def residualConstant (_ : Table A B) : ℝ := 1 + 4 * log (Fintype.card (A × B))

def sideConstant (P : Table A B) (κ : ℝ) : ℝ := residualConstant P + 12 / κ

def errorRate (P : Table A B) (κ s : ℝ) : ℝ :=
  2 / κ * (2 * √(s ^ 2 / 2) + 4 * √(s * sideConstant P κ))

theorem residualConstant_nonneg (P : Table A B) : 0 ≤ residualConstant P := by
  have := log_natCast_nonneg (Fintype.card (A × B))
  unfold residualConstant
  linarith

theorem sqrt_square_mul {n : ℝ} (hn : 0 ≤ n) (x : ℝ) : √(n * (n * x)) = n * √x := by
  rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hn hn), Real.sqrt_mul_self hn]

theorem block_core (hP : IsLaw P) (h : FullChannel P K κ) (b₀ : (A × B) × V) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hsκ : s ≤ κ / 2)
    (hg : blockGap r K r.C r.D ≤ (m + 1 : ℕ) * s ^ 4) :
    ∃ C₂ D₂ : r.Ω → ℕ, blockGap r K C₂ D₂ ≤ (m + 1 : ℕ) * (s ^ 2 * residualConstant P) ∧
      ∑ i, labelError r K C₂ (labelVector K (rowChannel P K) (columnChannel P K)) i ≤
        (m + 1 : ℕ) * errorRate P κ s ∧
      ∑ i, labelError r K D₂ (labelVector K (rowChannel P K) (columnChannel P K)) i ≤
        (m + 1 : ℕ) * errorRate P κ s := by
  have hn : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hκ := h.pos
  have hη : 0 < s ^ 2 := by positivity
  obtain ⟨R, hres, hR⟩ := residual_reveal r hP h.channel r.C r.D hη
  set C₂ := joinRecord r r.C R
  set D₂ := joinRecord r r.D R
  have hd := log_natCast_nonneg (Fintype.card (A × B))
  have hHR : entropy r.μ R ≤ (m + 1 : ℕ) * (s ^ 2 * log (Fintype.card (A × B))) := by
    have h1 : s ^ 2 * entropy r.μ R ≤ s ^ 2 * ((m + 1 : ℕ) * (s ^ 2 *
        log (Fintype.card (A × B)))) := by
      refine hR.trans ?_
      have := mul_le_mul_of_nonneg_left hg hd
      nlinarith
    exact le_of_mul_le_mul_left h1 hη
  have hs4 : s ^ 4 ≤ s ^ 2 := by
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hg2 : blockGap r K C₂ D₂ ≤ (m + 1 : ℕ) * (s ^ 2 * residualConstant P) := by
    have hj := blockGap_join r (K := K) r.C r.D R
    have h4 := mul_le_mul_of_nonneg_left hs4 hn.le
    unfold residualConstant
    nlinarith
  refine ⟨C₂, D₂, hg2, ?_⟩
  have hva : |s| ≤ κ / 2 := by rwa [abs_of_pos hs0]
  have hrow := h.row_thinning hP hs0 hsκ
  have hcol := h.column_thinning hP hs0 hsκ
  have grow := blockGap_row r hP h hva C₂ D₂
  have gcol := blockGap_column r hP h hva C₂ D₂
  have irow := blockInfo_le_gap r hP hrow.perturbed C₂ D₂
  have icol := blockInfo_le_gap r hP hcol.perturbed C₂ D₂
  have hc2 : 0 ≤ sideConstant P κ := by
    have := residualConstant_nonneg P
    unfold sideConstant
    have : 0 ≤ 12 / κ := by positivity
    linarith
  have hbound : ∀ x : ℝ, x ≤ blockGap r K C₂ D₂ + (m + 1 : ℕ) * (12 * s ^ 2 / κ) →
      (1 + s) / s * x ≤ 2 * ((m + 1 : ℕ) * (s * sideConstant P κ)) := by
    intro x hx
    have hpos : 0 ≤ (1 + s) / s := by positivity
    have hx' : x ≤ (m + 1 : ℕ) * (s ^ 2 * residualConstant P) +
        (m + 1 : ℕ) * (12 * s ^ 2 / κ) := by linarith
    refine (mul_le_mul_of_nonneg_left hx' hpos).trans ?_
    unfold sideConstant
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
    have hres0 := residualConstant_nonneg P
    have h12 : 0 ≤ 12 / κ := by positivity
    have e : 12 * s ^ 2 / κ = s ^ 2 * (12 / κ) := by ring
    rw [e]
    nlinarith [mul_nonneg hn.le (mul_nonneg (sq_nonneg s) (add_nonneg hres0 h12))]
  have sides : ∀ E ∈ ({C₂, D₂} : Set (r.Ω → ℕ)),
      ∑ k, localInfo r Prod.fst E (fun _ => K) k ≤ 2 * ((m + 1 : ℕ) * (s * sideConstant P κ)) ∧
      ∑ k, localInfo r Prod.snd E (fun _ => K) k ≤
        2 * ((m + 1 : ℕ) * (s * sideConstant P κ)) := by
    intro E hE
    have a1 := side_sum r hP hs0 hrow E b₀
    have a2 := side_sum r hP hs0 hcol E b₀
    rcases hE with rfl | rfl
    · exact ⟨a1.trans (hbound _ (irow.1.trans grow)), a2.trans (hbound _ (icol.2.1.trans gcol))⟩
    · exact ⟨a1.trans (hbound _ (irow.2.2.1.trans grow)),
        a2.trans (hbound _ (icol.2.2.2.trans gcol))⟩
  have total : ∀ E ∈ ({C₂, D₂} : Set (r.Ω → ℕ)),
      (∀ i, condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 i) (fun ω => r.Y ω.1 i)
        (fun ω => (E ω.1, ω.2)) ≤ s ^ 2) →
      ∑ i, labelError r K E (labelVector K (rowChannel P K) (columnChannel P K)) i ≤
        (m + 1 : ℕ) * errorRate P κ s := by
    intro E hE hE2
    obtain ⟨sa, sb⟩ := sides E hE
    have hν := isLaw_blockLaw r h.channel
    have ha0 : ∀ i, 0 ≤ localInfo r Prod.fst E (fun _ => K) i / 2 := fun i =>
      div_nonneg (condMutualInfo_nonneg hν _ _ _) zero_le_two
    have hb0 : ∀ i, 0 ≤ localInfo r Prod.snd E (fun _ => K) i / 2 := fun i =>
      div_nonneg (condMutualInfo_nonneg hν _ _ _) zero_le_two
    have qa := sum_sqrt_le (fun i => localInfo r Prod.fst E (fun _ => K) i / 2) ha0
      (S := (m + 1 : ℕ) * (s * sideConstant P κ)) (by rw [← sum_div]; linarith)
    have qb := sum_sqrt_le (fun i => localInfo r Prod.snd E (fun _ => K) i / 2) hb0
      (S := (m + 1 : ℕ) * (s * sideConstant P κ)) (by rw [← sum_div]; linarith)
    rw [Nat.cast_add, Nat.cast_one, ← Nat.cast_succ] at qa qb
    rw [sqrt_square_mul hn.le] at qa qb
    have qr : ∀ i, √(condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 i) (fun ω => r.Y ω.1 i)
        (fun ω => (E ω.1, ω.2)) / 2) ≤ √(s ^ 2 / 2) := fun i =>
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hE2 i) zero_le_two)
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => coordinate_bound r hP h b₀ E i
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
    have qr' := sum_le_sum fun i (_ : i ∈ univ) => qr i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at qr'
    refine hsum.trans ?_
    unfold errorRate
    have hk : 0 ≤ 2 / κ := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) * (2 / κ * (2 * √(s ^ 2 / 2) + 4 * √(s * sideConstant P κ))) =
      2 / κ * (2 * ((m + 1 : ℕ) * √(s ^ 2 / 2)) + 2 * ((m + 1 : ℕ) * √(s * sideConstant P κ)) +
        2 * ((m + 1 : ℕ) * √(s * sideConstant P κ))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hk
    push_cast at qr' qa qb ⊢
    linarith
  have hr0 : ∀ i, 0 ≤ condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 i)
      (fun ω => r.Y ω.1 i) (fun ω => (C₂ ω.1, ω.2)) :=
    fun i => condMutualInfo_nonneg (isLaw_blockLaw r h.channel) _ _ _
  have hr1 : ∀ i, 0 ≤ condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 i)
      (fun ω => r.Y ω.1 i) (fun ω => (D₂ ω.1, ω.2)) :=
    fun i => condMutualInfo_nonneg (isLaw_blockLaw r h.channel) _ _ _
  exact ⟨total C₂ (Or.inl rfl) fun i => by linarith [hres i, hr1 i],
    total D₂ (Or.inr rfl) fun i => by linarith [hres i, hr0 i]⟩

end B0184
