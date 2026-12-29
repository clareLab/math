module

public import B0184.Rigidity.Chain
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem sum_sqrt_le {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {S : ℝ}
    (hS : ∑ i, x i ≤ S) : ∑ i, √(x i) ≤ √(n * S) := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => √(x i))
  simp only [sq_sqrt (hx _), card_univ, Fintype.card_fin] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (le_abs_self _).trans (Real.abs_le_sqrt (h.trans ?_))
  exact mul_le_mul_of_nonneg_left hS hn

theorem entropyModulus_mono {d : ℕ} {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ t) :
    entropyModulus d x ≤ entropyModulus d t := by
  have hμ : IsLaw (fun _ : Unit => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
  have := entropyModulus_average hμ d (x := fun _ => x) (fun _ => hx) (by simpa using h)
  simpa using this

theorem sum_entropyModulus {m : ℕ} (d : ℕ) (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) {t : ℝ}
    (ht : ∑ i, x i ≤ t) :
    ∑ i, entropyModulus d (x i) ≤ (m + 1 : ℕ) * entropyModulus d (t / (m + 1 : ℕ)) := by
  have hn : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hμ : IsLaw (fun _ : Fin (m + 1) => 1 / ((m + 1 : ℕ) : ℝ)) := by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := entropyModulus_average hμ d (x := x) hx (t := t / (m + 1 : ℕ)) (by
    rw [← mul_sum, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right ht hn.le)
  rw [← mul_sum, one_div_mul_eq_div, div_le_iff₀ hn] at h
  linarith

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B} {m : ℕ}
variable (r : Extension (power P (m + 1))) {K : A × B → V → ℝ} {κ : ℝ}

theorem blockGap_row (hP : IsLaw P) (h : FullChannel P K κ) {v : ℝ} (hv : |v| ≤ κ / 2)
    (C D : r.Ω → ℕ) :
    blockGap r (perturbed P K (rowChannel P K) v) C D ≤
      blockGap r K C D + (m + 1 : ℕ) * (12 * v ^ 2 / κ) := by
  have hc := mul_le_mul_of_nonneg_left (h.row_cost hP hv) (Nat.cast_nonneg (m + 1))
  unfold blockGap
  rw [h.optimal]
  linarith

theorem blockGap_column (hP : IsLaw P) (h : FullChannel P K κ) {v : ℝ} (hv : |v| ≤ κ / 2)
    (C D : r.Ω → ℕ) :
    blockGap r (columnPerturbed P K (columnChannel P K) v) C D ≤
      blockGap r K C D + (m + 1 : ℕ) * (12 * v ^ 2 / κ) := by
  have hc := mul_le_mul_of_nonneg_left (h.column_cost hP hv) (Nat.cast_nonneg (m + 1))
  unfold blockGap
  rw [h.optimal]
  linarith

theorem blockInfo_le_gap (hP : IsLaw P) {Kv : A × B → V → ℝ} (hKv : IsChannel Kv)
    (C D : r.Ω → ℕ) :
    blockInfo r Prod.fst C (fun _ => Kv) ≤ blockGap r Kv C D ∧
      blockInfo r Prod.snd C (fun _ => Kv) ≤ blockGap r Kv C D ∧
      blockInfo r Prod.fst D (fun _ => Kv) ≤ blockGap r Kv C D ∧
      blockInfo r Prod.snd D (fun _ => Kv) ≤ blockGap r Kv C D := by
  have ht := block_terms r hP hKv C D
  have hν := isLaw_blockLaw r hKv
  have n1 := condMutualInfo_nonneg hν (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
    (fun ω => (ω.2, C ω.1))
  have n2 := condMutualInfo_nonneg hν (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
    (fun ω => (ω.2, D ω.1))
  have n3 := condMutualInfo_nonneg hν (fun ω => C ω.1) (fun ω => D ω.1) (fun ω => ω.2)
  have n4 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => (r.X ω.1, r.Y ω.1))
    (fun ω => (C ω.1, D ω.1))
  have n5 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.X ω.1)
  have n6 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.Y ω.1)
  have n7 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.X ω.1)
  have n8 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.Y ω.1)
  have e5 : blockInfo r Prod.fst C (fun _ => Kv) =
      condMutualInfo (blockLaw r Kv) (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.X ω.1) := rfl
  have e6 : blockInfo r Prod.snd C (fun _ => Kv) =
      condMutualInfo (blockLaw r Kv) (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.Y ω.1) := rfl
  have e7 : blockInfo r Prod.fst D (fun _ => Kv) =
      condMutualInfo (blockLaw r Kv) (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.X ω.1) := rfl
  have e8 : blockInfo r Prod.snd D (fun _ => Kv) =
      condMutualInfo (blockLaw r Kv) (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.Y ω.1) := rfl
  rw [e5, e6, e7, e8]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem side_sum {S : Type} [Fintype S] (hP : IsLaw P) {proj : A × B → S}
    {Kv : A × B → V → ℝ} {s : S → V → ℝ} {v : ℝ} (hv0 : 0 < v)
    (hd : ThinningData P proj K Kv s (1 / (1 + v))) (E : r.Ω → ℕ) (b₀ : (A × B) × V) :
    ∑ k, localInfo r proj E (fun _ => K) k ≤ (1 + v) / v * blockInfo r proj E (fun _ => Kv) := by
  have h := thinning r proj E hP hd b₀
  have h1v : (1 : ℝ) + v ≠ 0 := (by linarith : (0 : ℝ) < 1 + v).ne'
  have hv1 := hv0.ne'
  have hp : 1 - 1 / (1 + v) = v / (1 + v) := by
    rw [eq_div_iff h1v, sub_mul, one_div_mul_cancel h1v]
    ring
  rw [hp] at h
  have hpos : 0 < v / (1 + v) := div_pos hv0 (by linarith)
  rw [show (1 + v) / v * blockInfo r proj E (fun _ => Kv) =
    blockInfo r proj E (fun _ => Kv) / (v / (1 + v)) by rw [div_div_eq_mul_div]; ring]
  rw [le_div_iff₀ hpos, mul_comm]
  exact h

end B0184
