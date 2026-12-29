module

public import B0188.ProP.RankTolerance
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0188

theorem exists_rank_truncation {p l : ℕ} (hp : 1 < p) {r : ℝ} (hl : r < l) :
    ∃ (a : ℕ) (α γ : ℝ), r < α ∧ 0 < γ ∧ ∀ n m : ℕ, a ≤ m →
      ∃ s i : ℕ, s + i + 1 = p ^ m ∧
        ((p ^ n * s * l : ℕ) : ℝ) = ((p ^ (n + m) : ℕ) : ℝ) * α ∧
        ((i + 1 : ℕ) : ℝ) = γ * ((p ^ m : ℕ) : ℝ) := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ((l : ℝ) / (l - r))
    (show (1 : ℝ) < p by exact_mod_cast hp)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpa : 0 < (p : ℝ) ^ a := by positivity
  refine ⟨a, ((p : ℝ) ^ a - 1) * l / (p : ℝ) ^ a, 1 / (p : ℝ) ^ a, ?_,
    by positivity, fun n m hm => ?_⟩
  · rw [lt_div_iff₀ hpa]
    rw [div_lt_iff₀ (sub_pos.mpr hl)] at ha
    linarith
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h₁ : 0 < p ^ a := by positivity
    have h₂ : 0 < p ^ b := by positivity
    refine ⟨(p ^ a - 1) * p ^ b, p ^ b - 1, ?_, ?_, ?_⟩
    · rw [Nat.add_assoc, Nat.sub_add_cancel h₂, pow_add, Nat.sub_mul, one_mul,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h₁)]
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h₁, Nat.cast_one,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, pow_add, pow_add]
      field_simp
    · rw [Nat.sub_add_cancel h₂, Nat.cast_pow, Nat.cast_pow, pow_add]
      field_simp

theorem truncated_rank_lt {w o q l : ℕ} {r α : ℝ} (ho : 0 < o) (hq : 0 < q)
    (hr : r < α) (hw : (w : ℝ) / o ≤ r) (hl : (l : ℝ) = q * α) : w * q < o * l := by
  have hh := (div_lt_iff₀ (show (0 : ℝ) < o by positivity)).mp (hw.trans_lt hr)
  have h := mul_lt_mul_of_pos_right hh (show (0 : ℝ) < q by positivity)
  have : (w : ℝ) * q < o * (l : ℝ) := by rw [hl]; linarith only [h]
  exact_mod_cast this

theorem normalized_cyclic_rank_le {w o u d B b i s y δ q l : ℕ} {r α η γ : ℝ}
    (ho : 0 < o) (hu : 0 < u) (hb : 0 < B) (hq : 0 < q)
    (hα : 0 ≤ α) (ha : r < α) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hl : (l : ℝ) = q * α) (he : ((i + 1 : ℕ) : ℝ) = γ * ((s + i + 1 : ℕ) : ℝ))
    (hcard : u = (s + i + 1) * B)
    (h₁ : r - η ≤ (b : ℝ) / B) (h₂ : (b : ℝ) / B ≤ (d : ℝ) / u)
    (h₃ : (d : ℝ) / u ≤ (w : ℝ) / o) (h₄ : (w : ℝ) / o ≤ r)
    (hδ : (o * l - w * q) * δ ≤ (w * u - o * d) * l)
    (ht : (i + 1) * y + s * b ≤ δ + d) :
    (y : ℝ) / B ≤ r + ((α / (α - r) + 1) / γ) * η := by
  have hB : (0 : ℝ) < B := by positivity
  have hU : (0 : ℝ) < u := by positivity
  have hO : (0 : ℝ) < o := by positivity
  have hw : w * q ≤ o * l := (truncated_rank_lt ho hq ha h₄ hl).le
  have hd : o * d ≤ w * u := by
    rw [mul_comm]
    exact_mod_cast (div_le_div_iff₀ hU hO).mp h₃
  have hs := Nat.cast_le (α := ℝ) |>.mpr hδ
  rw [Nat.cast_mul, Nat.cast_mul (w * u - o * d), Nat.cast_sub hw, Nat.cast_sub hd] at hs
  push_cast at hs
  have h₅ := dimension_gap_le hO (show (0 : ℝ) < q by positivity) hU.le hα ha hl h₄
    ((le_div_iff₀ hU).mp (h₁.trans h₂)) (Nat.cast_nonneg δ) hs
  refine cyclic_rank_le (i := ((i + 1 : ℕ) : ℝ)) (s := (s : ℝ)) hB (by positivity) hγ
    ?_ ?_ (by positivity) hη ((div_le_iff₀ hU).mp (h₃.trans h₄)) ((le_div_iff₀ hB).mp h₁)
    h₅ ?_
  · rw [Nat.add_assoc] at hcard
    exact_mod_cast hcard
  · rw [Nat.add_assoc, Nat.cast_add s] at he
    exact he
  · exact_mod_cast ht

end B0188
