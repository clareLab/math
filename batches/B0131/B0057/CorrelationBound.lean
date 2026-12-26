module

public import B0057.Cube.Grouping
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

namespace B0057

open Finset Function
open scoped BigOperators ComplexConjugate

section Differences

variable {X : Type*} [AddCommGroup X]

theorem fwdDiff_fwdDiff_comm (u v : X) (H : X → UnitAddCircle) :
    fwdDiff u (fwdDiff v H) = fwdDiff v (fwdDiff u H) := by
  funext w
  simp only [fwdDiff]
  rw [add_right_comm w u v]
  abel

theorem fwdDiff_iter_comm (u v : X) (a b : ℕ) (H : X → UnitAddCircle) :
    (fwdDiff u)^[a] ((fwdDiff v)^[b] H) = (fwdDiff v)^[b] ((fwdDiff u)^[a] H) :=
  Function.Commute.iterate_iterate (fun H => fwdDiff_fwdDiff_comm u v H) a b H

theorem fin_append_const_apply {i j : ℕ} {α : Type*} (u v : α) (l : Fin (i + j)) :
    Fin.append (fun _ : Fin i => u) (fun _ : Fin j => v) l = if (l : ℕ) < i then u else v := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · rw [Fin.append_left]
    split_ifs with h
    · rfl
    · simp at h
  · rw [Fin.append_right]
    split_ifs with h
    · simp at h
    · rfl

theorem sum_fin_append_const {i j : ℕ} (u v : X) (E : Finset (Fin (i + j))) :
    ∑ l ∈ E, Fin.append (fun _ : Fin i => u) (fun _ : Fin j => v) l =
      (E.filter fun l : Fin (i + j) => (l : ℕ) < i).card • u +
        (E.filter fun l : Fin (i + j) => ¬(l : ℕ) < i).card • v := by
  simp only [fin_append_const_apply]
  rw [sum_ite, sum_const, sum_const]

theorem cubeDiff_fin_append_const {i j : ℕ} (u v : X) (Θ : X → UnitAddCircle) (w : X) :
    Statements.cubeDiff Θ (Fin.append (fun _ : Fin i => u) (fun _ : Fin j => v)) w =
      (fwdDiff u)^[i] ((fwdDiff v)^[j] Θ) w := by
  rw [cubeDiff_append, fwdDiff_iter_eq_cubeDiff]
  congr 1
  funext y
  rw [fwdDiff_iter_eq_cubeDiff]

theorem sum_range_succ_eq_add_sum_Ico {M : Type*} [AddCommMonoid M] (f : ℕ → M) {p : ℕ}
    (hp : 1 ≤ p) : ∑ m ∈ range (p + 1), f m = f 0 + ∑ m ∈ Ico 1 p, f m + f p := by
  rw [range_eq_Ico, sum_Ico_succ_top (Nat.zero_le p), sum_eq_sum_Ico_succ_bot (by omega)]

end Differences

section Deviations

variable {X : Type*} [AddCommGroup X] [Fintype X]

theorem deviation_fwdDiff_iter_le (F : ℕ → AddSubgroup X) (hF : Antitone F) (hF0 : F 0 = ⊤)
    {s i j ja jb : ℕ} (hja : 1 ≤ ja) (hjb : 1 ≤ jb) (hv : i + j ≤ s)
    (hs : s ≤ i * ja + j * jb) (Θ : X → UnitAddCircle) (D : X → X) (hD : ∀ w, D w ∈ F ja)
    {v : X} (hvF : v ∈ F jb) (hinj : ∀ m n : ℕ, Injective fun w => w + (m • D w + n • v)) :
    deviation (fun w => (fwdDiff (D w))^[i] ((fwdDiff v)^[j] Θ) w) ≤
      2 ^ s * cubeDeviation F s Θ := by
  have h := expect_norm_cubeDiff_le_cubeDeviation F hF hF0
    (Fin.append (fun _ : Fin i => ja) (fun _ : Fin j => jb))
    (fun l => by
      rw [fin_append_const_apply]
      split_ifs
      · exact hja
      · exact hjb) hv
    (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
      linarith) Θ
    (fun w => Fin.append (fun _ : Fin i => D w) (fun _ : Fin j => v))
    (fun w l => by
      simp only [fin_append_const_apply]
      split_ifs
      · exact hD w
      · exact hvF)
    (fun E => by
      simp only [sum_fin_append_const]
      exact hinj _ _)
  simp only [cubeDiff_fin_append_const] at h
  exact h

omit [AddCommGroup X] in
theorem deviation_iterate_le (g : ℕ → X → UnitAddCircle)
    (hg : ∀ l, deviation (g (l + 1)) ≤ 2 * deviation (g l)) (l t : ℕ) :
    deviation (g (l + t)) ≤ 2 ^ t * deviation (g l) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc]
    calc deviation (g (l + t + 1)) ≤ 2 * deviation (g (l + t)) := hg _
      _ ≤ 2 * (2 ^ t * deviation (g l)) := by linarith
      _ = 2 ^ (t + 1) * deviation (g l) := by ring

omit [AddCommGroup X] in
theorem deviation_const (c : UnitAddCircle) [Nonempty X] :
    deviation (fun _ : X => c) = ‖(AddCircle.toCircle c : ℂ) - 1‖ :=
  Fintype.expect_const _

end Deviations

theorem exists_deviation_nsmul_le (p : ℕ) [hp : Fact p.Prime] :
    ∀ n j : ℕ, 1 ≤ j → 2 * p ≤ j + n → ∃ K : ℝ, ∀ (Y : Type) [Fintype Y]
      (g : ℕ → Y → UnitAddCircle), (∀ l, deviation (g (l + 1)) ≤ 2 * deviation (g l)) →
      (∀ l w, ∑ m ∈ range (p + 1), p.choose m • g (m + l) w = g l w) →
      deviation (fun w => p • g j w) ≤ K * deviation (g p) := by
  have hp2 := hp.out.two_le
  have hdirect : ∀ j, p ≤ j → ∀ (Y : Type) [Fintype Y] (g : ℕ → Y → UnitAddCircle),
      (∀ l, deviation (g (l + 1)) ≤ 2 * deviation (g l)) →
      deviation (fun w => p • g j w) ≤ (p * 2 ^ (j - p) : ℝ) * deviation (g p) := by
    intro j hj Y _ g hg
    have h1 := deviation_nsmul_le (g j) p
    have h2 := deviation_iterate_le g hg p (j - p)
    rw [Nat.add_sub_cancel' hj] at h2
    calc deviation (fun w => p • g j w) ≤ p * deviation (g j) := h1
      _ ≤ p * (2 ^ (j - p) * deviation (g p)) := by gcongr
      _ = (p * 2 ^ (j - p) : ℝ) * deviation (g p) := by ring
  intro n
  induction n with
  | zero =>
    intro j _ hj
    exact ⟨_, fun Y _ g hg _ => hdirect j (by omega) Y g hg⟩
  | succ n ih =>
    intro j hj1 hjn
    by_cases hpj : p ≤ j
    · exact ⟨_, fun Y _ g hg _ => hdirect j hpj Y g hg⟩
    have ih' : ∀ m : ℕ, ∃ K : ℝ, 2 ≤ m → ∀ (Y : Type) [Fintype Y]
        (g : ℕ → Y → UnitAddCircle), (∀ l, deviation (g (l + 1)) ≤ 2 * deviation (g l)) →
        (∀ l w, ∑ m ∈ range (p + 1), p.choose m • g (m + l) w = g l w) →
        deviation (fun w => p • g (m + (j - 1)) w) ≤ K * deviation (g p) := by
      intro m
      by_cases hm : 2 ≤ m
      · obtain ⟨K, hK⟩ := ih (m + (j - 1)) (by omega) (by omega)
        exact ⟨K, fun _ => hK⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose Km hKm using ih'
    refine ⟨2 ^ (j - 1) + ∑ m ∈ Ico 2 p, ((p.choose m / p : ℕ) : ℝ) * Km m,
      fun Y _ g hg hbin => ?_⟩
    have hdvd : ∀ m ∈ Ico 2 p, p.choose m = p * (p.choose m / p) := fun m hm =>
      (Nat.mul_div_cancel' (hp.out.dvd_choose_self (by have := (mem_Ico.1 hm).1; omega)
        (mem_Ico.1 hm).2)).symm
    have hrel : ∀ w, p • g j w = -(g (p + (j - 1)) w + ∑ m ∈ Ico 2 p,
        (p.choose m / p) • (p • g (m + (j - 1)) w)) := by
      intro w
      have h := hbin (j - 1) w
      rw [sum_range_succ_eq_add_sum_Ico _ (by omega), Nat.choose_zero_right, one_smul,
        zero_add, sum_eq_sum_Ico_succ_bot (by omega), Nat.choose_one_right,
        Nat.choose_self, one_smul] at h
      have h' : p • g (1 + (j - 1)) w + ∑ m ∈ Ico 2 p, p.choose m • g (m + (j - 1)) w +
          g (p + (j - 1)) w = 0 := by
        have := sub_eq_zero.2 h
        rw [← this]
        abel
      rw [show 1 + (j - 1) = j by omega] at h'
      have hs : ∑ m ∈ Ico 2 p, p.choose m • g (m + (j - 1)) w =
          ∑ m ∈ Ico 2 p, (p.choose m / p) • (p • g (m + (j - 1)) w) := by
        refine sum_congr rfl fun m hm => ?_
        rw [smul_smul, mul_comm, ← hdvd m hm]
      rw [hs] at h'
      rw [eq_neg_iff_add_eq_zero, ← h']
      abel
    have hA := deviation_iterate_le g hg p (j - 1)
    calc deviation (fun w => p • g j w)
        = deviation (fun w => g (p + (j - 1)) w + ∑ m ∈ Ico 2 p,
            (p.choose m / p) • (p • g (m + (j - 1)) w)) := by
          simp only [hrel]
          exact deviation_neg _
      _ ≤ deviation (g (p + (j - 1))) + ∑ m ∈ Ico 2 p,
            deviation (fun w => (p.choose m / p) • (p • g (m + (j - 1)) w)) :=
          (deviation_add_le _ _).trans (add_le_add le_rfl (deviation_sum_le _ _))
      _ ≤ 2 ^ (j - 1) * deviation (g p) + ∑ m ∈ Ico 2 p,
            ((p.choose m / p : ℕ) : ℝ) * (Km m * deviation (g p)) := by
          refine add_le_add hA (sum_le_sum fun m hm => ?_)
          refine (deviation_nsmul_le _ _).trans ?_
          gcongr
          exact hKm m (mem_Ico.1 hm).1 Y g hg hbin
      _ = (2 ^ (j - 1) + ∑ m ∈ Ico 2 p, ((p.choose m / p : ℕ) : ℝ) * Km m) *
            deviation (g p) := by
          rw [add_mul, sum_mul]
          congr 1
          refine sum_congr rfl fun m _ => ?_
          ring

def CubeCorrelationBound (p k a b : ℕ) (C : ℝ) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Fintype X] (F : ℕ → AddSubgroup X), Antitone F →
    F 1 = ⊤ → ∀ (Θ : X → UnitAddCircle) (f₀ : X → ℂ) (z β : X) (K : AddSubgroup X)
    (δ : X → X) (y : X → ZMod p), (∀ w, ‖f₀ w‖ = 1) → z ∈ F k → β ∈ F b → p • β = 0 →
    β ∈ K → (∀ w, δ w ∈ F a) → (∀ w, δ w ∈ K) → (∀ w κ, κ ∈ K → δ (w + κ) = δ w) →
    (∀ w, y (w + β) = y w + 1) →
    (∀ w, f₀ (w + z) = (AddCircle.toCircle (toCircle p 1) : ℂ) * f₀ w) →
    (∀ w, Θ (w + p • δ w) = Θ (w + (y w).val • z)) →
    ‖𝔼 w, f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)‖ ≤ C * cubeDeviation F (k + 1) Θ

theorem exists_cubeCorrelationBound (p k a b : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) :
    ∃ C : ℝ, 0 ≤ C ∧ CubeCorrelationBound p k a b C := by
  have hp2 := hp.out.two_le
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨K₁, hK₁⟩ := exists_deviation_nsmul_le p (2 * p) 1 le_rfl (by omega)
  obtain ⟨K₂, hK₂0, hK₁₂⟩ : ∃ K₂ : ℝ, 0 ≤ K₂ ∧ K₁ ≤ K₂ :=
    ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 2 ^ p * 2 ^ (k + 1) + ∑ i ∈ Ico 1 p,
      ((p.choose i / p : ℕ) : ℝ) * (K₂ * (2 ^ (i - 1) * (2 ^ p * 2 ^ (k + 1)))) := ⟨_, rfl⟩
  have hC₅0 : 0 ≤ C₅ := by
    rw [hC₅]
    exact add_nonneg (by positivity) (sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK₂0 (by positivity)))
  refine ⟨p * (C₅ + 4 * p ^ 2 * 2 ^ (k + 1)),
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hC₅0 (by positivity)), ?_⟩
  intro X _ _ F hF hF1 Θ f₀ z β K δ y hf₀ hz hβ hpβ hβK hδa hδK hδ hy hH1 hH2
  have hF0 : F 0 = ⊤ := by
    apply top_unique
    rw [← hF1]
    exact hF (Nat.zero_le 1)
  have hdev0 : 0 ≤ cubeDeviation F (k + 1) Θ := cubeDeviation_nonneg _ _ _
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = 2 ^ (k + 1) * cubeDeviation F (k + 1) Θ := ⟨_, rfl⟩
  have hε₁0 : 0 ≤ ε₁ := by
    rw [hε₁]
    exact mul_nonneg (by positivity) hdev0
  have hinj : ∀ m n : ℕ, Injective fun w => w + (m • δ w + n • β) := by
    intro m n w w' (h : w + (m • δ w + n • β) = w' + (m • δ w' + n • β))
    have hκ : w' - w ∈ K := by
      have e : w' - w = m • δ w - m • δ w' := by
        calc w' - w = (w' + (m • δ w' + n • β)) - (m • δ w' + n • β) - w := by abel
          _ = (w + (m • δ w + n • β)) - (m • δ w' + n • β) - w := by rw [h]
          _ = m • δ w - m • δ w' := by abel
      rw [e]
      exact K.sub_mem (K.nsmul_mem (hδK w) m) (K.nsmul_mem (hδK w') m)
    have h1 : δ w' = δ w := by
      have := hδ w (w' - w) hκ
      simpa using this
    rw [h1] at h
    exact add_right_cancel h
  obtain ⟨φ, hφ⟩ : ∃ φ : X → UnitAddCircle, ∀ w, φ w = Θ (w + z) - Θ w := ⟨_, fun _ => rfl⟩
  have h1 : ∀ v : X, deviation (fun w => φ (w + v) - φ w) ≤ ε₁ := by
    intro v
    have := deviation_fwdDiff_iter_le F hF hF0 (s := k + 1) (i := 1) (j := 1) (ja := 1)
      (jb := k) le_rfl hk (by omega) (by omega) Θ (fun _ => v)
      (fun _ => by rw [hF1]; exact AddSubgroup.mem_top v) hz (fun m n => add_left_injective _)
    have e : (fun w => φ (w + v) - φ w) = fun w => (fwdDiff v)^[1] ((fwdDiff z)^[1] Θ) w := by
      funext w
      simp only [Function.iterate_one, fwdDiff, hφ]
    rw [e, hε₁]
    exact this
  have h1' : 𝔼 w', 𝔼 w, ‖(AddCircle.toCircle (φ w - φ w') : ℂ) - 1‖ ≤ ε₁ := by
    have hv : 𝔼 v, deviation (fun w => φ (w + v) - φ w) ≤ ε₁ := by
      calc 𝔼 v, deviation (fun w => φ (w + v) - φ w) ≤ 𝔼 _v : X, ε₁ :=
            Finset.expect_le_expect fun v _ => h1 v
        _ = ε₁ := Fintype.expect_const _
    refine Eq.trans_le ?_ hv
    calc 𝔼 w', 𝔼 w, ‖(AddCircle.toCircle (φ w - φ w') : ℂ) - 1‖
        = 𝔼 w', 𝔼 w, ‖(AddCircle.toCircle (φ w' - φ w) : ℂ) - 1‖ := by
          refine Finset.expect_congr rfl fun w' _ => Finset.expect_congr rfl fun w _ => ?_
          rw [← norm_toCircle_neg_sub_one, neg_sub]
      _ = 𝔼 w, 𝔼 w', ‖(AddCircle.toCircle (φ w' - φ w) : ℂ) - 1‖ := Finset.expect_comm _ _ _
      _ = 𝔼 w, 𝔼 v, ‖(AddCircle.toCircle (φ (w + v) - φ w) : ℂ) - 1‖ := by
          refine Finset.expect_congr rfl fun w _ => ?_
          exact (Fintype.expect_equiv (Equiv.addLeft w) _ _ fun v => rfl).symm
      _ = 𝔼 v, 𝔼 w, ‖(AddCircle.toCircle (φ (w + v) - φ w) : ℂ) - 1‖ :=
          Finset.expect_comm _ _ _
  obtain ⟨w', hw'⟩ : ∃ w', 𝔼 w, ‖(AddCircle.toCircle (φ w - φ w') : ℂ) - 1‖ ≤ ε₁ := by
    obtain ⟨w', -, h⟩ := Finset.exists_le_of_expect_le_expect (s := univ) (f := fun _ => ε₁)
      (g := fun w' => 𝔼 w, ‖(AddCircle.toCircle (φ w - φ w') : ℂ) - 1‖) univ_nonempty
      (by rw [Finset.expect_const univ_nonempty]; exact h1')
    exact ⟨w', h⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖(AddCircle.toCircle (φ w' - toCircle p 1) : ℂ) - 1‖ :=
    ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = 𝔼 w, f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) := ⟨_, rfl⟩
  have hAB : A = (AddCircle.toCircle (toCircle p 1) : ℂ) * 𝔼 w,
      f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) * conj (AddCircle.toCircle (φ w) : ℂ) := by
    rw [hA, show (𝔼 w, f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)) =
      𝔼 w, f₀ (w + z) * conj (AddCircle.toCircle (Θ (w + z)) : ℂ) from
      (expect_add_right (fun w => f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)) z).symm,
      Finset.mul_expect]
    refine Finset.expect_congr rfl fun w _ => ?_
    rw [hH1 w, show Θ (w + z) = Θ w + φ w by rw [hφ]; abel, coe_toCircle_add, map_mul]
    ring
  have hB : ‖(𝔼 w, f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) *
      conj (AddCircle.toCircle (φ w) : ℂ)) - conj (AddCircle.toCircle (φ w') : ℂ) * A‖ ≤ ε₁ := by
    rw [hA, Finset.mul_expect, ← Finset.expect_sub_distrib]
    refine (RCLike.norm_expect_le (K := ℝ)).trans
      ((Finset.expect_le_expect fun w _ => ?_).trans hw')
    have e : f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) * conj (AddCircle.toCircle (φ w) : ℂ) -
        conj (AddCircle.toCircle (φ w') : ℂ) * (f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)) =
        (f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ)) *
          conj ((AddCircle.toCircle (φ w) : ℂ) - AddCircle.toCircle (φ w')) := by
      rw [map_sub]
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_conj, hf₀, norm_toCircle, one_mul, one_mul,
      Complex.norm_conj, norm_toCircle_sub]
  have h2 : ‖A‖ * r ≤ ε₁ := by
    have hω : conj (AddCircle.toCircle (toCircle p 1) : ℂ) *
        (AddCircle.toCircle (toCircle p 1) : ℂ) = 1 := by
      rw [mul_comm]
      exact mul_conj_toCircle _
    have e1 : ‖A‖ * r = ‖conj (AddCircle.toCircle (φ w') : ℂ) * A -
        conj (AddCircle.toCircle (toCircle p 1) : ℂ) * A‖ := by
      rw [← sub_mul, norm_mul, ← map_sub, Complex.norm_conj, hr, ← norm_toCircle_sub, mul_comm]
    have e2 : conj (AddCircle.toCircle (toCircle p 1) : ℂ) * A = 𝔼 w,
        f₀ w * conj (AddCircle.toCircle (Θ w) : ℂ) * conj (AddCircle.toCircle (φ w) : ℂ) := by
      rw [hAB, ← mul_assoc, hω, one_mul]
    rw [e1, e2, norm_sub_rev]
    exact hB
  have h3 : ∀ m : ℕ, deviation (fun w => Θ (w + m • z) - Θ w - m • toCircle p 1) ≤
      m * (ε₁ + r) := by
    intro m
    induction m with
    | zero => simp [deviation]
    | succ m ih =>
      have heq : ∀ w, Θ (w + (m + 1) • z) - Θ w - (m + 1) • toCircle p 1 =
          (Θ ((w + z) + m • z) - Θ (w + z) - m • toCircle p 1) +
            ((φ w - φ w') + (φ w' - toCircle p 1)) := by
        intro w
        rw [hφ w, succ_nsmul, succ_nsmul, show w + (m • z + z) = w + z + m • z by abel]
        abel
      calc deviation (fun w => Θ (w + (m + 1) • z) - Θ w - (m + 1) • toCircle p 1)
          = deviation (fun w => (Θ ((w + z) + m • z) - Θ (w + z) - m • toCircle p 1) +
            ((φ w - φ w') + (φ w' - toCircle p 1))) := by simp only [heq]
        _ ≤ deviation (fun w => Θ ((w + z) + m • z) - Θ (w + z) - m • toCircle p 1) +
            deviation (fun w => (φ w - φ w') + (φ w' - toCircle p 1)) := deviation_add_le _ _
        _ ≤ m * (ε₁ + r) + (ε₁ + r) := by
          refine add_le_add ?_ ?_
          · exact (deviation_comp_bijective (fun w => Θ (w + m • z) - Θ w - m • toCircle p 1)
              (Equiv.addRight z).bijective).trans_le ih
          · refine (deviation_add_le _ _).trans (add_le_add hw' (le_of_eq ?_))
            rw [hr]
            exact deviation_const _
        _ = (m + 1 : ℕ) * (ε₁ + r) := by push_cast; ring
  have hι : ∀ w, toCircle p (y w) = (y w).val • toCircle p 1 := fun w => by
    rw [← toCircle_mul, mul_one]
  obtain ⟨γ, hγ⟩ : ∃ γ : X → UnitAddCircle, ∀ w,
      γ w = Θ (w + p • δ w) - Θ w - toCircle p (y w) := ⟨_, fun _ => rfl⟩
  have h3' : deviation γ ≤ p * p * (ε₁ + r) := by
    have hpt : ∀ w, ‖(AddCircle.toCircle (γ w) : ℂ) - 1‖ ≤ ∑ m ∈ range p,
        ‖(AddCircle.toCircle (Θ (w + m • z) - Θ w - m • toCircle p 1) : ℂ) - 1‖ := by
      intro w
      rw [hγ w, hH2 w, hι w]
      exact single_le_sum (f := fun m : ℕ =>
        ‖(AddCircle.toCircle (Θ (w + m • z) - Θ w - m • toCircle p 1) : ℂ) - 1‖)
        (fun m _ => norm_nonneg _) (mem_range.2 (ZMod.val_lt (y w)))
    calc deviation γ ≤ 𝔼 w, ∑ m ∈ range p,
          ‖(AddCircle.toCircle (Θ (w + m • z) - Θ w - m • toCircle p 1) : ℂ) - 1‖ :=
          Finset.expect_le_expect fun w _ => hpt w
      _ = ∑ m ∈ range p, deviation (fun w => Θ (w + m • z) - Θ w - m • toCircle p 1) :=
          Finset.expect_sum_comm _ _ _
      _ ≤ ∑ m ∈ range p, (p : ℝ) * (ε₁ + r) := sum_le_sum fun m hm =>
          (h3 m).trans (by gcongr; exact_mod_cast (mem_range.1 hm).le)
      _ = p * p * (ε₁ + r) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : X → UnitAddCircle, ∀ w,
      Φ w = Θ (w + β + p • δ w) - Θ (w + β) - Θ (w + p • δ w) + Θ w := ⟨_, fun _ => rfl⟩
  have h4 : deviation (fun w => Φ w - toCircle p 1) ≤ 2 * (p * p * (ε₁ + r)) := by
    have e : ∀ w, Φ w - toCircle p 1 = γ (w + β) - γ w := by
      intro w
      rw [hΦ w, hγ, hγ, hδ w β hβK, hy w, toCircle_add, add_right_comm w β]
      abel
    calc deviation (fun w => Φ w - toCircle p 1) = deviation (fun w => γ (w + β) - γ w) := by
          simp only [e]
      _ ≤ deviation (fun w => γ (w + β)) + deviation γ := deviation_sub_le _ _
      _ = deviation γ + deviation γ :=
          congrArg (· + _) (deviation_comp_bijective γ (Equiv.addRight β).bijective)
      _ ≤ 2 * (p * p * (ε₁ + r)) := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → X → UnitAddCircle, ∀ i j w,
      G i j w = (fwdDiff (δ w))^[i] ((fwdDiff β)^[j] Θ) w := ⟨_, fun _ _ _ => rfl⟩
  have hC1 : ∀ i j w, G (i + 1) j w = G i j (w + δ w) - G i j w := by
    intro i j w
    rw [hG, hG, hG, hδ w (δ w) (hδK w), Function.iterate_succ_apply']
    rfl
  have hC2 : ∀ i j w, G i (j + 1) w = G i j (w + β) - G i j w := by
    intro i j w
    have hc := congrFun (fwdDiff_iter_comm (δ w) β i 1 ((fwdDiff β)^[j] Θ)) w
    simp only [Function.iterate_one] at hc
    rw [hG, hG, hG, hδ w β hβK, Function.iterate_succ_apply', hc]
    rfl
  have hbijδ : Bijective fun w => w + δ w := Finite.injective_iff_bijective.1 (by
    intro w w' h
    exact hinj 1 0 (by simpa using h))
  have hD1 : ∀ i j, deviation (G (i + 1) j) ≤ 2 * deviation (G i j) := by
    intro i j
    calc deviation (G (i + 1) j) = deviation (fun w => G i j (w + δ w) - G i j w) := by
          rw [funext (hC1 i j)]
      _ ≤ deviation (fun w => G i j (w + δ w)) + deviation (G i j) := deviation_sub_le _ _
      _ = deviation (G i j) + deviation (G i j) :=
          congrArg (· + _) (deviation_comp_bijective (G i j) hbijδ)
      _ = 2 * deviation (G i j) := by ring
  have hD2 : ∀ i j, deviation (G i (j + 1)) ≤ 2 * deviation (G i j) := by
    intro i j
    calc deviation (G i (j + 1)) = deviation (fun w => G i j (w + β) - G i j w) := by
          rw [funext (hC2 i j)]
      _ ≤ deviation (fun w => G i j (w + β)) + deviation (G i j) := deviation_sub_le _ _
      _ = deviation (G i j) + deviation (G i j) :=
          congrArg (· + _) (deviation_comp_bijective (G i j) (Equiv.addRight β).bijective)
      _ = 2 * deviation (G i j) := by ring
  have hR2 : ∀ i l w, ∑ m ∈ range (p + 1), p.choose m • G i (m + l) w = G i l w := by
    intro i l w
    have hc : ∀ n, G i n w = (fwdDiff β)^[n] ((fwdDiff (δ w))^[i] Θ) w := fun n => by
      rw [hG, fwdDiff_iter_comm]
    have hN := shift_eq_sum_fwdDiff_iter β ((fwdDiff β)^[l] ((fwdDiff (δ w))^[i] Θ)) p w
    rw [hpβ, add_zero] at hN
    simp only [hc, Function.iterate_add_apply]
    exact hN.symm
  have hpG : ∀ i, deviation (fun w => p • G i 1 w) ≤ K₂ * deviation (G i p) := fun i =>
    (hK₁ X (G i) (hD2 i) (hR2 i)).trans
      (mul_le_mul_of_nonneg_right hK₁₂ (deviation_nonneg _))
  have hmin1 : k + 1 ≤ min p k * a + 1 * b := by
    rcases le_total p k with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      nlinarith
  have hmin2 : k + 1 ≤ 1 * a + min p k * b := by
    rcases le_total p k with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      nlinarith
  have hB1 : deviation (G (min p k) 1) ≤ ε₁ := by
    have := deviation_fwdDiff_iter_le F hF hF0 (s := k + 1) (i := min p k) (j := 1) ha hb
      (by omega) hmin1 Θ δ hδa hβ hinj
    rw [funext (hG (min p k) 1), hε₁]
    exact this
  have hB2 : deviation (G 1 (min p k)) ≤ ε₁ := by
    have := deviation_fwdDiff_iter_le F hF hF0 (s := k + 1) (i := 1) (j := min p k) ha hb
      (by omega) hmin2 Θ δ hδa hβ hinj
    rw [funext (hG 1 (min p k)), hε₁]
    exact this
  have hGp1 : deviation (G p 1) ≤ 2 ^ p * ε₁ := by
    have := deviation_iterate_le (fun i => G i 1) (fun i => hD1 i 1) (min p k) (p - min p k)
    simp only [show min p k + (p - min p k) = p by omega] at this
    refine this.trans ?_
    calc (2 : ℝ) ^ (p - min p k) * deviation (G (min p k) 1) ≤ 2 ^ (p - min p k) * ε₁ := by
          gcongr
      _ ≤ 2 ^ p * ε₁ := by
          gcongr
          · norm_num
          · omega
  have hG1p : deviation (G 1 p) ≤ 2 ^ p * ε₁ := by
    have := deviation_iterate_le (fun j => G 1 j) (fun j => hD2 1 j) (min p k) (p - min p k)
    simp only [show min p k + (p - min p k) = p by omega] at this
    refine this.trans ?_
    calc (2 : ℝ) ^ (p - min p k) * deviation (G 1 (min p k)) ≤ 2 ^ (p - min p k) * ε₁ := by
          gcongr
      _ ≤ 2 ^ p * ε₁ := by
          gcongr
          · norm_num
          · omega
  have hΦG : ∀ w, Φ w = G p 1 w + ∑ i ∈ Ico 1 p, (p.choose i / p) • (p • G i 1 w) := by
    intro w
    have hN := shift_eq_sum_fwdDiff_iter (δ w) ((fwdDiff β)^[1] Θ) p w
    rw [sum_range_succ_eq_add_sum_Ico _ (by omega), Nat.choose_zero_right, one_smul,
      Nat.choose_self, one_smul, Function.iterate_zero_apply] at hN
    have e1 : Φ w = (fwdDiff β)^[1] Θ (w + p • δ w) - (fwdDiff β)^[1] Θ w := by
      rw [hΦ w]
      simp only [Function.iterate_one, fwdDiff]
      rw [add_right_comm w (p • δ w) β]
      abel
    have e2 : ∀ i ∈ Ico 1 p, p.choose i • (fwdDiff (δ w))^[i] ((fwdDiff β)^[1] Θ) w =
        (p.choose i / p) • (p • G i 1 w) := by
      intro i hi
      rw [hG, smul_smul, mul_comm, Nat.mul_div_cancel' (hp.out.dvd_choose_self
        (by have := (mem_Ico.1 hi).1; omega) (mem_Ico.1 hi).2)]
    rw [e1, hN, hG, sum_congr rfl e2]
    abel
  have h5 : deviation Φ ≤ C₅ * cubeDeviation F (k + 1) Θ := by
    have hGip : ∀ i ∈ Ico 1 p, deviation (fun w => (p.choose i / p) • (p • G i 1 w)) ≤
        ((p.choose i / p : ℕ) : ℝ) * (K₂ * (2 ^ (i - 1) * (2 ^ p * ε₁))) := by
      intro i hi
      refine (deviation_nsmul_le _ _).trans ?_
      gcongr
      refine (hpG i).trans ?_
      gcongr
      have := deviation_iterate_le (fun i => G i p) (fun i => hD1 i p) 1 (i - 1)
      simp only [show 1 + (i - 1) = i by have := (mem_Ico.1 hi).1; omega] at this
      exact this.trans (by gcongr)
    calc deviation Φ = deviation (fun w => G p 1 w + ∑ i ∈ Ico 1 p,
          (p.choose i / p) • (p • G i 1 w)) := by rw [funext hΦG]
      _ ≤ deviation (G p 1) + ∑ i ∈ Ico 1 p,
          deviation (fun w => (p.choose i / p) • (p • G i 1 w)) :=
          (deviation_add_le _ _).trans (add_le_add le_rfl (deviation_sum_le _ _))
      _ ≤ 2 ^ p * ε₁ + ∑ i ∈ Ico 1 p,
          ((p.choose i / p : ℕ) : ℝ) * (K₂ * (2 ^ (i - 1) * (2 ^ p * ε₁))) :=
          add_le_add hGp1 (sum_le_sum hGip)
      _ = C₅ * cubeDeviation F (k + 1) Θ := by
          rw [hC₅, hε₁, add_mul, sum_mul]
          congr 1
          · ring
          · exact sum_congr rfl fun i _ => by ring
  have h6 : 4 / (p : ℝ) ≤ deviation Φ + deviation (fun w => Φ w - toCircle p 1) := by
    have hθ : toCircle p 1 = (((1 : ℝ) / p : ℝ) : UnitAddCircle) := by
      rw [toCircle, ZMod.val_one, Nat.cast_one]
    have h4p := four_div_le_norm_toCircle_sub_one hp2
    rw [← hθ] at h4p
    refine h4p.trans ?_
    rw [deviation, deviation, ← Finset.expect_add_distrib]
    calc ‖(AddCircle.toCircle (toCircle p 1) : ℂ) - 1‖ =
          𝔼 _w : X, ‖(AddCircle.toCircle (toCircle p 1) : ℂ) - 1‖ :=
          (Fintype.expect_const _).symm
      _ ≤ _ := Finset.expect_le_expect fun w _ => by
          have := norm_toCircle_sub_sub_one_le (Φ w) (Φ w - toCircle p 1)
          rwa [sub_sub_cancel] at this
  have hA1 : ‖A‖ ≤ 1 := by
    rw [hA]
    refine norm_expect_le_one _ fun w => ?_
    rw [norm_mul, Complex.norm_conj, hf₀, norm_toCircle, one_mul]
  have hQ : ‖A‖ * (4 / p) ≤ (C₅ + 4 * p ^ 2 * 2 ^ (k + 1)) * cubeDeviation F (k + 1) Θ := by
    have ha' : ‖A‖ * (4 / p) ≤ ‖A‖ * (C₅ * cubeDeviation F (k + 1) Θ + 2 * (p * p * (ε₁ + r))) :=
      mul_le_mul_of_nonneg_left (h6.trans (add_le_add h5 h4)) (norm_nonneg _)
    have t1 : ‖A‖ * (C₅ * cubeDeviation F (k + 1) Θ) ≤ C₅ * cubeDeviation F (k + 1) Θ := by
      have := mul_nonneg hC₅0 hdev0
      nlinarith
    have t2 : ‖A‖ * ε₁ ≤ ε₁ := by nlinarith
    calc ‖A‖ * (4 / p) ≤ ‖A‖ * (C₅ * cubeDeviation F (k + 1) Θ + 2 * (p * p * (ε₁ + r))) := ha'
      _ = ‖A‖ * (C₅ * cubeDeviation F (k + 1) Θ) + 2 * (p * p) * (‖A‖ * ε₁) +
          2 * (p * p) * (‖A‖ * r) := by ring
      _ ≤ C₅ * cubeDeviation F (k + 1) Θ + 2 * (p * p) * ε₁ + 2 * (p * p) * ε₁ := by gcongr
      _ = (C₅ + 4 * p ^ 2 * 2 ^ (k + 1)) * cubeDeviation F (k + 1) Θ := by rw [hε₁]; ring
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hQ0 : 0 ≤ (p : ℝ) * ((C₅ + 4 * p ^ 2 * 2 ^ (k + 1)) * cubeDeviation F (k + 1) Θ) :=
    mul_nonneg hp0.le (mul_nonneg (add_nonneg hC₅0 (by positivity)) hdev0)
  have e : (p : ℝ) * (‖A‖ * (4 / p)) = 4 * ‖A‖ := by field_simp
  have h4A : 4 * ‖A‖ ≤ p * ((C₅ + 4 * p ^ 2 * 2 ^ (k + 1)) * cubeDeviation F (k + 1) Θ) := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left hQ hp0.le
  rw [← hA]
  nlinarith

end B0057
