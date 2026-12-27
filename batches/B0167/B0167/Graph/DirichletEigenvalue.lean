module

public import B0167.Statements.Main
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

noncomputable section

variable {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}

theorem edgeEnergy_nonneg (hw : ∀ i j, 0 ≤ w i j) (g : Fin n → ℝ) : 0 ≤ edgeEnergy w g := by
  unfold edgeEnergy
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (hw x y) (sq_nonneg _)
  · exact le_rfl

theorem edgeEnergy_zero : edgeEnergy w (0 : Fin n → ℝ) = 0 := by
  simp [edgeEnergy]

theorem edgeEnergy_le_of_sq_le (hw : ∀ i j, 0 ≤ w i j) {g h : Fin n → ℝ}
    (hgh : ∀ x y, (g x - g y) ^ 2 ≤ (h x - h y) ^ 2) : edgeEnergy w g ≤ edgeEnergy w h := by
  unfold edgeEnergy
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (hgh x y) (hw x y)
  · exact le_rfl

theorem edgeEnergy_abs_le (hw : ∀ i j, 0 ≤ w i j) (g : Fin n → ℝ) :
    edgeEnergy w (fun x => |g x|) ≤ edgeEnergy w g :=
  edgeEnergy_le_of_sq_le hw fun x y => sq_le_sq.2 (abs_abs_sub_abs_le_abs_sub (g x) (g y))

theorem sum_edgeEnergy_le (hw : ∀ i j, 0 ≤ w i j) {ι : Type} (s : Finset ι)
    (h : ι → Fin n → ℝ) (g : Fin n → ℝ)
    (hgh : ∀ x y, ∑ i ∈ s, (h i x - h i y) ^ 2 ≤ (g x - g y) ^ 2) :
    ∑ i ∈ s, edgeEnergy w (h i) ≤ edgeEnergy w g := by
  unfold edgeEnergy
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hxy : x < y
  · simp only [hxy, ite_true]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hgh x y) (hw x y)
  · simp [hxy]

theorem mul_sq_le_edgeEnergy (hw : IsWeight w) (g : Fin n → ℝ) {u v : Fin n} (huv : u ≠ v) :
    w u v * (g u - g v) ^ 2 ≤ edgeEnergy w g := by
  have hF : ∀ x y : Fin n, 0 ≤ if x < y then w x y * (g x - g y) ^ 2 else 0 := fun x y => by
    split_ifs
    · exact mul_nonneg (hw.2.2 x y) (sq_nonneg _)
    · exact le_rfl
  have key : ∀ x y : Fin n, x < y →
      w x y * (g x - g y) ^ 2 ≤ edgeEnergy w g := fun x y hxy => by
    have h1 := Finset.single_le_sum (fun y _ => hF x y) (mem_univ y)
    have h2 := Finset.single_le_sum
      (fun x _ => Finset.sum_nonneg (s := univ) fun y _ => hF x y) (mem_univ x)
    simp only [hxy, ite_true] at h1
    exact h1.trans h2
  rcases lt_or_gt_of_ne huv with h | h
  · exact key u v h
  · have e : w u v * (g u - g v) ^ 2 = w v u * (g v - g u) ^ 2 := by
      rw [hw.1.apply u v]
      ring
    rw [e]
    exact key v u h

def inverseWeightSum (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ u, ∑ v, if w u v ≠ 0 then (w u v)⁻¹ else 0

theorem sq_sub_le_of_adj (hw : IsWeight w) (g : Fin n → ℝ) {u v : Fin n}
    (h : (SimpleGraph.fromRel fun i j => w i j ≠ 0).Adj u v) :
    (g u - g v) ^ 2 ≤ inverseWeightSum w * edgeEnergy w g := by
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨huv, h⟩ := h
  have hne : w u v ≠ 0 := by
    rcases h with h | h
    · exact h
    · rwa [hw.1.apply u v] at h
  have hpos : 0 < w u v := lt_of_le_of_ne (hw.2.2 u v) (Ne.symm hne)
  have hF : ∀ x y : Fin n, 0 ≤ if w x y ≠ 0 then (w x y)⁻¹ else 0 := fun x y => by
    split_ifs
    · exact inv_nonneg.2 (hw.2.2 x y)
    · exact le_rfl
  have hinv : (w u v)⁻¹ ≤ inverseWeightSum w := by
    have h1 := Finset.single_le_sum (fun y _ => hF u y) (mem_univ v)
    have h2 := Finset.single_le_sum
      (fun x _ => Finset.sum_nonneg (s := univ) fun y _ => hF x y) (mem_univ u)
    simp only [hne, ne_eq, not_false_eq_true, ite_true] at h1
    exact h1.trans h2
  have hE := mul_sq_le_edgeEnergy hw g huv
  have hD := edgeEnergy_nonneg hw.2.2 g
  calc (g u - g v) ^ 2 = (w u v)⁻¹ * (w u v * (g u - g v) ^ 2) := by
        field_simp
    _ ≤ (w u v)⁻¹ * edgeEnergy w g := mul_le_mul_of_nonneg_left hE (inv_nonneg.2 hpos.le)
    _ ≤ inverseWeightSum w * edgeEnergy w g := mul_le_mul_of_nonneg_right hinv hD

theorem abs_sub_le_length_mul_sqrt (hw : IsWeight w) (g : Fin n → ℝ) {u v : Fin n}
    (p : (SimpleGraph.fromRel fun i j => w i j ≠ 0).Walk u v) :
    |g u - g v| ≤ p.length * √(inverseWeightSum w * edgeEnergy w g) := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have h1 : |g a - g b| ≤ √(inverseWeightSum w * edgeEnergy w g) :=
      Real.abs_le_sqrt (sq_sub_le_of_adj hw g h)
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc |g a - g c| = |(g a - g b) + (g b - g c)| := by rw [sub_add_sub_cancel]
      _ ≤ |g a - g b| + |g b - g c| := abs_add_le _ _
      _ ≤ √(inverseWeightSum w * edgeEnergy w g) +
          p.length * √(inverseWeightSum w * edgeEnergy w g) := add_le_add h1 ih
      _ = (p.length + 1) * √(inverseWeightSum w * edgeEnergy w g) := by ring

theorem exists_sum_sq_le_edgeEnergy (hw : IsWeight w) (hc : IsConnectedWeight w) (z : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Fin n → ℝ, g z = 0 → ∑ x, g x ^ 2 ≤ C * edgeEnergy w g := by
  have hc' : (SimpleGraph.fromRel fun i j => w i j ≠ 0).Connected := hc
  let L : Fin n → ℕ := fun x => (Classical.choice (hc'.preconnected x z)).length
  have hS : 0 ≤ inverseWeightSum w := by
    unfold inverseWeightSum
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact inv_nonneg.2 (hw.2.2 x y)
    · exact le_rfl
  refine ⟨(∑ x, (L x : ℝ) ^ 2) * inverseWeightSum w + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS) one_pos,
    fun g hz => ?_⟩
  have hD := edgeEnergy_nonneg hw.2.2 g
  have hx : ∀ x, g x ^ 2 ≤ (L x : ℝ) ^ 2 * (inverseWeightSum w * edgeEnergy w g) := by
    intro x
    have h := abs_sub_le_length_mul_sqrt hw g (Classical.choice (hc'.preconnected x z))
    rw [hz, sub_zero] at h
    have h0 : 0 ≤ inverseWeightSum w * edgeEnergy w g := mul_nonneg hS hD
    calc g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
      _ ≤ ((L x : ℝ) * √(inverseWeightSum w * edgeEnergy w g)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = (L x : ℝ) ^ 2 * (inverseWeightSum w * edgeEnergy w g) := by
          rw [mul_pow, Real.sq_sqrt h0]
  calc ∑ x, g x ^ 2 ≤ ∑ x, (L x : ℝ) ^ 2 * (inverseWeightSum w * edgeEnergy w g) :=
        Finset.sum_le_sum fun x _ => hx x
    _ = (∑ x, (L x : ℝ) ^ 2) * inverseWeightSum w * edgeEnergy w g := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ ((∑ x, (L x : ℝ) ^ 2) * inverseWeightSum w + 1) * edgeEnergy w g := by
        nlinarith

theorem sum_sq_pos {g : Fin n → ℝ} (hg : g ≠ 0) : 0 < ∑ x, g x ^ 2 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
  have hx' : g x ≠ 0 := hx
  exact Finset.sum_pos' (fun y _ => sq_nonneg _)
    ⟨x, mem_univ x, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx'))⟩

theorem dirichletEigenvalue_le (hw : ∀ i j, 0 ≤ w i j) {U : Finset (Fin n)} {g : Fin n → ℝ}
    (hg : g ≠ 0) (hU : ∀ x ∉ U, g x = 0) :
    dirichletEigenvalue w U ≤ edgeEnergy w g / ∑ x, g x ^ 2 := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, ⟨hg, hU⟩, rfl⟩
  rintro _ ⟨h, -, rfl⟩
  exact div_nonneg (edgeEnergy_nonneg hw h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem le_dirichletEigenvalue {U : Finset (Fin n)} {x₀ : Fin n} (hx₀ : x₀ ∈ U) {c : ℝ}
    (h : ∀ g : Fin n → ℝ, g ≠ 0 → (∀ x ∉ U, g x = 0) → c ≤ edgeEnergy w g / ∑ x, g x ^ 2) :
    c ≤ dirichletEigenvalue w U := by
  refine le_csInf ⟨_, ⟨fun x => if x = x₀ then 1 else 0, ⟨?_, ?_⟩, rfl⟩⟩ ?_
  · intro h0
    have := congrFun h0 x₀
    simp at this
  · intro x hx
    have : x ≠ x₀ := fun e => hx (e ▸ hx₀)
    simp [this]
  · rintro _ ⟨g, ⟨hg, hU⟩, rfl⟩
    exact h g hg hU

theorem dirichletEigenvalue_pos (hw : IsWeight w) (hc : IsConnectedWeight w)
    {U : Finset (Fin n)} {x₀ z : Fin n} (hx₀ : x₀ ∈ U) (hz : z ∉ U) :
    0 < dirichletEigenvalue w U := by
  obtain ⟨C, hC, hCg⟩ := exists_sum_sq_le_edgeEnergy hw hc z
  refine lt_of_lt_of_le (inv_pos.2 hC) (le_dirichletEigenvalue hx₀ fun g hg hU => ?_)
  have hpos := sum_sq_pos hg
  rw [le_div_iff₀ hpos, inv_mul_le_iff₀ hC]
  exact hCg g (hU z hz)

theorem exists_notMem_of_two_mul_card_le {U : Finset (Fin n)} (h1 : 1 ≤ U.card)
    (h2 : 2 * U.card ≤ n) : ∃ z, z ∉ U := by
  have : U.card < (univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  exact ⟨z, hz⟩

theorem le_truncatedProfile (w : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) {U : Finset (Fin n)}
    (h1 : 1 ≤ U.card) (h2 : 2 * U.card ≤ n) :
    log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) / dirichletEigenvalue w U ≤
      truncatedProfile w m :=
  le_csSup ((Set.toFinite _).image _).bddAbove ⟨U, ⟨h1, h2⟩, rfl⟩

theorem truncatedProfile_le (w : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (hn : 2 ≤ n) {c : ℝ}
    (h : ∀ U : Finset (Fin n), 1 ≤ U.card → 2 * U.card ≤ n →
      log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) / dirichletEigenvalue w U ≤ c) :
    truncatedProfile w m ≤ c := by
  refine csSup_le ⟨_, ⟨{⟨0, by omega⟩}, ⟨?_, ?_⟩, rfl⟩⟩ ?_
  · simp only [Finset.card_singleton, le_refl]
  · simp only [Finset.card_singleton]
    omega
  · rintro _ ⟨U, ⟨h1, h2⟩, rfl⟩
    exact h U h1 h2

theorem log_div_max_nonneg {m : ℕ} (hm : m ≤ n) {U : Finset (Fin n)} (h1 : 1 ≤ U.card) :
    0 ≤ log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) := by
  have hU : (1 : ℝ) ≤ U.card := by exact_mod_cast h1
  have hUn : (U.card : ℝ) ≤ n := by
    have := Finset.card_le_univ U
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  refine Real.log_nonneg ?_
  rw [one_le_div (lt_of_lt_of_le one_pos (hU.trans (le_max_right _ _)))]
  exact max_le hmn hUn

theorem truncatedProfile_nonneg (hw : IsWeight w) (hc : IsConnectedWeight w) {m : ℕ}
    (hm : m ≤ n) (hn : 2 ≤ n) : 0 ≤ truncatedProfile w m := by
  let x₀ : Fin n := ⟨0, by omega⟩
  have h1 : 1 ≤ ({x₀} : Finset (Fin n)).card := by simp only [Finset.card_singleton, le_refl]
  have h2 : 2 * ({x₀} : Finset (Fin n)).card ≤ n := by
    simp only [Finset.card_singleton]
    omega
  obtain ⟨z, hz⟩ := exists_notMem_of_two_mul_card_le h1 h2
  have hl := log_div_max_nonneg hm h1
  have hlam := dirichletEigenvalue_pos hw hc (mem_singleton_self x₀) hz
  exact (div_nonneg hl hlam.le).trans (le_truncatedProfile w m h1 h2)

theorem log_mul_sum_sq_le (hw : IsWeight w) (hc : IsConnectedWeight w) {m : ℕ} (hm : m ≤ n)
    {U : Finset (Fin n)} (h1 : 1 ≤ U.card) (h2 : 2 * U.card ≤ n) {h : Fin n → ℝ}
    (hU : ∀ x ∉ U, h x = 0) :
    log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) * ∑ x, h x ^ 2 ≤
      truncatedProfile w m * edgeEnergy w h := by
  by_cases h0 : h = 0
  · subst h0
    simp [edgeEnergy_zero]
  obtain ⟨z, hz⟩ := exists_notMem_of_two_mul_card_le h1 h2
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  have hlam := dirichletEigenvalue_pos hw hc hx₀ hz
  have hl := log_div_max_nonneg hm h1
  have hR := le_truncatedProfile w m h1 h2
  have hpos := sum_sq_pos h0
  have hD := dirichletEigenvalue_le hw.2.2 h0 hU
  rw [div_le_iff₀ hlam] at hR
  rw [le_div_iff₀ hpos] at hD
  have hR0 : 0 ≤ truncatedProfile w m :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact hl.trans hR) hlam
  calc log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) * ∑ x, h x ^ 2
      ≤ truncatedProfile w m * dirichletEigenvalue w U * ∑ x, h x ^ 2 :=
        mul_le_mul_of_nonneg_right hR hpos.le
    _ = truncatedProfile w m * (dirichletEigenvalue w U * ∑ x, h x ^ 2) := by ring
    _ ≤ truncatedProfile w m * edgeEnergy w h := mul_le_mul_of_nonneg_left hD hR0

end

end B0167
