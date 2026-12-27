module

public import B0167.Entropy.TruncatedBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

abbrev Pt (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ballCount (v : Fin n → Pt n) (x : Fin n) (r : ℝ) : ℕ :=
  (univ.filter fun z => ‖v x - v z‖ ≤ r).card

def radius (v : Fin n → Pt n) (K : ℕ) (x : Fin n) : ℝ :=
  sInf ((fun y => ‖v x - v y‖) '' {y | K ≤ ballCount v x ‖v x - v y‖})

def IsTruncatedBound (M : ℝ) (v : Fin n → Pt n) (H : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (G : Fin n → ι → ℝ), (∀ x j, 0 ≤ G x j) →
    (∀ x y, ∑ j, (G x j - G y j) ^ 2 ≤ ‖v x - v y‖ ^ 2) →
      ∑ j, truncatedEnergy M (fun _ => (n : ℝ)⁻¹) (fun x => G x j) ≤ H

variable {v : Fin n → Pt n}

theorem ballCount_mono (x : Fin n) {r r' : ℝ} (h : r ≤ r') :
    ballCount v x r ≤ ballCount v x r' :=
  Finset.card_le_card fun _z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans h⟩

theorem ballCount_le (x : Fin n) (r : ℝ) : ballCount v x r ≤ n := by
  have := Finset.card_le_univ (univ.filter fun z => ‖v x - v z‖ ≤ r)
  rwa [Fintype.card_fin] at this

theorem radius_nonneg (K : ℕ) (x : Fin n) : 0 ≤ radius v K x := by
  unfold radius
  exact Real.sInf_nonneg fun _ ⟨y, _, hy⟩ => hy ▸ norm_nonneg _

theorem radius_le {K : ℕ} (hK : 1 ≤ K) {x : Fin n} {ρ : ℝ} (h : K ≤ ballCount v x ρ) :
    radius v K x ≤ ρ := by
  set S := univ.filter fun z => ‖v x - v z‖ ≤ ρ with hS
  have hSne : S.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hK h)
  obtain ⟨z, hzS, hz⟩ := Finset.exists_max_image S (fun z => ‖v x - v z‖) hSne
  have hcount : K ≤ ballCount v x ‖v x - v z‖ := by
    refine h.trans (Finset.card_le_card fun y hy => ?_)
    exact mem_filter.2 ⟨mem_univ _, hz y hy⟩
  have hmem : ‖v x - v z‖ ∈ (fun y => ‖v x - v y‖) '' {y | K ≤ ballCount v x ‖v x - v y‖} :=
    ⟨z, hcount, rfl⟩
  have hb : BddBelow ((fun y => ‖v x - v y‖) '' {y | K ≤ ballCount v x ‖v x - v y‖}) :=
    ⟨0, fun _ ⟨y, _, hy⟩ => hy ▸ norm_nonneg _⟩
  exact (csInf_le hb hmem).trans (mem_filter.1 hzS).2

theorem radius_mem {K : ℕ} (hK : K ≤ n) (hn : 0 < n) (x : Fin n) :
    ∃ y, K ≤ ballCount v x ‖v x - v y‖ ∧ radius v K x = ‖v x - v y‖ := by
  set T := (fun y => ‖v x - v y‖) '' {y | K ≤ ballCount v x ‖v x - v y‖} with hT
  have hne : T.Nonempty := by
    obtain ⟨z, -, hz⟩ := Finset.exists_max_image univ (fun z => ‖v x - v z‖)
      ⟨⟨0, hn⟩, mem_univ _⟩
    refine ⟨_, z, ?_, rfl⟩
    show K ≤ ballCount v x ‖v x - v z‖
    have : ballCount v x ‖v x - v z‖ = n := by
      unfold ballCount
      rw [Finset.filter_true_of_mem fun y _ => hz y (mem_univ y), Finset.card_univ,
        Fintype.card_fin]
    omega
  have hfin : T.Finite := (Set.toFinite _).image _
  obtain ⟨y, hy, e⟩ := hne.csInf_mem hfin
  exact ⟨y, hy, e.symm⟩

theorem le_ballCount_radius {K : ℕ} (hK : K ≤ n) (hn : 0 < n) (x : Fin n) :
    K ≤ ballCount v x (radius v K x) := by
  obtain ⟨y, hy, e⟩ := radius_mem (v := v) hK hn x
  rw [e]
  exact hy

theorem card_lt_radius_le {K : ℕ} (hK1 : 1 ≤ K) (x : Fin n) :
    (univ.filter fun z => ‖v x - v z‖ < radius v K x).card ≤ K - 1 := by
  by_contra hcon
  push Not at hcon
  set S := univ.filter fun z => ‖v x - v z‖ < radius v K x with hS
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z, hzS, hz⟩ := Finset.exists_max_image S (fun z => ‖v x - v z‖) hSne
  have hcount : K ≤ ballCount v x ‖v x - v z‖ := by
    have : S.card ≤ ballCount v x ‖v x - v z‖ :=
      Finset.card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, hz y hy⟩
    omega
  have := radius_le hK1 hcount
  have := (mem_filter.1 hzS).2
  linarith

theorem radius_le_add {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) (x y : Fin n) :
    radius v K y ≤ radius v K x + ‖v x - v y‖ := by
  refine radius_le hK1 ((le_ballCount_radius (v := v) hK hn x).trans
    (Finset.card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, ?_⟩))
  have h1 := (mem_filter.1 hz).2
  calc ‖v y - v z‖ ≤ ‖v y - v x‖ + ‖v x - v z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖v x - v y‖ + radius v K x := by rw [norm_sub_rev]; linarith
    _ = radius v K x + ‖v x - v y‖ := by ring

theorem radius_one (x : Fin n) : radius v 1 x = 0 := by
  refine le_antisymm (radius_le le_rfl ?_) (radius_nonneg 1 x)
  exact Finset.card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, by simp⟩⟩

theorem variance_uniform (hn : 0 < n) (g : Fin n → ℝ) :
    variance (fun _ : Fin n => (n : ℝ)⁻¹) g =
      (∑ x, ∑ y, (g x - g y) ^ 2) / (2 * (n : ℝ) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold variance
  set m := ∑ j : Fin n, (n : ℝ)⁻¹ * g j with hm
  have e1 : ∑ x, ∑ y, (g x - g y) ^ 2 = 2 * n * ∑ x, g x ^ 2 - 2 * (∑ x, g x) ^ 2 := by
    have : ∀ x y, (g x - g y) ^ 2 = g x ^ 2 - 2 * g x * g y + g y ^ 2 := fun x y => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have e2 : m = (∑ x, g x) / n := by
    rw [hm, ← Finset.mul_sum]
    field_simp
  have e3 : ∑ x, (n : ℝ)⁻¹ * (g x - m) ^ 2 =
      (n : ℝ)⁻¹ * (∑ x, g x ^ 2 - 2 * m * ∑ x, g x + n * m ^ 2) := by
    rw [← Finset.mul_sum]
    congr 1
    have : ∀ x, (g x - m) ^ 2 = g x ^ 2 - 2 * m * g x + m ^ 2 := fun x => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [e3, e1, e2]
  field_simp
  ring

theorem sum_sq_sub_le_of_isTruncatedBound {M H : ℝ} (hM : 1 ≤ M) (hn : 0 < n)
    (hH : IsTruncatedBound M v H) :
    (∑ x, ∑ y, ‖v x - v y‖ ^ 2) / (2 * (n : ℝ) ^ 2) ≤ H := by
  set c : ℝ := ∑ x, ∑ j, |v x j| with hc
  have hvc : ∀ x j, |v x j| ≤ c := fun x j => by
    have h1 : |v x j| ≤ ∑ j, |v x j| :=
      Finset.single_le_sum (f := fun j => |v x j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have h2 : ∑ j, |v x j| ≤ c :=
      Finset.single_le_sum (f := fun x => ∑ j, |v x j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)
    linarith
  set G : Fin n → Fin n → ℝ := fun x j => v x j + c with hG
  have hG0 : ∀ x j, 0 ≤ G x j := fun x j => by
    simp only [hG]
    linarith [neg_abs_le (v x j), hvc x j]
  have hGL : ∀ x y, ∑ j, (G x j - G y j) ^ 2 ≤ ‖v x - v y‖ ^ 2 := fun x y => by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    simp only [hG, PiLp.sub_apply]
    ring
  have h := hH (Fin n) G hG0 hGL
  have hp : ∀ x : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ => inv_nonneg.2 (Nat.cast_nonneg n)
  have hp1 : ∑ _x : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')
  refine le_trans ?_ h
  have hv : ∀ j, variance (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => G x j) ≤
      truncatedEnergy M (fun _ => (n : ℝ)⁻¹) (fun x => G x j) := fun j =>
    variance_le_truncatedEnergy hM hp hp1
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => hv j)
  simp only [variance_uniform hn]
  rw [← Finset.sum_div]
  have hpt : ∀ x y, ‖v x - v y‖ ^ 2 = ∑ j, (G x j - G y j) ^ 2 := fun x y => by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hG, PiLp.sub_apply]
    ring
  have e : ∑ x, ∑ y, ‖v x - v y‖ ^ 2 = ∑ j, ∑ x, ∑ y, (G x j - G y j) ^ 2 := by
    simp only [hpt]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
    exact Finset.sum_comm
  rw [e]

end

end B0167
