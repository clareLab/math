module

public import B0167.Statements.Main
public import B0118.Octopus.OctopusInequality

@[expose] public section

namespace B0167

open Finset Matrix B0118

noncomputable section

variable {n : ℕ}

def rightRegular (n : ℕ) : Equiv.Perm (Fin n) →* Module.End ℝ (Equiv.Perm (Fin n) → ℂ) where
  toFun g :=
    { toFun := fun ψ σ => ψ (σ * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun ψ => funext fun σ => congrArg ψ (mul_one σ)
  map_mul' g h := LinearMap.ext fun ψ => funext fun σ => congrArg ψ (mul_assoc σ g h).symm

theorem isOrthogonal_rightRegular (n : ℕ) : IsOrthogonal (rightRegular n) := fun g f f' =>
  congrArg Complex.re (Equiv.sum_comp (Equiv.mulRight g) fun σ => star (f σ) * f' σ)

def transpositionEnergy (F : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) : ℝ :=
  ∑ σ, F σ * (F σ - F (σ * Equiv.swap i j))

theorem swapEnergyRep_rightRegular (F : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) :
    swapEnergyRep (rightRegular n) (fun σ => (F σ : ℂ)) i j = transpositionEnergy F i j := by
  unfold swapEnergyRep realInner transpositionEnergy
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  show (star ((F σ : ℂ)) * ((F σ : ℂ) - (F (σ * Equiv.swap i j) : ℂ))).re = _
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem transpositionEnergy_comm (F : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) :
    transpositionEnergy F i j = transpositionEnergy F j i := by
  rw [transpositionEnergy, transpositionEnergy, Equiv.swap_comm]

theorem transpositionEnergy_self (F : Equiv.Perm (Fin n) → ℝ) (i : Fin n) :
    transpositionEnergy F i i = 0 := by
  simp [transpositionEnergy, Equiv.swap_self, ← Equiv.Perm.one_def]

theorem sum_mul_comp_mul_swap (F G : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) :
    ∑ σ, F σ * G (σ * Equiv.swap i j) = ∑ σ, F (σ * Equiv.swap i j) * G σ := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, mul_assoc, Equiv.swap_mul_self, mul_one]

theorem two_mul_transpositionEnergy (F : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) :
    2 * transpositionEnergy F i j = ∑ σ, (F σ - F (σ * Equiv.swap i j)) ^ 2 := by
  have h : ∑ σ, F (σ * Equiv.swap i j) * F (σ * Equiv.swap i j) = ∑ σ, F σ * F σ :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => F σ * F σ)
  have e : 2 * transpositionEnergy F i j = ∑ σ, (F σ - F (σ * Equiv.swap i j)) ^ 2 +
      (∑ σ, F σ * F σ - ∑ σ, F (σ * Equiv.swap i j) * F (σ * Equiv.swap i j)) := by
    rw [transpositionEnergy, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [e, h, sub_self, add_zero]

theorem transpositionEnergy_nonneg (F : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) :
    0 ≤ transpositionEnergy F i j := by
  have h := two_mul_transpositionEnergy F i j
  have h0 : 0 ≤ ∑ σ, (F σ - F (σ * Equiv.swap i j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

def blockEnergy (F : Equiv.Perm (Fin n) → ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ B, ∑ j ∈ B, transpositionEnergy F i j

theorem blockEnergy_le_octopus (G : Equiv.Perm (Fin n) → ℝ) (B : Finset (Fin n)) {z : Fin n}
    (hz : z ∉ B) :
    blockEnergy G B ≤ 2 * B.card * ∑ j ∈ B, transpositionEnergy G j z := by
  have h := octopus_inequality (rightRegular n) (isOrthogonal_rightRegular n) z
    (fun i => if i ∈ B then 1 else 0) (fun i => by split_ifs <;> norm_num)
    (by simp [hz])
    (fun σ => (G σ : ℂ))
  simp only [swapEnergyRep_rightRegular] at h
  have hx : ∀ T : Fin n → ℝ, ∑ j, (if j ∈ B then (1 : ℝ) else 0) * T j = ∑ j ∈ B, T j := by
    intro T
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have e1 : ∑ i, ∑ j, (if i ∈ B then (1 : ℝ) else 0) * (if j ∈ B then (1 : ℝ) else 0) *
      transpositionEnergy G i j = blockEnergy G B := by
    have e : ∀ i, ∑ j, (if i ∈ B then (1 : ℝ) else 0) * (if j ∈ B then (1 : ℝ) else 0) *
        transpositionEnergy G i j = (if i ∈ B then (1 : ℝ) else 0) *
          ∑ j ∈ B, transpositionEnergy G i j := by
      intro i
      rw [← hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun i _ => e i, hx]
    rfl
  have e2 : ∑ i, (if i ∈ B then (1 : ℝ) else 0) = B.card := by
    have := hx fun _ => 1
    simp only [mul_one] at this
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [e1, e2, hx] at h
  exact h

theorem blockEnergy_insert (G : Equiv.Perm (Fin n) → ℝ) (B : Finset (Fin n)) {z : Fin n}
    (hz : z ∉ B) :
    blockEnergy G (insert z B) = blockEnergy G B + 2 * ∑ j ∈ B, transpositionEnergy G j z := by
  unfold blockEnergy
  rw [Finset.sum_insert hz, Finset.sum_insert hz, transpositionEnergy_self, zero_add]
  simp only [Finset.sum_insert hz, Finset.sum_add_distrib]
  have e : ∑ j ∈ B, transpositionEnergy G z j = ∑ j ∈ B, transpositionEnergy G j z :=
    Finset.sum_congr rfl fun j _ => transpositionEnergy_comm G z j
  rw [e]
  ring

theorem blockEnergy_mul_card_le (G : Equiv.Perm (Fin n) → ℝ) {B : Finset (Fin n)}
    (hB : B.Nonempty) (D : Finset (Fin n)) (hD : Disjoint B D) :
    blockEnergy G B * (B ∪ D).card ≤ blockEnergy G (B ∪ D) * B.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert z D hzD ih =>
    have hzB : z ∉ B := fun h => Finset.disjoint_left.1 hD h (Finset.mem_insert_self z D)
    have hD' : Disjoint B D := Finset.disjoint_of_subset_right (Finset.subset_insert z D) hD
    have ih := ih hD'
    have hzBD : z ∉ B ∪ D := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hzB h
      · exact hzD h
    rw [Finset.union_insert, Finset.card_insert_of_notMem hzBD, blockEnergy_insert G _ hzBD]
    have hstep := blockEnergy_le_octopus G (B ∪ D) hzBD
    have hk : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
    have hm : (0 : ℝ) < (B ∪ D).card :=
      lt_of_lt_of_le hk (by exact_mod_cast Finset.card_le_card Finset.subset_union_left)
    push_cast
    set a := blockEnergy G B
    set b := blockEnergy G (B ∪ D)
    set t := ∑ j ∈ B ∪ D, transpositionEnergy G j z
    set m : ℝ := ((B ∪ D).card : ℝ)
    set k : ℝ := (B.card : ℝ)
    have h1 : a * m * (m + 1) ≤ b * k * (m + 1) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : k * (b * (m + 1)) ≤ k * ((b + 2 * t) * m) := by
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      linarith
    have h3 : (a * (m + 1)) * m ≤ ((b + 2 * t) * k) * m := by linarith
    exact le_of_mul_le_mul_right h3 hm

theorem blockEnergy_mul_le (G : Equiv.Perm (Fin n) → ℝ) {B : Finset (Fin n)}
    (hB : B.Nonempty) : blockEnergy G B * n ≤ blockEnergy G univ * B.card := by
  have h := blockEnergy_mul_card_le G hB (univ \ B) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
    Fintype.card_fin] at h
  exact h

end

end B0167
