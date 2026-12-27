module

public import B0165.Information.Density
public import B0165.Information.Independence
public import B0165.Spectral.Mixing
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω S T V : Type} [Fintype Ω]

def condProb (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) (s : S) (t : T) : ℝ :=
  law μ (fun ω => (f ω, g ω)) (s, t) / law μ g t

theorem condProb_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T) (s : S)
    (t : T) : 0 ≤ condProb μ f g s t :=
  div_nonneg (law_nonneg hμ _ _) (law_nonneg hμ _ _)

theorem law_pair_le_snd {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T) (s : S)
    (t : T) : law μ (fun ω => (f ω, g ω)) (s, t) ≤ law μ g t :=
  law_le_law hμ fun ω hω => by
    simp only [Prod.mk.injEq] at hω
    exact hω.2

theorem law_pair_le_fst {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T) (s : S)
    (t : T) : law μ (fun ω => (f ω, g ω)) (s, t) ≤ law μ f s :=
  law_le_law hμ fun ω hω => by
    simp only [Prod.mk.injEq] at hω
    exact hω.1

theorem law_mul_condProb {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : Ω → T) (s : S)
    (t : T) : law μ g t * condProb μ f g s t = law μ (fun ω => (f ω, g ω)) (s, t) := by
  unfold condProb
  rcases (law_nonneg hμ g t).eq_or_lt with h | h
  · have h0 : law μ (fun ω => (f ω, g ω)) (s, t) = 0 :=
      le_antisymm ((law_pair_le_snd hμ f g s t).trans h.symm.le) (law_nonneg hμ _ _)
    rw [h0, ← h]
    simp
  · rw [mul_div_assoc']
    exact mul_div_cancel_left₀ _ h.ne'

theorem sum_condProb_le_one [Fintype S] {μ : Ω → ℝ} (_hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S)
    (g : Ω → T) (t : T) : ∑ s, condProb μ f g s t ≤ 1 := by
  unfold condProb
  rw [← sum_div, sum_law_pair_first μ f g t]
  exact div_self_le_one _

theorem sum_filter_comp_eq [Fintype S] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (F : Ω → S)
    (P : S → Prop) [DecidablePred P] :
    ∑ ω ∈ univ.filter (fun ω => P (F ω)), μ ω = ∑ s, if P s then law μ F s else 0 := by
  have h := sum_mul_comp_univ hμ F (fun s => if P s then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [sum_filter]
  exact h

theorem sum_law_univ [Fintype S] {μ : Ω → ℝ} (hμ : IsLaw μ) (F : Ω → S) :
    ∑ s, law μ F s = 1 := by
  have h := sum_mul_comp_univ hμ.1 F (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h, hμ.2]

variable {W : Type}

def excessDensity (μ : Ω → ℝ) (A : Ω → S) (B : Ω → T) (Z : Ω → V) (α : S) (β : T) (z : V) :
    ℝ :=
  log (law μ Z z) + log (law μ (fun ω => (A ω, B ω)) (α, β)) -
    log (law μ (fun ω => (A ω, Z ω)) (α, z)) - log (law μ (fun ω => (B ω, Z ω)) (β, z))

theorem excessDensity_eq (μ : Ω → ℝ) (A : Ω → S) (B : Ω → T) (Z : Ω → V) (α : S) (β : T)
    (z : V) : excessDensity μ A B Z α β z = -log (law μ Z z) + pairDensity μ A B α β -
      pairDensity μ A Z α z - pairDensity μ B Z β z := by
  unfold excessDensity pairDensity
  ring

theorem condDensity_le_excessDensity {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → S) (B : Ω → T)
    (Z : Ω → V) {α : S} {β : T} {z : V}
    (h : 0 < law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z)) :
    condDensity μ A B Z α β z ≤ excessDensity μ A B Z α β z := by
  have h1 : law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z) ≤ law μ (fun ω => (A ω, B ω)) (α, β) :=
    law_le_law hμ fun ω hω => by
      simp only [Prod.mk.injEq] at hω ⊢
      exact ⟨hω.1, hω.2.1⟩
  have := Real.log_le_log h h1
  unfold condDensity excessDensity
  linarith

def kernelValue (μ : Ω → ℝ) (B : Ω → T) (Z : Ω → V) (k : ℕ) (z : V) (β : T)
    (i : Fin (8 * k + 1)) : ℝ :=
  -log (law μ Z z) - pairDensity μ B Z β z - (((i : ℕ) : ℝ) - 4 * k)

def kernelProb [Fintype T] (μ : Ω → ℝ) (B : Ω → T) (Z : Ω → V) (k : ℕ) (z : V) (lo hi : ℝ) :
    ℝ :=
  ∑ β, ∑ i : Fin (8 * k + 1), condProb μ B Z β z / (8 * k + 1) *
    (if lo ≤ kernelValue μ B Z k z β i ∧ kernelValue μ B Z k z β i ≤ hi then 1 else 0)

def lowerSection [Fintype T] (μ : Ω → ℝ) (A : Ω → S) (B : Ω → T) (Z : Ω → V) (u : ℝ) (α : S)
    (β : T) (z : V) : Finset T :=
  univ.filter fun β' => 0 < law μ (fun ω => (A ω, B ω, Z ω)) (α, β', z) ∧
    -u ≤ pairDensity μ A B α β' ∧
    ⌊excessDensity μ A B Z α β' z⌋ = ⌊excessDensity μ A B Z α β z⌋ ∧
    pairDensity μ B Z β' z ≤ pairDensity μ B Z β z

def sectionMass [Fintype T] (μ : Ω → ℝ) (A : Ω → S) (B : Ω → T) (Z : Ω → V) (u : ℝ) (α : S)
    (β : T) (z : V) : ℝ :=
  ∑ β' ∈ lowerSection μ A B Z u α β z,
    law μ (fun ω => (A ω, B ω, Z ω)) (α, β', z) / law μ (fun ω => (A ω, Z ω)) (α, z)

def IsAdmissible (μ : Ω → ℝ) (A : Ω → S) (B : Ω → T) (Z : Ω → V) (u : ℝ) (k : ℕ) (α : S)
    (β : T) (z : V) : Prop :=
  0 < law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z) ∧ -u ≤ pairDensity μ A B α β ∧
    -(4 * k : ℝ) ≤ excessDensity μ A B Z α β z ∧ excessDensity μ A B Z α β z ≤ 4 * k

theorem card_Icc_four_mul (k : ℕ) : ((Icc (-(4 * k : ℤ)) (4 * k)).card : ℝ) = 8 * k + 1 := by
  rw [Int.card_Icc, show 4 * (k : ℤ) + 1 - -(4 * k) = ((8 * k + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]
  push_cast
  ring

theorem sum_mass_bad_le [Fintype T] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → S) (B : Ω → T)
    (Z : Ω → V) (u : ℝ) (k : ℕ) (α : S) (z : V) :
    ∑ β ∈ univ.filter (fun β => IsAdmissible μ A B Z u k α β z ∧
      sectionMass μ A B Z u α β z < exp (-k)),
      law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z) / law μ (fun ω => (A ω, Z ω)) (α, z) ≤
      (8 * k + 1) * exp (-k) := by
  have hmaps : ∀ β ∈ univ.filter (fun β => IsAdmissible μ A B Z u k α β z ∧
      sectionMass μ A B Z u α β z < exp (-k)),
      ⌊excessDensity μ A B Z α β z⌋ ∈ Icc (-(4 * k : ℤ)) (4 * k) := by
    intro β hβ
    rw [mem_filter] at hβ
    obtain ⟨-, ⟨_, _, h1, h2⟩, _⟩ := hβ
    rw [mem_Icc]
    constructor
    · exact Int.le_floor.2 (by push_cast; linarith)
    · have h3 := Int.floor_le (excessDensity μ A B Z α β z)
      have h4 : ((⌊excessDensity μ A B Z α β z⌋ : ℤ) : ℝ) ≤ ((4 * k : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h4
  rw [← sum_fiberwise_of_maps_to hmaps, ← card_Icc_four_mul k, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun g _ => ?_
  rcases (univ.filter (fun β => IsAdmissible μ A B Z u k α β z ∧
      sectionMass μ A B Z u α β z < exp (-k))).filter
      (fun β => ⌊excessDensity μ A B Z α β z⌋ = g) |>.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]
    exact (exp_pos _).le
  · obtain ⟨β₀, hβ₀, hmax⟩ := exists_max_image _ (fun β => pairDensity μ B Z β z) hne
    have hβ₀' := hβ₀
    rw [mem_filter, mem_filter] at hβ₀'
    obtain ⟨⟨-, -, hbad⟩, hg₀⟩ := hβ₀'
    have hsub : (univ.filter (fun β => IsAdmissible μ A B Z u k α β z ∧
        sectionMass μ A B Z u α β z < exp (-k))).filter
        (fun β => ⌊excessDensity μ A B Z α β z⌋ = g) ⊆ lowerSection μ A B Z u α β₀ z := by
      intro β hβ
      have hm := hmax β hβ
      rw [mem_filter, mem_filter] at hβ
      obtain ⟨⟨-, ⟨hp, hj, -, -⟩, -⟩, hg⟩ := hβ
      simp only [lowerSection, mem_filter, mem_univ, true_and]
      exact ⟨hp, hj, hg.trans hg₀.symm, hm⟩
    calc _ ≤ sectionMass μ A B Z u α β₀ z :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg (law_nonneg hμ _ _) (law_nonneg hμ _ _)
      _ ≤ exp (-k) := hbad.le

theorem sum_bad_le [Fintype S] [Fintype T] [Fintype V] {μ : Ω → ℝ} (hμ : IsLaw μ) (A : Ω → S)
    (B : Ω → T) (Z : Ω → V) (u : ℝ) (k : ℕ) :
    ∑ ω ∈ univ.filter (fun ω => IsAdmissible μ A B Z u k (A ω) (B ω) (Z ω) ∧
      sectionMass μ A B Z u (A ω) (B ω) (Z ω) < exp (-k)), μ ω ≤ (8 * k + 1) * exp (-k) := by
  have h := sum_filter_comp_eq hμ.1 (fun ω => (A ω, B ω, Z ω))
    (fun p => IsAdmissible μ A B Z u k p.1 p.2.1 p.2.2 ∧
      sectionMass μ A B Z u p.1 p.2.1 p.2.2 < exp (-k))
  simp only at h
  refine (le_of_eq h).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have key : ∀ α z, ∑ β, (if IsAdmissible μ A B Z u k α β z ∧
      sectionMass μ A B Z u α β z < exp (-k) then
        law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z) else 0) ≤
      (8 * k + 1) * exp (-k) * law μ (fun ω => (A ω, Z ω)) (α, z) := by
    intro α z
    rcases (law_nonneg hμ.1 (fun ω => (A ω, Z ω)) (α, z)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      refine sum_nonpos fun β _ => ?_
      split_ifs
      · have : law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z) ≤
            law μ (fun ω => (A ω, Z ω)) (α, z) := law_le_law hμ.1 fun ω hω => by
          simp only [Prod.mk.injEq] at hω ⊢
          exact ⟨hω.1, hω.2.2⟩
        linarith
      · exact le_rfl
    · have e : ∑ β, (if IsAdmissible μ A B Z u k α β z ∧
          sectionMass μ A B Z u α β z < exp (-k) then
            law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z) else 0) =
          law μ (fun ω => (A ω, Z ω)) (α, z) * ∑ β ∈ univ.filter (fun β =>
            IsAdmissible μ A B Z u k α β z ∧ sectionMass μ A B Z u α β z < exp (-k)),
            law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z) / law μ (fun ω => (A ω, Z ω)) (α, z) := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun β _ => ?_
        split_ifs
        · rw [mul_div_assoc', mul_div_cancel_left₀ _ h0.ne']
        · rfl
      rw [e]
      calc law μ (fun ω => (A ω, Z ω)) (α, z) * _ ≤
            law μ (fun ω => (A ω, Z ω)) (α, z) * ((8 * k + 1) * exp (-k)) :=
            mul_le_mul_of_nonneg_left (sum_mass_bad_le hμ.1 A B Z u k α z) h0.le
        _ = _ := by ring
  calc _ = ∑ α, ∑ z, ∑ β, (if IsAdmissible μ A B Z u k α β z ∧
        sectionMass μ A B Z u α β z < exp (-k) then
          law μ (fun ω => (A ω, B ω, Z ω)) (α, β, z) else 0) :=
        sum_congr rfl fun α _ => sum_comm
    _ ≤ ∑ α, ∑ z, (8 * k + 1) * exp (-k) * law μ (fun ω => (A ω, Z ω)) (α, z) :=
        sum_le_sum fun α _ => sum_le_sum fun z _ => key α z
    _ = (8 * k + 1) * exp (-k) * ∑ p : S × V, law μ (fun ω => (A ω, Z ω)) p := by
        rw [Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun α _ => ?_
        rw [mul_sum]
    _ = (8 * k + 1) * exp (-k) := by rw [sum_law_univ hμ, mul_one]

theorem eight_mul_add_one_le_exp {k : ℕ} (hk : 3 ≤ k) :
    (8 * k + 1 : ℝ) ≤ exp (5 / 2 * k - 1) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hq := Real.quadratic_le_exp_of_nonneg (x := 5 / 2 * k - 1) (by linarith)
  nlinarith

theorem exp_le_kernelProb [Fintype T] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → S)
    (B : Ω → T) (Z : Ω → V) {u : ℝ} (hu : 1 ≤ u) {k : ℕ} (hk : 3 ≤ k) {α : S} {β : T} {z : V}
    (hadm : IsAdmissible μ A B Z u k α β z) (hgood : exp (-k) ≤ sectionMass μ A B Z u α β z) :
    exp (-(15 / 2 * k)) ≤ kernelProb μ B Z k z (pairDensity μ A Z α z - pairDensity μ A B α β)
      (pairDensity μ A Z α z + 2 * u) := by
  obtain ⟨hpos, hj, hlo, hhi⟩ := hadm
  obtain ⟨H, hH⟩ : ∃ H : ℤ, ⌊excessDensity μ A B Z α β z⌋ = H := ⟨_, rfl⟩
  have f1 := Int.floor_le (excessDensity μ A B Z α β z)
  rw [hH] at f1
  have h1 : -(4 * k : ℤ) ≤ H := by
    rw [← hH]
    exact Int.le_floor.2 (by push_cast; linarith)
  have h2 : H ≤ 4 * k := by
    have h4 : ((H : ℤ) : ℝ) ≤ ((4 * k : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h4
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, (ν : ℤ) = H + 4 * k :=
    ⟨(H + 4 * k).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hνlt : ν < 8 * k + 1 := by omega
  have hνr : (ν : ℝ) - 4 * k = H := by
    have : ((ν : ℤ) : ℝ) = ((H + 4 * k : ℤ) : ℝ) := by rw [hν]
    push_cast at this
    linarith
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hZpos : 0 < law μ Z z := lt_of_lt_of_le hpos (law_le_law hμ fun ω hω => by
    simp only [Prod.mk.injEq] at hω
    exact hω.2.2)
  have hAZpos : 0 < law μ (fun ω => (A ω, Z ω)) (α, z) := lt_of_lt_of_le hpos
    (law_le_law hμ fun ω hω => by
      simp only [Prod.mk.injEq] at hω ⊢
      exact ⟨hω.1, hω.2.2⟩)
  have hmem : ∀ β' ∈ lowerSection μ A B Z u α β z,
      (pairDensity μ A Z α z - pairDensity μ A B α β ≤ kernelValue μ B Z k z β' ⟨ν, hνlt⟩ ∧
        kernelValue μ B Z k z β' ⟨ν, hνlt⟩ ≤ pairDensity μ A Z α z + 2 * u) ∧
      exp (-(4 * k + 1)) *
        (law μ (fun ω => (A ω, B ω, Z ω)) (α, β', z) / law μ (fun ω => (A ω, Z ω)) (α, z)) ≤
        condProb μ B Z β' z := by
    intro β' hβ'
    simp only [lowerSection, mem_filter, mem_univ, true_and] at hβ'
    obtain ⟨hp', hj', hfl, hb'⟩ := hβ'
    rw [hH] at hfl
    have ee := excessDensity_eq μ A B Z α β z
    have ee' := excessDensity_eq μ A B Z α β' z
    have f2 := Int.lt_floor_add_one (excessDensity μ A B Z α β' z)
    rw [hfl] at f2
    have hH4 : (H : ℝ) ≤ 4 * k := by exact_mod_cast h2
    refine ⟨?_, ?_⟩
    · unfold kernelValue
      simp only
      rw [hνr]
      constructor <;> linarith
    · have hc := condDensity_le_excessDensity hμ A B Z hp'
      have hBZ : 0 < law μ (fun ω => (B ω, Z ω)) (β', z) := lt_of_lt_of_le hp'
        (law_le_law hμ fun ω hω => by
          simp only [Prod.mk.injEq] at hω ⊢
          exact ⟨hω.2.1, hω.2.2⟩)
      have hr : law μ (fun ω => (A ω, B ω, Z ω)) (α, β', z) * law μ Z z /
          (law μ (fun ω => (A ω, Z ω)) (α, z) * law μ (fun ω => (B ω, Z ω)) (β', z)) ≤
          exp (4 * k + 1) := by
        rw [← Real.log_le_iff_le_exp (div_pos (mul_pos hp' hZpos) (mul_pos hAZpos hBZ)),
          Real.log_div (mul_pos hp' hZpos).ne' (mul_pos hAZpos hBZ).ne',
          Real.log_mul hp'.ne' hZpos.ne', Real.log_mul hAZpos.ne' hBZ.ne']
        unfold condDensity at hc
        linarith
      rw [div_le_iff₀ (mul_pos hAZpos hBZ)] at hr
      unfold condProb
      rw [mul_div_assoc', div_le_div_iff₀ hAZpos hZpos]
      have hE1 : exp (-(4 * k + 1)) * exp (4 * k + 1) = 1 := by
        rw [← exp_add]
        simp
      have := mul_le_mul_of_nonneg_left hr (exp_pos (-(4 * k + 1))).le
      calc exp (-(4 * k + 1)) * law μ (fun ω => (A ω, B ω, Z ω)) (α, β', z) * law μ Z z =
            exp (-(4 * k + 1)) * (law μ (fun ω => (A ω, B ω, Z ω)) (α, β', z) * law μ Z z) := by
            ring
        _ ≤ exp (-(4 * k + 1)) * (exp (4 * k + 1) * (law μ (fun ω => (A ω, Z ω)) (α, z) *
            law μ (fun ω => (B ω, Z ω)) (β', z))) := this
        _ = law μ (fun ω => (B ω, Z ω)) (β', z) * law μ (fun ω => (A ω, Z ω)) (α, z) := by
            rw [← mul_assoc, hE1]
            ring
  have hw : ∀ β' i, 0 ≤ condProb μ B Z β' z / (8 * k + 1) *
      (if pairDensity μ A Z α z - pairDensity μ A B α β ≤ kernelValue μ B Z k z β' i ∧
        kernelValue μ B Z k z β' i ≤ pairDensity μ A Z α z + 2 * u then 1 else 0) := by
    intro β' i
    refine mul_nonneg (div_nonneg (condProb_nonneg hμ _ _ _ _) (by positivity)) ?_
    split_ifs <;> norm_num
  calc exp (-(15 / 2 * k)) ≤ exp (-(4 * k + 1)) * exp (-k) / (8 * k + 1) := by
        rw [le_div_iff₀ (by positivity)]
        calc exp (-(15 / 2 * k)) * (8 * k + 1) ≤ exp (-(15 / 2 * k)) * exp (5 / 2 * k - 1) :=
              mul_le_mul_of_nonneg_left (eight_mul_add_one_le_exp hk) (exp_pos _).le
          _ = exp (-(4 * k + 1)) * exp (-k) := by
              rw [← exp_add, ← exp_add]
              congr 1
              ring
    _ ≤ exp (-(4 * k + 1)) * sectionMass μ A B Z u α β z / (8 * k + 1) := by
        gcongr
    _ = ∑ β' ∈ lowerSection μ A B Z u α β z, exp (-(4 * k + 1)) *
          (law μ (fun ω => (A ω, B ω, Z ω)) (α, β', z) / law μ (fun ω => (A ω, Z ω)) (α, z)) /
          (8 * k + 1) := by
        rw [sectionMass, mul_sum, sum_div]
    _ ≤ ∑ β' ∈ lowerSection μ A B Z u α β z, condProb μ B Z β' z / (8 * k + 1) *
          (if pairDensity μ A Z α z - pairDensity μ A B α β ≤ kernelValue μ B Z k z β' ⟨ν, hνlt⟩ ∧
            kernelValue μ B Z k z β' ⟨ν, hνlt⟩ ≤ pairDensity μ A Z α z + 2 * u then 1 else 0) := by
        refine sum_le_sum fun β' hβ' => ?_
        rw [ite_eq_left (hmem β' hβ').1, mul_one]
        exact div_le_div_of_nonneg_right (hmem β' hβ').2 (by positivity)
    _ ≤ ∑ β', condProb μ B Z β' z / (8 * k + 1) *
          (if pairDensity μ A Z α z - pairDensity μ A B α β ≤ kernelValue μ B Z k z β' ⟨ν, hνlt⟩ ∧
            kernelValue μ B Z k z β' ⟨ν, hνlt⟩ ≤ pairDensity μ A Z α z + 2 * u then 1 else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun β' _ _ => hw β' _
    _ ≤ kernelProb μ B Z k z (pairDensity μ A Z α z - pairDensity μ A B α β)
          (pairDensity μ A Z α z + 2 * u) := by
        unfold kernelProb
        refine sum_le_sum fun β' _ => ?_
        exact single_le_sum (f := fun i => condProb μ B Z β' z / (8 * k + 1) *
          (if pairDensity μ A Z α z - pairDensity μ A B α β ≤ kernelValue μ B Z k z β' i ∧
            kernelValue μ B Z k z β' i ≤ pairDensity μ A Z α z + 2 * u then 1 else 0))
          (fun i _ => hw β' i) (mem_univ _)

end

end B0165
