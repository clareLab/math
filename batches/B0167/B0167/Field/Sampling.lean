module

public import B0167.Field.RevealBound

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

theorem mul_log_sum_le {ι : Type} [Fintype ι] {α a b : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i = 0 → a i = 0) :
    (∑ i, α i * a i) * log ((∑ i, α i * a i) / ∑ i, α i * b i) ≤
      ∑ i, α i * a i * log (a i / b i) := by
  have hS0 : 0 ≤ ∑ i, α i * a i := Finset.sum_nonneg fun i _ => mul_nonneg (hα i) (ha i)
  rcases hS0.eq_or_lt with h0 | hSpos
  · rw [← h0, zero_mul]
    have hz : ∀ i, α i * a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hα j) (ha j)).1 h0.symm i
        (mem_univ i)
    exact le_of_eq (Finset.sum_eq_zero fun i _ => by rw [hz i, zero_mul]).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < α i * a i := by
    by_contra h
    push Not at h
    have : ∑ i, α i * a i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have hα0 : 0 < α i₀ := lt_of_le_of_ne (hα i₀) fun h => by
    rw [← h, zero_mul] at hi₀
    exact lt_irrefl _ hi₀
  have ha0 : 0 < a i₀ := lt_of_le_of_ne (ha i₀) fun h => by
    rw [← h, mul_zero] at hi₀
    exact lt_irrefl _ hi₀
  have hb0 : 0 < b i₀ := lt_of_le_of_ne (hb i₀) fun h => ha0.ne' (hab i₀ h.symm)
  have hTpos : 0 < ∑ i, α i * b i := lt_of_lt_of_le (mul_pos hα0 hb0)
    (Finset.single_le_sum (fun i _ => mul_nonneg (hα i) (hb i)) (mem_univ i₀))
  set S := ∑ i, α i * a i with hS
  set T := ∑ i, α i * b i with hT
  have hST : 0 < S / T := div_pos hSpos hTpos
  have key : ∀ i, α i * a i - α i * b i * (S / T) ≤
      α i * a i * log (a i / b i) - α i * a i * log (S / T) := by
    intro i
    rcases (mul_nonneg (hα i) (ha i)).eq_or_lt with h1 | h1
    · rw [← h1]
      have : 0 ≤ α i * b i * (S / T) := mul_nonneg (mul_nonneg (hα i) (hb i)) hST.le
      simp only [zero_mul]
      linarith
    · have hαi : 0 < α i := lt_of_le_of_ne (hα i) fun h => by
        rw [← h, zero_mul] at h1
        exact lt_irrefl _ h1
      have hai : 0 < a i := lt_of_le_of_ne (ha i) fun h => by
        rw [← h, mul_zero] at h1
        exact lt_irrefl _ h1
      have hbi : 0 < b i := lt_of_le_of_ne (hb i) fun h => hai.ne' (hab i h.symm)
      have hv : 0 < α i * b i * (S / T) := mul_pos (mul_pos hαi hbi) hST
      have h := sub_le_mul_log_div h1.le hv.le fun h => absurd h hv.ne'
      have e : α i * a i / (α i * b i * (S / T)) = (a i / b i) / (S / T) := by
        have := hαi.ne'
        have := hbi.ne'
        have := hST.ne'
        field_simp
      rw [e, log_div (div_pos hai hbi).ne' hST.ne'] at h
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← hS, ← hT] at hsum
  have e : T * (S / T) = S := by
    have := hTpos.ne'
    field_simp
  linarith

def twoStageWeight (δ : ℝ) (q : Fin n → ℝ) (H B : Finset (Fin n)) : ℝ :=
  (∏ _x ∈ H, (1 - δ)) * (∏ x ∈ B \ H, (δ - q x)) * ∏ x ∈ Bᶜ, q x

theorem retentionWeight_eq_sum_twoStageWeight (δ : ℝ) (q : Fin n → ℝ) (B : Finset (Fin n)) :
    retentionWeight (fun x => 1 - q x) B =
      ∑ H, (if H ⊆ B then twoStageWeight δ q H B else 0) := by
  unfold retentionWeight twoStageWeight
  have e : ∏ x ∈ B, (1 - q x) = ∏ x ∈ B, ((1 - δ) + (δ - q x)) :=
    Finset.prod_congr rfl fun x _ => by ring
  rw [e, Finset.prod_add, Finset.sum_mul, ← Finset.sum_filter]
  have hB : (univ.filter fun H => H ⊆ B) = B.powerset := by
    ext H
    simp
  rw [hB]
  refine Finset.sum_congr rfl fun H _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun x _ => by ring

theorem sum_twoStageWeight (δ : ℝ) (q : Fin n → ℝ) (H : Finset (Fin n)) :
    ∑ B, (if H ⊆ B then twoStageWeight δ q H B else 0) =
      retentionWeight (fun _ => 1 - δ) H := by
  set f : Fin n → ℝ := fun x => if x ∈ H then 1 else δ - q x with hf
  set g : Fin n → ℝ := fun x => if x ∈ H then 0 else q x with hg
  have hB : ∀ B : Finset (Fin n), (if H ⊆ B then twoStageWeight δ q H B else 0) =
      (∏ x ∈ H, (1 - δ)) * ((∏ x ∈ B, f x) * ∏ x ∈ Bᶜ, g x) := fun B => by
    unfold twoStageWeight
    by_cases hHB : H ⊆ B
    · rw [ite_eq_left hHB, mul_assoc]
      congr 2
      · rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.sdiff_eq_filter]
      · exact (Finset.prod_congr rfl fun x hx => by
          have hxH : x ∉ H := fun h => (Finset.mem_compl.1 hx) (hHB h)
          simp only [hg, ite_eq_right hxH]).symm
    · rw [ite_eq_right hHB]
      obtain ⟨x, hxH, hxB⟩ := Finset.not_subset.1 hHB
      have h0 : ∏ x ∈ Bᶜ, g x = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.2 hxB) (by simp only [hg, ite_eq_left hxH])
      rw [h0, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun B _ => hB B, ← Finset.mul_sum, sum_prod_mul_prod_compl]
  unfold retentionWeight
  congr 1
  have e : ∀ x, f x + g x = if x ∈ H then 1 else δ := fun x => by
    simp only [hf, hg]
    split_ifs <;> ring
  rw [Finset.prod_congr rfl fun x _ => e x, Finset.prod_ite, Finset.prod_const_one, one_mul]
  have hc : (univ.filter fun x => x ∉ H) = Hᶜ := by
    ext x
    simp
  rw [hc]
  exact Finset.prod_congr rfl fun x _ => by ring

theorem restrictCompl_restrictCompl {H B : Finset (Fin n)} (h : H ⊆ B) (c : Fin s)
    (σ : Fin n → Fin s) : restrictCompl B c (restrictCompl H c σ) = restrictCompl B c σ := by
  funext z
  unfold restrictCompl
  by_cases hz : z ∈ B
  · rw [ite_eq_left hz, ite_eq_left hz]
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right fun h' => hz (h h')]

theorem twoStageWeight_restrictCompl {H B : Finset (Fin n)} (h : H ⊆ B) (δ : ℝ)
    (p : Fin n → Fin s → ℝ) (c : Fin s) (σ : Fin n → Fin s) :
    twoStageWeight δ (fun x => 1 - p x (restrictCompl H c σ x)) H B =
      twoStageWeight δ (fun x => 1 - p x (σ x)) H B := by
  unfold twoStageWeight
  have h1 : ∀ x, x ∉ H → restrictCompl H c σ x = σ x := fun x hx => by
    unfold restrictCompl
    rw [ite_eq_right hx]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun x hx => by
      simp only [h1 x (Finset.mem_sdiff.1 hx).2]
  · exact Finset.prod_congr rfl fun x hx => by
      simp only [h1 x fun h' => (Finset.mem_compl.1 hx) (h h')]

theorem classMass_eq_zero_of_classMass {G μ : (Fin n → Fin s) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hGμ : ∀ σ, μ σ = 0 → G σ = 0) {B : Finset (Fin n)} {c : Fin s} {τ : Fin n → Fin s}
    (h : classMass B c μ τ = 0) : classMass B c G τ = 0 := by
  unfold classMass
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with h'
  · have hle := le_classMass hμ0 σ (B := B) (c := c)
    rw [h', h] at hle
    exact hGμ σ (le_antisymm hle (hμ0 σ))
  · rfl

def revealWeight (δ : ℝ) (p : Fin n → Fin s → ℝ) (c : Fin s) (B : Finset (Fin n))
    (τ₀ : Fin n → Fin s) (i : Finset (Fin n) × (Fin n → Fin s)) : ℝ :=
  if i.1 ⊆ B then (if restrictCompl B c i.2 = τ₀ then
    twoStageWeight δ (fun x => 1 - p x (i.2 x)) i.1 B else 0) else 0

theorem classMass_retention_eq (δ : ℝ) (p : Fin n → Fin s → ℝ) (G : (Fin n → Fin s) → ℝ)
    (c : Fin s) (B : Finset (Fin n)) (τ₀ : Fin n → Fin s) :
    classMass B c (fun σ => G σ * retentionWeight (fun x => p x (σ x)) B) τ₀ =
      ∑ i, revealWeight δ p c B τ₀ i * classMass i.1 c G i.2 := by
  have e1 : ∀ σ : Fin n → Fin s, retentionWeight (fun x => p x (σ x)) B =
      ∑ H, (if H ⊆ B then twoStageWeight δ (fun x => 1 - p x (σ x)) H B else 0) := fun σ => by
    rw [← retentionWeight_eq_sum_twoStageWeight]
    congr 1
    funext x
    ring
  have e2 : classMass B c (fun σ => G σ * retentionWeight (fun x => p x (σ x)) B) τ₀ =
      ∑ H, ∑ σ, G σ * revealWeight δ p c B τ₀ (H, σ) := by
    unfold classMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]
    unfold revealWeight
    dsimp only
    by_cases hr : restrictCompl B c σ = τ₀
    · rw [ite_eq_left hr, e1 σ]
      congr 1
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hH : H ⊆ B
      · rw [ite_eq_left hH, ite_eq_left hH, ite_eq_left hr]
      · rw [ite_eq_right hH, ite_eq_right hH]
    · rw [ite_eq_right hr]
      symm
      refine mul_eq_zero_of_right (G σ) (Finset.sum_eq_zero fun H _ => ?_)
      simp [hr]
  rw [e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [sum_mul_eq_sum_classMass H c G (fun σ => revealWeight δ p c B τ₀ (H, σ))]
  · exact Finset.sum_congr rfl fun τ _ => mul_comm _ _
  · intro σ
    unfold revealWeight
    dsimp only
    by_cases hH : H ⊆ B
    · rw [ite_eq_left hH, ite_eq_left hH, restrictCompl_restrictCompl hH,
        twoStageWeight_restrictCompl hH]
    · rw [ite_eq_right hH, ite_eq_right hH]

theorem sum_revealWeight (δ : ℝ) (p : Fin n → Fin s → ℝ) (c : Fin s)
    (i : Finset (Fin n) × (Fin n → Fin s)) :
    ∑ B, ∑ τ₀, revealWeight δ p c B τ₀ i = retentionWeight (fun _ => 1 - δ) i.1 := by
  rw [← sum_twoStageWeight δ (fun x => 1 - p x (i.2 x)) i.1]
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold revealWeight
  by_cases hH : i.1 ⊆ B
  · simp only [ite_eq_left hH]
    rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
  · simp only [ite_eq_right hH, Finset.sum_const_zero]

theorem revealWeight_nonneg {δ : ℝ} (hδ1 : δ ≤ 1) {p : Fin n → Fin s → ℝ}
    (hp : ∀ x a, 1 - δ ≤ p x a ∧ p x a ≤ 1) (c : Fin s) (B : Finset (Fin n))
    (τ₀ : Fin n → Fin s) (i : Finset (Fin n) × (Fin n → Fin s)) :
    0 ≤ revealWeight δ p c B τ₀ i := by
  unfold revealWeight twoStageWeight
  split_ifs
  · refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun x _ => by linarith)
      (Finset.prod_nonneg fun x _ => ?_)) (Finset.prod_nonneg fun x _ => ?_)
    · have := (hp x (i.2 x)).1
      linarith
    · have := (hp x (i.2 x)).2
      linarith
  · exact le_rfl
  · exact le_rfl

theorem sum_classMass_log_le {δ : ℝ} (hδ1 : δ ≤ 1) {p : Fin n → Fin s → ℝ}
    (hp : ∀ x a, 1 - δ ≤ p x a ∧ p x a ≤ 1) {G μ : (Fin n → Fin s) → ℝ}
    (hG0 : ∀ σ, 0 ≤ G σ) (hμ0 : ∀ σ, 0 ≤ μ σ) (hGμ : ∀ σ, μ σ = 0 → G σ = 0) (c : Fin s) :
    ∑ B, ∑ τ₀, classMass B c (fun σ => G σ * retentionWeight (fun x => p x (σ x)) B) τ₀ *
        log (classMass B c (fun σ => G σ * retentionWeight (fun x => p x (σ x)) B) τ₀ /
          classMass B c (fun σ => μ σ * retentionWeight (fun x => p x (σ x)) B) τ₀) ≤
      ∑ H, retentionWeight (fun _ => 1 - δ) H *
        ∑ τ, classMass H c G τ * log (classMass H c G τ / classMass H c μ τ) := by
  have hstep : ∀ B τ₀,
      classMass B c (fun σ => G σ * retentionWeight (fun x => p x (σ x)) B) τ₀ *
        log (classMass B c (fun σ => G σ * retentionWeight (fun x => p x (σ x)) B) τ₀ /
          classMass B c (fun σ => μ σ * retentionWeight (fun x => p x (σ x)) B) τ₀) ≤
      ∑ i, revealWeight δ p c B τ₀ i * classMass i.1 c G i.2 *
        log (classMass i.1 c G i.2 / classMass i.1 c μ i.2) := by
    intro B τ₀
    rw [classMass_retention_eq δ p G c B τ₀, classMass_retention_eq δ p μ c B τ₀]
    exact mul_log_sum_le (revealWeight_nonneg hδ1 hp c B τ₀)
      (fun i => classMass_nonneg hG0 i.2) (fun i => classMass_nonneg hμ0 i.2)
      fun i h => classMass_eq_zero_of_classMass hμ0 hGμ h
  refine (Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun τ₀ _ => hstep B τ₀).trans
    (le_of_eq ?_)
  have e : ∑ B, ∑ τ₀, ∑ i, revealWeight δ p c B τ₀ i * classMass i.1 c G i.2 *
      log (classMass i.1 c G i.2 / classMass i.1 c μ i.2) =
      ∑ i, (classMass i.1 c G i.2 * log (classMass i.1 c G i.2 / classMass i.1 c μ i.2)) *
        ∑ B, ∑ τ₀, revealWeight δ p c B τ₀ i := by
    rw [Finset.sum_congr rfl fun B _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ₀ _ => by ring
  rw [e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [sum_revealWeight]
  ring

theorem ent_eq_mul_relEntropy {Ω : Type} [Fintype Ω] {μ F : Ω → ℝ} (hμ : IsLaw μ)
    (hF : ∀ ω, 0 ≤ F ω) (hZ : 0 < ∑ ω, μ ω * F ω) :
    ent μ F = (∑ ω, μ ω * F ω) * relEntropy (fun ω => μ ω * F ω / ∑ ω, μ ω * F ω) μ := by
  set Z := ∑ ω, μ ω * F ω with hZdef
  unfold ent relEntropy
  rw [← hZdef, Finset.mul_sum]
  have e : ∀ ω, Z * (μ ω * F ω / Z * log (μ ω * F ω / Z / μ ω)) =
      μ ω * (F ω * log (F ω)) - μ ω * F ω * log Z := by
    intro ω
    rcases (hμ.1 ω).eq_or_lt with h0 | hμp
    · rw [← h0]
      simp
    rcases (hF ω).eq_or_lt with h1 | hFp
    · rw [← h1]
      simp
    have e1 : μ ω * F ω / Z / μ ω = F ω / Z := by
      have := hμp.ne'
      have := hZ.ne'
      field_simp
    rw [e1, log_div hFp.ne' hZ.ne']
    have := hZ.ne'
    field_simp
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_sub_distrib, ← Finset.sum_mul]

theorem classMass_const_mul (B : Finset (Fin n)) (c : Fin s) (a : ℝ) (G : (Fin n → Fin s) → ℝ)
    (τ : Fin n → Fin s) : classMass B c (fun σ => a * G σ) τ = a * classMass B c G τ := by
  unfold classMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp

theorem revealedPart_le {K δ : ℝ} (hK : 1 ≤ K) {k : Fin s → ℕ} (hk : ∑ a, k a = n)
    (hn : 1 ≤ n) {A A' : Fin n → Fin s → ℝ} (hA' : ∀ x a, 1 ≤ A' x a ∧ A' x a ≤ K)
    (hp : ∀ x a, 1 - δ ≤ A x a / A' x a ∧ A x a / A' x a ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (c : Fin s) {F : (Fin n → Fin s) → ℝ} (hF : ∀ σ, 0 ≤ F σ) :
    revealedPart k A A' c F ≤
      (2 * min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) + 2) * δ * ent (fieldLaw k A') F := by
  have hA'0 : ∀ x a, 0 < A' x a := fun x a => lt_of_lt_of_le one_pos (hA' x a).1
  have hμ := isLaw_fieldLaw (k := k) hA'0 hk
  set μ := fieldLaw k A' with hμdef
  set Z := ∑ σ, μ σ * F σ with hZdef
  have hG0 : ∀ σ, 0 ≤ μ σ * F σ := fun σ => mul_nonneg (hμ.1 σ) (hF σ)
  have hGμ : ∀ σ, μ σ = 0 → μ σ * F σ = 0 := fun σ h => by rw [h, zero_mul]
  have hrev : revealedPart k A A' c F = ∑ B, ∑ τ₀,
      classMass B c (fun σ => μ σ * F σ *
        retentionWeight (fun x => A x (σ x) / A' x (σ x)) B) τ₀ *
      log (classMass B c (fun σ => μ σ * F σ *
        retentionWeight (fun x => A x (σ x) / A' x (σ x)) B) τ₀ /
        classMass B c (fun σ => μ σ *
          retentionWeight (fun x => A x (σ x) / A' x (σ x)) B) τ₀) - Z * log Z := by
    unfold revealedPart
    congr 1
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun τ₀ _ => ?_
    have e1 : (fun σ => jointWeight k A A' B σ * F σ) = (fun σ => μ σ * F σ *
        retentionWeight (fun x => A x (σ x) / A' x (σ x)) B) := funext fun σ => by
      unfold jointWeight retentionProbability
      ring
    rw [e1]
    rfl
  have h5 := sum_classMass_log_le hδ1 (p := fun x a => A x a / A' x a) hp hG0 hμ.1 hGμ c
  rw [hrev]
  rcases (Finset.sum_nonneg fun σ (_ : σ ∈ univ) => hG0 σ).eq_or_lt with hZ0 | hZpos
  · have hZ0' : Z = 0 := hZ0.symm
    have hz : ∀ σ, μ σ * F σ = 0 := fun σ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hG0 j).1 hZ0.symm σ (mem_univ σ)
    have hcm : ∀ H τ, classMass H c (fun σ => μ σ * F σ) τ = 0 := fun H τ => by
      unfold classMass
      exact Finset.sum_eq_zero fun σ _ => by simp [hz]
    simp only [hcm, zero_div, log_zero, mul_zero, Finset.sum_const_zero] at h5
    have hent : ent μ F = 0 := by
      unfold ent
      rw [← hZdef, hZ0', zero_mul, sub_zero]
      exact Finset.sum_eq_zero fun σ _ => by rw [← mul_assoc, hz σ, zero_mul]
    rw [hent, mul_zero, hZ0', zero_mul, sub_zero]
    exact h5
  have hZne : Z ≠ 0 := hZpos.ne'
  set ν : (Fin n → Fin s) → ℝ := fun σ => μ σ * F σ / Z with hνdef
  have hν0 : ∀ σ, 0 ≤ ν σ := fun σ => div_nonneg (hG0 σ) hZpos.le
  have hν1 : ∑ σ, ν σ = 1 := by
    rw [hνdef, ← Finset.sum_div, ← hZdef, div_self hZpos.ne']
  have hνμ : ∀ σ, μ σ = 0 → ν σ = 0 := fun σ h => by
    simp only [hνdef, h, zero_mul, zero_div]
  have hGν : ∀ σ, μ σ * F σ = Z * ν σ := fun σ => by
    simp only [hνdef]
    field_simp
  have hcm : ∀ H τ, classMass H c (fun σ => μ σ * F σ) τ = Z * classMass H c ν τ :=
    fun H τ => by
      rw [← classMass_const_mul]
      congr 1
      funext σ
      exact hGν σ
  have hμc : ∀ σ, μ σ ≠ 0 → σ ∈ colourings k := fun σ h => by
    by_contra hσ
    exact h (fieldLaw_eq_zero hσ)
  have hinner : ∀ H, ∑ τ, classMass H c (fun σ => μ σ * F σ) τ *
      log (classMass H c (fun σ => μ σ * F σ) τ / classMass H c μ τ) =
      Z * marginalEntropy c ν μ H + Z * log Z := by
    intro H
    unfold marginalEntropy
    rw [sum_mul_restrictCompl H c ν (fun τ => log (classMass H c ν τ / classMass H c μ τ)),
      Finset.mul_sum]
    have hsumν : ∑ τ, classMass H c ν τ = 1 := by rw [sum_classMass, hν1]
    have e : Z * log Z = ∑ τ, Z * classMass H c ν τ * log Z := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsumν, mul_one]
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hcm]
    rcases (classMass_nonneg hν0 (B := H) (c := c) τ).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    have hμpos : 0 < classMass H c μ τ := by
      rcases (classMass_nonneg hμ.1 (B := H) (c := c) τ).eq_or_lt with h0 | h0
      · exact absurd (classMass_eq_zero_of_classMass hμ.1 hνμ h0.symm) hpos.ne'
      · exact h0
    rw [mul_div_assoc, log_mul hZpos.ne' (div_pos hpos hμpos).ne']
    ring
  simp only [hinner] at h5
  have hbound := sum_retentionWeight_mul_le (G := marginalEntropy c ν μ)
    (θ := (2 * min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) + 2) * relEntropy ν μ) hδ0 hδ1 hn
    fun m hm => avgSub_marginalEntropy_le_linear hK hA' hk ⟨hν0, hν1⟩ hνμ hn c hm
  have hsplit : ∑ H, retentionWeight (fun _ => 1 - δ) H *
      (Z * marginalEntropy c ν μ H + Z * log Z) =
      Z * ∑ H, retentionWeight (fun _ => 1 - δ) H * marginalEntropy c ν μ H + Z * log Z := by
    have e : ∑ H : Finset (Fin n), retentionWeight (fun _ => 1 - δ) H * (Z * log Z) =
        Z * log Z := by
      rw [← Finset.sum_mul, sum_retentionWeight, one_mul]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [e, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun H _ => by ring
  rw [hsplit] at h5
  have hent := ent_eq_mul_relEntropy hμ hF hZpos
  rw [← hZdef] at hent
  have hνeq : (fun ω => μ ω * F ω / Z) = ν := rfl
  rw [hνeq] at hent
  rw [hent]
  have hb2 := mul_le_mul_of_nonneg_left hbound hZpos.le
  nlinarith

end

end B0167
