module

public import B0167.Exclusion.Embedding
public import B0167.Subset.RandomSubset

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

def restrictCompl (B : Finset (Fin n)) (c : Fin s) (σ : Fin n → Fin s) : Fin n → Fin s :=
  fun z => if z ∈ B then c else σ z

def classMass (B : Finset (Fin n)) (c : Fin s) (ν : (Fin n → Fin s) → ℝ)
    (τ : Fin n → Fin s) : ℝ :=
  ∑ σ, if restrictCompl B c σ = τ then ν σ else 0

def siteClassMass (B : Finset (Fin n)) (c : Fin s) (ν : (Fin n → Fin s) → ℝ) (x : Fin n)
    (p : (Fin n → Fin s) × Fin s) : ℝ :=
  ∑ σ, if restrictCompl B c σ = p.1 ∧ σ x = p.2 then ν σ else 0

def marginalEntropy (c : Fin s) (ν μ : (Fin n → Fin s) → ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ σ, ν σ * log (classMass B c ν (restrictCompl B c σ) / classMass B c μ (restrictCompl B c σ))

def remainingCount (k : Fin s → ℕ) (B : Finset (Fin n)) (τ : Fin n → Fin s) (a : Fin s) : ℕ :=
  k a - (univ.filter fun z => z ∉ B ∧ τ z = a).card

theorem restrictCompl_eq_iff {B : Finset (Fin n)} {c : Fin s} {σ σ' : Fin n → Fin s} :
    restrictCompl B c σ' = restrictCompl B c σ ↔ ∀ z ∉ B, σ' z = σ z := by
  constructor
  · intro h z hz
    have h' := congrFun h z
    simpa [restrictCompl, hz] using h'
  · intro h
    funext z
    unfold restrictCompl
    split_ifs with hz
    · rfl
    · exact h z hz

theorem restrictCompl_erase_eq_iff {B : Finset (Fin n)} {x : Fin n} (_hx : x ∈ B) {c : Fin s}
    {σ σ' : Fin n → Fin s} :
    restrictCompl (B.erase x) c σ' = restrictCompl (B.erase x) c σ ↔
      restrictCompl B c σ' = restrictCompl B c σ ∧ σ' x = σ x := by
  rw [restrictCompl_eq_iff, restrictCompl_eq_iff]
  constructor
  · intro h
    exact ⟨fun z hz => h z fun hz' => hz (Finset.mem_of_mem_erase hz'), h x (by simp)⟩
  · rintro ⟨h1, h2⟩ z hz
    by_cases hzx : z = x
    · rw [hzx]
      exact h2
    · exact h1 z fun hzB => hz (Finset.mem_erase.2 ⟨hzx, hzB⟩)

theorem restrictCompl_comp_swap {B : Finset (Fin n)} {x y : Fin n} (hx : x ∈ B) (hy : y ∈ B)
    (c : Fin s) (σ : Fin n → Fin s) :
    restrictCompl B c (σ ∘ Equiv.swap x y) = restrictCompl B c σ := by
  rw [restrictCompl_eq_iff]
  intro z hz
  have hzx : z ≠ x := fun h => hz (h ▸ hx)
  have hzy : z ≠ y := fun h => hz (h ▸ hy)
  simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

theorem classMass_restrictCompl_erase {B : Finset (Fin n)} {x : Fin n} (hx : x ∈ B) (c : Fin s)
    (ν : (Fin n → Fin s) → ℝ) (σ : Fin n → Fin s) :
    classMass (B.erase x) c ν (restrictCompl (B.erase x) c σ) =
      siteClassMass B c ν x (restrictCompl B c σ, σ x) := by
  unfold classMass siteClassMass
  simp only [restrictCompl_erase_eq_iff hx]

theorem restrictCompl_empty (c : Fin s) (σ : Fin n → Fin s) : restrictCompl ∅ c σ = σ := by
  funext z
  simp [restrictCompl]

theorem restrictCompl_univ (c : Fin s) (σ : Fin n → Fin s) :
    restrictCompl univ c σ = fun _ => c := by
  funext z
  simp [restrictCompl]

theorem classMass_empty (c : Fin s) (ν : (Fin n → Fin s) → ℝ) (σ : Fin n → Fin s) :
    classMass ∅ c ν σ = ν σ := by
  unfold classMass
  simp [restrictCompl_empty]

theorem classMass_univ (c : Fin s) (ν : (Fin n → Fin s) → ℝ) (σ : Fin n → Fin s) :
    classMass univ c ν (restrictCompl univ c σ) = ∑ σ', ν σ' := by
  unfold classMass
  simp [restrictCompl_univ]

theorem sum_siteClassMass_mul (B : Finset (Fin n)) (c : Fin s) (u : (Fin n → Fin s) → ℝ)
    (x : Fin n) (G : (Fin n → Fin s) × Fin s → ℝ) :
    ∑ p, siteClassMass B c u x p * G p = ∑ σ, u σ * G (restrictCompl B c σ, σ x) := by
  unfold siteClassMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : ∀ p : (Fin n → Fin s) × Fin s,
      (if restrictCompl B c σ = p.1 ∧ σ x = p.2 then u σ else 0) * G p =
        if (restrictCompl B c σ, σ x) = p then u σ * G p else 0 := fun p => by
    by_cases h : (restrictCompl B c σ, σ x) = p
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Prod.ext h'.1 h'.2), zero_mul]
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_ite_eq]
  simp

theorem sum_siteClassMass (B : Finset (Fin n)) (c : Fin s) (u : (Fin n → Fin s) → ℝ)
    (x : Fin n) : ∑ p, siteClassMass B c u x p = ∑ σ, u σ := by
  have h := sum_siteClassMass_mul B c u x fun _ => 1
  simpa using h

theorem siteClassMass_le_classMass {B : Finset (Fin n)} {c : Fin s} {u : (Fin n → Fin s) → ℝ}
    (hu : ∀ σ, 0 ≤ u σ) (x : Fin n) (p : (Fin n → Fin s) × Fin s) :
    siteClassMass B c u x p ≤ classMass B c u p.1 := by
  unfold siteClassMass classMass
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact hu σ
  · exact le_rfl

theorem le_siteClassMass {B : Finset (Fin n)} {c : Fin s} {u : (Fin n → Fin s) → ℝ}
    (hu : ∀ σ, 0 ≤ u σ) (x : Fin n) (σ : Fin n → Fin s) :
    u σ ≤ siteClassMass B c u x (restrictCompl B c σ, σ x) := by
  unfold siteClassMass
  have h := Finset.single_le_sum (f := fun σ' => if restrictCompl B c σ' =
    (restrictCompl B c σ, σ x).1 ∧ σ' x = (restrictCompl B c σ, σ x).2 then u σ' else 0)
    (fun σ' _ => by split_ifs <;> first | exact hu σ' | exact le_rfl) (mem_univ σ)
  simpa using h

theorem le_classMass {B : Finset (Fin n)} {c : Fin s} {u : (Fin n → Fin s) → ℝ}
    (hu : ∀ σ, 0 ≤ u σ) (σ : Fin n → Fin s) : u σ ≤ classMass B c u (restrictCompl B c σ) := by
  unfold classMass
  have h := Finset.single_le_sum (f := fun σ' => if restrictCompl B c σ' = restrictCompl B c σ
    then u σ' else 0) (fun σ' _ => by split_ifs <;> first | exact hu σ' | exact le_rfl)
    (mem_univ σ)
  simpa using h

theorem siteClassMass_nonneg {B : Finset (Fin n)} {c : Fin s} {u : (Fin n → Fin s) → ℝ}
    (hu : ∀ σ, 0 ≤ u σ) (x : Fin n) (p : (Fin n → Fin s) × Fin s) :
    0 ≤ siteClassMass B c u x p :=
  Finset.sum_nonneg fun σ _ => by split_ifs <;> first | exact hu σ | exact le_rfl

theorem card_filter_mem_eq_remainingCount {k : Fin s → ℕ} {σ : Fin n → Fin s}
    (hσ : σ ∈ colourings k) (B : Finset (Fin n)) (c : Fin s) (a : Fin s) :
    (B.filter fun y => σ y = a).card = remainingCount k B (restrictCompl B c σ) a := by
  have hk : (univ.filter fun z => σ z = a).card = k a := (mem_filter.1 hσ).2 a
  have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter fun z => σ z = a)
    (fun z => z ∈ B)
  rw [Finset.filter_filter, Finset.filter_filter, hk] at hsplit
  have e1 : (univ.filter fun z => σ z = a ∧ z ∈ B) = B.filter fun y => σ y = a := by
    ext z
    simp [and_comm]
  have e2 : (univ.filter fun z => σ z = a ∧ z ∉ B) =
      univ.filter fun z => z ∉ B ∧ restrictCompl B c σ z = a := by
    refine Finset.filter_congr fun z _ => ?_
    simp only [restrictCompl]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by rw [ite_eq_right h2]; exact h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [ite_eq_right h1] at h2, h1⟩
  rw [e1, e2] at hsplit
  unfold remainingCount
  omega

variable {k : Fin s → ℕ}

theorem fieldLaw_one_comp (p : Equiv.Perm (Fin n)) (σ : Fin n → Fin s) :
    fieldLaw k (fun _ _ => 1) (σ ∘ p) = fieldLaw k (fun _ _ => 1) σ := by
  rw [fieldLaw_one_eq, fieldLaw_one_eq, if_congr (comp_mem_colourings_iff p) rfl rfl]

theorem fieldLaw_one_nonneg (σ : Fin n → Fin s) : 0 ≤ fieldLaw k (fun _ _ => 1) σ := by
  rw [fieldLaw_one_eq]
  split_ifs
  · positivity
  · exact le_rfl

theorem mem_colourings_of_fieldLaw_ne {σ : Fin n → Fin s}
    (h : fieldLaw k (fun _ _ => 1) σ ≠ 0) : σ ∈ colourings k := by
  by_contra hσ
  rw [fieldLaw_one_eq, ite_eq_right hσ] at h
  exact h rfl

theorem sum_mem_siteClassMass_eq {u : (Fin n → Fin s) → ℝ}
    (hu : ∀ σ, u σ ≠ 0 → σ ∈ colourings k) (B : Finset (Fin n)) (c : Fin s)
    (p : (Fin n → Fin s) × Fin s) :
    ∑ y ∈ B, siteClassMass B c u y p = classMass B c u p.1 * remainingCount k B p.1 p.2 := by
  unfold siteClassMass classMass
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h1 : restrictCompl B c σ = p.1
  · rw [ite_eq_left h1]
    by_cases h0 : u σ = 0
    · simp [h0]
    · have hσ := hu σ h0
      have hc := card_filter_mem_eq_remainingCount hσ B c p.2
      rw [h1] at hc
      have e : ∑ y ∈ B, (if restrictCompl B c σ = p.1 ∧ σ y = p.2 then u σ else 0) =
          ∑ y ∈ B, if σ y = p.2 then u σ else 0 :=
        Finset.sum_congr rfl fun y _ => by simp only [h1, true_and]
      rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc, mul_comm]
  · rw [ite_eq_right h1, zero_mul]
    exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right fun h => h1 h.1]

theorem siteClassMass_symm {μ : (Fin n → Fin s) → ℝ}
    (hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ) {B : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (c : Fin s) (p : (Fin n → Fin s) × Fin s) :
    siteClassMass B c μ x p = siteClassMass B c μ y p := by
  unfold siteClassMass
  conv_lhs => rw [← sum_comp_swap_eq _ x y]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [restrictCompl_comp_swap hx hy, hμs]
  simp [Equiv.swap_apply_left]

theorem siteClassMass_mul_sq_comp_swap {μ : (Fin n → Fin s) → ℝ}
    (hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ) {B : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (c : Fin s) (f : (Fin n → Fin s) → ℝ)
    (p : (Fin n → Fin s) × Fin s) :
    siteClassMass B c (fun σ => μ σ * f σ ^ 2) y p =
      ∑ σ, (if restrictCompl B c σ = p.1 ∧ σ x = p.2 then μ σ else 0) *
        f (σ ∘ Equiv.swap x y) ^ 2 := by
  simp only [siteClassMass]
  conv_lhs => rw [← sum_comp_swap_eq _ x y]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [restrictCompl_comp_swap hx hy, hμs]
  simp only [Function.comp_apply, Equiv.swap_apply_right]
  split_ifs <;> ring

theorem sq_sqrt_sub_sqrt_le {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (a b : ι → ℝ) :
    (√(∑ i, w i * a i ^ 2) - √(∑ i, w i * b i ^ 2)) ^ 2 ≤ ∑ i, w i * (a i - b i) ^ 2 := by
  have hA : 0 ≤ ∑ i, w i * a i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hB : 0 ≤ ∑ i, w i * b i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hcs : ∑ i, w i * a i * b i ≤ √(∑ i, w i * a i ^ 2) * √(∑ i, w i * b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √(w i) * a i)
      (fun i => √(w i) * b i)
    have e1 : ∀ i, √(w i) * a i * (√(w i) * b i) = w i * a i * b i := fun i => by
      rw [show √(w i) * a i * (√(w i) * b i) = (√(w i) * √(w i)) * a i * b i by ring,
        Real.mul_self_sqrt (hw i)]
    have e2 : ∀ (i : ι) (t : ι → ℝ), (√(w i) * t i) ^ 2 = w i * t i ^ 2 := fun i t => by
      rw [mul_pow, Real.sq_sqrt (hw i)]
    simp only [e1, e2] at h
    exact h
  have e3 : ∑ i, w i * (a i - b i) ^ 2 =
      ∑ i, w i * a i ^ 2 + ∑ i, w i * b i ^ 2 - 2 * ∑ i, w i * a i * b i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3, sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

theorem sum_sqrt_siteClassMass_sub_sq_le {μ : (Fin n → Fin s) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ) {B : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (c : Fin s) (f : (Fin n → Fin s) → ℝ) :
    ∑ p, (√(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) -
        √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) y p)) ^ 2 ≤
      ∑ σ, μ σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 := by
  by_cases hxy : x = y
  · subst hxy
    have h0 : ∀ p, (√(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) -
        √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) ^ 2 = 0 := fun p => by ring
    rw [Finset.sum_congr rfl fun p _ => h0 p, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun σ _ => mul_nonneg (hμ0 σ) (sq_nonneg _)
  have hw : ∀ (p : (Fin n → Fin s) × Fin s) σ,
      0 ≤ (if restrictCompl B c σ = p.1 ∧ σ x = p.2 then μ σ else 0) :=
    fun p σ => by split_ifs <;> first | exact hμ0 σ | exact le_rfl
  have hx' : ∀ p, siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p =
      ∑ σ, (if restrictCompl B c σ = p.1 ∧ σ x = p.2 then μ σ else 0) * f σ ^ 2 := fun p => by
    simp only [siteClassMass]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  have h1 : ∀ p, (√(siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p) -
      √(siteClassMass B c (fun σ => μ σ * f σ ^ 2) y p)) ^ 2 ≤
      siteClassMass B c (fun σ => μ σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2) x p := fun p => by
    rw [hx' p, siteClassMass_mul_sq_comp_swap hμs hx hy c f p]
    refine (sq_sqrt_sub_sqrt_le (hw p) _ _).trans (le_of_eq ?_)
    simp only [siteClassMass]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  exact sum_siteClassMass B c _ x

theorem sum_unifOn_mul {m : ℕ} (B : Finset (Fin n)) (G : Fin n → ℝ) :
    ∑ x, unifOn m B x * G x = (m : ℝ)⁻¹ * ∑ x ∈ B, G x := by
  unfold unifOn
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ B)]
  rw [Finset.sum_eq_zero (s := univ.filter fun x => ¬ x ∈ B) fun x hx => by
    rw [ite_eq_right (mem_filter.1 hx).2, zero_mul], add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]

theorem ent_unifOn_eq {m : ℕ} (B : Finset (Fin n)) (g : Fin n → ℝ) :
    ent (unifOn m B) g = (m : ℝ)⁻¹ * ∑ x ∈ B, g x *
      (log (g x) - log ((m : ℝ)⁻¹ * ∑ y ∈ B, g y)) := by
  unfold ent
  rw [sum_unifOn_mul, sum_unifOn_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem log_div_sub_log_div {N1 D1 N0 D0 m r S T : ℝ} (hN1 : 0 < N1) (hN0 : 0 < N0)
    (hD0 : 0 < D0) (hm : 0 < m) (hr : 0 < r) (hS : S = N0 * r) (hT : T = D0 * r)
    (hD1 : T = m * D1) :
    log (N1 / D1) - log (N0 / D0) = log N1 - log (m⁻¹ * S) := by
  have hD1' : D1 = D0 * r / m := by
    rw [eq_div_iff hm.ne', mul_comm, ← hD1, hT]
  subst hS
  have h1 : D0 * r ≠ 0 := (mul_pos hD0 hr).ne'
  have h2 : D0 * r / m ≠ 0 := (div_pos (mul_pos hD0 hr) hm).ne'
  have h3 : N0 * r ≠ 0 := (mul_pos hN0 hr).ne'
  rw [hD1', Real.log_div hN1.ne' h2, Real.log_div h1 hm.ne', Real.log_mul hD0.ne' hr.ne',
    Real.log_div hN0.ne' hD0.ne', Real.log_mul (inv_ne_zero hm.ne') h3,
    Real.log_mul hN0.ne' hr.ne', Real.log_inv]
  ring

theorem marginalEntropy_erase_sub {μ ν : (Fin n → Fin s) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hν0 : ∀ σ, 0 ≤ ν σ) (hμc : ∀ σ, μ σ ≠ 0 → σ ∈ colourings k)
    (hνμ : ∀ σ, ν σ ≠ 0 → μ σ ≠ 0) (hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ)
    {B : Finset (Fin n)} {m : ℕ} (hB : B.card = m) {x : Fin n} (hx : x ∈ B) (c : Fin s) :
    marginalEntropy c ν μ (B.erase x) - marginalEntropy c ν μ B =
      ∑ σ, ν σ * (log (siteClassMass B c ν x (restrictCompl B c σ, σ x)) -
        log ((m : ℝ)⁻¹ * ∑ y ∈ B, siteClassMass B c ν y (restrictCompl B c σ, σ x))) := by
  have hνc : ∀ σ, ν σ ≠ 0 → σ ∈ colourings k := fun σ h => hμc σ (hνμ σ h)
  unfold marginalEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_sub]
  by_cases h0 : ν σ = 0
  · rw [h0, zero_mul, zero_mul]
  have hμσ := hνμ σ h0
  have hσ := hμc σ hμσ
  have hνpos : 0 < ν σ := lt_of_le_of_ne (hν0 σ) (Ne.symm h0)
  have hμpos : 0 < μ σ := lt_of_le_of_ne (hμ0 σ) (Ne.symm hμσ)
  have hm : (0 : ℝ) < m := by
    have h1 : 0 < B.card := Finset.card_pos.2 ⟨x, hx⟩
    rw [hB] at h1
    exact_mod_cast h1
  have hr := card_filter_mem_eq_remainingCount hσ B c (σ x)
  have hr1 : 0 < (B.filter fun y => σ y = σ x).card :=
    Finset.card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  rw [hr] at hr1
  have hrpos : (0 : ℝ) < remainingCount k B (restrictCompl B c σ) (σ x) := Nat.cast_pos.2 hr1
  have hN1 := lt_of_lt_of_le hνpos (le_siteClassMass hν0 x σ (B := B) (c := c))
  have hN0 := lt_of_lt_of_le hνpos (le_classMass hν0 σ (B := B) (c := c))
  have hD0 := lt_of_lt_of_le hμpos (le_classMass hμ0 σ (B := B) (c := c))
  have hsumμ := sum_mem_siteClassMass_eq hμc B c (restrictCompl B c σ, σ x)
  have hsumν := sum_mem_siteClassMass_eq hνc B c (restrictCompl B c σ, σ x)
  have hsym : ∑ y ∈ B, siteClassMass B c μ y (restrictCompl B c σ, σ x) =
      (m : ℝ) * siteClassMass B c μ x (restrictCompl B c σ, σ x) := by
    rw [Finset.sum_congr rfl fun y hy => (siteClassMass_symm hμs hx hy c
      (restrictCompl B c σ, σ x)).symm, Finset.sum_const, hB, nsmul_eq_mul]
  rw [classMass_restrictCompl_erase hx, classMass_restrictCompl_erase hx]
  rw [log_div_sub_log_div hN1 hN0 hD0 hm hrpos hsumν hsumμ hsym]

theorem sum_erase_marginalEntropy_sub {μ ν : (Fin n → Fin s) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hν0 : ∀ σ, 0 ≤ ν σ) (hμc : ∀ σ, μ σ ≠ 0 → σ ∈ colourings k)
    (hνμ : ∀ σ, ν σ ≠ 0 → μ σ ≠ 0) (hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ)
    {B : Finset (Fin n)} {m : ℕ} (hB : B.card = m) (c : Fin s) :
    (m : ℝ)⁻¹ * ∑ x ∈ B, (marginalEntropy c ν μ (B.erase x) - marginalEntropy c ν μ B) =
      ∑ p, ent (unifOn m B) (fun x => siteClassMass B c ν x p) := by
  rw [Finset.sum_congr rfl fun x hx => marginalEntropy_erase_sub hμ0 hν0 hμc hνμ hμs hB hx c]
  simp only [ent_unifOn_eq]
  conv_rhs => rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (sum_siteClassMass_mul B c ν x (fun p => log (siteClassMass B c ν x p) -
      log ((m : ℝ)⁻¹ * ∑ y ∈ B, siteClassMass B c ν y p))).symm

theorem sum_powersetCard_succ_erase (m : ℕ) (G : Finset (Fin n) → ℝ) :
    ∑ B ∈ powersetCard (m + 1) (univ : Finset (Fin n)), ∑ x ∈ B, G (B.erase x) =
      ((n : ℝ) - m) * ∑ B ∈ powersetCard m (univ : Finset (Fin n)), G B := by
  have h1 : ∀ B ∈ powersetCard (m + 1) (univ : Finset (Fin n)), ∑ x ∈ B, G (B.erase x) =
      ∑ x, if x ∈ B then G (B.erase x) else 0 := fun B _ => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ x : Fin n, ∑ B ∈ powersetCard (m + 1) (univ : Finset (Fin n)),
      (if x ∈ B then G (B.erase x) else 0) =
      ∑ B ∈ powersetCard m (univ : Finset (Fin n)), if x ∉ B then G B else 0 := fun x => by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun B => B.erase x) (fun B => insert x B) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      simp only [mem_powersetCard, mem_filter] at hB ⊢
      refine ⟨⟨subset_univ _, ?_⟩, by simp⟩
      rw [Finset.card_erase_of_mem hB.2, hB.1.2, Nat.add_sub_cancel]
    · intro B hB
      simp only [mem_powersetCard, mem_filter] at hB ⊢
      refine ⟨⟨subset_univ _, ?_⟩, Finset.mem_insert_self x B⟩
      rw [Finset.card_insert_of_notMem hB.2, hB.1.2]
    · intro B hB
      simp only [mem_powersetCard, mem_filter] at hB
      exact Finset.insert_erase hB.2
    · intro B hB
      simp only [mem_powersetCard, mem_filter] at hB
      exact Finset.erase_insert hB.2
    · intro B _
      rfl
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hBc : B.card = m := (mem_powersetCard.1 hB).2
  have hc : (univ.filter fun x => x ∉ B).card = n - m := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ_sdiff,
      Fintype.card_fin, hBc]
  have hmn : m ≤ n := by
    have := Finset.card_le_univ B
    rw [hBc, Fintype.card_fin] at this
    exact this
  rw [hc, Nat.cast_sub hmn]

theorem avgSub_eq_avgSub_succ {m : ℕ} (hmn : m < n) (G : Finset (Fin n) → ℝ) :
    avgSub n m G =
      avgSub n (m + 1) (fun B => ((m : ℝ) + 1)⁻¹ * ∑ x ∈ B, G (B.erase x)) := by
  unfold avgSub
  rw [← Finset.mul_sum, sum_powersetCard_succ_erase]
  have hc := Nat.choose_succ_right_eq n m
  have hc' : ((n.choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) =
      (n.choose m : ℝ) * ((n : ℝ) - m) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hc
    push_cast [hmn.le] at this
    exact this
  have hC : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn.le
  have hC' : (0 : ℝ) < n.choose (m + 1) := by exact_mod_cast Nat.choose_pos hmn
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have e : ((n.choose (m + 1) : ℕ) : ℝ) = (n.choose m : ℝ) * ((n : ℝ) - m) / ((m : ℝ) + 1) := by
    rw [eq_div_iff hm1]
    exact hc'
  rw [div_eq_div_iff hC.ne' hC'.ne', e]
  ring

theorem avgSub_zero (G : Finset (Fin n) → ℝ) : avgSub n 0 G = G ∅ := by
  unfold avgSub
  simp

theorem avgSub_self (G : Finset (Fin n) → ℝ) : avgSub n n G = G univ := by
  unfold avgSub
  have h : powersetCard n (univ : Finset (Fin n)) = {univ} := by
    have := Finset.powersetCard_self (univ : Finset (Fin n))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  rw [h]
  simp

theorem ent_eq_sum_avgSub {μ : (Fin n → Fin s) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (hμc : ∀ σ, μ σ ≠ 0 → σ ∈ colourings k)
    (hμs : ∀ σ (x y : Fin n), μ (σ ∘ Equiv.swap x y) = μ σ) (c : Fin s)
    (f : (Fin n → Fin s) → ℝ) :
    ent μ (fun σ => f σ ^ 2) =
      ∑ m ∈ range n, avgSub n (m + 1) (fun B => ∑ p, ent (unifOn (m + 1) B)
        (fun x => siteClassMass B c (fun σ => μ σ * f σ ^ 2) x p)) := by
  have hν0 : ∀ σ, 0 ≤ μ σ * f σ ^ 2 := fun σ => mul_nonneg (hμ0 σ) (sq_nonneg _)
  have hνμ : ∀ σ, μ σ * f σ ^ 2 ≠ 0 → μ σ ≠ 0 := fun σ h h' => h (by rw [h', zero_mul])
  have h0 : marginalEntropy c (fun σ => μ σ * f σ ^ 2) μ ∅ =
      ∑ σ, μ σ * (f σ ^ 2 * log (f σ ^ 2)) := by
    simp only [marginalEntropy, restrictCompl_empty, classMass_empty]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : μ σ = 0
    · rw [hσ]
      ring
    · rw [mul_div_cancel_left₀ _ hσ]
      ring
  have hn : marginalEntropy c (fun σ => μ σ * f σ ^ 2) μ univ =
      (∑ σ, μ σ * f σ ^ 2) * log (∑ σ, μ σ * f σ ^ 2) := by
    simp only [marginalEntropy, classMass_univ, hμ1, div_one]
    rw [← Finset.sum_mul]
  have htel : ent μ (fun σ => f σ ^ 2) = ∑ m ∈ range n,
      (avgSub n m (marginalEntropy c (fun σ => μ σ * f σ ^ 2) μ) -
        avgSub n (m + 1) (marginalEntropy c (fun σ => μ σ * f σ ^ 2) μ)) := by
    rw [Finset.sum_range_sub', avgSub_zero, avgSub_self, h0, hn]
    rfl
  rw [htel]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m < n := Finset.mem_range.1 hm
  rw [avgSub_eq_avgSub_succ hmn (marginalEntropy c (fun σ => μ σ * f σ ^ 2) μ)]
  unfold avgSub
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBc : B.card = m + 1 := (mem_powersetCard.1 hB).2
  dsimp only
  rw [← sum_erase_marginalEntropy_sub hμ0 hν0 hμc hνμ hμs hBc c, Finset.sum_sub_distrib,
    Finset.sum_const, hBc, nsmul_eq_mul, mul_sub]
  push_cast
  rw [inv_mul_cancel_left₀ (by positivity : ((m : ℝ) + 1) ≠ 0)]

end

end B0167
