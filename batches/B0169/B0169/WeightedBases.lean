module

public import B0169.FlagBasis
public import B0169.GenericPoint
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0169

open Module Submodule Matrix

structure WeightedBases (k n : ℕ) (E : Type*) [Field E] where
  e : Basis (Fin k) E (Fin k → E)
  r : Basis (Fin n) E (Fin n → E)
  q : Basis (Fin n) E (Fin n → E)
  x : Fin k → ℝ
  y : Fin n → ℝ
  z : Fin n → ℝ

variable {F : Type*} [Field F] {k n : ℕ} {E : Type*} [Field E] [Algebra F E]

def CoversSupport (T : Fin k → Matrix (Fin n) (Fin n) F) (Φ : WeightedBases k n E) : Prop :=
  ∀ i a b, Φ.x i + Φ.y a + Φ.z b < 1 → Φ.r a ⬝ᵥ (specialise T (Φ.e i) *ᵥ Φ.q b) = 0

namespace WeightedBases

def cost (Φ : WeightedBases k n E) (κ : ℝ) : ℝ :=
  ∑ i, Φ.x i + κ * (∑ a, Φ.y a + ∑ b, Φ.z b)

def normSq (Φ : WeightedBases k n E) : ℝ :=
  ∑ i, Φ.x i ^ 2 + ∑ a, Φ.y a ^ 2 + ∑ b, Φ.z b ^ 2

def Nonneg (Φ : WeightedBases k n E) : Prop :=
  (∀ i, 0 ≤ Φ.x i) ∧ (∀ a, 0 ≤ Φ.y a) ∧ ∀ b, 0 ≤ Φ.z b

def SameFlags (Φ Ψ : WeightedBases k n E) : Prop :=
  (∀ s, lowerSpan (E := E) Φ.e Φ.x s = lowerSpan Ψ.e Ψ.x s) ∧
    (∀ s, lowerSpan (E := E) Φ.r Φ.y s = lowerSpan Ψ.r Ψ.y s) ∧
      ∀ s, lowerSpan (E := E) Φ.q Φ.z s = lowerSpan Ψ.q Ψ.z s

noncomputable def midpoint (Φ Ψ : WeightedBases k n E) : WeightedBases k n E where
  e := Φ.e
  r := Φ.r
  q := Φ.q
  x := fun i => (Φ.x i + Ψ.x i) / 2
  y := fun a => (Φ.y a + Ψ.y a) / 2
  z := fun b => (Φ.z b + Ψ.z b) / 2

end WeightedBases

open WeightedBases

def IsFeasible (T : Fin k → Matrix (Fin n) (Fin n) F) (κ c₀ : ℝ) (Φ : WeightedBases k n E) :
    Prop :=
  CoversSupport T Φ ∧ Φ.Nonneg ∧ Φ.cost κ ≤ c₀

theorem eq_zero_of_mem_span_of_forall {M : Type*} [AddCommGroup M] [Module E M]
    (φ : M →ₗ[E] E) {s : Set M} (h : ∀ v ∈ s, φ v = 0) {v : M} (hv : v ∈ span E s) :
    φ v = 0 :=
  LinearMap.mem_ker.1 ((Submodule.span_le.2 fun v hv => LinearMap.mem_ker.2 (h v hv)) hv)

theorem dotProduct_specialise_mulVec_eq_zero (T : Fin k → Matrix (Fin n) (Fin n) F)
    {A : Set (Fin k → E)} {P Q : Set (Fin n → E)}
    (h : ∀ c ∈ A, ∀ u ∈ P, ∀ w ∈ Q, u ⬝ᵥ (specialise T c *ᵥ w) = 0) :
    ∀ c ∈ span E A, ∀ u ∈ span E P, ∀ w ∈ span E Q, u ⬝ᵥ (specialise T c *ᵥ w) = 0 := by
  have h1 : ∀ c ∈ A, ∀ u ∈ P, ∀ w ∈ span E Q, u ⬝ᵥ (specialise T c *ᵥ w) = 0 := by
    intro c hc u hu w hw
    let φ : (Fin n → E) →ₗ[E] E :=
      { toFun := fun w => u ⬝ᵥ (specialise T c *ᵥ w)
        map_add' := fun w w' => by simp only [mulVec_add, dotProduct_add]
        map_smul' := fun a w => by simp only [mulVec_smul, dotProduct_smul, RingHom.id_apply] }
    exact eq_zero_of_mem_span_of_forall φ (fun w hw => h c hc u hu w hw) hw
  have h2 : ∀ c ∈ A, ∀ u ∈ span E P, ∀ w ∈ span E Q, u ⬝ᵥ (specialise T c *ᵥ w) = 0 := by
    intro c hc u hu w hw
    let φ : (Fin n → E) →ₗ[E] E :=
      { toFun := fun u => u ⬝ᵥ (specialise T c *ᵥ w)
        map_add' := fun u u' => add_dotProduct u u' _
        map_smul' := fun a u => by simp only [smul_dotProduct, RingHom.id_apply] }
    exact eq_zero_of_mem_span_of_forall φ (fun u hu => h1 c hc u hu w hw) hu
  intro c hc u hu w hw
  let φ : (Fin k → E) →ₗ[E] E :=
    { toFun := fun c => u ⬝ᵥ (specialise T c *ᵥ w)
      map_add' := fun c c' => by simp only [specialise_add, add_mulVec, dotProduct_add]
      map_smul' := fun a c => by
        have e : a • c = fun l => a * c l := rfl
        simp only [e, specialise_mul_left, smul_mulVec, dotProduct_smul,
          RingHom.id_apply] }
  exact eq_zero_of_mem_span_of_forall φ (fun c hc => h2 c hc u hu w hw) hc

theorem coversSupport_iff (T : Fin k → Matrix (Fin n) (Fin n) F) (Φ : WeightedBases k n E) :
    CoversSupport T Φ ↔ ∀ s a b : ℝ, s + a + b ≤ 1 →
      ∀ c ∈ lowerSpan (E := E) Φ.e Φ.x s, ∀ u ∈ lowerSpan (E := E) Φ.r Φ.y a,
        ∀ w ∈ lowerSpan (E := E) Φ.q Φ.z b, u ⬝ᵥ (specialise T c *ᵥ w) = 0 := by
  constructor
  · intro h s a b hsab
    apply dotProduct_specialise_mulVec_eq_zero
    rintro _ ⟨i, hi, rfl⟩ _ ⟨a', ha', rfl⟩ _ ⟨b', hb', rfl⟩
    simp only [Set.mem_ofPred_eq] at hi ha' hb'
    exact h i a' b' (by linarith)
  · intro h i a b hlt
    set δ := (1 - (Φ.x i + Φ.y a + Φ.z b)) / 3
    have hδ : 0 < δ := by
      simp only [δ]
      linarith
    refine h (Φ.x i + δ) (Φ.y a + δ) (1 - (Φ.x i + δ) - (Φ.y a + δ)) (by linarith) _
      (Submodule.subset_span ⟨i, ?_, rfl⟩) _ (Submodule.subset_span ⟨a, ?_, rfl⟩) _
      (Submodule.subset_span ⟨b, ?_, rfl⟩)
    · show Φ.x i < Φ.x i + δ
      linarith
    · show Φ.y a < Φ.y a + δ
      linarith
    · show Φ.z b < 1 - (Φ.x i + δ) - (Φ.y a + δ)
      simp only [δ]
      linarith

theorem WeightedBases.SameFlags.symm {Φ Ψ : WeightedBases k n E} (h : Φ.SameFlags Ψ) :
    Ψ.SameFlags Φ :=
  ⟨fun s => (h.1 s).symm, fun s => (h.2.1 s).symm, fun s => (h.2.2 s).symm⟩

theorem WeightedBases.SameFlags.trans {Φ Ψ Θ : WeightedBases k n E} (h : Φ.SameFlags Ψ)
    (h' : Ψ.SameFlags Θ) : Φ.SameFlags Θ :=
  ⟨fun s => (h.1 s).trans (h'.1 s), fun s => (h.2.1 s).trans (h'.2.1 s),
    fun s => (h.2.2 s).trans (h'.2.2 s)⟩

theorem WeightedBases.SameFlags.coversSupport {T : Fin k → Matrix (Fin n) (Fin n) F}
    {Φ Ψ : WeightedBases k n E} (h : Φ.SameFlags Ψ) (hΦ : CoversSupport T Φ) :
    CoversSupport T Ψ := by
  rw [coversSupport_iff] at hΦ ⊢
  intro s a b hsab
  rw [← h.1 s, ← h.2.1 a, ← h.2.2 b]
  exact hΦ s a b hsab

theorem WeightedBases.SameFlags.cost_eq {Φ Ψ : WeightedBases k n E} (h : Φ.SameFlags Ψ) (κ : ℝ) :
    Φ.cost κ = Ψ.cost κ := by
  have h1 := sum_eq_of_lowerSpan_eq Φ.e.linearIndependent Ψ.e.linearIndependent h.1 fun t => t
  have h2 := sum_eq_of_lowerSpan_eq Φ.r.linearIndependent Ψ.r.linearIndependent h.2.1 fun t => t
  have h3 := sum_eq_of_lowerSpan_eq Φ.q.linearIndependent Ψ.q.linearIndependent h.2.2 fun t => t
  unfold cost
  rw [h1, h2, h3]

theorem WeightedBases.SameFlags.normSq_eq {Φ Ψ : WeightedBases k n E} (h : Φ.SameFlags Ψ) :
    Φ.normSq = Ψ.normSq := by
  have h1 := sum_eq_of_lowerSpan_eq Φ.e.linearIndependent Ψ.e.linearIndependent h.1
    fun t => t ^ 2
  have h2 := sum_eq_of_lowerSpan_eq Φ.r.linearIndependent Ψ.r.linearIndependent h.2.1
    fun t => t ^ 2
  have h3 := sum_eq_of_lowerSpan_eq Φ.q.linearIndependent Ψ.q.linearIndependent h.2.2
    fun t => t ^ 2
  unfold normSq
  rw [h1, h2, h3]

theorem WeightedBases.SameFlags.nonneg {Φ Ψ : WeightedBases k n E} (h : Φ.SameFlags Ψ)
    (hΦ : Φ.Nonneg) :
    Ψ.Nonneg :=
  ⟨forall_of_lowerSpan_eq Φ.e.linearIndependent Ψ.e.linearIndependent h.1 _ hΦ.1,
    forall_of_lowerSpan_eq Φ.r.linearIndependent Ψ.r.linearIndependent h.2.1 _ hΦ.2.1,
    forall_of_lowerSpan_eq Φ.q.linearIndependent Ψ.q.linearIndependent h.2.2 _ hΦ.2.2⟩

theorem WeightedBases.SameFlags.isFeasible {T : Fin k → Matrix (Fin n) (Fin n) F} {κ c₀ : ℝ}
    {Φ Ψ : WeightedBases k n E} (h : Φ.SameFlags Ψ) (hΦ : IsFeasible T κ c₀ Φ) :
    IsFeasible T κ c₀ Ψ :=
  ⟨h.coversSupport hΦ.1, h.nonneg hΦ.2.1, (h.cost_eq κ) ▸ hΦ.2.2⟩

theorem isFeasible_midpoint {T : Fin k → Matrix (Fin n) (Fin n) F} {κ c₀ : ℝ}
    {Φ Ψ : WeightedBases k n E} (he : Φ.e = Ψ.e) (hr : Φ.r = Ψ.r) (hq : Φ.q = Ψ.q)
    (hΦ : IsFeasible T κ c₀ Φ) (hΨ : IsFeasible T κ c₀ Ψ) :
    IsFeasible T κ c₀ (midpoint Φ Ψ) := by
  refine ⟨?_, ⟨fun i => ?_, fun a => ?_, fun b => ?_⟩, ?_⟩
  · intro i a b hlt
    simp only [midpoint] at hlt ⊢
    by_cases h1 : Φ.x i + Φ.y a + Φ.z b < 1
    · exact hΦ.1 i a b h1
    · have h2 : Ψ.x i + Ψ.y a + Ψ.z b < 1 := by linarith
      rw [he, hr, hq]
      exact hΨ.1 i a b h2
  · have := hΦ.2.1.1 i
    have := hΨ.2.1.1 i
    simp only [midpoint]
    linarith
  · have := hΦ.2.1.2.1 a
    have := hΨ.2.1.2.1 a
    simp only [midpoint]
    linarith
  · have := hΦ.2.1.2.2 b
    have := hΨ.2.1.2.2 b
    simp only [midpoint]
    linarith
  · have h1 := hΦ.2.2
    have h2 := hΨ.2.2
    have half : ∀ {ι : Type} [Fintype ι] (u v : ι → ℝ),
        ∑ i, (u i + v i) / 2 = (∑ i, u i + ∑ i, v i) / 2 := by
      intro ι _ u v
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    have e : (midpoint Φ Ψ).cost κ = (Φ.cost κ + Ψ.cost κ) / 2 := by
      simp only [cost, midpoint]
      rw [half, half, half]
      ring
    rw [e]
    linarith

theorem sum_midpoint_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    4 * ∑ i, ((u i + v i) / 2) ^ 2 + ∑ i, (u i - v i) ^ 2 =
      2 * ∑ i, u i ^ 2 + 2 * ∑ i, v i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem normSq_midpoint (Φ Ψ : WeightedBases k n E) :
    4 * (midpoint Φ Ψ).normSq + (∑ i, (Φ.x i - Ψ.x i) ^ 2 + ∑ a, (Φ.y a - Ψ.y a) ^ 2 +
      ∑ b, (Φ.z b - Ψ.z b) ^ 2) = 2 * Φ.normSq + 2 * Ψ.normSq := by
  have h1 := sum_midpoint_sq Φ.x Ψ.x
  have h2 := sum_midpoint_sq Φ.y Ψ.y
  have h3 := sum_midpoint_sq Φ.z Ψ.z
  simp only [normSq, midpoint]
  linarith

theorem exists_common_bases (Φ Ψ : WeightedBases k n E) :
    ∃ Φ' Ψ' : WeightedBases k n E, Φ'.SameFlags Φ ∧ Ψ'.SameFlags Ψ ∧ Φ'.e = Ψ'.e ∧
      Φ'.r = Ψ'.r ∧ Φ'.q = Ψ'.q := by
  obtain ⟨fe, xe, xe', hxe, hxe'⟩ := exists_common_basis Φ.e Ψ.e Φ.x Ψ.x
  obtain ⟨fr, yr, yr', hyr, hyr'⟩ := exists_common_basis Φ.r Ψ.r Φ.y Ψ.y
  obtain ⟨fq, zq, zq', hzq, hzq'⟩ := exists_common_basis Φ.q Ψ.q Φ.z Ψ.z
  exact ⟨⟨fe, fr, fq, xe, yr, zq⟩, ⟨fe, fr, fq, xe', yr', zq'⟩, ⟨hxe, hyr, hzq⟩,
    ⟨hxe', hyr', hzq'⟩, rfl, rfl, rfl⟩

theorem eq_of_sum_sq_sub_eq_zero {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (h : ∑ i, (u i - v i) ^ 2 = 0) : u = v := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i - v i))).1 h i
    (Finset.mem_univ i)
  have := (pow_eq_zero_iff two_ne_zero).1 this
  linarith

theorem sameFlags_of_isMinOn {T : Fin k → Matrix (Fin n) (Fin n) F} {κ c₀ : ℝ}
    {Φ Ψ : WeightedBases k n E} (hΦ : IsFeasible T κ c₀ Φ) (hΨ : IsFeasible T κ c₀ Ψ)
    (hmin : ∀ Θ : WeightedBases k n E, IsFeasible T κ c₀ Θ → Φ.normSq ≤ Θ.normSq)
    (hΨΦ : Ψ.normSq ≤ Φ.normSq) : Φ.SameFlags Ψ := by
  obtain ⟨Φ', Ψ', hΦ', hΨ', he, hr, hq⟩ := exists_common_bases Φ Ψ
  have fΦ' := hΦ'.symm.isFeasible hΦ
  have fΨ' := hΨ'.symm.isFeasible hΨ
  have hm := hmin _ (isFeasible_midpoint he hr hq fΦ' fΨ')
  have hid := normSq_midpoint Φ' Ψ'
  rw [hΦ'.normSq_eq, hΨ'.normSq_eq] at hid
  have n1 : 0 ≤ ∑ i, (Φ'.x i - Ψ'.x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have n2 : 0 ≤ ∑ a, (Φ'.y a - Ψ'.y a) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have n3 : 0 ≤ ∑ b, (Φ'.z b - Ψ'.z b) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hx := eq_of_sum_sq_sub_eq_zero (by linarith : ∑ i, (Φ'.x i - Ψ'.x i) ^ 2 = 0)
  have hy := eq_of_sum_sq_sub_eq_zero (by linarith : ∑ a, (Φ'.y a - Ψ'.y a) ^ 2 = 0)
  have hz := eq_of_sum_sq_sub_eq_zero (by linarith : ∑ b, (Φ'.z b - Ψ'.z b) ^ 2 = 0)
  have hΦΨ' : Φ'.SameFlags Ψ' := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
    · rw [he, hx]
    · rw [hr, hy]
    · rw [hq, hz]
  exact hΦ'.symm.trans (hΦΨ'.trans hΨ')

end B0169
