module

public import B0169.WeightedBases
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace B0169

open Module Submodule Matrix WeightedBases

variable {F : Type*} [Field F] {k n : ℕ} {L : Type*} [Field L] [Algebra F L]

theorem linearIndependent_conj (σ : L ≃+* L) {ι : Type*} [Fintype ι] {v : ι → (ι → L)}
    (hv : LinearIndependent L v) : LinearIndependent L fun i => fun j => σ (v i j) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc i
  have h1 : ∑ i, σ.symm (c i) • v i = 0 := by
    funext j
    have := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    have h2 := congrArg σ.symm this
    simpa [map_sum, map_mul] using h2
  have := hv _ h1 i
  simpa using this

noncomputable def conjBasis (σ : L ≃+* L) {ι : Type*} [Fintype ι] (b : Basis ι L (ι → L)) :
    Basis ι L (ι → L) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i => fun j => σ (b i j))
    (linearIndependent_conj σ b.linearIndependent) (Module.finrank_fintype_fun_eq_card L).symm

theorem conjBasis_apply (σ : L ≃+* L) {ι : Type*} [Fintype ι] (b : Basis ι L (ι → L)) (i : ι) :
    conjBasis σ b i = fun j => σ (b i j) := by
  unfold conjBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

noncomputable def WeightedBases.conj (σ : L ≃+* L) (Φ : WeightedBases k n L) :
    WeightedBases k n L where
  e := conjBasis σ Φ.e
  r := conjBasis σ Φ.r
  q := conjBasis σ Φ.q
  x := Φ.x
  y := Φ.y
  z := Φ.z

theorem dotProduct_specialise_conj (σ : L ≃+* L)
    (hσ : ∀ t : F, σ (algebraMap F L t) = algebraMap F L t) (T : Fin k → Matrix (Fin n) (Fin n) F)
    (c : Fin k → L) (u w : Fin n → L) :
    (fun j => σ (u j)) ⬝ᵥ (specialise T (fun l => σ (c l)) *ᵥ fun j => σ (w j)) =
      σ (u ⬝ᵥ (specialise T c *ᵥ w)) := by
  have h1 : specialise T (fun l => σ (c l)) = (specialise T c).map σ := by
    have := specialise_map (σ : L →+* L) hσ T c
    simpa using this
  rw [h1]
  simp only [dotProduct, mulVec, Matrix.map_apply, map_sum, map_mul]

theorem coversSupport_conj (σ : L ≃+* L) (hσ : ∀ t : F, σ (algebraMap F L t) = algebraMap F L t)
    {T : Fin k → Matrix (Fin n) (Fin n) F} {Φ : WeightedBases k n L} (h : CoversSupport T Φ) :
    CoversSupport T (Φ.conj σ) := by
  intro i a b hlt
  simp only [WeightedBases.conj, conjBasis_apply] at hlt ⊢
  rw [dotProduct_specialise_conj σ hσ T, h i a b hlt, map_zero]

theorem isFeasible_conj (σ : L ≃+* L) (hσ : ∀ t : F, σ (algebraMap F L t) = algebraMap F L t)
    {T : Fin k → Matrix (Fin n) (Fin n) F} {κ c₀ : ℝ} {Φ : WeightedBases k n L}
    (h : IsFeasible T κ c₀ Φ) : IsFeasible T κ c₀ (Φ.conj σ) :=
  ⟨coversSupport_conj σ hσ h.1, h.2.1, h.2.2⟩

theorem conj_mem_lowerSpan (σ : L ≃+* L) {ι : Type*} [Fintype ι] (b : Basis ι L (ι → L))
    (x : ι → ℝ) (s : ℝ) {v : ι → L} (hv : v ∈ lowerSpan (E := L) b x s) :
    (fun j => σ (v j)) ∈ lowerSpan (E := L) (conjBasis σ b) x s := by
  unfold lowerSpan at hv ⊢
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    exact Submodule.subset_span ⟨i, hi, (conjBasis_apply σ b i)⟩
  | zero =>
    have e : (fun j => σ ((0 : ι → L) j)) = 0 := by
      funext j
      simp
    rw [e]
    exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    have e : (fun j => σ ((v + w) j)) = (fun j => σ (v j)) + fun j => σ (w j) := by
      funext j
      simp
    rw [e]
    exact Submodule.add_mem _ hv hw
  | smul a v _ hv =>
    have e : (fun j => σ ((a • v) j)) = σ a • fun j => σ (v j) := by
      funext j
      simp
    rw [e]
    exact Submodule.smul_mem _ _ hv

abbrev BasisTriple (k n : ℕ) (L : Type*) [Field L] :=
  Basis (Fin k) L (Fin k → L) × Basis (Fin n) L (Fin n → L) × Basis (Fin n) L (Fin n → L)

abbrev WeightTriple (k n : ℕ) := (Fin k → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

noncomputable def WeightedBases.ofWeights (β : BasisTriple k n L) (w : WeightTriple k n) :
    WeightedBases k n L :=
  ⟨β.1, β.2.1, β.2.2, w.1, w.2.1, w.2.2⟩

theorem isClosed_isFeasible (T : Fin k → Matrix (Fin n) (Fin n) F) (κ c₀ : ℝ)
    (β : BasisTriple k n L) :
    IsClosed {w : WeightTriple k n | IsFeasible T κ c₀ (WeightedBases.ofWeights β w)} := by
  set C : Fin k → Fin n → Fin n → L := fun i a b =>
    β.2.1 a ⬝ᵥ (specialise T (β.1 i) *ᵥ β.2.2 b)
  have e : {w : WeightTriple k n | IsFeasible T κ c₀ (WeightedBases.ofWeights β w)} =
      (⋂ i, ⋂ a, ⋂ b, {w : WeightTriple k n |
        w.1 i + w.2.1 a + w.2.2 b < 1 → C i a b = 0}) ∩
      ((⋂ i, {w : WeightTriple k n | 0 ≤ w.1 i}) ∩
        (⋂ a, {w : WeightTriple k n | 0 ≤ w.2.1 a}) ∩
        (⋂ b, {w : WeightTriple k n | 0 ≤ w.2.2 b})) ∩
      {w : WeightTriple k n | ∑ i, w.1 i + κ * (∑ a, w.2.1 a + ∑ b, w.2.2 b) ≤ c₀} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, IsFeasible, CoversSupport,
      WeightedBases.Nonneg, WeightedBases.cost, WeightedBases.ofWeights, C, and_assoc]
  rw [e]
  refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)) ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b => ?_
    by_cases hC : C i a b = 0
    · simp only [hC, imp_true_iff, Set.ofPred_true]
      exact isClosed_univ
    · simp only [hC, imp_false, not_lt]
      exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun a => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun b => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le (by fun_prop) continuous_const

theorem isCompact_isFeasible (T : Fin k → Matrix (Fin n) (Fin n) F) {κ : ℝ} (hκ : 0 < κ)
    (c₀ : ℝ) (β : BasisTriple k n L) :
    IsCompact {w : WeightTriple k n | IsFeasible T κ c₀ (WeightedBases.ofWeights β w)} := by
  refine (isCompact_Icc (a := ((0, 0, 0) : WeightTriple k n))
    (b := (fun _ => c₀, fun _ => c₀ / κ, fun _ => c₀ / κ))).of_isClosed_subset
    (isClosed_isFeasible T κ c₀ β) ?_
  rintro w ⟨_, ⟨hx, hy, hz⟩, hcost⟩
  simp only [WeightedBases.ofWeights, WeightedBases.cost] at hx hy hz hcost
  have sx : 0 ≤ ∑ i, w.1 i := Finset.sum_nonneg fun i _ => hx i
  have sy : 0 ≤ ∑ a, w.2.1 a := Finset.sum_nonneg fun a _ => hy a
  have sz : 0 ≤ ∑ b, w.2.2 b := Finset.sum_nonneg fun b _ => hz b
  have hyz : 0 ≤ κ * (∑ a, w.2.1 a + ∑ b, w.2.2 b) := mul_nonneg hκ.le (by linarith)
  refine ⟨⟨fun i => hx i, fun a => hy a, fun b => hz b⟩,
    ⟨fun i => ?_, fun a => ?_, fun b => ?_⟩⟩
  · have := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ i)
    show w.1 i ≤ c₀
    linarith
  · have := Finset.single_le_sum (fun a _ => hy a) (Finset.mem_univ a)
    show w.2.1 a ≤ c₀ / κ
    rw [le_div_iff₀ hκ]
    nlinarith
  · have := Finset.single_le_sum (fun b _ => hz b) (Finset.mem_univ b)
    show w.2.2 b ≤ c₀ / κ
    rw [le_div_iff₀ hκ]
    nlinarith

instance finite_basis {ι V : Type*} [Finite ι] [Finite V] [AddCommGroup V] [Module L V] :
    Finite (Basis ι L V) :=
  Finite.of_injective (fun b : Basis ι L V => (b : ι → V)) fun _ _ h =>
    Basis.eq_of_apply_eq (congrFun h)

theorem continuous_normSq_ofWeights (β : BasisTriple k n L) :
    Continuous fun w : WeightTriple k n => (WeightedBases.ofWeights β w).normSq := by
  simp only [WeightedBases.normSq, WeightedBases.ofWeights]
  fun_prop

theorem exists_isFeasible_isMinOn [Finite L] (T : Fin k → Matrix (Fin n) (Fin n) F) {κ : ℝ}
    (hκ : 0 < κ) (c₀ : ℝ) {Φ₀ : WeightedBases k n L} (h₀ : IsFeasible T κ c₀ Φ₀) :
    ∃ Φ : WeightedBases k n L, IsFeasible T κ c₀ Φ ∧
      ∀ Θ : WeightedBases k n L, IsFeasible T κ c₀ Θ → Φ.normSq ≤ Θ.normSq := by
  classical
  have : Fintype (BasisTriple k n L) := Fintype.ofFinite _
  have hmin : ∀ β : BasisTriple k n L,
      {w : WeightTriple k n | IsFeasible T κ c₀ (WeightedBases.ofWeights β w)}.Nonempty →
      ∃ w ∈ {w : WeightTriple k n | IsFeasible T κ c₀ (WeightedBases.ofWeights β w)},
        ∀ w' ∈ {w : WeightTriple k n | IsFeasible T κ c₀ (WeightedBases.ofWeights β w)},
          (WeightedBases.ofWeights β w).normSq ≤ (WeightedBases.ofWeights β w').normSq := by
    intro β hne
    obtain ⟨w, hw, hmin⟩ := (isCompact_isFeasible T hκ c₀ β).exists_isMinOn hne
      (continuous_normSq_ofWeights β).continuousOn
    exact ⟨w, hw, fun w' hw' => hmin hw'⟩
  choose! wmin hwS hwmin using hmin
  have hgood : (Finset.univ.filter fun β : BasisTriple k n L =>
      {w : WeightTriple k n | IsFeasible T κ c₀ (WeightedBases.ofWeights β w)}.Nonempty).Nonempty
      := by
    refine ⟨(Φ₀.e, Φ₀.r, Φ₀.q), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨(Φ₀.x, Φ₀.y, Φ₀.z), h₀⟩
  obtain ⟨β, hβ, hβmin⟩ := Finset.exists_min_image _
    (fun β : BasisTriple k n L => (WeightedBases.ofWeights β (wmin β)).normSq) hgood
  have hβne := (Finset.mem_filter.1 hβ).2
  refine ⟨WeightedBases.ofWeights β (wmin β), hwS β hβne, fun Θ hΘ => ?_⟩
  have hΘ' : ((Θ.x, Θ.y, Θ.z) : WeightTriple k n) ∈
      {w : WeightTriple k n | IsFeasible T κ c₀
        (WeightedBases.ofWeights ((Θ.e, Θ.r, Θ.q) : BasisTriple k n L) w)} := hΘ
  have hne : {w : WeightTriple k n | IsFeasible T κ c₀
      (WeightedBases.ofWeights ((Θ.e, Θ.r, Θ.q) : BasisTriple k n L) w)}.Nonempty := ⟨_, hΘ'⟩
  have h1 := hβmin (Θ.e, Θ.r, Θ.q) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
  have h2 := hwmin (Θ.e, Θ.r, Θ.q) hne _ hΘ'
  exact h1.trans h2

theorem normSq_conj (σ : L ≃+* L) (Φ : WeightedBases k n L) : (Φ.conj σ).normSq = Φ.normSq :=
  rfl

theorem exists_isFeasible_sameFlags_conj [Finite L] (σ : L ≃+* L)
    (hσ : ∀ t : F, σ (algebraMap F L t) = algebraMap F L t)
    (T : Fin k → Matrix (Fin n) (Fin n) F) {κ : ℝ} (hκ : 0 < κ) (c₀ : ℝ)
    {Φ₀ : WeightedBases k n L} (h₀ : IsFeasible T κ c₀ Φ₀) :
    ∃ Φ : WeightedBases k n L, IsFeasible T κ c₀ Φ ∧ (Φ.conj σ).SameFlags Φ := by
  obtain ⟨Φ, hΦ, hmin⟩ := exists_isFeasible_isMinOn T hκ c₀ h₀
  have hc := isFeasible_conj σ hσ hΦ
  exact ⟨Φ, hΦ, (sameFlags_of_isMinOn hΦ hc hmin (normSq_conj σ Φ).le).symm⟩

end B0169
