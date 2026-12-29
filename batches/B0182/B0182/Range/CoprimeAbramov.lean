module

public import B0182.Range.CoprimeFactors
public import B0182.Range.PrimaryComponent
public import B0182.Range.OpenSubgroup

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace

variable {Γ : Type} [AddCommGroup Γ] [Countable Γ]

theorem exists_exhaustion_of_torsion {m : ℕ} [NeZero m] (hm : ∀ γ : Γ, m • γ = 0) :
    ∃ E : ℕ → AddSubgroup Γ, (∀ n, Finite (E n)) ∧ Monotone E ∧ ∀ γ, ∃ n, γ ∈ E n := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat Γ
  let S := fun n => (Finset.range n).image f
  refine ⟨fun n => AddSubgroup.closure (S n : Set Γ), fun n => ?_, ?_, fun γ => ?_⟩
  · obtain ⟨H, hp, hs⟩ := exists_finite_addSubgroup_superset hm (S n)
    exact (Set.Finite.subset (show (H : Set Γ).Finite from hp)
      ((AddSubgroup.closure_le H).2 hs)).to_subtype
  · intro i j h
    exact AddSubgroup.closure_mono
      (Finset.coe_subset.2 (Finset.image_mono f (Finset.range_mono h)))
  · obtain ⟨j, rfl⟩ := hf γ
    exact ⟨j + 1, AddSubgroup.subset_closure
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_self j)))⟩

def HasAbramovProperty (Γ : Type) [AddCommGroup Γ] (k : ℕ) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [AddAction Γ X] (μ : Measure X),
    Statements.IsSystem Γ μ → Statements.IsErgodicAction Γ μ →
      Statements.IsOfOrderAtMost Γ μ k → Statements.IsAbramov Γ μ k

attribute [local instance] shiftAction

theorem hasAbramovProperty_of_coprime {m a b k : ℕ} [NeZero m] [NeZero a] [NeZero b]
    (hm : ∀ γ : Γ, m • γ = 0) (H K : AddSubgroup Γ) (hab : Nat.Coprime a b)
    (ha : ∀ γ ∈ H, a • γ = 0) (hb : ∀ γ ∈ K, b • γ = 0)
    (hs : ∀ γ : Γ, ∃ x ∈ H, ∃ y ∈ K, γ = x + y)
    (hH : HasAbramovProperty H k) (hK : HasAbramovProperty K k) :
    HasAbramovProperty Γ k := by
  intro X _ _ μ hsys herg hord
  have := hsys.standardBorelSpace
  have := hsys.isProbabilityMeasure
  have := hsys.measurableConstVAdd
  have : Nonempty X := ⟨(ae_of_all μ fun _ => trivial).exists.choose⟩
  let ν : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  have : VAddInvariantMeasure Γ X ν := hsys.vaddInvariantMeasure
  obtain ⟨E, hfin, hE, hcover⟩ := exists_exhaustion_of_torsion hm
  let : ∀ n, Fintype (E n) := fun n => @Fintype.ofFinite _ (hfin n)
  have hg := generateFrom_invariantSets_of_coprime ν E hE hcover herg hord H K hab ha hb
  refine isAbramov_of_forall_integral_mul_conj_eq_zero fun u hu C hC horth => ?_
  refine ae_eq_zero_of_generateFrom (P := {R | Statements.IsPolynomial Γ μ k R})
    (G := invariantSets H μ ∪ invariantSets K μ) (fun R hR => hR.1) (isPolynomial_zero k)
    (fun Q hQ R hR => ?_) hu hC horth (fun A hA => ?_) (fun A hA ε hε => ?_) hg
  · have e : Q - R = fun x => Q x + -R x := funext fun x => sub_eq_add_neg _ _
    show Statements.IsPolynomial Γ μ k (Q - R)
    rw [e]
    exact isPolynomial_add hQ (isPolynomial_neg hR)
  · exact hA.elim (fun h => h.1) fun h => h.1
  · rcases hA with h | h
    · refine exists_approx_indicator_of_invariant K.subtype Subtype.val_injective H
        (fun γ => ?_) hsys herg hord (hK _) h.1 h.2 hε
      obtain ⟨x, hx, y, hy, rfl⟩ := hs γ
      exact ⟨⟨y, hy⟩, by simpa using hx⟩
    · refine exists_approx_indicator_of_invariant H.subtype Subtype.val_injective K
        (fun γ => ?_) hsys herg hord (hH _) h.1 h.2 hε
      obtain ⟨x, hx, y, hy, rfl⟩ := hs γ
      exact ⟨⟨x, hx⟩, by simpa using hy⟩

end B0182
