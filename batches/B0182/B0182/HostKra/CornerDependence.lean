module

public import B0182.HostKra.CornerIndependence

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace

section Coordinates

variable {X : Type*} {n : ℕ}

@[instance_reducible]
def cornerSigma (m : MeasurableSpace X) (S : Set (Fin n → Bool)) :
    MeasurableSpace (cubeCornerIndices n → X) :=
  @coordinateSigma _ X m ((Subtype.val : cubeCornerIndices n → _) ⁻¹' S)

theorem cornerSigma_mono {m m' : MeasurableSpace X} (hm : m ≤ m')
    {S T : Set (Fin n → Bool)} (h : S ⊆ T) : cornerSigma m S ≤ cornerSigma m' T :=
  (coordinateSigma_le_of_le hm _).trans
    (@coordinateSigma_mono _ X m' _ _ (Set.preimage_mono h))

theorem cornerSigma_singleton (m : MeasurableSpace X) (u : cubeCornerIndices n) :
    cornerSigma m {u.val} = @coordinateSigma _ X m {u} := by
  have he : (Subtype.val : cubeCornerIndices n → _) ⁻¹' {u.val} = {u} := by
    ext x
    exact Subtype.val_injective.eq_iff
  rw [cornerSigma, he]

theorem cornerSigma_union (m : MeasurableSpace X) (S T : Set (Fin n → Bool)) :
    cornerSigma m (S ∪ T) = cornerSigma m S ⊔ cornerSigma m T := by
  rw [cornerSigma, Set.preimage_union, @coordinateSigma_union _ X m]
  rfl

end Coordinates

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem le_relativeCompletion_cornerSigma_of_isLowerSet {n k : ℕ} (z : cornerSupport Γ μ n)
    (ih : ∀ (u : cubeCornerIndices n) (d : ℕ), d < k → vertexWeight u.val = d + 1 →
      cornerSigma (fourierSigma Γ μ d) {u.val} ≤
        relativeCompletion (cornerMeasure μ E hE hcover herg z :
          Measure (cubeCornerIndices n → X)) (cornerSigma (fourierSigma Γ μ d) (Set.Iio u.val)))
    {S T : Set (Fin n → Bool)} (hs : IsLowerSet S) (ht : IsLowerSet T) (hst : T ⊆ S)
    (hk : ∀ v ∈ S, v ∉ T → vertexWeight v ≤ k) (w : cubeCornerIndices n) (hw : w.val ∈ T)
    (hw' : ∀ v ∈ S, v ∉ T → ¬ w.val ≤ v) :
    let ρ := (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X))
    let F := @cornerSigma X n (fourierSigma Γ μ k)
    F {w.val} ≤ relativeCompletion ρ (F (S \ {w.val})) →
      F {w.val} ≤ relativeCompletion ρ (F (T \ {w.val})) := by
  intro ρ F
  induction S using WellFounded.induction (measure (fun U : Set (Fin n → Bool) => U.ncard)).wf with
  | h S step =>
    intro h
    by_cases hsub : S ⊆ T
    · rwa [Set.Subset.antisymm hsub hst] at h
    obtain ⟨v, hv, hvt⟩ := Set.not_subset.1 hsub
    obtain ⟨x, hvx, hx⟩ := S.toFinite.exists_le_maximal hv
    have hxt : x ∉ T := fun h => hvt (ht hvx h)
    have hxw : x ≠ w.val := fun e => hxt (e.symm ▸ hw)
    have h0 : x ≠ ⊥ := fun e => hxt (e.symm ▸ ht bot_le hw)
    let u : cubeCornerIndices n := ⟨x, h0⟩
    have hp : vertexWeight x ≠ 0 := fun h => h0 (eq_bot_of_vertexWeight_zero _ h)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hdk : d < k := by have := hk x hx.1 hxt; omega
    let R := S \ {x}
    have hr : IsLowerSet R := isLowerSet_diff_maximal hs hx
    have htr : T ⊆ R := fun y hy => ⟨hst hy, fun e => hxt ((show y = x from e) ▸ hy)⟩
    have hlt : R.ncard < S.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h hx.1).2 rfl⟩
    refine step R hlt hr htr (fun y hy => hk _ hy.1) (fun y hy => hw' _ hy.1) ?_
    have hmax : ∀ y ∈ S, u.val ≤ y → vertexWeight y ≤ d + 1 := by
      intro y hy hle
      rw [le_antisymm (hx.2 hy hle) hle, hd]
    have hpred : Set.Iio x ⊆ R \ {w.val} := by
      intro y hy
      have hxy := Set.mem_Iio.1 hy
      refine ⟨⟨hs hxy.le hx.1, hxy.ne⟩, fun he => ?_⟩
      exact hw' x hx.1 hxt ((show y = w.val from he) ▸ hxy.le)
    have hB : F (R \ {w.val}) ≤ cornerSigma mX R :=
      cornerSigma_mono (fourierSigma_le Γ μ k) Set.sdiff_subset
    have hlow : @coordinateSigma _ X (fourierSigma Γ μ d) {u} ≤
        relativeCompletion ρ (F (R \ {w.val})) := by
      rw [← cornerSigma_singleton]
      exact (ih u d hdk hd).trans
        (relativeCompletion_mono ρ (cornerSigma_mono (fourierSigma_mono Γ μ hdk.le) hpred))
    have hdel := le_relativeCompletion_cornerMeasure μ E hE hcover herg u hs hx.1 hmax z
      (F (R \ {w.val})) hB hlow
    refine le_trans (le_inf ?_ ?_) hdel
    · exact cornerSigma_mono (fourierSigma_le Γ μ k) (Set.singleton_subset_iff.2 (htr hw))
    · refine h.trans (relativeCompletion_mono ρ ?_)
      have he : S \ {w.val} = (R \ {w.val}) ∪ {x} := by
        ext y
        by_cases e : y = x <;> simp [R, e, hx.1, hxw]
      rw [he, show F ((R \ {w.val}) ∪ {x}) = F (R \ {w.val}) ⊔ F {x} from
        cornerSigma_union _ _ _]
      refine sup_le le_sup_left (le_trans ?_ le_sup_right)
      change cornerSigma (fourierSigma Γ μ k) {u.val} ≤ _
      rw [cornerSigma_singleton]
      exact coordinateSigma_le_of_le (fourierSigma_le Γ μ k) _

end B0182
