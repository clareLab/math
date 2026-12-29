module

public import B0182.HostKra.MaximalIndependence
public import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace Filter

section Order

variable {V X : Type*} [mX : MeasurableSpace X]

theorem coordinateSigma_le_sup_singleton {m : MeasurableSpace X} (hm : m ≤ mX)
    {T S : Set V} (h : T ⊆ S) (v : V) :
    @coordinateSigma V X m T ≤
      @coordinateSigma V X m {v} ⊔ @coordinateSigma V X mX (S \ {v}) := by
  have he : T ⊆ {v} ∪ (S \ {v}) := by
    intro w hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · exact Or.inr ⟨h hw, hwv⟩
  refine (@coordinateSigma_mono V X m _ _ he).trans ?_
  rw [@coordinateSigma_union V X m]
  exact sup_le_sup_left (coordinateSigma_le_of_le hm _) _

theorem isLowerSet_diff_maximal [PartialOrder V] {S : Set V} (hs : IsLowerSet S)
    {w : V} (hw : Maximal (· ∈ S) w) : IsLowerSet (S \ {w}) := by
  intro v u huv hv
  refine ⟨hs huv hv.1, fun h => ?_⟩
  obtain rfl : u = w := h
  exact hv.2 (le_antisymm (hw.2 hv.1 huv) huv)

theorem eq_bot_of_vertexWeight_zero {n : ℕ} (w : Fin n → Bool) (hw : vertexWeight w = 0) :
    w = ⊥ := by
  funext i
  show w i = false
  apply Bool.eq_false_iff.2
  intro h
  have : Nonempty {i // w i = true} := ⟨⟨i, h⟩⟩
  exact (Fintype.card_pos (α := {i // w i = true})).ne' hw

end Order

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condExp_sup_fourierSigma_of_maximal {n d : ℕ} {S : Set (Fin n → Bool)}
    (hs : IsLowerSet S) {u : Fin n → Bool} (hu : Maximal (· ∈ S) u)
    (hd : vertexWeight u ≤ d + 1) {f : ((Fin n → Bool) → X) → ℝ}
    (hf : StronglyMeasurable[coordinateSigma {u}] f)
    (hi : Integrable f (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    let B := @coordinateSigma _ X (fourierSigma Γ μ d) {u}
    ν[f | B ⊔ coordinateSigma (S \ {u})] =ᵐ[ν] ν[f | B] := by
  intro ν B
  cases hw : vertexWeight u with
  | zero =>
    have he : S \ {u} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
      have h : u ≤ v := by rw [eq_bot_of_vertexWeight_zero u hw]; exact bot_le
      exact hv.2 (le_antisymm (hu.2 hv.1 h) h)
    simp [he, coordinateSigma]
  | succ e =>
    have hle : B ≤ coordinateSigma {u} := coordinateSigma_le_of_le (fourierSigma_le Γ μ d) _
    refine condExp_sup_ae_eq_of_condExp_indicator (mΩ := MeasurableSpace.pi)
      (coordinateSigma_le _) hle
      (coordinateSigma_le _) ?_ hf hi
    intro t ht
    have hl : Set.Iio u ⊆ S \ {u} := fun v hv => ⟨hs (Set.mem_Iio.1 hv).le hu.1,
      (Set.mem_Iio.1 hv).ne⟩
    have h := aestronglyMeasurable_condExp_indicator_of_reverse (ν := ν)
      (mΩ := MeasurableSpace.pi)
      (coordinateSigma_le {u}) (coordinateSigma_le_of_le (fourierSigma_le Γ μ e) _)
      (coordinateSigma_le _) (fun s h => condExp_indicator_maximal μ E hE hcover e u hw
        (isLowerSet_diff_maximal hs hu) (fun h => h.2 rfl) hl h) ht
    obtain ⟨g, hg, heg⟩ := h
    exact ⟨g, hg.mono (coordinateSigma_le_of_le (fourierSigma_mono Γ μ (by omega : e ≤ d)) _),
      heg⟩

theorem condExp_sup_fourierSigma_of_isLowerSet {n d : ℕ} {S : Set (Fin n → Bool)}
    (hs : IsLowerSet S) {u : Fin n → Bool} (hu : u ∈ S)
    (hd : ∀ w ∈ S, u ≤ w → vertexWeight w ≤ d + 1)
    {f : ((Fin n → Bool) → X) → ℝ} (hf : StronglyMeasurable[coordinateSigma {u}] f)
    (hi : Integrable f (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))) :
    let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
    let B := @coordinateSigma _ X (fourierSigma Γ μ d) {u}
    ν[f | B ⊔ coordinateSigma (S \ {u})] =ᵐ[ν] ν[f | B] := by
  intro ν B
  induction S using WellFounded.induction (measure (fun T : Set (Fin n → Bool) => T.ncard)).wf with
  | h S ih =>
    obtain ⟨w, huw, hw⟩ := S.toFinite.exists_le_maximal hu
    by_cases he : u = w
    · subst w
      exact condExp_sup_fourierSigma_of_maximal μ E hE hcover hs hw (hd _ hu le_rfl) hf hi
    let T := S \ {w}
    have ht : IsLowerSet T := isLowerSet_diff_maximal hs hw
    have hut : u ∈ T := ⟨hu, he⟩
    have hlt : T.ncard < S.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h hw.1).2 rfl⟩
    have hrec := ih T hlt ht hut fun v hv => hd v hv.1
    have heq : S \ {u} = (T \ {u}) ∪ {w} := by
      ext v
      simp only [T, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
      by_cases hv : v = w
      · simp [hv, hw.1, Ne.symm he]
      · simp [hv]
    have hB : B ≤ coordinateSigma T :=
      (coordinateSigma_le_of_le (fourierSigma_le Γ μ d) _).trans
        (coordinateSigma_mono (Set.singleton_subset_iff.2 hut))
    have hle : B ⊔ coordinateSigma (T \ {u}) ≤ coordinateSigma T :=
      sup_le hB (coordinateSigma_mono Set.sdiff_subset)
    rw [heq, coordinateSigma_union, ← sup_assoc]
    refine EventuallyEq.trans ?_ hrec
    refine condExp_sup_ae_eq_of_condExp_indicator (mΩ := MeasurableSpace.pi)
      (coordinateSigma_le _) hle
      (coordinateSigma_le _) ?_ (hf.mono (coordinateSigma_mono
        (Set.singleton_subset_iff.2 hut))) hi
    intro s h
    have hpos : 0 < vertexWeight w := by
      by_contra! h0
      exact he (le_antisymm huw (by rw [eq_bot_of_vertexWeight_zero w (by omega)]; exact bot_le))
    obtain ⟨e, hw'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hde : e ≤ d := by have := hd w hw.1 huw; omega
    have hl : Set.Iio w ⊆ T := fun v hv => ⟨hs (Set.mem_Iio.1 hv).le hw.1, (Set.mem_Iio.1 hv).ne⟩
    obtain ⟨g, hg, heg⟩ := aestronglyMeasurable_condExp_indicator_maximal μ E hE hcover w
      hw' ht (fun h => h.2 rfl) hl h
    refine ⟨g, hg.mono ?_, heg⟩
    exact (coordinateSigma_le_of_le (fourierSigma_mono Γ μ hde) _).trans
      (coordinateSigma_le_sup_singleton (fourierSigma_le Γ μ d) hl u)

end B0182
