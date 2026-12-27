module

public import B0170.Closure.Separation
public import B0170.ThreeParty.Boundary

@[expose] public section

namespace B0170

open B0047

variable (k : ℕ)

def labelRetraction : Party3 ⊕ Fin k → Party3 :=
  Sum.elim id fun _ => .D

theorem filter_labelRetraction {S : Finset Party3} (hS : Party3.D ∉ S) :
    (Finset.univ.filter fun a => labelRetraction k a ∈ S) = S.map Function.Embedding.inl := by
  ext a
  rw [Finset.mem_filter, Finset.mem_map]
  rcases a with p | i
  · simp [labelRetraction]
  · simp [labelRetraction, hS]

theorem ineq3pad_eq (t : Finset (Party3 ⊕ Fin k) → ℝ) :
    ineq3pad k t = ineq3 fun S => t (Finset.univ.filter fun a => labelRetraction k a ∈ S) := by
  simp only [ineq3pad, ineq3, tripartiteInfo]
  rw [filter_labelRetraction k (S := {.A}) (by decide),
    filter_labelRetraction k (S := {.B}) (by decide),
    filter_labelRetraction k (S := {.C}) (by decide),
    filter_labelRetraction k (S := {.A, .B, .C}) (by decide),
    filter_labelRetraction k (S := {.A} ∪ {.B}) (by decide),
    filter_labelRetraction k (S := {.A} ∪ {.C}) (by decide),
    filter_labelRetraction k (S := {.B} ∪ {.C}) (by decide),
    filter_labelRetraction k (S := {.A} ∪ {.B} ∪ {.C}) (by decide)]
  simp only [Finset.map_union, Finset.map_singleton, Finset.map_insert]
  rfl

theorem isHolographicEntropyInequality_ineq3pad :
    IsHolographicEntropyInequality (ineq3pad k) := by
  refine ⟨⟨fun s t => ?_, fun c t => ?_⟩, fun t ht => ?_⟩
  · simp only [ineq3pad, tripartiteInfo, Pi.add_apply]
    ring
  · simp only [ineq3pad, tripartiteInfo, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [ineq3pad_eq]
    exact isHolographicEntropyInequality_ineq3.2 _ (ht.pullback (labelRetraction k))

theorem ineq3pad_grouped (φ : Site3 → Party3 ⊕ Fin k) :
    0 ≤ ineq3pad k (grouped bulk3 φ) := by
  rw [ineq3pad_eq]
  have e : (fun S => grouped bulk3 φ (Finset.univ.filter fun a => labelRetraction k a ∈ S)) =
      grouped bulk3 (labelRetraction k ∘ φ) := by
    funext S
    simp only [grouped, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
  rw [e]
  exact three_grouping _

def E3pad : List ((Site3 ⊕ (Party3 ⊕ Fin k)) × (Site3 ⊕ (Party3 ⊕ Fin k)) × ℕ) :=
  [(.inl .a, .inr (.inl .A), 10), (.inl .b, .inr (.inl .B), 10), (.inl .c, .inr (.inl .C), 10),
    (.inl .d, .inr (.inl .D), 10), (.inl .e, .inr (.inl .A), 1)]

theorem weight3pad_eq : weight3pad k = edgeSum (E3pad k) 1 := by
  funext u v
  rcases u with u | u | u <;> rcases v with v | v | v
  · simp [weight3pad, edgeSum, edgeW, E3pad]
  · cases u <;> cases v <;> norm_num [weight3pad, weight3, edgeSum, edgeW, E3pad, Party3.site]
  · simp [weight3pad, edgeSum, edgeW, E3pad]
  · cases u <;> cases v <;> norm_num [weight3pad, weight3, edgeSum, edgeW, E3pad, Party3.site]
  · simp [weight3pad, edgeSum, edgeW, E3pad]
  · simp [weight3pad, edgeSum, edgeW, E3pad]
  · simp [weight3pad, edgeSum, edgeW, E3pad]
  · simp [weight3pad, edgeSum, edgeW, E3pad]
  · simp [weight3pad, edgeSum, edgeW, E3pad]

theorem cutList_E3pad (W : Finset Site3) (S : Finset (Party3 ⊕ Fin k)) :
    cutList (E3pad k) (W.disjSum S) =
      cutList E3 (W.disjSum (Finset.univ.filter fun p => Sum.inl p ∈ S)) := by
  simp [cutList, E3pad, E3]

theorem minGeneralizedEntropy_weight3pad (S : Finset (Party3 ⊕ Fin k)) :
    minGeneralizedEntropy (weight3pad k) bulk3 S =
      boundary3 (Finset.univ.filter fun p => Sum.inl p ∈ S) := by
  unfold boundary3 minGeneralizedEntropy
  rw [weight3pad_eq, weight3_eq]
  simp only [cutWeight_edgeSum, cutList_E3pad]

theorem ineq3pad_boundary : ineq3pad k (minGeneralizedEntropy (weight3pad k) bulk3) = -1 := by
  rw [ineq3pad_eq]
  have e : (fun S => minGeneralizedEntropy (weight3pad k) bulk3
      (Finset.univ.filter fun a => labelRetraction k a ∈ S)) = boundary3 := by
    funext S
    rw [minGeneralizedEntropy_weight3pad]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [e]
  exact ineq3_boundary3

end B0170
