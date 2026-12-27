module

public import B0151.Representation.Relations
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0151

namespace RepresentationSpace

variable {K : ℕ}

def lowerIndices (C : Set (CounterConfig K)) : Set (RepresentationIndex K) :=
  {u | ∃ c ∈ C, u.2.1 = c.1 ∧ u.2.2.1 ≤ c.2}

noncomputable def truncationSubmodule (C : Set (CounterConfig K)) :
    Submodule (ZMod 2) (RepresentationSpace K) :=
  Submodule.span (ZMod 2) ((fun u => Finsupp.single u 1) '' (lowerIndices C)ᶜ)

variable {C : Set (CounterConfig K)}

theorem mem_lowerIndices_of_shiftAt {n : Fin K} {j : Fin 3} {s : ℕ} {u : RepresentationIndex K}
    (h : shiftAt n j s u ∈ lowerIndices C) : u ∈ lowerIndices C := by
  obtain ⟨c, hc, h1, h2⟩ := h
  refine ⟨c, hc, h1, fun m => le_trans ?_ (h2 m)⟩
  show u.2.2.1 m ≤ Function.update u.2.2.1 n (u.2.2.1 n + s) m
  by_cases hm : m = n
  · subst hm
    rw [Function.update_self]
    omega
  · rw [Function.update_of_ne hm]

theorem single_mem_truncation {u : RepresentationIndex K} (hu : u ∉ lowerIndices C) :
    Finsupp.single u 1 ∈ truncationSubmodule C :=
  Submodule.subset_span ⟨u, hu, rfl⟩

theorem isInvariant_truncationSubmodule : IsInvariant (truncationSubmodule C) := by
  have hcoord : ∀ n k f, truncationSubmodule C ≤
      (truncationSubmodule C).comap (coordinateMap n k f) := by
    intro n k f
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, coordinateMap_single, one_smul]
    by_cases hf : f ∈ u.2.2.2
    · rw [coordinateImage_of_mem hf]
      exact single_mem_truncation hu
    · rw [coordinateImage_of_notMem hf]
      exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (single_mem_truncation fun h => hu (mem_lowerIndices_of_shiftAt h))
  refine ⟨fun n k => hcoord n k _, fun n k => hcoord n k _, fun e => ?_⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, hu, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, flagMap_single, one_smul]
  by_cases he : e ∈ u.2.2.2
  · rw [flagImage_of_mem he]
    exact single_mem_truncation hu
  · rw [flagImage_of_notMem he]
    exact Submodule.add_mem _ (single_mem_truncation hu) (single_mem_truncation fun h => hu h)

theorem truncationSubmodule_le_ker {M : List (CounterCommand K)} {c : CounterConfig K} :
    truncationSubmodule {c' | Relation.EqvGen (CounterStep M) c c'} ≤
      LinearMap.ker (acceptanceFunctional M c) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, hu, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, acceptanceFunctional,
    Finsupp.linearCombination_single, one_smul]
  exact ite_eq_right fun h => hu ⟨_, Relation.EqvGen.symm _ _ h.2.2, rfl, le_rfl⟩

theorem finite_lowerIndices (hC : C.Finite) : (lowerIndices C).Finite := by
  refine (Set.finite_univ.prod (hC.biUnion fun c _ => (Set.finite_singleton c.1).prod
    ((Set.Finite.pi fun n => Set.finite_Iic (c.2 n)).prod Set.finite_univ))).subset ?_
  rintro ⟨κ, i, δ, β⟩ ⟨c, hc, h1, h2⟩
  exact ⟨Set.mem_univ _, Set.mem_biUnion hc ⟨h1, fun n _ => h2 n, Set.mem_univ _⟩⟩

theorem finite_quotient {J : Submodule (ZMod 2) (RepresentationSpace K)} (hC : C.Finite)
    (hJ : truncationSubmodule C ≤ J) : Finite (RepresentationSpace K ⧸ J) := by
  let S := Submodule.span (ZMod 2) ((fun u => Finsupp.single u (1 : ZMod 2)) '' lowerIndices C)
  have : Module.Finite (ZMod 2) S :=
    Module.Finite.span_of_finite (R := ZMod 2) ((finite_lowerIndices hC).image _)
  have : Finite S := Module.finite_of_finite (ZMod 2)
  refine Finite.of_surjective (fun s : S => Submodule.Quotient.mk (p := J)
    (s : RepresentationSpace K)) fun q => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective J q
  have htop : S ⊔ J = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← (Finsupp.basisSingleOne (R := ZMod 2) (ι := RepresentationIndex K)).span_eq,
      Finsupp.coe_basisSingleOne]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    by_cases hu : u ∈ lowerIndices C
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨u, hu, rfl⟩)
    · exact Submodule.mem_sup_right (hJ (single_mem_truncation hu))
  have hv : v ∈ S ⊔ J := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨s, hs, j, hj, rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨⟨s, hs⟩, ?_⟩
  show Submodule.Quotient.mk s = Submodule.Quotient.mk (s + j)
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero J).mpr hj, add_zero]

theorem exists_finite_quotient {M : List (CounterCommand K)} (hv : IsValidMachine M)
    {c : CounterConfig K} (hc : ¬ IsAccepted M c)
    (hfin : {c' | Relation.EqvGen (CounterStep M) c c'}.Finite) :
    ∃ J : Submodule (ZMod 2) (RepresentationSpace K), ∃ _ : IsInvariant J,
      machineSubmodule M ≤ J ∧ J ≤ LinearMap.ker (acceptanceFunctional M c) ∧
        Finite (RepresentationSpace K ⧸ J) :=
  ⟨_, isInvariant_machineSubmodule.sup isInvariant_truncationSubmodule, le_sup_left,
    sup_le (machineSubmodule_le_ker hv hc) truncationSubmodule_le_ker,
    finite_quotient hfin le_sup_right⟩

end RepresentationSpace

end B0151
