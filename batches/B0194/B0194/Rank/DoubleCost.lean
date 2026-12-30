module

public import B0194.Rank.DoubleIncidence
public import B0194.Rank.DoubleIntersection

@[expose] public noncomputable section

namespace B0194

open Matrix InvariantSubspace PP MonoidAlgebra

universe u

variable {H G : Type u} [Group H] [Group G] {i : H →* G} (hi : Function.Injective i)
  {ι κ μ α β : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]

omit [Fintype ι] [Fintype α] in
theorem PP.system_inf {R : Type u} [Ring R] (A : Matrix ι κ R) (B : Matrix ι μ R)
    (C : Matrix α κ R) (D : Matrix α β R) :
    system A B ⊓ system C D = system (fromRows A C) (fromBlocks B 0 0 D) := by
  funext M x
  apply propext
  change (_ ∧ _) ↔ _
  constructor
  · rintro ⟨⟨y, hy⟩, z, hz⟩
    refine ⟨Sum.elim y z, ?_⟩
    funext j
    cases j with
    | inl j => simpa [act, Fintype.sum_sum_type] using congrFun hy j
    | inr j => simpa [act, Fintype.sum_sum_type] using congrFun hz j
  · rintro ⟨y, hy⟩
    constructor
    · refine ⟨y ∘ Sum.inl, funext fun j => ?_⟩
      simpa [act, Fintype.sum_sum_type] using congrFun hy (Sum.inl j)
    · refine ⟨y ∘ Sum.inr, funext fun j => ?_⟩
      simpa [act, Fintype.sum_sum_type] using congrFun hy (Sum.inr j)

variable (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G))

namespace triangularSubring

def groupSystem (i : H →* G) :=
  system (mapDomainRingHom ℂ i) Bool (vnRankSylvester H) (vnRankSylvester G)

def groupIncidence (i : H →* G) := doubleIncidence (mapDomainRingHom ℂ i) A B

include hi in
theorem cost_le_bound (b : (groupSystem i).Bound (groupIncidence A B i)) :
    ∃ Y, IsPP Y ∧ incidenceCost hi A B Y ≤ b.cost := by
  let f := mapDomainRingHom ℂ i
  let p := vnRankSylvester H
  let q := vnRankSylvester G
  let P := sharedInput f p q A B b
  let Q := vertexOutput f p q A B b
  have hp : Definable P := Definable.proj (b.input_pp ())
  have hd : (Fintype.card κ : ℝ) - length p P + length q Q ≤ b.cost := by
    refine le_trans ?_ (double_cost f p q A B b).ge
    exact add_le_add (codim_proj p (b.input_pp ())) le_rfl
  obtain ⟨a, d, _, _, C, D, he⟩ := hp
  let Y := projectedKernel C D
  refine ⟨Y, isPP_projectedKernel C D, le_trans ?_ hd⟩
  let U := PP.system (C.map f) (D.map f)
  have he' : U = fun M x => P (scalars f M) x := by rw [he]; rfl
  have hl := double_output f p q A B b (definable_system _ _) he'
  have hy : length p P = dim Y := by rw [he, length_system, dim_projectedKernel]
  have hu : length q U = dim (induced hi Y) := by
    unfold U Y
    rw [induced_projectedKernel, dim_projectedKernel, length_system]
    rfl
  have hm : length q (U ⊓ PP.system A B) =
      dim (induced hi Y ⊓ projectedKernel A B) := by
    unfold U Y
    rw [induced_projectedKernel, projectedKernel_inf, dim_projectedKernel,
      PP.system_inf, length_system]
    rfl
  have ht := dim_inf_comapInv_add_dim_sup_mapInv (convolveCLM A) (convolveCLM_commutes A)
    (induced hi Y) (closedRange B)
  rw [← projectedKernel_eq_comap, dim_closedRange] at ht
  change 2 * (length q U + q.rankOf B - length q (U ⊓ PP.system A B)) ≤ length q Q at hl
  rw [hu, hm, show q.rankOf B = vnRank B from rankOf_vnRankSylvester B] at hl
  rw [incidenceCost, hy]
  linarith

include hi in
theorem exists_cost_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ Y, IsPP Y ∧ incidenceCost hi A B Y <
      (groupSystem i).value (groupIncidence A B i) + ε := by
  by_contra! h
  have hl : (groupSystem i).value (groupIncidence A B i) + ε ≤
      (groupSystem i).value (groupIncidence A B i) := by
    apply TriangularSystem.le_value
    intro b
    obtain ⟨Y, hy, hc⟩ := cost_le_bound hi A B b
    exact (h Y hy).trans hc
  linarith

end triangularSubring

end B0194
