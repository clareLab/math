module

public import B0171.MalcevNeumann.DivisionRing
public import B0171.Statements.Main

@[expose] public section

namespace B0171

open B0096

noncomputable section

open Function

namespace MalcevNeumannSeries

variable {F G : Type} [DivisionRing F] [Group G] [LinearOrder G] [MulLeftStrictMono G]
  [MulRightStrictMono G]

def supportedSubfield (N : Subgroup G) : Subfield (MalcevNeumannSeries F G) where
  carrier := {f | support f.coeff ⊆ N}
  mul_mem' {f g} hf hg := fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset f g hx
    exact N.mul_mem (hf ha) (hg hb)
  one_mem' := fun x hx => by
    rw [mem_support, one_def, coeff_single] at hx
    split_ifs at hx with h
    · rw [h]
      exact N.one_mem
    · exact absurd rfl hx
  add_mem' {f g} hf hg := fun x hx => by_contra fun hxN => hx (by
    rw [coeff_add, show f.coeff x = 0 from by_contra fun h => hxN (hf h),
      show g.coeff x = 0 from by_contra fun h => hxN (hg h), add_zero])
  zero_mem' := fun x hx => absurd (coeff_zero x) hx
  neg_mem' {f} hf := fun x hx => hf (by rw [mem_support, coeff_neg, neg_ne_zero] at hx; exact hx)
  inv_mem' f hf := support_inv_subset f N hf

variable (F G) in
def embeddingField : Subfield (MalcevNeumannSeries F G) :=
  Subfield.closure (Set.range (groupAlgebraMap F G))

variable (F G) in
def malcevNeumannEmbedding : MonoidAlgebra F G →+* embeddingField F G :=
  (groupAlgebraMap F G).codRestrict _ fun x => Subfield.subset_closure (Set.mem_range_self x)

theorem val_malcevNeumannEmbedding (x : MonoidAlgebra F G) :
    (malcevNeumannEmbedding F G x : MalcevNeumannSeries F G) = groupAlgebraMap F G x := rfl

theorem support_subset_of_mem_divisionClosure (N : Subgroup G) {c : embeddingField F G}
    (hc : c ∈ divisionClosure (malcevNeumannEmbedding F G) N) :
    support (c : MalcevNeumannSeries F G).coeff ⊆ N := by
  have hle : divisionClosure (malcevNeumannEmbedding F G) N ≤
      (supportedSubfield N).comap (embeddingField F G).subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Subfield.mem_comap]
    intro g hg
    rw [mem_support] at hg
    exact hx (Finsupp.mem_support_iff.mpr (by rwa [← coeff_groupAlgebraMap]))
  exact hle hc

theorem eq_zero_of_sum_mul_single_eq_zero (N : Subgroup G) {n : ℕ} (g : Fin n → G)
    (hg : ∀ i j, g i * (g j)⁻¹ ∈ N → i = j) (c : Fin n → MalcevNeumannSeries F G)
    (hc : ∀ i, support (c i).coeff ⊆ N) (hsum : ∑ i, c i * single (g i) 1 = 0) (i : Fin n) :
    c i = 0 := by
  ext x
  rw [coeff_zero]
  by_cases hx : x ∈ N
  · have := congrArg (fun f : MalcevNeumannSeries F G => f.coeff (x * g i)) hsum
    simp only [coeff_sum, coeff_mul_single, mul_one, coeff_zero] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hji
      by_contra hne
      apply hji
      refine (hg i j ?_).symm
      have := N.mul_mem (N.inv_mem hx) (hc j hne)
      simpa [mul_assoc] using this
    · intro h
      exact absurd (Finset.mem_univ i) h
  · by_contra hne
    exact hx (hc i hne)

theorem strongIndependent (N : Subgroup G) {n : ℕ} (g : Fin n → G)
    (hg : ∀ i j, g i * (g j)⁻¹ ∈ N → i = j) (c : Fin n → embeddingField F G)
    (hc : ∀ i, c i ∈ divisionClosure (malcevNeumannEmbedding F G) N)
    (hsum : ∑ i, c i * malcevNeumannEmbedding F G (MonoidAlgebra.of F G (g i)) = 0) :
    ∀ i, c i = 0 := by
  intro i
  apply Subtype.ext
  refine eq_zero_of_sum_mul_single_eq_zero N g hg (fun j => (c j : MalcevNeumannSeries F G))
    (fun j => support_subset_of_mem_divisionClosure N (hc j)) ?_ i
  have := congrArg (embeddingField F G).subtype hsum
  rw [map_sum, map_zero] at this
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← groupAlgebraMap_of]
  rfl

theorem isHughesFree : IsHughesFree (malcevNeumannEmbedding F G) where
  injective x y h := groupAlgebraMap_injective (congrArg Subtype.val h)
  epic := by
    rw [eq_top_iff]
    rintro ⟨d, hd⟩ -
    have hle : embeddingField F G ≤
        (Subfield.closure (Set.range (malcevNeumannEmbedding F G))).map
          (embeddingField F G).subtype := by
      refine Subfield.closure_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Subfield.mem_map.mpr
        ⟨malcevNeumannEmbedding F G x, Subfield.subset_closure ⟨x, rfl⟩, rfl⟩
    obtain ⟨k, hk, hkd⟩ := Subfield.mem_map.mp (hle hd)
    have : k = ⟨d, hd⟩ := Subtype.ext hkd
    rw [← this]
    exact hk
  independent := by
    rintro H N - - hNH ⟨α, -, hker⟩ n h hh hdist c hc hsum
    have hnormal : (N.subgroupOf H).Normal := hker ▸ α.normal_ker
    refine strongIndependent N h (fun i j hij => ?_) c hc hsum
    have hmem : (⟨h i * (h j)⁻¹, hNH hij⟩ : H) ∈ N.subgroupOf H := hij
    have := hnormal.conj_mem _ hmem (⟨h j, hh j⟩ : H)⁻¹
    rw [Subgroup.mem_subgroupOf] at this
    have h' : (h j)⁻¹ * h i ∈ N := by simpa [mul_assoc] using this
    exact (hdist j i h').symm

end MalcevNeumannSeries

end

end B0171
