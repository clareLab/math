module

public import B0194.Rank.ModelRepresentation
public import B0194.Rank.OreHughesFree

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical Matrix

variable {G k D : Type*} [Group G] [Field k] [DivisionRing D]
  {N : ℕ} (σ : G → Mat k N N) (x : MonoidAlgebra k G)

omit [Group G] in
theorem modelBlock_coeff (i j : Fin N) (g : G) :
    (modelBlock σ x i j).coeff g = x.coeff g * σ g i j := by
  simp only [modelBlock, Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single, Finsupp.single_apply]
  by_cases hg : g ∈ x.coeff.support
  · simp [hg]
  · simp [hg, Finsupp.notMem_support_iff.mp hg]

omit [Group G] in
theorem modelBlock_support (i j : Fin N) :
    (modelBlock σ x i j).coeff.support ⊆ x.coeff.support := by
  intro g hg
  rw [Finsupp.mem_support_iff, modelBlock_coeff] at hg
  exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hg)

def rowSupport (b : Fin N → MonoidAlgebra k G) :=
  Finset.univ.biUnion fun i => (b i).coeff.support

theorem vecMul_modelBlock_coeff (b : Fin N → MonoidAlgebra k G) {u v : G}
    (hu : UniqueMul (rowSupport b) x.coeff.support u v) (hb : b ᵥ* modelBlock σ x = 0) :
    (fun i => (b i).coeff u * x.coeff v) ᵥ* σ v = 0 := by
  funext j
  have he := congrArg (fun z : MonoidAlgebra k G => z.coeff (u * v)) (congrFun hb j)
  simp only [Matrix.vecMul, dotProduct, coeff_sum, Finsupp.finsetSum_apply, Pi.zero_apply,
    coeff_zero, Finsupp.zero_apply] at he ⊢
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  have hs : (b i).coeff.support ⊆ rowSupport b :=
    fun _ h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
  rw [coeff_mul_mul_of_uniqueMul (hu.mono hs (modelBlock_support σ x i j)),
    modelBlock_coeff, mul_assoc]

def modelDefect (σ : G → Mat k N N) (g : G) := 1 - σ g * σ g⁻¹

theorem vecMul_modelBlock_eq_zero [UniqueProds G] (hx : x ≠ 0) (b : Fin N → MonoidAlgebra k G)
    (hb : b ᵥ* modelBlock σ x = 0) (hd : b ᵥ* modelBlock (modelDefect σ) x = 0) :
    b = 0 := by
  by_contra hn
  have hs : (rowSupport b).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr
      (show (b i).coeff ≠ 0 from fun h => hi (by ext; simp [h]))
    exact ⟨g, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hg⟩⟩
  have ht := Finsupp.support_nonempty_iff.mpr
    (show x.coeff ≠ 0 from fun h => hx (by ext; simp [h]))
  obtain ⟨u, hu, v, hv, he⟩ := UniqueProds.uniqueMul_of_nonempty hs ht
  have hl := vecMul_modelBlock_coeff σ x b he hb
  have hr := vecMul_modelBlock_coeff (modelDefect σ) x b he hd
  rw [modelDefect, Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul,
    hl, Matrix.zero_vecMul, sub_zero] at hr
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hv)
    (congrFun hr i)

variable (φ : MonoidAlgebra k G →+* D)

theorem vecMul_denominator (b : Fin N → MonoidAlgebra k G) (a : MonoidAlgebra k G)
    (c : Fin N → D) (hi : Function.Injective φ) (he : ∀ i, φ (b i) = φ a * c i)
    (A : Mat (MonoidAlgebra k G) N N) (hc : c ᵥ* A.map φ = 0) :
    b ᵥ* A = 0 := by
  funext j
  apply hi
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, he, mul_assoc,
    ← Finset.mul_sum, Pi.zero_apply, map_zero]
  have hh := congrFun hc j
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hh
  rw [hh, mul_zero]

theorem vecMul_modelBlock_map_eq_zero [UniqueProds G] (hx : x ≠ 0)
    (ho : LeftOre (MonoidAlgebra k G)) (hi : Function.Injective φ)
    (hg : Subfield.closure (Set.range φ) = ⊤) (c : Fin N → D)
    (hc : c ᵥ* (modelBlock σ x).map φ = 0)
    (hd : c ᵥ* (modelBlock (modelDefect σ) x).map φ = 0) : c = 0 := by
  obtain ⟨a, ha, he⟩ := ho.common_denominator hi c Finset.univ (by simp [hg])
  choose b hb using fun i => he i (Finset.mem_univ _)
  have hz := vecMul_modelBlock_eq_zero σ x hx b
    (vecMul_denominator φ b a c hi hb _ hc) (vecMul_denominator φ b a c hi hb _ hd)
  funext i
  have hh := hb i
  rw [hz, Pi.zero_apply, map_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (fun h => ha (hi (h.trans (map_zero φ).symm)))

end B0194
