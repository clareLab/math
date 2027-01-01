module

public import B0194.Rank.CyclicDivisionRank
public import B0194.Rank.ModelLimit

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

variable {G k D C I : Type*} [Group G] [Field k] [DivisionRing D] [Group C]
  (φ : MonoidAlgebra k G →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  (b : Multiplicative ℤ →* C) {N m n l s : ℕ} (σ : G → Mat k N N)
  (T : Finset H) (A : H → Mat k m n) (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C)

def exchangeFactors {X Y Z W : Type*} (e : X ≃ Y × Z) : X × W ≃ (Y × W) × Z where
  toFun p := (((e p.1).1, p.2), (e p.1).2)
  invFun q := (e.symm (q.1.1, q.2), q.1.2)
  left_inv p := by simp
  right_inv q := by simp

theorem modelBlock_sum {α : Type*} (S : Finset α) (x : α → MonoidAlgebra k G) :
    modelBlock σ (∑ g ∈ S, x g) = ∑ g ∈ S, modelBlock σ (x g) := by
  induction S using Finset.induction_on with
  | empty => simp [modelBlock_zero]
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, modelBlock_add, ih]

def modelCoefficient (g : H) : Matrix (Fin m × Fin N) (Fin n × Fin N) k :=
  fun i j => A g i.1 j.1 * σ g.val i.2 j.2

theorem twistedModel_subgroupSum :
    twistedModel φ σ (subgroupSum T A) = characterMatrix φ id T (modelCoefficient σ A) := by
  rw [← modelExpansion_map]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, modelExpansion, subgroupSum, modelBlock_sum, Matrix.sum_apply,
    modelBlock_single, characterMatrix, modelCoefficient, id_eq, map_sum]

theorem twistedModel_cyclicExpansion :
    twistedModel φ σ (cyclicExpansion χ b T A e f) =
      (cyclicMatrix φ χ id T (modelCoefficient σ A) b).submatrix
        (exchangeFactors e) (exchangeFactors f) := by
  rw [← modelExpansion_map]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, modelExpansion, cyclicExpansion, modelBlock_sum, Matrix.sum_apply,
    map_sum, Matrix.submatrix_apply, cyclicMatrix, id_eq]
  refine Finset.sum_congr rfl fun g _ => ?_
  change _ = if b (χ g) * (f j.1).2 = (e i.1).2 then
    φ (single g.val (A g (e i.1).1 (f j.1).1 * σ g.val i.2 j.2)) else 0
  by_cases h : b (χ g) * (f j.1).2 = (e i.1).2
  · rw [ite_eq_left h, modelBlock_single, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, modelBlock_zero, Matrix.zero_apply, map_zero, ite_eq_right h]

theorem rowRank_twistedModel_cyclicExpansion [Fintype C] (hf : IsHughesFree k G D φ)
    (hg : H.FG) (hc : Function.Surjective χ) :
    rowRank (twistedModel φ σ (cyclicExpansion χ b T A e f)) =
      Fintype.card C * rowRank (twistedModel φ σ (subgroupSum T A)) := by
  rw [twistedModel_cyclicExpansion, rowRank_submatrix_equiv, twistedModel_subgroupSum]
  exact rowRank_cyclicMatrix φ χ id T _ b hf hg hc

theorem IsHughesFree.exists_cyclic_model_limit (hf : IsHughesFree k G D φ)
    (ω : Ultrafilter I) (d : I → ℕ) (ρ : ∀ i, G → Mat k (d i) (d i))
    (hs : IsMatrixModel ω d ρ) :
    ∃ r : SylvesterRank (MonoidAlgebra k G),
      (∀ a c (M : Mat (MonoidAlgebra k G) a c),
        Tendsto (fun i => (rowRank (twistedModel φ (ρ i) M) : ℝ) / d i) ω (𝓝 (r.rank M))) ∧
      ∀ K : Subgroup G, K.FG → ∀ ψ : K →* Multiplicative ℤ, Function.Surjective ψ →
        CyclicInvariant r ψ := by
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hs.1 i⟩⟩
  let r := (RankUltraproduct.rank ω D (fun i => Fin (d i))).comap (modelHom φ ω ρ hs)
  have ht (a c) (M : Mat (MonoidAlgebra k G) a c) :
      Tendsto (fun i => (rowRank (twistedModel φ (ρ i) M) : ℝ) / d i) ω (𝓝 (r.rank M)) :=
    tendsto_modelHom φ ω ρ hs M
  refine ⟨r, ht, ?_⟩
  intro K hg ψ hc B _ _ t S a c M u v p q
  refine tendsto_nhds_unique (ht _ _ (cyclicExpansion ψ t S M p q)) ?_
  refine ((ht _ _ (subgroupSum S M)).const_mul (Fintype.card B : ℝ)).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [rowRank_twistedModel_cyclicExpansion φ ψ t (ρ i) S M p q hf hg hc,
    Nat.cast_mul, mul_div_assoc]

end B0194
