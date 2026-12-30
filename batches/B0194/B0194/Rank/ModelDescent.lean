module

public import B0194.Rank.ModelLowerBound
public import B0194.Rank.MarkedApproximation

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open Matrix hiding single
open scoped Classical

variable {G Q I : Type*} [Group G] [Group Q] {q : G →* Q}
  {ω : Ultrafilter I} {d : I → ℕ} {σ : ∀ i, G → Mat ℂ (d i) (d i)}

theorem SylvesterRank.exists_quotient {E : Type*} [DivisionRing E]
    (r : SylvesterRank (MonoidAlgebra E G)) (hq : Function.Surjective q)
    (hk : ∀ g, q g = 1 → r.scalarRank (single g 1 - 1) = 0) :
    ∃ s : SylvesterRank (MonoidAlgebra E Q), ∀ m n (A : Mat (MonoidAlgebra E G) m n),
      s.rank (A.map (mapDomain q)) = r.rank A := by
  let f := r.rankCongruence.mk'
  have hf (g : G) (hg : q g = 1) : f (single g 1) = 1 := by
    rw [← map_one f]
    exact Quotient.sound (s := r.rankCongruence.toSetoid) (hk g hg)
  have he (g u : G) (h : q g = q u) (c : E) : f (single g c) = f (single u c) := by
    have hm : single g c = single (g * u⁻¹) (1 : E) * single u c := by
      rw [single_mul_single, inv_mul_cancel_right, one_mul]
    rw [hm, map_mul, hf _ (by rw [map_mul, map_inv, h, mul_inv_cancel]), one_mul]
  choose t ht using fun a => hq a
  have ha (x : MonoidAlgebra E G) : f x = f (mapDomain t (mapDomain q x)) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [mapDomain_zero]
    | add x y hx hy =>
      rw [mapDomain_add, mapDomain_add, map_add, map_add, ← hx, ← hy]
    | single g a =>
      rw [mapDomain_single, mapDomain_single]
      exact he _ _ (ht _).symm _
  refine SylvesterRank.exists_of_surjective (mapDomainRingHom E q)
    (mapDomainRingHom_surjective hq) r fun m n A B hab => ?_
  refine r.rank_eq_of_congruent A B (Matrix.ext fun i j => ?_)
  have hij : mapDomain q (A i j) = mapDomain q (B i j) := congrArg (fun M => M i j) hab
  exact (ha _).trans ((congrArg (fun x => f (mapDomain t x)) hij).trans (ha _).symm)

theorem modelMatrix_difference {n : ℕ} (ρ : G → Mat ℂ n n) (ho : ρ 1 = 1) (g : G) :
    (modelMatrix ρ (Matrix.of fun (_ _ : Fin 1) => single g 1 - 1)).rank =
      (ρ g - 1).rank := by
  let e := Equiv.uniqueProd (Fin n) (Fin 1)
  have he : modelMatrix ρ (Matrix.of fun (_ _ : Fin 1) => single g 1 - 1) =
      (ρ g - 1).submatrix e e := by
    refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
    have hx : single g (1 : ℂ) - 1 = single g 1 + single 1 (-1) := by
      rw [sub_eq_add_neg, MonoidAlgebra.single_neg, MonoidAlgebra.one_def]
    rw [modelMatrix_apply, Matrix.of_apply, hx, modelSum_add, modelSum_single, modelSum_single,
      ho, one_smul, neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [he, rank_submatrix]

theorem UnitaryModel.quotient_rank (h : UnitaryModel q ω d σ) (hq : Function.Surjective q)
    (hk : ∀ g, q g = 1 →
      Tendsto (fun i => ((σ i g - 1).rank : ℝ) / d i) ω (𝓝 0)) :
    ∃ s : SylvesterRank (MonoidAlgebra ℂ Q),
      (∀ m n (A : Mat (MonoidAlgebra ℂ Q) m n), vnRank A ≤ s.rank A) ∧
      ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n),
        Tendsto (fun i => ((modelMatrix (σ i) A).rank : ℝ) / d i) ω
          (𝓝 (s.rank (A.map (mapDomain q)))) := by
  obtain ⟨r, hr, ht⟩ := h.exists_rank hq
  have hz (g : G) (hg : q g = 1) : r.scalarRank (single g 1 - 1) = 0 := by
    refine tendsto_nhds_unique (ht 1 1 (Matrix.of fun _ _ => single g 1 - 1)) ?_
    refine (hk g hg).congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [modelMatrix_difference _ (h.model.2.1 i)]
  obtain ⟨s, hs⟩ := r.exists_quotient hq hz
  refine ⟨s, ?_, fun m n A => by rw [hs]; exact ht _ _ _⟩
  intro m n A
  obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix (mapDomainRingHom ℂ q)
    (mapDomainRingHom_surjective hq) A
  exact (hr _ _ B).trans_eq (hs _ _ B).symm

end B0194
