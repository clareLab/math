module

public import B0194.Rank.ProjectedKernel
public import B0194.Rank.RankDenominator

@[expose] public noncomputable section

namespace B0194

open Matrix
open scoped Classical

variable {α β : Type*}

def HasDenseFiniteSupport (X : Submodule ℂ (L2 α)) : Prop :=
  ∀ Y : Submodule ℂ (L2 α), IsClosed (Y : Set (L2 α)) →
    (∀ x ∈ X, (Function.support (x : α → ℂ)).Finite → x ∈ Y) → X ≤ Y

theorem HasDenseFiniteSupport.map {X : Submodule ℂ (L2 α)} (h : HasDenseFiniteSupport X)
    (T : L2 α →L[ℂ] L2 β) (ht : ∀ x : L2 α, (Function.support (x : α → ℂ)).Finite →
      (Function.support (T x : β → ℂ)).Finite) :
    HasDenseFiniteSupport (X.map T.toLinearMap).topologicalClosure := by
  intro Y hc hy
  refine Submodule.topologicalClosure_minimal _ (Submodule.map_le_iff_le_comap.mpr ?_) hc
  refine h _ (hc.preimage T.continuous) fun x hx hf => ?_
  exact hy _ (Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩) (ht x hf)

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]

theorem coeff_id (x : MonoidAlgebra ℂ G) :
    MonoidAlgebra.mapDomain (MonoidHom.id G) x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, hx, hy]
  | single g c => rw [MonoidAlgebra.mapDomain_single]; rfl

omit [Group G] [Fintype ι] in
theorem exists_column (x : L2 (ι × G)) (hx : (Function.support (x : ι × G → ℂ)).Finite) :
    ∃ c : ι → MonoidAlgebra ℂ G, ∀ i g, (c i).coeff g = (x : ι × G → ℂ) (i, g) := by
  have hf (i : ι) : (Function.support fun g => (x : ι × G → ℂ) (i, g)).Finite :=
    (hx.image Prod.snd).subset fun g hg => ⟨(i, g), hg, rfl⟩
  exact ⟨fun i => MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ (hf i)), fun _ _ => rfl⟩

theorem finite_support_convolveCLM (A : Matrix ι κ (MonoidAlgebra ℂ G)) (x : L2 (κ × G))
    (hx : (Function.support (x : κ × G → ℂ)).Finite) :
    (Function.support (convolveCLM A x : ι × G → ℂ)).Finite := by
  obtain ⟨c, hc⟩ := exists_column x hx
  have he : x = markedColumn (MonoidHom.id G) c := by
    refine lp.ext (funext fun ⟨j, g⟩ => ?_)
    rw [markedColumn_apply, coeff_id, hc]
  have ha : A.map (MonoidAlgebra.mapDomain (MonoidHom.id G)) = A :=
    Matrix.ext fun i j => coeff_id _
  have hm := convolveCLM_markedColumn (q := MonoidHom.id G) A c
  rw [ha, ← he] at hm
  rw [hm]
  refine (Set.finite_univ.prod
    (Set.finite_iUnion fun i => (A.mulVec c i).coeff.support.finite_toSet)).subset ?_
  rintro ⟨i, g⟩ h
  refine ⟨trivial, Set.mem_iUnion.mpr ⟨i, ?_⟩⟩
  rw [Function.mem_support, markedColumn_apply, coeff_id] at h
  exact Finsupp.mem_support_iff.mpr h

theorem convolveCLM_single_one {inst : DecidableEq (κ × G)}
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (j : κ) (i : ι) (g : G) :
    (convolveCLM A (lp.single 2 (j, 1) 1) : ι × G → ℂ) (i, g) = (A i j).coeff g := by
  rw [convolveCLM_apply, convolve_eq_sum_lmul, Finset.sum_eq_single j]
  · change lmul (A i j) _ g = _
    unfold lmul
    rw [Finsupp.sum_eq_single g]
    · simp [lp.single_apply]
    · intro b _ hb
      have h : b⁻¹ * g ≠ 1 := fun e => hb (inv_mul_eq_one.mp e)
      simp [lp.single_apply, h]
    · intro _
      simp
  · intro l _ hl
    have hz : (fun t : G => (lp.single 2 (j, (1 : G)) (1 : ℂ) : κ × G → ℂ) (l, t)) = 0 := by
      funext t
      simp [lp.single_apply, hl]
    rw [hz, lmul_zero_right]
    rfl
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem range_le_of_columns {inst : DecidableEq (κ × G)}
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (X : InvariantSubspace ι G)
    (h : ∀ j, convolveCLM A (lp.single 2 (j, 1) 1) ∈ X.1) :
    (convolveCLM A).range ≤ X.1 := by
  rintro _ ⟨x, rfl⟩
  refine ((convolveCLM A).hasSum (lp.hasSum_single (p := 2) (by simp) x)).mem X.2.1 ?_
  rintro ⟨j, g⟩
  have he (c : ℂ) : lp.single 2 (j, g) c =
      c • rightTranslate g⁻¹ (lp.single 2 (j, 1) (1 : ℂ)) := by
    rw [rightTranslate_single, inv_inv, one_mul]
    refine lp.ext (funext fun p => ?_)
    by_cases hp : p = (j, g) <;> simp [lp.single_apply, hp]
  change convolveCLM A (lp.single 2 (j, g) _) ∈ X.1
  rw [he, map_smul, convolveCLM_commutes A]
  exact X.1.smul_mem _ (X.2.2 _ _ (h j))

end B0194
