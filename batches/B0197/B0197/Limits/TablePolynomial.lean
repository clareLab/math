module

public import B0197.Limits.Density
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set

noncomputable section

variable {k : ℕ}

instance polishSpace_Icc : PolishSpace (Icc (-1 : ℝ) 1) := isClosed_Icc.polishSpace

instance countable_mvPolynomial_rat : Countable (MvPolynomial (TableIndex k) ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

def tableCoordinate (qs : TableIndex k) : C(TableSpace k, ℝ) :=
  ⟨fun y => (y qs : ℝ), continuous_subtype_val.comp (continuous_apply qs)⟩

def tableAlgHom (k : ℕ) : MvPolynomial (TableIndex k) ℝ →ₐ[ℝ] C(TableSpace k, ℝ) :=
  MvPolynomial.aeval tableCoordinate

theorem tableAlgHom_apply (P : MvPolynomial (TableIndex k) ℝ) (y : TableSpace k) :
    tableAlgHom k P y = MvPolynomial.eval (fun qs => (y qs : ℝ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [tableAlgHom]
  | add P Q hP hQ => rw [map_add, ContinuousMap.add_apply, hP, hQ, map_add]
  | mul_X P qs hP =>
      rw [map_mul, ContinuousMap.mul_apply, hP, map_mul, MvPolynomial.eval_X]
      simp [tableAlgHom, tableCoordinate]

def ratMap (k : ℕ) : MvPolynomial (TableIndex k) ℚ →+ C(TableSpace k, ℝ) :=
  (tableAlgHom k).toLinearMap.toAddMonoidHom.comp
    (MvPolynomial.map (algebraMap ℚ ℝ)).toAddMonoidHom

theorem ratMap_apply (P : MvPolynomial (TableIndex k) ℚ) (y : TableSpace k) :
    ratMap k P y = MvPolynomial.eval (fun qs => (y qs : ℝ)) (MvPolynomial.map (algebraMap ℚ ℝ) P) :=
  tableAlgHom_apply _ y

def polynomialSubgroup (k : ℕ) : AddSubgroup C(TableSpace k, ℝ) := (ratMap k).range

theorem one_mem_polynomialSubgroup : (1 : C(TableSpace k, ℝ)) ∈ polynomialSubgroup k :=
  ⟨1, by simp [ratMap]⟩

theorem countable_polynomialSubgroup :
    (polynomialSubgroup k : Set C(TableSpace k, ℝ)).Countable :=
  countable_range (ratMap k)

theorem separatesPoints_tableAlgHom : (tableAlgHom k).range.SeparatesPoints := by
  intro y y' hne
  obtain ⟨qs, hqs⟩ := Function.ne_iff.1 hne
  refine ⟨_, ⟨tableAlgHom k (MvPolynomial.X qs), ⟨_, rfl⟩, rfl⟩, ?_⟩
  simp only [tableAlgHom_apply, MvPolynomial.eval_X]
  exact fun h => hqs (Subtype.ext h)

theorem smul_monomial_mem_closure (m : TableIndex k →₀ ℕ) (c : ℝ) :
    c • tableAlgHom k (MvPolynomial.monomial m 1) ∈
      (polynomialSubgroup k).topologicalClosure := by
  set S := (polynomialSubgroup k).topologicalClosure
  have hcl : IsClosed {c : ℝ | c • tableAlgHom k (MvPolynomial.monomial m 1) ∈ S} :=
    (polynomialSubgroup k).isClosed_topologicalClosure.preimage
      (f := fun c : ℝ => c • tableAlgHom k (MvPolynomial.monomial m 1))
      (continuous_id.smul continuous_const)
  have hrat : range ((↑) : ℚ → ℝ) ⊆
      {c : ℝ | c • tableAlgHom k (MvPolynomial.monomial m 1) ∈ S} := by
    rintro _ ⟨q, rfl⟩
    refine (polynomialSubgroup k).le_topologicalClosure ⟨MvPolynomial.monomial m q, ?_⟩
    simp only [ratMap, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, MvPolynomial.map_monomial, LinearMap.toAddMonoidHom_coe,
      AlgHom.toLinearMap_apply, eq_ratCast]
    rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h := closure_minimal hrat hcl
  rw [Rat.denseRange_cast.closure_eq] at h
  exact h (mem_univ c)

theorem tableAlgHom_mem_closure (P : MvPolynomial (TableIndex k) ℝ) :
    tableAlgHom k P ∈ (polynomialSubgroup k).topologicalClosure := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun m _ => ?_
  have h : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  exact smul_monomial_mem_closure m _

theorem dense_polynomialSubgroup : Dense (polynomialSubgroup k : Set C(TableSpace k, ℝ)) := by
  intro x
  have hx : x ∈ (tableAlgHom k).range.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
      separatesPoints_tableAlgHom]
    exact Algebra.mem_top
  have hsub : ((tableAlgHom k).range : Set C(TableSpace k, ℝ)) ⊆
      ((polynomialSubgroup k).topologicalClosure : Set C(TableSpace k, ℝ)) := by
    rintro _ ⟨P, rfl⟩
    exact tableAlgHom_mem_closure P
  have h1 := closure_mono hsub hx
  rw [AddSubgroup.topologicalClosure_coe, closure_closure] at h1
  exact h1

theorem exists_field_polynomial (P : MvPolynomial (TableIndex k) ℚ) :
    ∃ (N : ℕ) (b : Fin N → ℕ) (P' : MvPolynomial (FieldIndex k N) ℝ),
      ∀ (hk : 0 < k) (a : ℕ → Test k) (ha : ∀ q, a q ∈ testBall k) (x : Heis k),
        ratMap k P (tableMap hk a ha x) =
          MvPolynomial.eval (fieldCoordinates hk (fun j => a (b j)) x) P' := by
  obtain ⟨N, f, -, P₀, hP₀⟩ := MvPolynomial.exists_fin_rename (MvPolynomial.map (algebraMap ℚ ℝ) P)
  refine ⟨N, fun j => (f j).1, MvPolynomial.rename (fun j => (j, (f j).2)) P₀,
    fun hk a ha x => ?_⟩
  rw [ratMap_apply, hP₀, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  rfl

end

end B0197
