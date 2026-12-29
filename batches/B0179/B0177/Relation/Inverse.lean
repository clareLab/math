module

public import B0177.Relation.Rank
public import Mathlib.Algebra.Algebra.Defs

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

variable {R : Type u} [Ring R] (r : SylvesterRank R)

section Action

variable {ι κ ν : Type*} [Fintype κ] {M : Type*} [AddCommGroup M] [Module R M]

theorem smulVec_smul_of_commute {c : R} (hc : ∀ a : R, c * a = a * c) (A : Matrix ι κ R)
    (x : κ → M) : smulVec A (c • x) = c • smulVec A x := by
  ext i
  simp only [smulVec_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, hc]

theorem smulVec_of_unit (b : R) (y : Unit → M) :
    smulVec (Matrix.of fun _ _ => b : Matrix Unit Unit R) y = b • y := by
  ext u
  cases u
  simp [smulVec_apply]

theorem PPFormula.smul_mem_sol_of_commute {ν : Type} [Fintype ν] (φ : PPFormula R ν) {c : R}
    (hc : ∀ a : R, c * a = a * c) {v : ν → M} (hv : v ∈ φ.sol M) : c • v ∈ φ.sol M := by
  obtain ⟨y, hy⟩ := hv
  refine ⟨c • y, ?_⟩
  rw [smulVec_smul_of_commute hc, smulVec_smul_of_commute hc, ← smul_add, hy, smul_zero]

end Action

theorem SylvesterRank.rankOn_unit (b : R) :
    r.rankOn (Matrix.of fun _ _ => b : Matrix Unit Unit R) = r.rankOf b :=
  rfl

theorem SylvesterRank.rankOf_add_rankOf_one_sub {p : R} (hp : p * p = p) :
    r.rankOf p + r.rankOf (1 - p) = 1 := by
  have he : (Matrix.of fun _ _ => p : RM R 1 1) * (Matrix.of fun _ _ => p) =
      Matrix.of fun _ _ => p := by
    ext i j
    simp [Matrix.mul_apply, hp]
  have h1 : (1 : RM R 1 1) - Matrix.of (fun _ _ => p) = Matrix.of fun _ _ => 1 - p := by
    ext i j
    rw [Subsingleton.elim i j]
    simp
  have h := r.rank_add_rank_one_sub _ he
  rw [h1] at h
  exact_mod_cast h

namespace RelationHom

theorem scalar_commute {c : R} (hc : ∀ a : R, c * a = a * c) (x : EndRing r) :
    scalar r c * x = x * scalar r c := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  rw [mul_def, mul_def, scalar_apply, graph, comp_mk, comp_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ z x h => ?_)
  rw [mem_comp_sol] at h ⊢
  obtain ⟨y, h₁, h₂⟩ := h
  rw [mem_matrixGraph_sol, smulVec_of_unit] at h₁
  refine ⟨c • x, ?_, (mem_matrixGraph_sol _ _ _).2 (smulVec_of_unit c x).symm⟩
  have e : Sum.elim z (c • x) = c • Sum.elim y x := by
    rw [h₁]
    ext (i | i) <;> rfl
  rw [e]
  exact φ.smul_mem_sol_of_commute hc h₂

abbrev endAlgebra (k : Type*) [CommSemiring k] [Algebra k R] : Algebra k (EndRing r) :=
  RingHom.toAlgebra' ((scalar r).comp (algebraMap k R))
    (fun c x => scalar_commute r (fun a => Algebra.commutes c a) x)

section Inverse

variable {M : Type*} [AddCommGroup M] [Module R M]

def inverseRelation (a p q : R) : PPFormula R (Unit ⊕ Unit) :=
  (comapFun Sum.inl (ker (Matrix.of fun _ _ => 1 - p : Matrix Unit Unit R))).inf
    (ker (fromCols (Matrix.of fun _ _ => a : Matrix Unit Unit R) (Matrix.of fun _ _ => -q)))

theorem mem_inverseRelation_sol (a p q : R) (y x : Unit → M) :
    Sum.elim y x ∈ (inverseRelation a p q).sol M ↔ (1 - p) • y = 0 ∧ a • y + (-q) • x = 0 := by
  rw [inverseRelation, mem_inf_sol, mem_comapFun_sol, Sum.elim_comp_inl, mem_ker_sol,
    mem_ker_sol, fromCols_smulVec, smulVec_of_unit, smulVec_of_unit, smulVec_of_unit]

def preimageRange (a q : R) : PPFormula R Unit :=
  (map (Matrix.of fun _ _ => a : Matrix Unit Unit R) (top Unit)).comap
    (Matrix.of fun _ _ => q : Matrix Unit Unit R)

theorem mem_preimageRange_sol (a q : R) (x : Unit → M) :
    x ∈ (preimageRange a q).sol M ↔ ∃ m : Unit → M, a • m = q • x := by
  rw [preimageRange, mem_comap_sol, mem_map_sol, smulVec_of_unit]
  simp only [smulVec_of_unit]
  exact ⟨fun ⟨m, _, h⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨m, mem_top_sol m, h⟩⟩

theorem mem_ker_unit_sol (b : R) (x : Unit → M) :
    x ∈ (ker (Matrix.of fun _ _ => b : Matrix Unit Unit R)).sol M ↔ b • x = 0 := by
  rw [mem_ker_sol, smulVec_of_unit]

theorem mem_map_unit_sol (b : R) (φ : PPFormula R Unit) (z : Unit → M) :
    z ∈ (map (Matrix.of fun _ _ => b : Matrix Unit Unit R) φ).sol M ↔
      ∃ x ∈ φ.sol M, b • x = z := by
  rw [mem_map_sol]
  simp only [smulVec_of_unit]

variable {a p q : R} (hp : p * p = p)
include hp

theorem one_sub_smul_smul (m : Unit → M) : (1 - p) • p • m = 0 := by
  rw [smul_smul, sub_mul, one_mul, hp, sub_self, zero_smul]

theorem admitted_inverseRelation (hap : a * p = a) (hqa : q * a = a)
    (h₁ : r.rankOf a = r.rankOf p) (h₂ : r.rankOf a = r.rankOf q) :
    Admitted r (inverseRelation a p q) := by
  have hK : (ker (Matrix.of fun _ _ => 1 - p : Matrix Unit Unit R)).dim r = r.rankOf p := by
    rw [dim_ker, r.rankOn_unit, Fintype.card_unit, Nat.cast_one]
    linarith [r.rankOf_add_rankOf_one_sub hp]
  have hA : (map (Matrix.of fun _ _ => a : Matrix Unit Unit R) (top Unit)).dim r = r.rankOf a :=
    by rw [dim_map_top, r.rankOn_unit]
  constructor
  · refine le_antisymm (dim_le_card r _) ?_
    have hD := dim_eq_kernel_add_map r (Matrix.of fun _ _ => q : Matrix Unit Unit R)
      (preimageRange a q)
    have e₁ : (PPFormula.graph (Matrix.of fun _ _ => q : Matrix Unit Unit R)
        (preimageRange a q)).zeroFiber.dim r =
        (ker (Matrix.of fun _ _ => q : Matrix Unit Unit R)).dim r := by
      refine dim_eq_of_sol_eq r fun M _ _ => ?_
      ext x
      rw [mem_kernel_sol, mem_ker_unit_sol, mem_preimageRange_sol, smulVec_of_unit]
      refine ⟨fun h => h.2, fun h => ⟨⟨0, by rw [h, smul_zero]⟩, h⟩⟩
    have e₂ : (map (Matrix.of fun _ _ => q : Matrix Unit Unit R) (preimageRange a q)).dim r =
        (map (Matrix.of fun _ _ => a : Matrix Unit Unit R) (top Unit)).dim r := by
      refine dim_eq_of_sol_eq r fun M _ _ => ?_
      ext z
      rw [mem_map_unit_sol, mem_map_unit_sol]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimageRange_sol] at hx
        obtain ⟨m, hm⟩ := hx
        exact ⟨m, mem_top_sol m, hm⟩
      · rintro ⟨m, -, rfl⟩
        refine ⟨a • m, (mem_preimageRange_sol a q _).2 ⟨m, ?_⟩, ?_⟩
        · rw [smul_smul, hqa]
        · rw [smul_smul, hqa]
    have hDW : (preimageRange a q).Implies (dom (inverseRelation a p q)) := by
      intro M _ _ x hx
      rw [mem_preimageRange_sol] at hx
      obtain ⟨m, hm⟩ := hx
      rw [mem_dom_sol]
      refine ⟨p • m, (mem_inverseRelation_sol a p q _ x).2 ⟨one_sub_smul_smul hp m, ?_⟩⟩
      rw [smul_smul, hap, hm, neg_smul, add_neg_cancel]
    have h3 := dim_le_of_implies r hDW
    rw [e₁, e₂, dim_ker, hA, r.rankOn_unit, Fintype.card_unit, Nat.cast_one] at hD
    rw [Fintype.card_unit, Nat.cast_one]
    linarith
  · refine le_antisymm ?_ (dim_nonneg r _)
    have hm := dim_eq_kernel_add_map r (Matrix.of fun _ _ => a : Matrix Unit Unit R)
      (ker (Matrix.of fun _ _ => 1 - p : Matrix Unit Unit R))
    have h3 : (map (Matrix.of fun _ _ => a : Matrix Unit Unit R) (top Unit)).dim r ≤
        (map (Matrix.of fun _ _ => a : Matrix Unit Unit R)
          (ker (Matrix.of fun _ _ => 1 - p : Matrix Unit Unit R))).dim r := by
      refine dim_le_of_implies r fun M _ _ z hz => ?_
      rw [mem_map_unit_sol] at hz ⊢
      obtain ⟨m, -, rfl⟩ := hz
      refine ⟨p • m, (mem_ker_unit_sol _ _).2 (one_sub_smul_smul hp m), ?_⟩
      rw [smul_smul, hap]
    have h4 : (vert (inverseRelation a p q)).Implies
        (PPFormula.graph (Matrix.of fun _ _ => a : Matrix Unit Unit R)
          (ker (Matrix.of fun _ _ => 1 - p : Matrix Unit Unit R))).zeroFiber := by
      intro M _ _ y hy
      rw [mem_vert_sol, mem_inverseRelation_sol, smul_zero, add_zero] at hy
      rw [mem_kernel_sol, mem_ker_unit_sol, smulVec_of_unit]
      exact hy
    have h5 := dim_le_of_implies r h4
    rw [hA] at h3
    linarith

theorem exists_inverse (hap : a * p = a) (hqa : q * a = a) (h₁ : r.rankOf a = r.rankOf p)
    (h₂ : r.rankOf a = r.rankOf q) :
    ∃ w : EndRing r, w * scalar r a = scalar r p ∧ scalar r a * w = scalar r q := by
  have hW := admitted_inverseRelation r hp hap hqa h₁ h₂
  refine ⟨mk r _ hW, ?_, ?_⟩
  · rw [mul_def, scalar_apply, scalar_apply, graph, graph, comp_mk]
    refine (mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ z x h => ?_)).symm
    rw [mem_matrixGraph_sol, smulVec_of_unit] at h
    rw [mem_comp_sol]
    refine ⟨a • x, (mem_inverseRelation_sol a p q _ _).2 ⟨?_, ?_⟩,
      (mem_matrixGraph_sol _ _ _).2 (smulVec_of_unit a x).symm⟩
    · rw [h]
      exact one_sub_smul_smul hp x
    · rw [h, smul_smul, hap, smul_smul, neg_mul, hqa, neg_smul, add_neg_cancel]
  · rw [mul_def, scalar_apply, scalar_apply, graph, graph, comp_mk]
    refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ z x h => ?_)
    rw [mem_comp_sol] at h
    obtain ⟨y, h₁, h₂⟩ := h
    rw [mem_matrixGraph_sol, smulVec_of_unit] at h₁
    rw [mem_inverseRelation_sol] at h₂
    rw [mem_matrixGraph_sol, smulVec_of_unit, h₁]
    have h₃ := h₂.2
    rw [neg_smul, add_neg_eq_zero] at h₃
    exact h₃

end Inverse

end RelationHom

end B0177
