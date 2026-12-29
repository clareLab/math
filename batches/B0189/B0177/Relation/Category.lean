module

public import B0177.Relation.Basic
public import B0177.PositivePrimitive.Restriction
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R]

namespace PPFormula

def FinPresentation (R : Type u) (ν : Type) : Type u :=
  Σ k l : ℕ, Matrix (Fin k) ν R × Matrix (Fin k) (Fin l) R

variable {ν : Type} [Fintype ν]

def ofFin (c : FinPresentation R ν) : PPFormula R ν where
  rel := Fin c.1
  wit := Fin c.2.1
  A := c.2.2.1
  B := c.2.2.2

def toFin (φ : PPFormula R ν) : FinPresentation R ν :=
  ⟨Fintype.card φ.rel, Fintype.card φ.wit,
    φ.A.submatrix (Fintype.equivFin φ.rel).symm (Equiv.refl ν),
    φ.B.submatrix (Fintype.equivFin φ.rel).symm (Fintype.equivFin φ.wit).symm⟩

theorem mem_ofFin_sol {M : Type*} [AddCommGroup M] [Module R M] (k l : ℕ)
    (A : Matrix (Fin k) ν R) (B : Matrix (Fin k) (Fin l) R) (x : ν → M) :
    x ∈ (ofFin ⟨k, l, A, B⟩).sol M ↔ ∃ y : Fin l → M, smulVec A x + smulVec B y = 0 :=
  Iff.rfl

theorem sol_ofFin_toFin (φ : PPFormula R ν) (M : Type*) [AddCommGroup M] [Module R M] :
    (ofFin (toFin φ)).sol M = φ.sol M := by
  ext x
  have hA : smulVec (φ.A.submatrix (Fintype.equivFin φ.rel).symm (Equiv.refl ν)) x =
      smulVec φ.A x ∘ (Fintype.equivFin φ.rel).symm := by
    rw [smulVec_submatrix]
    rfl
  have hB : ∀ y : Fin (Fintype.card φ.wit) → M,
      smulVec (φ.B.submatrix (Fintype.equivFin φ.rel).symm (Fintype.equivFin φ.wit).symm) y =
        smulVec φ.B (y ∘ Fintype.equivFin φ.wit) ∘ (Fintype.equivFin φ.rel).symm := by
    intro y
    rw [smulVec_submatrix, Equiv.symm_symm]
  rw [toFin, mem_ofFin_sol]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ Fintype.equivFin φ.wit, ?_⟩
    rw [hA, hB] at hy
    ext i
    have h := congrFun hy (Fintype.equivFin φ.rel i)
    simpa using h
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ (Fintype.equivFin φ.wit).symm, ?_⟩
    rw [hA, hB]
    have e : (y ∘ (Fintype.equivFin φ.wit).symm) ∘ Fintype.equivFin φ.wit = y := by
      ext l
      simp
    rw [e]
    ext i
    have h := congrFun hy ((Fintype.equivFin φ.rel).symm i)
    simpa using h

theorem implies_toFin (φ : PPFormula R ν) : φ.Implies (ofFin (toFin φ)) :=
  fun M _ _ => (sol_ofFin_toFin φ M).ge

theorem toFin_implies (φ : PPFormula R ν) : (ofFin (toFin φ)).Implies φ :=
  fun M _ _ => (sol_ofFin_toFin φ M).le

variable (r : SylvesterRank R)
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem admitted_toFin {φ : PPFormula R (β ⊕ α)} (h : Admitted r φ) :
    Admitted r (ofFin (toFin φ)) :=
  admitted_of_implies r h (toFin_implies φ) (le_antisymm (dim_le_card r _)
    (h.1.symm.le.trans (dim_le_of_implies r (dom_implies (implies_toFin φ)))))

variable (α β) in
def AdmittedPresentation : Type u := {c : FinPresentation R (β ⊕ α) // Admitted r (ofFin c)}

variable [DecidableEq α] [DecidableEq β]

variable (α β) in
instance relationSetoid : Setoid (AdmittedPresentation r α β) where
  r c d := Equivalent r (ofFin c.1) (ofFin d.1)
  iseqv := ⟨fun c => equivalent_refl r c.2, fun h => equivalent_symm r h,
    fun {c d _} h₁ h₂ => equivalent_trans r c.2 d.2 h₁ h₂⟩

end PPFormula

open PPFormula

variable (r : SylvesterRank R)
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

variable (α β) in
def RelationHom : Type u := Quotient (relationSetoid r α β)

namespace RelationHom

def mk (φ : PPFormula R (β ⊕ α)) (h : Admitted r φ) : RelationHom r α β :=
  Quotient.mk _ ⟨toFin φ, admitted_toFin r h⟩

theorem sound {c d : AdmittedPresentation r α β} (h : Equivalent r (ofFin c.1) (ofFin d.1)) :
    (Quotient.mk _ c : RelationHom r α β) = Quotient.mk _ d :=
  Quotient.sound h

theorem mk_eq_mk_of_common {φ ψ : PPFormula R (β ⊕ α)} (hφ : Admitted r φ) (hψ : Admitted r ψ)
    (K : PPFormula R (β ⊕ α)) (hK : (dom K).dim r = Fintype.card α) (h₁ : K.Implies φ)
    (h₂ : K.Implies ψ) : mk r φ hφ = mk r ψ hψ :=
  sound r (equivalent_of_implies r hK (implies_trans h₁ (implies_toFin φ))
    (implies_trans h₂ (implies_toFin ψ)))

theorem mk_eq_mk {φ ψ : PPFormula R (β ⊕ α)} (hφ : Admitted r φ) (hψ : Admitted r ψ)
    (h : φ.Implies ψ) : mk r φ hφ = mk r ψ hψ :=
  mk_eq_mk_of_common r hφ hψ φ hφ.1 (implies_refl φ) h

theorem mk_eq_mk_of_equivalent {φ ψ : PPFormula R (β ⊕ α)} (hφ : Admitted r φ)
    (hψ : Admitted r ψ) (h : Equivalent r φ ψ) : mk r φ hφ = mk r ψ hψ :=
  mk_eq_mk_of_common r hφ hψ (φ.inf ψ) h (inf_implies_left φ ψ) (inf_implies_right φ ψ)

theorem quotient_mk_eq (c : AdmittedPresentation r α β) :
    (Quotient.mk _ c : RelationHom r α β) = mk r (ofFin c.1) c.2 :=
  sound r (equivalent_of_implies' r c.2 (implies_toFin _))

theorem exists_mk (x : RelationHom r α β) : ∃ φ hφ, mk r φ hφ = x :=
  Quotient.inductionOn x fun c => ⟨_, c.2, (quotient_mk_eq r c).symm⟩

def graph (P : Matrix β α R) : RelationHom r α β := mk r (matrixGraph P) (admitted_matrixGraph r P)

instance : Zero (RelationHom r α β) := ⟨graph r 0⟩

def identity : RelationHom r α α := graph r 1

instance : Add (RelationHom r α β) where
  add := Quotient.lift₂
    (fun c d => mk r (PPFormula.add (ofFin c.1) (ofFin d.1)) (admitted_add r c.2 d.2))
    (fun c₁ d₁ c₂ d₂ h₁ h₂ => mk_eq_mk_of_common r _ _
      (PPFormula.add ((ofFin c₁.1).inf (ofFin c₂.1)) ((ofFin d₁.1).inf (ofFin d₂.1)))
      (admitted_add r (admitted_inf r c₁.2 h₁) (admitted_inf r d₁.2 h₂)).1
      (add_implies (inf_implies_left _ _) (inf_implies_left _ _))
      (add_implies (inf_implies_right _ _) (inf_implies_right _ _)))

instance : Neg (RelationHom r α β) where
  neg := Quotient.lift (fun c => mk r (PPFormula.neg (ofFin c.1)) (admitted_neg r c.2))
    (fun c₁ c₂ h => mk_eq_mk_of_common r _ _ (PPFormula.neg ((ofFin c₁.1).inf (ofFin c₂.1)))
      (admitted_neg r (admitted_inf r c₁.2 h)).1 (neg_implies (inf_implies_left _ _))
      (neg_implies (inf_implies_right _ _)))

def comp : RelationHom r β γ → RelationHom r α β → RelationHom r α γ :=
  Quotient.lift₂
    (fun c d => mk r (PPFormula.comp (ofFin c.1) (ofFin d.1)) (admitted_comp r c.2 d.2))
    (fun c₁ d₁ c₂ d₂ h₁ h₂ => mk_eq_mk_of_common r _ _
      (PPFormula.comp ((ofFin c₁.1).inf (ofFin c₂.1)) ((ofFin d₁.1).inf (ofFin d₂.1)))
      (admitted_comp r (admitted_inf r c₁.2 h₁) (admitted_inf r d₁.2 h₂)).1
      (comp_implies (inf_implies_left _ _) (inf_implies_left _ _))
      (comp_implies (inf_implies_right _ _) (inf_implies_right _ _)))

theorem add_mk {φ ψ : PPFormula R (β ⊕ α)} (hφ : Admitted r φ) (hψ : Admitted r ψ) :
    mk r φ hφ + mk r ψ hψ = mk r (PPFormula.add φ ψ) (admitted_add r hφ hψ) := by
  show mk r (PPFormula.add (ofFin (toFin φ)) (ofFin (toFin ψ)))
    (admitted_add r (admitted_toFin r hφ) (admitted_toFin r hψ)) = _
  exact mk_eq_mk r _ _ (add_implies (toFin_implies φ) (toFin_implies ψ))

theorem neg_mk {φ : PPFormula R (β ⊕ α)} (hφ : Admitted r φ) :
    -mk r φ hφ = mk r (PPFormula.neg φ) (admitted_neg r hφ) := by
  show mk r (PPFormula.neg (ofFin (toFin φ))) (admitted_neg r (admitted_toFin r hφ)) = _
  exact mk_eq_mk r _ _ (neg_implies (toFin_implies φ))

theorem comp_mk {φ : PPFormula R (γ ⊕ β)} {ψ : PPFormula R (β ⊕ α)} (hφ : Admitted r φ)
    (hψ : Admitted r ψ) :
    comp r (mk r φ hφ) (mk r ψ hψ) = mk r (PPFormula.comp φ ψ) (admitted_comp r hφ hψ) := by
  show mk r (PPFormula.comp (ofFin (toFin φ)) (ofFin (toFin ψ)))
    (admitted_comp r (admitted_toFin r hφ) (admitted_toFin r hψ)) = _
  exact mk_eq_mk r _ _ (comp_implies (toFin_implies φ) (toFin_implies ψ))

theorem zero_def : (0 : RelationHom r α β) = mk r (matrixGraph 0) (admitted_matrixGraph r 0) :=
  rfl

theorem identity_def :
    identity r = mk r (matrixGraph (1 : Matrix α α R)) (admitted_matrixGraph r 1) := rfl

section Laws

theorem add_assoc' (x y z : RelationHom r α β) : x + y + z = x + (y + z) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r y
  obtain ⟨χ, hχ, rfl⟩ := exists_mk r z
  rw [add_mk, add_mk, add_mk, add_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ y x h => ?_)
  rw [mem_add_sol] at h ⊢
  obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := h
  rw [mem_add_sol] at h₁
  obtain ⟨a, b, ha, hb, rfl⟩ := h₁
  exact ⟨a, b + y₂, ha, (mem_add_sol _ _ _ _).2 ⟨b, y₂, hb, h₂, rfl⟩, (add_assoc _ _ _).symm⟩

theorem add_comm' (x y : RelationHom r α β) : x + y = y + x := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r y
  rw [add_mk, add_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ y x h => ?_)
  rw [mem_add_sol] at h ⊢
  obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := h
  exact ⟨y₂, y₁, h₂, h₁, add_comm _ _⟩

theorem zero_add' (x : RelationHom r α β) : 0 + x = x := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  rw [zero_def, add_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ y x h => ?_)
  rw [mem_add_sol] at h
  obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := h
  rw [mem_matrixGraph_sol, zero_smulVec] at h₁
  rw [h₁, zero_add]
  exact h₂

theorem neg_add_cancel' (x : RelationHom r α β) : -x + x = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  rw [neg_mk, add_mk, zero_def]
  refine mk_eq_mk_of_common r _ _ (restrictDom (matrixGraph 0) (dom φ)) ?_ ?_ ?_
  · rw [← hφ.1]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    simp only [mem_dom_sol, mem_restrictDom_sol, mem_matrixGraph_sol, zero_smulVec]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, rfl, h⟩⟩
  · refine implies_of_sumElim fun M _ _ y x h => ?_
    rw [mem_restrictDom_sol, mem_matrixGraph_sol, zero_smulVec, mem_dom_sol] at h
    obtain ⟨rfl, z, hz⟩ := h
    refine (mem_add_sol _ _ _ _).2 ⟨-z, z, ?_, hz, neg_add_cancel z⟩
    rwa [mem_neg_sol, neg_neg]
  · exact implies_of_sumElim fun M _ _ y x h => ((mem_restrictDom_sol _ _ _ _).1 h).1

instance : AddCommGroup (RelationHom r α β) where
  __ := AddGroup.ofLeftAxioms (add_assoc' r) (zero_add' r) (neg_add_cancel' r)
  add_comm := add_comm' r

theorem comp_assoc (x : RelationHom r γ δ) (y : RelationHom r β γ) (z : RelationHom r α β) :
    comp r (comp r x y) z = comp r x (comp r y z) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r y
  obtain ⟨χ, hχ, rfl⟩ := exists_mk r z
  rw [comp_mk, comp_mk, comp_mk, comp_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ w x h => ?_)
  rw [mem_comp_sol] at h ⊢
  obtain ⟨y, h₁, h₂⟩ := h
  rw [mem_comp_sol] at h₁
  obtain ⟨z, h₃, h₄⟩ := h₁
  exact ⟨z, h₃, (mem_comp_sol _ _ _ _).2 ⟨y, h₄, h₂⟩⟩

theorem id_comp (x : RelationHom r α β) : comp r (identity r) x = x := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  rw [identity_def, comp_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ w x h => ?_)
  rw [mem_comp_sol] at h
  obtain ⟨y, h₁, h₂⟩ := h
  rw [mem_matrixGraph_sol, one_smulVec] at h₁
  rwa [h₁]

theorem comp_id (x : RelationHom r α β) : comp r x (identity r) = x := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  rw [identity_def, comp_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ w x h => ?_)
  rw [mem_comp_sol] at h
  obtain ⟨y, h₁, h₂⟩ := h
  rw [mem_matrixGraph_sol, one_smulVec] at h₂
  rwa [← h₂]

theorem comp_add (x : RelationHom r β γ) (y z : RelationHom r α β) :
    comp r x (y + z) = comp r x y + comp r x z := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r y
  obtain ⟨χ, hχ, rfl⟩ := exists_mk r z
  rw [add_mk, comp_mk, comp_mk, comp_mk, add_mk]
  refine (mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ w x h => ?_)).symm
  rw [mem_add_sol] at h
  obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ := h
  rw [mem_comp_sol] at h₁ h₂ ⊢
  obtain ⟨y₁, h₃, h₄⟩ := h₁
  obtain ⟨y₂, h₅, h₆⟩ := h₂
  exact ⟨y₁ + y₂, sumElim_mem_add φ h₃ h₅, (mem_add_sol _ _ _ _).2 ⟨y₁, y₂, h₄, h₆, rfl⟩⟩

theorem add_comp (x y : RelationHom r β γ) (z : RelationHom r α β) :
    comp r (x + y) z = comp r x z + comp r y z := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r y
  obtain ⟨χ, hχ, rfl⟩ := exists_mk r z
  rw [add_mk, comp_mk, comp_mk, comp_mk, add_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ w x h => ?_)
  rw [mem_comp_sol] at h
  obtain ⟨y, h₁, h₂⟩ := h
  rw [mem_add_sol] at h₁ ⊢
  obtain ⟨w₁, w₂, h₃, h₄, rfl⟩ := h₁
  exact ⟨w₁, w₂, (mem_comp_sol _ _ _ _).2 ⟨y, h₃, h₂⟩, (mem_comp_sol _ _ _ _).2 ⟨y, h₄, h₂⟩,
    rfl⟩

theorem graph_add (P Q : Matrix β α R) : graph r (P + Q) = graph r P + graph r Q := by
  rw [graph, graph, graph, add_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ y x h => ?_)
  rw [mem_matrixGraph_sol, add_smulVec] at h
  exact (mem_add_sol _ _ _ _).2 ⟨_, _, (mem_matrixGraph_sol P _ x).2 rfl,
    (mem_matrixGraph_sol Q _ x).2 rfl, h.symm⟩

theorem graph_mul (P : Matrix γ β R) (Q : Matrix β α R) :
    graph r (P * Q) = comp r (graph r P) (graph r Q) := by
  rw [graph, graph, graph, comp_mk]
  refine mk_eq_mk r _ _ (implies_of_sumElim fun M _ _ y x h => ?_)
  rw [mem_matrixGraph_sol, mul_smulVec] at h
  exact (mem_comp_sol _ _ _ _).2 ⟨_, (mem_matrixGraph_sol P _ _).2 h,
    (mem_matrixGraph_sol Q _ x).2 rfl⟩

theorem graph_zero : graph r (0 : Matrix β α R) = 0 := rfl

theorem graph_one : graph r (1 : Matrix α α R) = identity r := rfl

end Laws

def compAddHom (x : RelationHom r β γ) : RelationHom r α β →+ RelationHom r α γ :=
  AddMonoidHom.mk' (comp r x) (comp_add r x)

def compAddHom' (z : RelationHom r α β) : RelationHom r β γ →+ RelationHom r α γ :=
  AddMonoidHom.mk' (fun x => comp r x z) (fun x y => add_comp r x y z)

def graphAddHom : Matrix β α R →+ RelationHom r α β :=
  AddMonoidHom.mk' (graph r) (graph_add r)

theorem comp_zero (x : RelationHom r β γ) : comp r x (0 : RelationHom r α β) = 0 :=
  map_zero (compAddHom r x)

theorem zero_comp (z : RelationHom r α β) : comp r (0 : RelationHom r β γ) z = 0 :=
  map_zero (compAddHom' r z)

theorem comp_sum {ι : Type*} (s : Finset ι) (x : RelationHom r β γ)
    (f : ι → RelationHom r α β) : comp r x (∑ i ∈ s, f i) = ∑ i ∈ s, comp r x (f i) :=
  map_sum (compAddHom r x) f s

theorem sum_comp {ι : Type*} (s : Finset ι) (f : ι → RelationHom r β γ)
    (z : RelationHom r α β) : comp r (∑ i ∈ s, f i) z = ∑ i ∈ s, comp r (f i) z :=
  map_sum (compAddHom' r z) f s

theorem graph_sum {ι : Type*} (s : Finset ι) (P : ι → Matrix β α R) :
    graph r (∑ i ∈ s, P i) = ∑ i ∈ s, graph r (P i) :=
  map_sum (graphAddHom r) P s

def rank : RelationHom r α β → ℝ :=
  Quotient.lift (fun c => (out (ofFin c.1)).dim r)
    (fun c d h => dim_out_eq_of_equivalent r c.2 d.2 h)

theorem rank_mk {φ : PPFormula R (β ⊕ α)} (hφ : Admitted r φ) :
    rank r (mk r φ hφ) = (out φ).dim r :=
  dim_out_eq_of_implies r hφ (admitted_toFin r hφ) (toFin_implies φ)

theorem rank_nonneg (x : RelationHom r α β) : 0 ≤ rank r x := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  rw [rank_mk]
  exact dim_nonneg r _

theorem rank_graph (P : Matrix β α R) : rank r (graph r P) = r.rankOn P := by
  rw [graph, rank_mk, dim_out_matrixGraph]

theorem rank_comp_le_left (x : RelationHom r β γ) (y : RelationHom r α β) :
    rank r (comp r x y) ≤ rank r x := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r y
  rw [comp_mk, rank_mk, rank_mk]
  exact dim_out_comp_le_left r φ ψ

theorem rank_comp_le_right (x : RelationHom r β γ) (y : RelationHom r α β) :
    rank r (comp r x y) ≤ rank r y := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r y
  rw [comp_mk, rank_mk, rank_mk]
  exact dim_out_comp_le_right r hφ ψ

theorem rank_add_le (x y : RelationHom r α β) : rank r (x + y) ≤ rank r x + rank r y := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk r y
  rw [add_mk, rank_mk, rank_mk, rank_mk]
  exact dim_out_add_le r φ ψ

theorem rank_neg (x : RelationHom r α β) : rank r (-x) = rank r x := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  rw [neg_mk, rank_mk, rank_mk, dim_out_neg]

theorem rank_zero : rank r (0 : RelationHom r α β) = 0 := by
  rw [← graph_zero, rank_graph, r.rankOn_zero]

theorem eq_zero_of_rank_eq_zero {x : RelationHom r α β} (h : rank r x = 0) : x = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk r x
  rw [rank_mk] at h
  rw [zero_def]
  exact mk_eq_mk_of_equivalent r _ _ (equivalent_zero_of_dim_out r hφ h)

end RelationHom

end B0177
