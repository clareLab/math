module

public import B0194.Rank.RelationQuotient

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R : Type u} [Ring R] {κ μ ν : Type}
  [Fintype κ] [Fintype μ] [Fintype ν]
  (ρ : SylvesterRank R)

def linearRelation (A : Matrix μ κ R) : Relation R κ μ := fun _ x y => act A x = y

theorem admissible_linearRelation (A : Matrix μ κ R) : Admissible ρ (linearRelation A) := by
  classical
  constructor
  · have he : graph (linearRelation A) =
        system (fromCols A (-(1 : Matrix μ μ R))) (0 : Matrix μ μ R) := by
      funext M x
      have h (y : Tuple M μ) : act (-(1 : Matrix μ μ R)) y = -y := by
        ext i
        simp [act, Matrix.one_apply, ite_smul]
      simp [graph, linearRelation, system, cols_act, h, ← sub_eq_add_neg, sub_eq_zero]
    rw [he]
    exact definable_system _ _
  · have he : domain (linearRelation A) = ⊤ := by
      funext M x
      exact propext (iff_true_intro ⟨_, rfl⟩)
    rw [he, length_top]
  · have he : vertical (linearRelation A) =
        (fun (M : TestModule R) (y : Tuple M μ) => y = 0) := by
      funext M y
      simp [vertical, linearRelation, eq_comm]
    rw [he, length_bot]

def ofMatrix (A : Matrix μ κ R) : Hom ρ κ μ := mk (admissible_linearRelation ρ A)

theorem rank_ofMatrix (A : Matrix μ κ R) : (ofMatrix ρ A).rank = ρ.rankOf A := by
  have ht := admissible_linearRelation ρ A
  have he := (split_image ρ ht.pp).2.2
  rw [ht.length_graph] at he
  change _ = _ + length ρ (fun (M : TestModule R) x => act A (M := M) x = 0) at he
  rw [length_kernel] at he
  change length ρ (image (linearRelation A)) = _
  linarith

theorem ofMatrix_mul (A : Matrix ν μ R) (B : Matrix μ κ R) :
    ofMatrix ρ (A * B) = (ofMatrix ρ A).compose (ofMatrix ρ B) := by
  refine mk_eq_of_le (admissible_linearRelation ρ _)
    ((admissible_linearRelation ρ A).comp (admissible_linearRelation ρ B)) ?_
  intro M x y h
  exact ⟨_, rfl, (mul_act A B x).symm.trans h⟩

theorem ofMatrix_add (A B : Matrix μ κ R) :
    ofMatrix ρ (A + B) = ofMatrix ρ A + ofMatrix ρ B := by
  refine mk_eq_of_le (admissible_linearRelation ρ _)
    ((admissible_linearRelation ρ A).add (admissible_linearRelation ρ B)) ?_
  intro M x y h
  change act (A + B) x = y at h
  subst y
  refine ⟨_, rfl, ?_⟩
  change act B x = act (A + B) x - act A x
  ext i
  simp [act, add_smul, Finset.sum_add_distrib]

namespace Hom

variable {ρ}

instance : Zero (Hom ρ κ μ) := ⟨ofMatrix ρ 0⟩

open scoped Classical in
def identity (ρ : SylvesterRank R) (κ : Type) [Fintype κ] : Hom ρ κ κ :=
  ofMatrix ρ 1

theorem ofMatrix_one [DecidableEq κ] : ofMatrix ρ (1 : Matrix κ κ R) = identity ρ κ := by
  unfold identity
  congr 1
  ext i j
  simp [Matrix.one_apply]

theorem ofMatrix_zero : ofMatrix ρ (0 : Matrix μ κ R) = 0 := rfl

theorem rank_zero : rank (0 : Hom ρ κ μ) = 0 := by
  rw [← ofMatrix_zero, rank_ofMatrix]
  simp [SylvesterRank.rankOf, ρ.rank_zero]

theorem eq_zero_of_rank (f : Hom ρ κ μ) (hr : f.rank = 0) : f = 0 := by
  induction f using induction with
  | @h T ht =>
    let S : Relation R κ μ := fun M x y => T M x y ∧ linearRelation (0 : Matrix μ κ R) M x y
    have hs : Definable (graph S) := ht.pp.inf (admissible_linearRelation ρ 0).pp
    have he : domain S = kernel T := by
      funext M x
      simp [domain, S, linearRelation, kernel]
    have hk := (split_image ρ ht.pp).2.2
    rw [ht.length_graph, ← rank_mk ht, hr, zero_add] at hk
    have hv := length_zero_of_le ρ (split_domain ρ hs).2.1 (split_domain ρ ht.pp).2.1
      ht.vert (fun _ _ h => h.1)
    exact (mk_eq ht (admissible_linearRelation ρ 0)).mpr
      ⟨S, ⟨hs, by rw [he, hk], hv⟩, fun _ _ _ a => a.1, fun _ _ _ a => a.2⟩

end Hom

end B0194.PP
