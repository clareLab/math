module

public import B0096.Cubical.Quotient
public import B0096.Homology.Carriers
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0096

namespace PrecubicalSet

noncomputable section

open Finsupp

variable (k : Type*) [Field k] (X : PrecubicalSet)

def faceSign (b : Bool) : k :=
  if b then 1 else -1

def cubicalBoundary (n : ℕ) : (X.cube (n + 1) →₀ k) →ₗ[k] (X.cube n →₀ k) :=
  linearCombination k fun x =>
    ∑ ib : Fin (n + 1) × Bool, ((-1 : k) ^ (ib.1 : ℕ) * faceSign k ib.2) •
      single (X.face ib.1 ib.2 x) 1

variable {k X}

theorem cubicalBoundary_single (n : ℕ) (x : X.cube (n + 1)) (c : k) :
    cubicalBoundary k X n (single x c) =
      c • ∑ ib : Fin (n + 1) × Bool, ((-1 : k) ^ (ib.1 : ℕ) * faceSign k ib.2) •
        single (X.face ib.1 ib.2 x) 1 :=
  linearCombination_single _ _ _

theorem cubicalBoundary_single_eq (n : ℕ) (x : X.cube (n + 1)) :
    cubicalBoundary k X n (single x 1) =
      ∑ i : Fin (n + 1), (-1 : k) ^ (i : ℕ) •
        (single (X.face i true x) 1 - single (X.face i false x) 1) := by
  rw [cubicalBoundary_single, one_smul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, faceSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg,
    neg_smul, smul_add, smul_neg, sub_eq_add_neg]

theorem sum_sum_cubeFace (n : ℕ) (x : X.cube (n + 2)) :
    (∑ jb : Fin (n + 2) × Bool, ∑ ia : Fin (n + 1) × Bool,
      ((-1 : k) ^ (jb.1 : ℕ) * faceSign k jb.2 * ((-1 : k) ^ (ia.1 : ℕ) * faceSign k ia.2)) •
        single (X.face ia.1 ia.2 (X.face jb.1 jb.2 x)) (1 : k)) = 0 := by
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let T : (Fin (n + 1) × Bool) × (Fin (n + 2) × Bool) → (X.cube n →₀ k) := fun p =>
    ((-1 : k) ^ (p.2.1 : ℕ) * faceSign k p.2.2 * ((-1 : k) ^ (p.1.1 : ℕ) * faceSign k p.1.2)) •
      single (X.face p.1.1 p.1.2 (X.face p.2.1 p.2.2 x)) 1
  change ∑ p, T p = 0
  let s : Finset ((Fin (n + 1) × Bool) × (Fin (n + 2) × Bool)) :=
    Finset.univ.filter fun p => (p.2.1 : ℕ) ≤ (p.1.1 : ℕ)
  rw [← Finset.sum_add_sum_compl s, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun p hp => ((Fin.castLT p.2.1 (lt_of_le_of_lt
    (Finset.mem_filter.mp hp).2 p.1.1.2), p.2.2), (p.1.1.succ, p.1.2))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castLT, Fin.val_succ, not_le] at hp ⊢
    omega
  · rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩ hp ⟨⟨i', a'⟩, ⟨j', b'⟩⟩ hp' h
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLT, Fin.val_succ] at h
    obtain ⟨⟨h1, rfl⟩, h3, rfl⟩ := h
    simp only [Prod.mk.injEq, Fin.ext_iff, and_true]
    constructor <;> omega
  · rintro ⟨⟨i', b⟩, ⟨j', a⟩⟩ hp'
    simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hp'
    have hj0 : (j' : ℕ) ≠ 0 := by omega
    have hne : j' ≠ 0 := fun h => hj0 (by rw [h]; rfl)
    refine ⟨((j'.pred hne, a), (Fin.castSucc i', b)), ?_, ?_⟩
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]
      omega
    · exact Prod.ext (Prod.ext (Fin.castLT_castSucc _ _) rfl)
        (Prod.ext (Fin.succ_pred j' hne) rfl)
  · rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩ hp
    have hji : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hp).2
    have hlt : (j : ℕ) < n + 1 := lt_of_le_of_lt hji i.2
    have hle : Fin.castLT j hlt ≤ i := by rw [Fin.le_def]; exact hji
    have hface : X.face (Fin.castLT j hlt) b (X.face i.succ a x) = X.face i a (X.face j b x) := by
      rw [X.face_face _ _ b a x hle, Fin.castSucc_castLT]
    simp only [T, hface, Fin.val_castLT, Fin.val_succ, pow_succ, ← neg_smul]
    congr 1
    ring

theorem cubicalBoundary_comp (n : ℕ) :
    (cubicalBoundary k X n).comp (cubicalBoundary k X (n + 1)) = 0 := by
  refine Finsupp.lhom_ext fun x c => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, cubicalBoundary_single, map_smul, map_sum]
  have e : ∀ jb : Fin (n + 2) × Bool, cubicalBoundary k X n
      (((-1 : k) ^ (jb.1 : ℕ) * faceSign k jb.2) • single (X.face jb.1 jb.2 x) (1 : k)) =
      ∑ ia : Fin (n + 1) × Bool, ((-1 : k) ^ (jb.1 : ℕ) * faceSign k jb.2 *
        ((-1 : k) ^ (ia.1 : ℕ) * faceSign k ia.2)) •
          single (X.face ia.1 ia.2 (X.face jb.1 jb.2 x)) 1 := by
    intro jb
    rw [map_smul, cubicalBoundary_single, one_smul, Finset.smul_sum]
    simp only [smul_smul]
  simp only [e, sum_sum_cubeFace, smul_zero]

theorem isComplex_cubicalBoundary :
    IsComplex (C := fun n => X.cube n →₀ k) (cubicalBoundary k X) :=
  cubicalBoundary_comp

theorem augmentation_cubicalBoundary_zero (v : X.cube (0 + 1) →₀ k) :
    augmentation (X.cube 0) (cubicalBoundary k X 0 v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw, add_zero]
  | single x c =>
    rw [cubicalBoundary_single, map_smul, map_sum]
    simp [augmentation_single, faceSign, Fintype.sum_prod_type]

theorem isEquivariant_cubicalBoundary {G : Type*} [Group G] [∀ n, MulAction G (X.cube n)]
    (hG : ∀ {n : ℕ} (i : Fin (n + 1)) (b : Bool) (g : G) (x : X.cube (n + 1)),
      X.face i b (g • x) = g • X.face i b x) (n : ℕ) :
    IsEquivariant (H := G) (cubicalBoundary k X n) :=
  isEquivariant_of_single fun g x => by
    rw [cubicalBoundary_single, cubicalBoundary_single, one_smul, one_smul, map_sum]
    refine Finset.sum_congr rfl fun ib _ => ?_
    rw [map_smul, actionMap_single, hG]

end

end PrecubicalSet

end B0096
