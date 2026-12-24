module

public import B0096.Cubical.Basic
public import B0096.Homology.Ordered
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace B0096

namespace PrecubicalSet

theorem succAbove_comp_succAbove_of_le {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    (j.succ).succAbove ∘ i.succAbove = (i.castSucc).succAbove ∘ j.succAbove := by
  funext x
  apply Fin.ext
  rw [Fin.le_def] at h
  simp only [Function.comp_apply, val_succAbove, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

variable {P : Type} [Group P] {D : Type} (gen : D → P)
  (IsCube : ∀ n : ℕ, P → (Fin n → D) → Prop)
  (hface : ∀ (n : ℕ) (p : P) (κ : Fin (n + 1) → D) (j : Fin (n + 1)) (b : Bool),
    IsCube (n + 1) p κ → IsCube n (p * cond b (gen (κ j)) 1) (κ ∘ j.succAbove))
  (hcomm : ∀ (n : ℕ) (p : P) (κ : Fin n → D), IsCube n p κ →
    ∀ j j', Commute (gen (κ j)) (gen (κ j')))

def cubicalCayleyComplex : PrecubicalSet where
  cube n := {x : P × (Fin n → D) // IsCube n x.1 x.2}
  face j b x := ⟨(x.1.1 * cond b (gen (x.1.2 j)) 1, x.1.2 ∘ j.succAbove), hface _ _ _ j b x.2⟩
  face_face i j a b x h := by
    apply Subtype.ext
    apply Prod.ext
    · change x.1.1 * cond b (gen (x.1.2 j.succ)) 1 * cond a (gen (x.1.2 (j.succ.succAbove i))) 1 =
        x.1.1 * cond a (gen (x.1.2 i.castSucc)) 1 *
          cond b (gen (x.1.2 (i.castSucc.succAbove j))) 1
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.le_def] at *; simp; omega),
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h), mul_assoc,
        mul_assoc]
      congr 1
      have hc := hcomm _ _ _ x.2 j.succ i.castSucc
      cases a <;> cases b <;> simp [hc.eq]
    · exact congrArg (x.1.2 ∘ ·) (succAbove_comp_succAbove_of_le h)

variable {gen IsCube hface hcomm}

theorem cubicalCayleyComplex_face {n : ℕ} (j : Fin (n + 1)) (b : Bool)
    (x : (cubicalCayleyComplex gen IsCube hface hcomm).cube (n + 1)) :
    ((cubicalCayleyComplex gen IsCube hface hcomm).face j b x).1 =
      (x.1.1 * cond b (gen (x.1.2 j)) 1, x.1.2 ∘ j.succAbove) :=
  rfl

theorem vertexAt_cubicalCayleyComplex : ∀ {n : ℕ}
    (x : (cubicalCayleyComplex gen IsCube hface hcomm).cube n) (ε : Fin n → Bool),
    ((cubicalCayleyComplex gen IsCube hface hcomm).vertexAt x ε).1.1 =
      x.1.1 * (List.ofFn fun j => cond (ε j) (gen (x.1.2 j)) 1).prod
  | 0, x, ε => by simp [vertexAt_zero]
  | n + 1, x, ε => by
    rw [vertexAt_succ, vertexAt_cubicalCayleyComplex, List.ofFn_succ, List.prod_cons,
      cubicalCayleyComplex_face, mul_assoc]
    simp [Fin.succAbove_zero]

theorem edgeAt_cubicalCayleyComplex_label : ∀ {n : ℕ}
    (x : (cubicalCayleyComplex gen IsCube hface hcomm).cube (n + 1)) (ε : Fin (n + 1) → Bool)
    (i : Fin (n + 1)), ((cubicalCayleyComplex gen IsCube hface hcomm).edgeAt x ε i).1.2 0 =
      x.1.2 i
  | 0, x, ε, i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  | n + 1, x, ε, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [edgeAt_succ_last, edgeAt_cubicalCayleyComplex_label, cubicalCayleyComplex_face]
      simp [Fin.succAbove_zero]
    | cast i =>
      rw [edgeAt_succ_castSucc, edgeAt_cubicalCayleyComplex_label, cubicalCayleyComplex_face]
      simp [Fin.succAbove_last]

theorem edgeAt_cubicalCayleyComplex {n : ℕ}
    (x : (cubicalCayleyComplex gen IsCube hface hcomm).cube (n + 1)) (ε : Fin (n + 1) → Bool)
    (i : Fin (n + 1)) :
    ((cubicalCayleyComplex gen IsCube hface hcomm).edgeAt x ε i).1.1 =
      ((cubicalCayleyComplex gen IsCube hface hcomm).vertexAt x ε).1.1 *
        (cond (ε i) (gen (x.1.2 i)) 1)⁻¹ := by
  have h := congrArg (fun y => y.1.1)
    ((cubicalCayleyComplex gen IsCube hface hcomm).germVertex_germ x ε i)
  change ((cubicalCayleyComplex gen IsCube hface hcomm).edgeAt x ε i).1.1 *
    cond (ε i) (gen (((cubicalCayleyComplex gen IsCube hface hcomm).edgeAt x ε i).1.2 0)) 1 =
      _ at h
  rw [edgeAt_cubicalCayleyComplex_label] at h
  rw [← h, mul_inv_cancel_right]

end PrecubicalSet

end B0096
