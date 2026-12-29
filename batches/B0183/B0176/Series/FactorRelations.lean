module

public import B0176.Series.CommonFactor
public import B0176.Valuation.ResidueImage

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u w

variable {K : Type u} [Field K] {X : Type w} {a b r l : ℕ} {A : Mat (Series K X) a b}

def FactorRelation (A : Mat (Series K X) a b) (r : ℕ) (Y : Mat (Series K X) a l)
    (d : Fin l → K) : Prop :=
  ∃ P : Mat (Series K X) a r, LeftFactor A P ∧ ∃ f, coeffVec f [] = 0 ∧
    Y *ᵥ (fun j => C (d j)) = P *ᵥ f

theorem FactorRelation.add (hr : innerRank A = r) {Y : Mat (Series K X) a l}
    {d d' : Fin l → K} (h : FactorRelation A r Y d) (h' : FactorRelation A r Y d') :
    FactorRelation A r Y (d + d') := by
  obtain ⟨P, hp, f, hf, he⟩ := h
  obtain ⟨Q, hq, g, hg, he'⟩ := h'
  obtain ⟨U, hU, hU'⟩ := exists_common_leftFactor hr hp hq
  have hau := hp.trans hU
  obtain ⟨M, rfl⟩ := hU
  obtain ⟨N, rfl⟩ := hU'
  refine ⟨U, hau, M *ᵥ f + N *ᵥ g, ?_, ?_⟩
  · change coeffVec (M *ᵥ f) [] + coeffVec (N *ᵥ g) [] = 0
    rw [coeffVec_mulVec_nil, coeffVec_mulVec_nil, hf, hg, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero]
  · have e : (fun j => C ((d + d') j)) =
        (fun j => (C (d j) : Series K X)) + fun j => C (d' j) :=
      funext fun _ => C_add _ _
    rw [e, Matrix.mulVec_add, he, he', Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]

theorem FactorRelation.smul {Y : Mat (Series K X) a l} {d : Fin l → K}
    (h : FactorRelation A r Y d) (c : K) : FactorRelation A r Y (c • d) := by
  obtain ⟨P, hp, f, hf, he⟩ := h
  refine ⟨P, hp, fun j => f j * C c, ?_, ?_⟩
  · funext i
    change (f i * C c).coeff [] = 0
    rw [coeff_mul_C, show (f i).coeff [] = 0 from congrFun hf i, zero_mul]
  · have e : (fun j => (C ((c • d) j) : Series K X)) = fun j => C (d j) * C c := by
      funext j
      ext w
      rw [coeff_mul_C, coeff_C, coeff_C, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [mul_comm]
    rw [e, mulVec_mul_C, mulVec_mul_C, he]

def factorRelations (hr : innerRank A = r) (Y : Mat (Series K X) a l) :
    Submodule K (Fin l → K) where
  carrier := {d | FactorRelation A r Y d}
  zero_mem' := by
    obtain ⟨P, hp⟩ := exists_leftFactor hr
    refine ⟨P, hp, 0, rfl, ?_⟩
    have e : (fun j => C ((0 : Fin l → K) j)) = (0 : Fin l → Series K X) := funext fun _ => C_zero
    rw [e, Matrix.mulVec_zero, Matrix.mulVec_zero]
  add_mem' := FactorRelation.add hr
  smul_mem' c _ h := FactorRelation.smul h c

theorem exists_factorRelation (hr : innerRank A = r) (Y : Mat (Series K X) a l)
    (hy : ∀ i, InFactor A r (fun j => Y j i)) (hl : r < l) :
    ∃ d ≠ (0 : Fin l → K), FactorRelation A r Y d := by
  obtain ⟨P, hp, hP⟩ := exists_leftFactor_family hr _ hy
  have hex : ∀ i, ∃ f, (fun j => Y j i) = P *ᵥ f := hP
  choose f hf using hex
  let V : Mat (Series K X) r l := Matrix.of fun j i => f i j
  have he : Y = P * V := Matrix.ext fun i j => congrFun (hf j) i
  let y := fun j => coeffVec (f j) []
  have hli : ¬ LinearIndependent K y := by
    intro h
    have h' := h.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_fin] at h'
    exact hl.not_ge h'
  rw [Fintype.linearIndependent_iff] at hli
  push Not at hli
  obtain ⟨d, hd, j, hj⟩ := hli
  refine ⟨d, fun h => hj (congrFun h j), P, hp, V *ᵥ fun j => C (d j), ?_, ?_⟩
  · rw [coeffVec_mulVec_C, mulVec_eq_sum_smul]
    exact hd
  · rw [he, Matrix.mulVec_mulVec]

theorem FactorRelation.constant_zero {Y : Mat (Series K X) a l} {d : Fin l → K}
    (h : FactorRelation A r Y d) : coeffVec (Y *ᵥ fun j => C (d j)) [] = 0 := by
  obtain ⟨P, -, f, hf, he⟩ := h
  rw [he, coeffVec_mulVec_nil, hf, Matrix.mulVec_zero]

theorem FactorRelation.rightQuotient_mem {Y : Mat (Series K X) a l} {d : Fin l → K}
    (h : FactorRelation A r Y d) (x : X) :
    InFactor A r (fun i => rightQuotient x ((Y *ᵥ fun j => C (d j)) i)) := by
  obtain ⟨P, hp, f, hf, he⟩ := h
  rw [he, rightQuotient_mulVec_of_nil _ hf]
  exact ⟨P, hp, _, rfl⟩

end B0176.Series
