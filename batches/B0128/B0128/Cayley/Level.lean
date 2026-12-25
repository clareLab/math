module

public import B0128.Cayley.Words
public import B0082.Group.Unipotent
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace B0128

open B0082

open scoped Polynomial
open Matrix

variable {F : Type*} [Field F] [DecidableEq F]

def unitPair : NonzeroPair F := ⟨(1, 1), one_ne_zero, one_ne_zero⟩

noncomputable def pairEquiv [Fintype F] {n : ℕ} (hc : Fintype.card (NonzeroPair F) = n + 1) :
    Fin (n + 1) ≃ NonzeroPair F :=
  (Fintype.equivFinOfCardEq hc).symm.trans
    (Equiv.swap ((Fintype.equivFinOfCardEq hc).symm 0) unitPair)

theorem pairEquiv_zero [Fintype F] {n : ℕ} (hc : Fintype.card (NonzeroPair F) = n + 1) :
    pairEquiv hc 0 = unitPair := by
  simp [pairEquiv, Equiv.swap_apply_left]

theorem pairEquiv_ne [Fintype F] {n : ℕ} (hc : Fintype.card (NonzeroPair F) = n + 1)
    {i : Fin (n + 1)} (hi : i ≠ 0) : pairEquiv hc i ≠ unitPair := by
  rw [← pairEquiv_zero hc]
  exact fun h => hi ((pairEquiv hc).injective h)

section Words

variable [Fintype F] {n : ℕ} (hc : Fintype.card (NonzeroPair F) = n + 1)

noncomputable def wordHom : FreeGroup (Fin (n + 1)) →* FreeGroup (NonzeroPair F) :=
  FreeGroup.lift fun i => if i = 0 then FreeGroup.of unitPair
    else FreeGroup.of (pairEquiv hc i) * (FreeGroup.of unitPair)⁻¹

noncomputable def wordHomInv : FreeGroup (NonzeroPair F) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.lift fun x => if x = unitPair then FreeGroup.of 0
    else FreeGroup.of ((pairEquiv hc).symm x) * FreeGroup.of 0

theorem wordHomInv_comp_wordHom : (wordHomInv hc).comp (wordHom hc) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, wordHom, FreeGroup.lift_apply_of]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, wordHomInv, FreeGroup.lift_apply_of, ite_eq_left rfl, hi]
  · rw [ite_eq_right hi, map_mul, map_inv, wordHomInv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, ite_eq_right (pairEquiv_ne hc hi), ite_eq_left rfl,
      Equiv.symm_apply_apply,
      mul_inv_cancel_right]

theorem wordHom_injective : Function.Injective (wordHom hc) := fun a b hab => by
  have := congrArg (wordHomInv hc) hab
  rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, wordHomInv_comp_wordHom] at this

theorem norm_wordHom_of (i : Fin (n + 1)) : (wordHom hc (FreeGroup.of i)).norm ≤ 2 := by
  rw [wordHom, FreeGroup.lift_apply_of]
  split_ifs
  · rw [FreeGroup.norm_of]
    norm_num
  · refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of, FreeGroup.norm_of]

theorem norm_wordHom_mk_le (W : List (Fin (n + 1) × Bool)) :
    (wordHom hc (FreeGroup.mk W)).norm ≤ 2 * W.length := by
  induction W with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, FreeGroup.norm_one]
    exact Nat.zero_le _
  | cons x W ih =>
    have hx : FreeGroup.mk (x :: W) = FreeGroup.mk [x] * FreeGroup.mk W := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [hx, map_mul]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    have h1 : (wordHom hc (FreeGroup.mk [x])).norm ≤ 2 := by
      obtain ⟨i, b⟩ := x
      cases b
      · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
          rw [FreeGroup.of, FreeGroup.inv_mk]
          rfl
        rw [this, map_inv, FreeGroup.norm_inv_eq]
        exact norm_wordHom_of hc i
      · exact norm_wordHom_of hc i
    rw [List.length_cons]
    omega

end Words

section Level

variable [Fintype F] {m : ℕ} [Fact (1 < m)] (h : ℕ)

noncomputable def commutatorElement (x : NonzeroPair F) : CongruenceElement F m :=
  unipotentColumn x.1.2 * unipotentRow h x.1.1 * unipotentColumn (-x.1.2) *
    unipotentRow h (-x.1.1)

noncomputable def pairHom : FreeGroup (NonzeroPair F) →* CongruenceElement F m :=
  FreeGroup.lift (commutatorElement h)

variable {n : ℕ} (hc : Fintype.card (NonzeroPair F) = n + 1)

noncomputable def levelHom : FreeGroup (Fin (n + 1)) →* CongruenceElement F m :=
  (pairHom h).comp (wordHom hc)

omit [DecidableEq F] [Fintype F] in
theorem elementMatrix_mul (g g' : CongruenceElement F m) :
    elementMatrix (g * g') = elementMatrix g * elementMatrix g' :=
  rfl

omit [DecidableEq F] [Fintype F] in
theorem elementMatrix_one : elementMatrix (1 : CongruenceElement F m) = 1 :=
  rfl

omit [DecidableEq F] [Fintype F] in
theorem elementMatrix_injective : Function.Injective (elementMatrix : CongruenceElement F m → _) :=
  fun _ _ hgg => Subtype.ext (Units.ext hgg)

variable {h}

omit [DecidableEq F] [Fintype F] in
theorem elementMatrix_unipotentRow (t : F) :
    elementMatrix (unipotentRow (m := m) h t) =
      (Truncated.mk F m).mapMatrix (factor true (t ^ h)) :=
  upperAt_eq_map h t

omit [DecidableEq F] [Fintype F] in
theorem elementMatrix_unipotentColumn (t : F) :
    elementMatrix (unipotentColumn (m := m) t) = (Truncated.mk F m).mapMatrix (factor false t) :=
  lowerAt_eq_map t

omit [DecidableEq F] [Fintype F] in
theorem commutatorElement_inv (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (x : NonzeroPair F) :
    (commutatorElement (m := m) h x)⁻¹ = unipotentRow h x.1.1 * unipotentColumn x.1.2 *
      unipotentRow h (-x.1.1) * unipotentColumn (-x.1.2) := by
  rw [commutatorElement, _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev,
    unipotentRow_neg hfrob hh,
    unipotentColumn_neg, inv_inv, inv_inv, ← unipotentRow_neg hfrob hh, ← unipotentColumn_neg]
  simp only [mul_assoc]

omit [DecidableEq F] [Fintype F] in
theorem elementMatrix_commutatorElement (x : NonzeroPair F) :
    elementMatrix (commutatorElement (m := m) h x) =
      (Truncated.mk F m).mapMatrix (letterProduct (letters h (x, true))) := by
  simp only [commutatorElement, elementMatrix_mul, elementMatrix_unipotentRow,
    elementMatrix_unipotentColumn, letters, headLetters,
    tailLetters, letterProduct, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    mul_assoc]

omit [DecidableEq F] [Fintype F] in
theorem elementMatrix_commutatorElement_inv (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h)
    (hh : 0 < h) (x : NonzeroPair F) :
    elementMatrix (commutatorElement (m := m) h x)⁻¹ =
      (Truncated.mk F m).mapMatrix (letterProduct (letters h (x, false))) := by
  rw [commutatorElement_inv hfrob hh]
  simp only [elementMatrix_mul, elementMatrix_unipotentRow, elementMatrix_unipotentColumn, letters,
    headLetters, tailLetters, letterProduct, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, mul_assoc]

omit [DecidableEq F] [Fintype F] in
theorem elementMatrix_pairHom_mk (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (L : List (NonzeroPair F × Bool)) :
    elementMatrix (pairHom (m := m) h (FreeGroup.mk L)) =
      (Truncated.mk F m).mapMatrix (letterProduct (L.flatMap (letters h))) := by
  rw [pairHom, FreeGroup.lift_mk]
  induction L with
  | nil =>
    simp [elementMatrix_one, letterProduct_nil]
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, elementMatrix_mul, ih, List.flatMap_cons,
      letterProduct_append, map_mul]
    congr 1
    obtain ⟨x, b⟩ := x
    cases b
    · exact elementMatrix_commutatorElement_inv hfrob hh x
    · exact elementMatrix_commutatorElement x

theorem levelHom_eq_one_iff (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (w : FreeGroup (Fin (n + 1))) :
    levelHom (m := m) h hc w = 1 ↔ ∀ k < m, ∀ a b,
      (letterProduct ((wordHom hc w).toWord.flatMap (letters h)) a b).coeff k =
        ((1 : Matrix (Fin 2) (Fin 2) F[X]) a b).coeff k := by
  have e1 : levelHom (m := m) h hc w = pairHom h (FreeGroup.mk (wordHom hc w).toWord) := by
    rw [FreeGroup.mk_toWord]
    rfl
  rw [e1]
  constructor
  · intro h1 k hk a b
    have h2 := congrArg elementMatrix h1
    rw [elementMatrix_pairHom_mk hfrob hh, elementMatrix_one,
      ← map_one (Truncated.mk F m).mapMatrix]
      at h2
    have h3 := congrFun (congrFun h2 a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h3
    exact (Truncated.mk_eq_mk_iff.1 h3) k hk
  · intro h1
    apply elementMatrix_injective
    rw [elementMatrix_pairHom_mk hfrob hh, elementMatrix_one,
      ← map_one (Truncated.mk F m).mapMatrix]
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact Truncated.mk_eq_mk_iff.2 fun k hk => h1 k hk a b

theorem le_of_levelHom_eq_one (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (W : List (Fin (n + 1) × Bool)) (hred : FreeGroup.IsReduced W) (hW : W ≠ [])
    (h1 : levelHom (m := m) h hc (FreeGroup.mk W) = 1) : m ≤ 8 * W.length := by
  have hne : FreeGroup.mk W ≠ 1 := fun h0 =>
    hW (by rw [← hred.reduce_eq, ← FreeGroup.toWord_mk, h0, FreeGroup.toWord_one])
  have hne' : wordHom hc (FreeGroup.mk W) ≠ 1 := fun h0 =>
    hne (wordHom_injective hc (h0.trans (map_one _).symm))
  set Y := (wordHom hc (FreeGroup.mk W)).toWord with hY
  have hYne : Y ≠ [] := by
    rw [hY]
    exact FreeGroup.toWord_eq_nil_iff.not.2 hne'
  have hYlen : Y.length ≤ 2 * W.length := norm_wordHom_mk_le hc W
  have hYred : FreeGroup.IsReduced Y := FreeGroup.isReduced_toWord
  obtain ⟨y, rest, hyr⟩ := List.exists_cons_of_ne_nil hYne
  rw [hyr] at hYred hYlen
  have hcoef := (levelHom_eq_one_iff hc hfrob hh _).1 h1
  rw [← hY, hyr, ← letterProduct_mergedLetters hfrob hh] at hcoef
  obtain ⟨hchain, hpos⟩ := letterTypes_mergedLetters hfrob hh y rest hYred
  have hle := le_length_letterTypes _ hchain hpos m hcoef
  have hle' := length_letterTypes_mergedLetters_le (h := h) y rest
  rw [List.length_cons] at hYlen
  omega

end Level

end B0128
