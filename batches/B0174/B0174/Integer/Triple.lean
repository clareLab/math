module

public import B0174.Integer.Graded

@[expose] public section

namespace B0174

open Matrix Finset Statements

noncomputable section

section General

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (β : Fin 5 → V → Option V)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem gradedMap_comm (hβ0 : β 0 = some) (j : Monomial × V ⊕ E) :
    (gradedMap yStep β j).bind (gradedMap xStep β) =
      (gradedMap xStep β j).bind (gradedMap yStep β) := by
  rcases j with ⟨t, v⟩ | k
  · cases t <;> simp [gradedMap, xStep, yStep, hβ0, Option.bind_map, Function.comp_def]
  · rfl

def degreeShift (α : V ≃ V) : Equiv.Perm (Monomial × V ⊕ E) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) α) (Equiv.refl _)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem gradedMap_shift (step : Monomial → Option (Monomial × Fin 5)) (α : V ≃ V)
    (j : Monomial × V ⊕ E)
    (hα : ∀ t t' b v, j = .inl (t, v) → step t = some (t', b) → β b (α v) = (β b v).map α) :
    gradedMap step β (degreeShift α j) = (gradedMap step β j).map (degreeShift α) := by
  rcases j with ⟨t, v⟩ | k
  · simp only [degreeShift, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id_eq, gradedMap]
    cases hs : step t with
    | none => simp
    | some c =>
      simp only [Option.bind_some, Option.map_map]
      rw [hα t c.1 c.2 v rfl (by rw [hs]), Option.map_map]
      rfl
  · rfl

theorem pmat_some_mul (τ : Equiv.Perm (Monomial × V ⊕ E))
    (f : Monomial × V ⊕ E → Option (Monomial × V ⊕ E)) :
    pmat ℤ (fun j => some (τ j)) * pmat ℤ f = pmat ℤ (fun j => (f j).map τ) := by
  rw [pmat_mul]
  congr 1
  funext j
  cases f j <;> rfl

theorem mul_pmat_some (τ : Equiv.Perm (Monomial × V ⊕ E))
    (f : Monomial × V ⊕ E → Option (Monomial × V ⊕ E)) :
    pmat ℤ f * pmat ℤ (fun j => some (τ j)) = pmat ℤ (fun j => f (τ j)) := by
  rw [pmat_mul]
  rfl

theorem rank_le_card_of_columns {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (g : κ → ι) (hg : g.Injective)
    (hA : ∀ i j, (∀ c, j ≠ g c) → A i j = 0) : A.rank ≤ Fintype.card κ := by
  classical
  set Sel : Matrix κ ι ℤ := Matrix.of fun c i => if i = g c then 1 else 0 with hSel
  have hA' : A = (A * Selᵀ) * Sel := by
    ext x y
    rw [Matrix.mul_apply]
    have e1 : ∀ c, (A * Selᵀ) x c = A x (g c) := by
      intro c
      rw [Matrix.mul_apply, Finset.sum_eq_single (g c)]
      · simp [hSel]
      · intro z _ hz
        simp [hSel, hz]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [e1]
    have e2 : ∀ c, Sel c y = if y = g c then 1 else 0 := fun c => rfl
    simp only [e2, mul_ite, mul_one, mul_zero]
    by_cases hy : ∃ c, y = g c
    · obtain ⟨c, rfl⟩ := hy
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'
        rw [ite_eq_right]
        exact fun e => hc' (hg e).symm
      · intro h
        exact absurd (Finset.mem_univ _) h
    · push Not at hy
      rw [hA x y hy]
      exact (Finset.sum_eq_zero fun c _ => ite_eq_right (hy c)).symm
  rw [hA']
  exact (rank_mul_le_right _ _).trans (rank_le_card_height _)

omit [Fintype V] [Fintype E] in
theorem one_add_pmat_zero_or_one (f : Monomial × V ⊕ E → Option (Monomial × V ⊕ E))
    (hf : ∀ j, f j ≠ some j) (i j : Monomial × V ⊕ E) :
    (1 + pmat ℤ f) i j = 0 ∨ (1 + pmat ℤ f) i j = 1 := by
  rw [Matrix.add_apply, Matrix.one_apply, pmat_apply]
  by_cases hij : i = j
  · subst hij
    simp [hf i]
  · by_cases h : f j = some i <;> simp [hij, h]

end General

section Concrete

variable {p : ℕ} [Fact p.Prime] {s h e : ℕ} [NeZero s]

abbrev gradedIndexType (p : ℕ) [Fact p.Prime] (s e : ℕ) : Type :=
  Monomial × (Fin s × Fin (planeCard p)) ⊕ Fin e

def xMap (p : ℕ) [Fact p.Prime] (s h e : ℕ) [NeZero s] :
    gradedIndexType p s e → Option (gradedIndexType p s e) :=
  gradedMap xStep (baseMap p s h)

def yMap (p : ℕ) [Fact p.Prime] (s h e : ℕ) [NeZero s] :
    gradedIndexType p s e → Option (gradedIndexType p s e) :=
  gradedMap yStep (baseMap p s h)

def cyclicShift (p : ℕ) [Fact p.Prime] (s e : ℕ) [NeZero s] :
    Equiv.Perm (gradedIndexType p s e) :=
  degreeShift (shiftPerm s (planeCard p))

def intT (p : ℕ) [Fact p.Prime] (s e : ℕ) [NeZero s] :
    Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ :=
  pmat ℤ fun j => some (cyclicShift p s e j)

def intX (p : ℕ) [Fact p.Prime] (s h e : ℕ) [NeZero s] :
    Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ :=
  1 + pmat ℤ (xMap p s h e)

def intY (p : ℕ) [Fact p.Prime] (s h e : ℕ) [NeZero s] :
    Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ :=
  1 + pmat ℤ (yMap p s h e)

theorem baseMap_injective (b : Fin 5) (v v' w : Fin s × Fin (planeCard p))
    (hv : baseMap p s h b v = some w) (hv' : baseMap p s h b v' = some w) : v = v' := by
  fin_cases b
  · change some v = some w at hv
    change some v' = some w at hv'
    exact (Option.some.inj hv).trans (Option.some.inj hv').symm
  · change some (fiberPerm s (planeCard p) (pointPerm (elemA p)) v) = some w at hv
    change some (fiberPerm s (planeCard p) (pointPerm (elemA p)) v') = some w at hv'
    exact (fiberPerm s (planeCard p) (pointPerm (elemA p))).injective
      ((Option.some.inj hv).trans (Option.some.inj hv').symm)
  · change some (fiberPerm s (planeCard p) (pointPerm (cycB p)) v) = some w at hv
    change some (fiberPerm s (planeCard p) (pointPerm (cycB p)) v') = some w at hv'
    exact (fiberPerm s (planeCard p) (pointPerm (cycB p))).injective
      ((Option.some.inj hv).trans (Option.some.inj hv').symm)
  · change some (twistPerm s (planeCard p) v) = some w at hv
    change some (twistPerm s (planeCard p) v') = some w at hv'
    exact (twistPerm s (planeCard p)).injective
      ((Option.some.inj hv).trans (Option.some.inj hv').symm)
  · change halfMap s h (planeCard p) v = some w at hv
    change halfMap s h (planeCard p) v' = some w at hv'
    simp only [halfMap] at hv hv'
    split_ifs at hv hv'; simp_all

theorem baseMap_zero : baseMap p s h 0 = some := rfl

theorem shiftPerm_fst_val (x : Fin s × Fin (planeCard p)) :
    ((shiftPerm s (planeCard p) x).1 : ℕ) = ((x.1 : ℕ) + 1) % s := by
  have key : ∀ y : ZMod s, (((finCast s).symm y : Fin s) : ℕ) = y.val := by
    intro y
    conv_rhs => rw [← RingEquiv.apply_symm_apply (finCast s) y]
    rw [finCast_val, ZMod.val_cast_of_lt (Fin.isLt _)]
  show (((finCast s).symm (finCast s x.1 + 1) : Fin s) : ℕ) = _
  rw [key, finCast_val, show ((x.1 : ℕ) : ZMod s) + 1 = (((x.1 : ℕ) + 1 : ℕ) : ZMod s) by
    push_cast; rfl, ZMod.val_natCast]

theorem baseMap_shift (b : Fin 5) (hb : b ≠ 4) (v : Fin s × Fin (planeCard p)) :
    baseMap p s h b (shiftPerm s (planeCard p) v) =
      (baseMap p s h b v).map (shiftPerm s (planeCard p)) := by
  fin_cases b
  · rfl
  · rfl
  · rfl
  · show some (twistPerm s _ (shiftPerm s _ v)) = some (shiftPerm s _ (twistPerm s _ v))
    obtain ⟨a, l⟩ := v
    refine congrArg some (Prod.ext ?_ rfl)
    show (finCast s).symm (finCast s ((finCast s).symm (finCast s a + 1)) + ((l : ℕ) : ZMod s)) =
      (finCast s).symm (finCast s ((finCast s).symm (finCast s a + ((l : ℕ) : ZMod s))) + 1)
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, add_right_comm]
  · exact absurd rfl hb

theorem xMap_ne_self (j : gradedIndexType p s e) : xMap p s h e j ≠ some j := by
  intro hj
  have := gradedMap_deg xStep (baseMap p s h) (fun t t' b hs => xStep_deg hs) j j hj
  omega

theorem yMap_ne_self (j : gradedIndexType p s e) : yMap p s h e j ≠ some j := by
  intro hj
  have := gradedMap_deg yStep (baseMap p s h) (fun t t' b hs => yStep_deg hs) j j hj
  omega

theorem intX_mul_intY : intX p s h e * intY p s h e = intY p s h e * intX p s h e := by
  have hc : pmat ℤ (xMap p s h e) * pmat ℤ (yMap p s h e) =
      pmat ℤ (yMap p s h e) * pmat ℤ (xMap p s h e) := by
    rw [pmat_mul, pmat_mul]
    congr 1
    funext j
    exact gradedMap_comm (baseMap p s h) baseMap_zero j
  simp only [intX, intY, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hc]
  abel

theorem intT_mul_intY : intT p s e * intY p s h e = intY p s h e * intT p s e := by
  have hc : intT p s e * pmat ℤ (yMap p s h e) = pmat ℤ (yMap p s h e) * intT p s e := by
    rw [intT, pmat_some_mul, mul_pmat_some]
    congr 1
    funext j
    refine (gradedMap_shift (baseMap p s h) yStep (shiftPerm s (planeCard p)) j ?_).symm
    intro t t' b v _ hs
    exact baseMap_shift b (yStep_ne_four hs) v
  simp only [intY, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hc]

theorem intX_sub_one_pow : (intX p s h e - 1) ^ 5 = 0 := by
  rw [intX, add_sub_cancel_left]
  exact pmat_pow_succ_bound (xMap p s h e) totalDeg
    (gradedMap_deg xStep (baseMap p s h) (fun t t' b hs => xStep_deg hs)) 4 totalDeg_le

theorem intY_sub_one_pow : (intY p s h e - 1) ^ 5 = 0 := by
  rw [intY, add_sub_cancel_left]
  exact pmat_pow_succ_bound (yMap p s h e) totalDeg
    (gradedMap_deg yStep (baseMap p s h) (fun t t' b hs => yStep_deg hs)) 4 totalDeg_le

def exceptionalColumn (p : ℕ) [Fact p.Prime] (s h e : ℕ) [NeZero s] (hs : s = 2 * h)
    (c : Bool × Fin (planeCard p)) : gradedIndexType p s e :=
  .inl (.x3, (if c.1 then ⟨h - 1, by have := NeZero.ne s; omega⟩
    else ⟨s - 1, by have := NeZero.ne s; omega⟩, c.2))

theorem exceptionalColumn_injective (hs : s = 2 * h) (h1 : 1 ≤ h) :
    Function.Injective (exceptionalColumn p s h e hs) := by
  rintro ⟨b, l⟩ ⟨b', l'⟩ hbl
  simp only [exceptionalColumn, Sum.inl.injEq, Prod.mk.injEq, true_and] at hbl
  obtain ⟨hb, hl⟩ := hbl
  subst hl
  cases b <;> cases b' <;> simp_all [Fin.ext_iff] <;> omega

theorem rank_intT_commutator_le (hs : s = 2 * h) (h1 : 1 ≤ h) :
    (intT p s e * intX p s h e - intX p s h e * intT p s e).rank ≤ 2 * planeCard p := by
  have e1 : intT p s e * intX p s h e - intX p s h e * intT p s e =
      pmat ℤ (fun j => (xMap p s h e j).map (cyclicShift p s e)) -
        pmat ℤ (fun j => xMap p s h e (cyclicShift p s e j)) := by
    rw [intX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, intT,
      pmat_some_mul, mul_pmat_some]
    abel
  rw [e1]
  have hcard : Fintype.card (Bool × Fin (planeCard p)) = 2 * planeCard p := by simp
  rw [← hcard]
  refine rank_le_card_of_columns _ (exceptionalColumn p s h e hs)
    (exceptionalColumn_injective hs h1) fun i j hj => ?_
  have hcol : (xMap p s h e j).map (cyclicShift p s e) = xMap p s h e (cyclicShift p s e j) := by
    symm
    refine gradedMap_shift (baseMap p s h) xStep (shiftPerm s (planeCard p)) j ?_
    rintro t t' b ⟨a, l⟩ rfl hst
    by_cases hb : b = 4
    · subst hb
      have ht : t = .x3 := by
        cases t <;> simp_all [xStep]
      subst ht
      have hne1 := hj (true, l)
      have hne2 := hj (false, l)
      simp only [exceptionalColumn, ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and,
        ↓reduceIte, and_true, Bool.false_eq_true] at hne1 hne2
      have ha1 : (a : ℕ) ≠ h - 1 := fun e => hne1 (Fin.ext e)
      have ha2 : (a : ℕ) ≠ s - 1 := fun e => hne2 (Fin.ext e)
      have hval := shiftPerm_fst_val (p := p) (a, l)
      have hlt : (a : ℕ) + 1 < s := by have := a.isLt; omega
      rw [Nat.mod_eq_of_lt hlt] at hval
      change halfMap s h (planeCard p) (shiftPerm s _ (a, l)) =
        (halfMap s h (planeCard p) (a, l)).map _
      simp only [halfMap]
      by_cases hah : (a : ℕ) < h
      · rw [ite_eq_left (by rw [hval]; omega), ite_eq_left hah]
        rfl
      · rw [ite_eq_right (by rw [hval]; omega), ite_eq_right hah]
        rfl
    · exact baseMap_shift b hb _
  simp only [Matrix.sub_apply, pmat_apply, hcol, sub_self]

end Concrete

end

end B0174
