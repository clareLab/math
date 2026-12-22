module

public import B0040.Basic.LinSys

@[expose] public section

namespace B0040

open scoped commutatorElement

theorem filter_fst_eq {V : Type} [DecidableEq V] {q : ℕ} {l : List (V × ZMod q)}
    (h : (l.map Prod.fst).Nodup) {x : V × ZMod q} (hx : x ∈ l) :
    l.filter (fun y => decide (y.1 = x.1)) = [x] := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hy : y.1 = x.1
    · have hxy : x = y := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact h'
        · exact absurd (hy ▸ List.mem_map_of_mem h' : y.1 ∈ l.map Prod.fst) h.1
      subst hxy
      have hnil : l.filter (fun y => decide (y.1 = x.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz hzx
        simp only [decide_eq_true_eq] at hzx
        exact h.1 (List.mem_map.mpr ⟨z, hz, hzx⟩)
      simp [hnil]
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left fun h' => hy (h' ▸ rfl)
      simp [hy, ih h.2 hx']

theorem prod_map_filter_eq {α M : Type*} [Monoid M] (f : α → M) (p : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = false → f a = 1) →
      (l.map f).prod = ((l.filter p).map f).prod
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.prod_cons,
      prod_map_filter_eq f p l fun b hb => h b (List.mem_cons_of_mem a hb), List.filter_cons]
    by_cases ha : p a = true
    · simp [ha]
    · rw [h a List.mem_cons_self (by simpa using ha)]
      simp [ha]

namespace LinSys

variable {q : ℕ} (S : LinSys q)

theorem coeff_of_mem {r : S.R} {x : S.V × ZMod q} (hx : x ∈ S.row r) :
    S.coeff r x.1 = x.2.val := by
  rw [coeff, filter_fst_eq (S.nodup r) hx]
  simp

theorem coeff_of_not_mem {r : S.R} {v : S.V} (hv : v ∉ (S.row r).map Prod.fst) :
    S.coeff r v = 0 := by
  rw [coeff, List.filter_eq_nil_iff.mpr]
  · rfl
  · intro y hy hyv
    simp only [decide_eq_true_eq] at hyv
    exact hv (List.mem_map.mpr ⟨y, hy, hyv⟩)

theorem mem_of_coeff_ne_zero {r : S.R} {v : S.V} (h : S.coeff r v ≠ 0) :
    ∃ x ∈ S.row r, x.1 = v := by
  by_contra hc
  exact h (S.coeff_of_not_mem fun hv => hc (List.mem_map.mp hv))

theorem coeff_ne_zero {r : S.R} {x : S.V × ZMod q} (hx : x ∈ S.row r) : S.coeff r x.1 ≠ 0 := by
  rw [S.coeff_of_mem hx, Int.natCast_ne_zero, ne_eq, ZMod.val_eq_zero]
  exact S.ne_zero r x hx

theorem prod_dense {H : Type*} [Group H] (X : S.V → H) (r : S.R)
    (hc : ∀ x ∈ S.row r, ∀ y ∈ S.row r, Commute (X x.1) (X y.1)) :
    ((List.finRange (Fintype.card S.V)).map fun j =>
      X ((Fintype.equivFin S.V).symm j) ^ S.coeff r ((Fintype.equivFin S.V).symm j)).prod =
      S.rowProd X r := by
  set e := (Fintype.equivFin S.V).symm
  set f : S.V → H := fun v => X v ^ S.coeff r v with hf
  set R := (S.row r).map Prod.fst with hR
  have h1 : ((List.finRange (Fintype.card S.V)).map fun j => f (e j)) =
      ((List.finRange (Fintype.card S.V)).map e).map f := by rw [List.map_map]; rfl
  have hLn : ((List.finRange (Fintype.card S.V)).map e).Nodup :=
    (List.nodup_finRange _).map e.injective
  have hLm : ∀ v, v ∈ (List.finRange (Fintype.card S.V)).map e := fun v =>
    List.mem_map.mpr ⟨e.symm v, List.mem_finRange _, e.apply_symm_apply v⟩
  have hperm : ((List.finRange (Fintype.card S.V)).map e).filter (fun v => decide (v ∈ R))
      |>.Perm R :=
    (List.perm_ext_iff_of_nodup (hLn.filter _) (S.nodup r)).mpr fun v => by
      simp [hLm v, hR]
  have hpair : ((((List.finRange (Fintype.card S.V)).map e).filter
      fun v => decide (v ∈ R)).map f).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_filter, decide_eq_true_eq] at hv hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv.2
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw.2
    exact ((hc x hx y hy).zpow_left _).zpow_right _
  show ((List.finRange (Fintype.card S.V)).map fun j => f (e j)).prod = _
  rw [h1, prod_map_filter_eq f (fun v => decide (v ∈ R)) _ fun v _ hv => by
      rw [hf]
      simp only
      rw [S.coeff_of_not_mem (by rw [← hR]; simpa using hv), zpow_zero],
    (hperm.map f).prod_eq' hpair, hR, List.map_map, rowProd]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  rw [Function.comp_apply, hf]
  simp only
  rw [S.coeff_of_mem hx, zpow_natCast]

end LinSys

namespace IntSys

variable (m : ℕ) {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ)

theorem pow_x (j : Fin n) : (PresentedGroup.of (some j) : Γ m A b) ^ m = 1 := by
  rw [PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))

theorem pow_J : J m A b ^ m = 1 := by
  rw [J, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inl rfl))))

theorem comm_J (j : Fin n) : Commute (PresentedGroup.of (some j) : Γ m A b) (J m A b) := by
  rw [← commutatorElement_eq_one_iff_commute, J, PresentedGroup.of, PresentedGroup.of,
    ← map_commutatorElement]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))

theorem comm_rel {i : Fin k} {j l : Fin n} (hj : A i j ≠ 0) (hl : A i l ≠ 0) :
    Commute (PresentedGroup.of (some j) : Γ m A b) (PresentedGroup.of (some l)) := by
  rw [← commutatorElement_eq_one_iff_commute, PresentedGroup.of, PresentedGroup.of,
    ← map_commutatorElement]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨i, j, l, hj, hl, rfl⟩))

theorem row_rel (i : Fin k) :
    ((List.finRange n).map fun j => (PresentedGroup.of (some j) : Γ m A b) ^ A i j).prod =
      J m A b ^ b i := by
  have h := PresentedGroup.one_of_mem (rels := rels m A b) (Or.inr ⟨i, rfl⟩)
  rw [map_mul, map_inv, mul_inv_eq_one, map_list_prod, map_zpow, List.map_map] at h
  simpa [Function.comp_def, map_zpow, PresentedGroup.of, J] using h

end IntSys

namespace LinSys

variable {q : ℕ} (S : LinSys q)

theorem isSol_intSys : S.IsSol
    (fun v => (PresentedGroup.of (some (Fintype.equivFin S.V v)) : IntSys.Γ q S.denseA S.denseB))
    (IntSys.J q S.denseA S.denseB) := by
  have hcomm : ∀ r, ∀ x ∈ S.row r, ∀ y ∈ S.row r,
      Commute (PresentedGroup.of (some (Fintype.equivFin S.V x.1)) : IntSys.Γ q S.denseA S.denseB)
        (PresentedGroup.of (some (Fintype.equivFin S.V y.1))) := by
    intro r x hx y hy
    refine IntSys.comm_rel q S.denseA S.denseB (i := Fintype.equivFin S.R r) ?_ ?_
    · simpa [denseA] using S.coeff_ne_zero hx
    · simpa [denseA] using S.coeff_ne_zero hy
  refine ⟨fun v => IntSys.pow_x q _ _ _, IntSys.pow_J q _ _, fun v => IntSys.comm_J q _ _ _, hcomm,
    fun r => ?_⟩
  rw [← S.prod_dense _ r (hcomm r)]
  have h := IntSys.row_rel q S.denseA S.denseB (Fintype.equivFin S.R r)
  have hA : ∀ j, S.denseA (Fintype.equivFin S.R r) j =
      S.coeff r ((Fintype.equivFin S.V).symm j) := fun j => by simp [denseA]
  have hB : S.denseB (Fintype.equivFin S.R r) = ((S.rhs r).val : ℤ) := by simp [denseB]
  simp only [hA, hB, zpow_natCast] at h
  simpa using h

theorem intSys_rels_hold : ∀ g ∈ IntSys.rels q S.denseA S.denseB,
    FreeGroup.lift (fun o : Option (Fin (Fintype.card S.V)) =>
      Option.elim o S.J fun j => S.x ((Fintype.equivFin S.V).symm j)) g = 1 := by
  rintro _ ((((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨i, j, l, hj, hl, rfl⟩) | ⟨i, rfl⟩)
  · simpa using S.isSol_canonical.pow_j
  · simpa using S.isSol_canonical.pow_X _
  · simpa [commutatorElement_eq_one_iff_commute] using S.isSol_canonical.comm_j _
  · simp only [denseA, Matrix.of_apply] at hj hl
    obtain ⟨x, hx, hxj⟩ := S.mem_of_coeff_ne_zero hj
    obtain ⟨y, hy, hyl⟩ := S.mem_of_coeff_ne_zero hl
    have h := S.isSol_canonical.comm_row _ x hx y hy
    rw [hxj, hyl] at h
    simpa [commutatorElement_eq_one_iff_commute] using h
  · rw [map_mul, map_inv, mul_inv_eq_one, map_list_prod]
    have h := S.prod_dense S.x ((Fintype.equivFin S.R).symm i) (S.isSol_canonical.comm_row _)
    rw [S.isSol_canonical.prod_row] at h
    simpa [List.map_map, Function.comp_def, denseA, denseB] using h

theorem equiv_intSys :
    ∃ e : S.Γ ≃* IntSys.Γ q S.denseA S.denseB, e S.J = IntSys.J q S.denseA S.denseB := by
  have hBF : (PresentedGroup.toGroup S.intSys_rels_hold).comp (S.lift S.isSol_intSys) =
      MonoidHom.id _ := by
    refine PresentedGroup.ext fun o => ?_
    cases o with
    | none =>
      show PresentedGroup.toGroup S.intSys_rels_hold (S.lift S.isSol_intSys S.J) = S.J
      rw [S.lift_J]
      exact PresentedGroup.toGroup.of _
    | some v =>
      show PresentedGroup.toGroup S.intSys_rels_hold (S.lift S.isSol_intSys (S.x v)) = S.x v
      rw [S.lift_x]
      refine (PresentedGroup.toGroup.of _).trans ?_
      simp
  have hFB : (S.lift S.isSol_intSys).comp (PresentedGroup.toGroup S.intSys_rels_hold) =
      MonoidHom.id _ := by
    refine PresentedGroup.ext fun o => ?_
    cases o with
    | none =>
      show S.lift S.isSol_intSys
          (PresentedGroup.toGroup S.intSys_rels_hold (PresentedGroup.of none)) =
        IntSys.J q S.denseA S.denseB
      rw [PresentedGroup.toGroup.of]
      exact S.lift_J _
    | some j =>
      show S.lift S.isSol_intSys
          (PresentedGroup.toGroup S.intSys_rels_hold (PresentedGroup.of (some j))) =
        PresentedGroup.of (some j)
      rw [PresentedGroup.toGroup.of]
      simp only [Option.elim]
      rw [S.lift_x]
      simp
  refine ⟨MonoidHom.toMulEquiv _ _ hBF hFB, ?_⟩
  show S.lift S.isSol_intSys S.J = _
  exact S.lift_J _

end LinSys

end B0040
