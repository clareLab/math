module

public import B0040.Analysis.Operator
public import B0040.Basic.Dense
public import B0040.CubeSystem.Solutions
public import B0040.Statements.Lin

@[expose] public section

namespace B0040

open scoped commutatorElement

theorem LinCons.holds_tri {V : Type} {G : Type*} [Group G] {m : ℕ} (X : V → G) (j : G)
    (x y z : V) (c : ZMod m) :
    (LinCons.tri x y z c).Holds X j ↔ (Commute (X x) (X y) ∧ Commute (X y) (X z) ∧
      Commute (X x) (X z) ∧ X x * X y * X z = j ^ c.val) := Iff.rfl

theorem pow_eq_one_of_dvd {G : Type*} [Monoid G] {g : G} {q m : ℕ} (hqm : q ∣ m)
    (h : g ^ q = 1) : g ^ m = 1 := by
  obtain ⟨k, rfl⟩ := hqm
  rw [pow_mul, h, one_pow]

theorem prod_flatMap_replicate {V G : Type*} [Monoid G] {q : ℕ} (g : V → G) :
    ∀ l : List (V × ZMod q),
      ((l.flatMap fun x => List.replicate x.2.val x.1).map g).prod =
        (l.map fun x => g x.1 ^ x.2.val).prod
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, prod_flatMap_replicate g l,
      List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons]

theorem getElem_fin_mem {α : Type*} (l : List α) (i : Fin l.length) : l[i] ∈ l :=
  List.getElem_mem i.2

namespace LinSys

variable {q : ℕ} (S : LinSys q) {m : ℕ}

theorem mem_linOf_zero : LinCons.zero LVar.o ∈ (linOf m S).cons := List.mem_cons_self

theorem mem_linOf_row {r : S.R} {c : LinCons (LVar S) m} (h : c ∈ S.rowCons m r) :
    c ∈ (linOf m S).cons :=
  List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ r), h⟩))

theorem mem_linOf_var {v : S.V} {c : LinCons (LVar S) m} (h : c ∈ S.varCons m v) :
    c ∈ (linOf m S).cons :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), h⟩))

theorem mem_rowCons_pr (r : S.R)
    (ii : {ii : Fin (S.row r).length × Fin (S.row r).length // ii.1 ≠ ii.2}) :
    LinCons.tri (LVar.base (S.row r)[ii.1.1].1) (LVar.base (S.row r)[ii.1.2].1)
      (LVar.pr ⟨r, ii⟩) 0 ∈ S.rowCons m r :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨ii, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))

theorem mem_rowCons_ng (r : S.R) (i : Fin (S.expand r).length) :
    LinCons.tri (S.sig r i.val) (LVar.base (S.expand r)[i]) (LVar.ng ⟨r, i⟩) 0 ∈
      S.rowCons m r :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩))

theorem mem_rowCons_sm (r : S.R) (i : Fin (S.expand r).length) :
    LinCons.tri (LVar.ng ⟨r, i⟩) (LVar.sm ⟨r, i⟩) LVar.o (0 : ZMod m) ∈ S.rowCons m r :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))

theorem mem_rowCons_last (r : S.R) :
    LinCons.tri (S.sig r (S.expand r).length) LVar.o LVar.o
      ((m / q * (S.rhs r).val : ℕ) : ZMod m) ∈ S.rowCons m r :=
  List.mem_append_right _ List.mem_cons_self

theorem mem_varCons_ng (v : S.V) (i : Fin q) :
    LinCons.tri (S.sig' v i.val) (LVar.base v) (LVar.ng' v i) (0 : ZMod m) ∈ S.varCons m v :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩)

theorem mem_varCons_sm (v : S.V) (i : Fin q) :
    LinCons.tri (LVar.ng' v i) (LVar.sm' v i) LVar.o (0 : ZMod m) ∈ S.varCons m v :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_cons_of_mem _ List.mem_cons_self⟩)

theorem mem_varCons_last (v : S.V) :
    LinCons.tri (S.sig' v q) LVar.o LVar.o (0 : ZMod m) ∈ S.varCons m v :=
  List.mem_append_right _ List.mem_cons_self

theorem sig_zero (r : S.R) : S.sig r 0 = LVar.o := by simp [sig]

theorem sig_succ (r : S.R) {i : ℕ} (hi : i + 1 ≤ (S.expand r).length) :
    S.sig r (i + 1) = LVar.sm ⟨r, ⟨i, by omega⟩⟩ := by
  simp [sig, hi]

theorem sig'_zero (v : S.V) : S.sig' v 0 = LVar.o := by simp [sig']

theorem sig'_succ (v : S.V) {i : ℕ} (hi : i + 1 ≤ q) :
    S.sig' v (i + 1) = LVar.sm' v ⟨i, by omega⟩ := by
  simp [sig', hi]

theorem expand_mem {r : S.R} {v : S.V} (h : v ∈ S.expand r) : ∃ x ∈ S.row r, x.1 = v := by
  obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp h
  exact ⟨x, hx, (List.eq_of_mem_replicate hv).symm⟩

theorem cast_rhs_val (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) (r : S.R) :
    (((m / q * (S.rhs r).val : ℕ) : ZMod m)).val = m / q * (S.rhs r).val := by
  have : NeZero q := ⟨by omega⟩
  apply ZMod.val_cast_of_lt
  have h1 := ZMod.val_lt (S.rhs r)
  obtain ⟨k, rfl⟩ := hqm
  rw [Nat.mul_div_cancel_left _ hq]
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  calc k * (S.rhs r).val < k * q := Nat.mul_lt_mul_of_pos_left h1 hk
    _ = q * k := Nat.mul_comm _ _

theorem mem_linOf {c : LinCons (LVar S) m} (hc : c ∈ (linOf m S).cons) :
    c = LinCons.zero LVar.o ∨ (∃ r, c ∈ S.rowCons m r) ∨ ∃ v, c ∈ S.varCons m v := by
  change c ∈ LinCons.zero LVar.o :: ((Finset.univ : Finset S.R).toList.flatMap (S.rowCons m) ++
    (Finset.univ : Finset S.V).toList.flatMap (S.varCons m)) at hc
  rcases List.mem_cons.mp hc with h | h
  · exact Or.inl h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp h
    exact Or.inr (Or.inl ⟨r, hr⟩)
  · obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp h
    exact Or.inr (Or.inr ⟨v, hv⟩)

theorem mem_rowCons {r : S.R} {c : LinCons (LVar S) m} (h : c ∈ S.rowCons m r) :
    (∃ ii : {ii : Fin (S.row r).length × Fin (S.row r).length // ii.1 ≠ ii.2},
      c = LinCons.tri (LVar.base (S.row r)[ii.1.1].1) (LVar.base (S.row r)[ii.1.2].1)
        (LVar.pr ⟨r, ii⟩) 0) ∨
    (∃ i : Fin (S.expand r).length,
      c = LinCons.tri (S.sig r i.val) (LVar.base (S.expand r)[i]) (LVar.ng ⟨r, i⟩) 0 ∨
      c = LinCons.tri (LVar.ng ⟨r, i⟩) (LVar.sm ⟨r, i⟩) LVar.o 0) ∨
    c = LinCons.tri (S.sig r (S.expand r).length) LVar.o LVar.o
      ((m / q * (S.rhs r).val : ℕ) : ZMod m) := by
  unfold rowCons at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨ii, -, hii⟩ := List.mem_map.mp h
      exact Or.inl ⟨ii, hii.symm⟩
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp hi with hi | hi
      · exact Or.inr (Or.inl ⟨i, Or.inl hi⟩)
      rcases List.mem_cons.mp hi with hi | hi
      · exact Or.inr (Or.inl ⟨i, Or.inr hi⟩)
      · simp at hi
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr (Or.inr h)
    · simp at h

theorem mem_varCons {v : S.V} {c : LinCons (LVar S) m} (h : c ∈ S.varCons m v) :
    (∃ i : Fin q, c = LinCons.tri (S.sig' v i.val) (LVar.base v) (LVar.ng' v i) 0 ∨
      c = LinCons.tri (LVar.ng' v i) (LVar.sm' v i) LVar.o 0) ∨
    c = LinCons.tri (S.sig' v q) LVar.o LVar.o 0 := by
  unfold varCons at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hi with hi | hi
    · exact Or.inl ⟨i, Or.inl hi⟩
    rcases List.mem_cons.mp hi with hi | hi
    · exact Or.inl ⟨i, Or.inr hi⟩
    · simp at hi
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr h
    · simp at h

section Restrict

variable {G : Type*} [Group G]

theorem restrict (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) (Y : LVar S → G) (j : G)
    (hY : ∀ c ∈ (linOf m S).cons, c.Holds Y j) (hj : j ^ m = 1)
    (hjc : ∀ v, Commute (Y v) j) :
    S.IsSol (fun v => Y (LVar.base v)) (j ^ (m / q)) := by
  have ho : Y LVar.o = 1 := hY _ (S.mem_linOf_zero)
  have hchain : ∀ r : S.R, ∀ i ≤ (S.expand r).length, Y (S.sig r i) =
      (((S.expand r).take i).map fun v => Y (LVar.base v)).prod := by
    intro r i
    induction i with
    | zero => intro _; rw [sig_zero, ho]; simp
    | succ i ih =>
      intro hi
      have h1 := ((LinCons.holds_tri _ _ _ _ _ _).mp
        (hY _ (S.mem_linOf_row (S.mem_rowCons_ng (m := m) r ⟨i, hi⟩)))).2.2.2
      have h2 := ((LinCons.holds_tri _ _ _ _ _ _).mp
        (hY _ (S.mem_linOf_row (S.mem_rowCons_sm (m := m) r ⟨i, hi⟩)))).2.2.2
      rw [ZMod.val_zero, pow_zero] at h1 h2
      rw [ho, mul_one, mul_eq_one_iff_eq_inv] at h2
      rw [mul_eq_one_iff_eq_inv] at h1
      rw [sig_succ S r hi, ← inv_inv (Y (LVar.sm _)), ← h2, ← h1, ih (by omega),
        List.take_succ_eq_append_getElem (show i < (S.expand r).length by omega),
        List.map_append, List.prod_append]
      simp
  have hpowv : ∀ v : S.V, ∀ i ≤ q, Y (S.sig' v i) = Y (LVar.base v) ^ i := by
    intro v i
    induction i with
    | zero => intro _; rw [sig'_zero, ho, pow_zero]
    | succ i ih =>
      intro hi
      have h1 := ((LinCons.holds_tri _ _ _ _ _ _).mp
        (hY _ (S.mem_linOf_var (S.mem_varCons_ng (m := m) v ⟨i, hi⟩)))).2.2.2
      have h2 := ((LinCons.holds_tri _ _ _ _ _ _).mp
        (hY _ (S.mem_linOf_var (S.mem_varCons_sm (m := m) v ⟨i, hi⟩)))).2.2.2
      rw [ZMod.val_zero, pow_zero] at h1 h2
      rw [ho, mul_one, mul_eq_one_iff_eq_inv] at h2
      rw [mul_eq_one_iff_eq_inv] at h1
      rw [sig'_succ S v hi, ← inv_inv (Y (LVar.sm' _ _)), ← h2, ← h1, ih (by omega), pow_succ]
  refine ⟨fun v => ?_, ?_, fun v => (hjc _).pow_right _, fun r x hx y hy => ?_, fun r => ?_⟩
  · have h := ((LinCons.holds_tri _ _ _ _ _ _).mp
      (hY _ (S.mem_linOf_var (S.mem_varCons_last (m := m) v)))).2.2.2
    rw [ZMod.val_zero, pow_zero, ho, mul_one, mul_one, hpowv v q le_rfl] at h
    exact h
  · rw [← pow_mul, Nat.div_mul_cancel hqm, hj]
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hy
    by_cases hii : i = i'
    · subst hii
      exact Commute.refl _
    · exact ((LinCons.holds_tri _ _ _ _ _ _).mp
        (hY _ (S.mem_linOf_row (S.mem_rowCons_pr (m := m) r
        ⟨(⟨i, hi⟩, ⟨i', hi'⟩), fun e => hii (congrArg Fin.val e)⟩)))).1
  · have h := ((LinCons.holds_tri _ _ _ _ _ _).mp
      (hY _ (S.mem_linOf_row (S.mem_rowCons_last (m := m) r)))).2.2.2
    rw [ho, mul_one, mul_one, cast_rhs_val S hm hq hqm, pow_mul,
      hchain r _ le_rfl, List.take_length] at h
    rw [rowProd, ← h, expand]
    exact (prod_flatMap_replicate (fun v => Y (LVar.base v)) (S.row r)).symm

end Restrict

section Extend

variable {G : Type*} [Group G]

noncomputable def ext (X : S.V → G) : LVar S → G
  | .base v => X v
  | .o => 1
  | .pr ⟨r, ii⟩ => (X (S.row r)[ii.1.1].1 * X (S.row r)[ii.1.2].1)⁻¹
  | .sm ⟨r, i⟩ => (((S.expand r).take (i.val + 1)).map X).prod
  | .ng ⟨r, i⟩ => ((((S.expand r).take (i.val + 1)).map X).prod)⁻¹
  | .sm' v i => X v ^ (i.val + 1)
  | .ng' v i => (X v ^ (i.val + 1))⁻¹

theorem ext_sig (X : S.V → G) (r : S.R) {i : ℕ} (hi : i ≤ (S.expand r).length) :
    S.ext X (S.sig r i) = (((S.expand r).take i).map X).prod := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [sig_zero]
    simp [ext]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [sig_succ S r hi]
    rfl

theorem ext_sig' (X : S.V → G) (v : S.V) {i : ℕ} (hi : i ≤ q) :
    S.ext X (S.sig' v i) = X v ^ i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [sig'_zero]
    simp [ext]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [sig'_succ S v hi]
    rfl

theorem comm_lists {X : S.V → G} {j' : G} (h : S.IsSol X j') (r : S.R) {l l' : List S.V}
    (hl : ∀ v ∈ l, ∃ x ∈ S.row r, x.1 = v) (hl' : ∀ v ∈ l', ∃ x ∈ S.row r, x.1 = v) :
    Commute (l.map X).prod (l'.map X).prod := by
  refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
  obtain ⟨x, hx, rfl⟩ := hl u hu
  obtain ⟨y, hy, rfl⟩ := hl' v hv
  exact h.comm_row r x hx y hy

theorem extend_holds (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) (X : S.V → G) (j : G)
    (h : S.IsSol X (j ^ (m / q))) (c : LinCons (LVar S) m) (hc : c ∈ (linOf m S).cons) :
    c.Holds (S.ext X) j := by
  have hexp : ∀ r : S.R, ∀ n, ∀ v ∈ (S.expand r).take n, ∃ x ∈ S.row r, x.1 = v :=
    fun r n v hv => S.expand_mem (List.mem_of_mem_take hv)
  rcases S.mem_linOf hc with rfl | ⟨r, hr⟩ | ⟨v, hv⟩
  · rfl
  · rcases S.mem_rowCons hr with ⟨ii, rfl⟩ | ⟨i, rfl | rfl⟩ | rfl
    · have hab := h.comm_row r _ (getElem_fin_mem _ ii.1.1) _ (getElem_fin_mem _ ii.1.2)
      refine (LinCons.holds_tri _ _ _ _ _ _).mpr
        ⟨hab, (hab.symm.mul_right (Commute.refl _)).inv_right,
          ((Commute.refl _).mul_right hab).inv_right, ?_⟩
      show X _ * X _ * (X _ * X _)⁻¹ = j ^ (0 : ZMod m).val
      rw [mul_inv_cancel, ZMod.val_zero, pow_zero]
    · have hs := S.ext_sig X r (i := i.val) (by omega)
      have hEi : (S.expand r)[i] ∈ S.expand r := getElem_fin_mem _ i
      have hc1 := comm_lists S h r (hexp r i.val) (fun v hv => by
        rw [List.mem_singleton] at hv
        subst hv
        exact S.expand_mem hEi)
      have hc2 := comm_lists S h r (hexp r i.val) (hexp r (i.val + 1))
      have hc3 := comm_lists S h r (l := [(S.expand r)[i]]) (fun v hv => by
        rw [List.mem_singleton] at hv
        subst hv
        exact S.expand_mem hEi) (hexp r (i.val + 1))
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one] at hc1 hc3
      refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [hs]
        exact hc1
      · exact hc3.inv_right
      · rw [hs]
        exact hc2.inv_right
      · show S.ext X (S.sig r i.val) * X (S.expand r)[i] *
          ((((S.expand r).take (i.val + 1)).map X).prod)⁻¹ = j ^ (0 : ZMod m).val
        rw [hs, List.take_succ_eq_append_getElem i.2, List.map_append, List.prod_append,
          ZMod.val_zero, pow_zero]
        simp
    · refine (LinCons.holds_tri _ _ _ _ _ _).mpr
        ⟨(Commute.refl _).inv_left, Commute.one_right _, Commute.one_right _, ?_⟩
      show (((((S.expand r).take (i.val + 1)).map X).prod)⁻¹ *
        (((S.expand r).take (i.val + 1)).map X).prod) * 1 = j ^ (0 : ZMod m).val
      rw [inv_mul_cancel, mul_one, ZMod.val_zero, pow_zero]
    · refine (LinCons.holds_tri _ _ _ _ _ _).mpr
        ⟨Commute.one_right _, Commute.one_left _, Commute.one_right _, ?_⟩
      show S.ext X (S.sig r (S.expand r).length) * 1 * 1 = _
      rw [mul_one, mul_one, S.ext_sig X r le_rfl, List.take_length, cast_rhs_val S hm hq hqm,
        pow_mul, ← h.prod_row r, rowProd, expand]
      exact prod_flatMap_replicate X (S.row r)
  · rcases S.mem_varCons hv with ⟨i, rfl | rfl⟩ | rfl
    · have hs := S.ext_sig' X v (i := i.val) i.2.le
      refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [hs]
        exact (Commute.refl _).pow_left _
      · exact ((Commute.refl _).pow_right _).inv_right
      · rw [hs]
        exact ((Commute.refl _).pow_pow _ _).inv_right
      · show S.ext X (S.sig' v i.val) * X v * (X v ^ (i.val + 1))⁻¹ = j ^ (0 : ZMod m).val
        rw [hs, ← pow_succ, mul_inv_cancel, ZMod.val_zero, pow_zero]
    · refine (LinCons.holds_tri _ _ _ _ _ _).mpr
        ⟨(Commute.refl _).inv_left, Commute.one_right _, Commute.one_right _, ?_⟩
      show (X v ^ (i.val + 1))⁻¹ * X v ^ (i.val + 1) * 1 = j ^ (0 : ZMod m).val
      rw [inv_mul_cancel, mul_one, ZMod.val_zero, pow_zero]
    · refine (LinCons.holds_tri _ _ _ _ _ _).mpr
        ⟨Commute.one_right _, Commute.one_left _, Commute.one_right _, ?_⟩
      show S.ext X (S.sig' v q) * 1 * 1 = j ^ (0 : ZMod m).val
      rw [mul_one, mul_one, S.ext_sig' X v le_rfl, h.pow_X, ZMod.val_zero, pow_zero]

theorem extend (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) (X : S.V → G) (j : G)
    (h : S.IsSol X (j ^ (m / q))) :
    (∀ v, S.ext X v ^ m = 1) ∧ ∀ c ∈ (linOf m S).cons, c.Holds (S.ext X) j := by
  have hexp : ∀ r : S.R, ∀ n, ∀ v ∈ (S.expand r).take n, ∃ x ∈ S.row r, x.1 = v :=
    fun r n v hv => S.expand_mem (List.mem_of_mem_take hv)
  have hpowl : ∀ r : S.R, ∀ n, ((((S.expand r).take n).map X).prod) ^ q = 1 := by
    intro r n
    refine list_prod_pow_eq_one q _ ?_ fun g hg => ?_
    · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      obtain ⟨x, hx, rfl⟩ := hexp r n u hu
      obtain ⟨y, hy, rfl⟩ := hexp r n v hv
      exact h.comm_row r x hx y hy
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hg
      exact h.pow_X u
  refine ⟨fun v => ?_, fun c hc => S.extend_holds hm hq hqm X j h c hc⟩
  refine pow_eq_one_of_dvd hqm ?_
  cases v with
  | base v => exact h.pow_X v
  | o => exact one_pow _
  | pr x =>
    obtain ⟨r, ii⟩ := x
    have hab := h.comm_row r _ (getElem_fin_mem _ ii.1.1) _ (getElem_fin_mem _ ii.1.2)
    show ((X (S.row r)[ii.1.1].1 * X (S.row r)[ii.1.2].1)⁻¹) ^ q = 1
    rw [inv_pow, hab.mul_pow, h.pow_X, h.pow_X, one_mul, inv_one]
  | sm x =>
    obtain ⟨r, i⟩ := x
    exact hpowl r _
  | ng x =>
    obtain ⟨r, i⟩ := x
    show ((((S.expand r).take (i.val + 1)).map X).prod)⁻¹ ^ q = 1
    rw [inv_pow, hpowl, inv_one]
  | sm' v i =>
    show (X v ^ (i.val + 1)) ^ q = 1
    rw [← pow_mul, mul_comm, pow_mul, h.pow_X, one_pow]
  | ng' v i =>
    show ((X v ^ (i.val + 1))⁻¹) ^ q = 1
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, h.pow_X, one_pow, inv_one]

end Extend

end LinSys

theorem ω_pow_div {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) :
    ω m ^ (m / q) = ω q := by
  obtain ⟨k, rfl⟩ := hqm
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.mul_div_cancel_left _ hq, ω, ω, ← Complex.exp_nat_mul]
  congr 1
  rw [Nat.cast_mul, ← mul_div_assoc, mul_comm (q : ℂ) (k : ℂ), mul_div_mul_left _ _ hk']

theorem ωU_pow_div {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ωU m H ^ (m / q) = ωU q H := by
  refine Subtype.ext ?_
  rw [ωU_pow_coe, ω_pow_div hm hq hqm]
  rfl

theorem ωU_pow_self {m : ℕ} (hm : 0 < m) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : ωU m H ^ m = 1 := by
  refine Subtype.ext ?_
  rw [ωU_pow_coe, (ω_prim hm).pow_eq_one, one_smul]
  rfl

theorem ωU_central {m : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : unitary (H →L[ℂ] H)) : Commute u (ωU m H) := by
  show u * ωU m H = ωU m H * u
  refine Subtype.ext ?_
  show (u : H →L[ℂ] H) * (ω m • 1) = (ω m • 1) * (u : H →L[ℂ] H)
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem linOf_opSol_iff {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) (S : LinSys q)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∃ Y : (linOf m S).V → unitary (H →L[ℂ] H), (linOf m S).IsOpSol Y) ↔
      ∃ X : S.V → unitary (H →L[ℂ] H), S.IsSol X (ωU q H) := by
  constructor
  · rintro ⟨Y, hY⟩
    refine ⟨fun v => Y (LVar.base v), ?_⟩
    have := S.restrict hm hq hqm Y (ωU m H) hY.2 (ωU_pow_self hm H) (fun v => ωU_central H _)
    rwa [ωU_pow_div hm hq hqm] at this
  · rintro ⟨X, hX⟩
    rw [← ωU_pow_div hm hq hqm] at hX
    exact ⟨S.ext X, S.extend hm hq hqm X (ωU m H) hX⟩

theorem linOf_hasOpSol_iff {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) (S : LinSys q) :
    (linOf m S).HasOpSol ↔ S.HasOpSol := by
  constructor
  · rintro ⟨H, i1, i2, i3, i4, Y, hY⟩
    exact ⟨H, i1, i2, i3, i4, (linOf_opSol_iff hm hq hqm S H).mp ⟨Y, hY⟩⟩
  · rintro ⟨H, i1, i2, i3, i4, X, hX⟩
    exact ⟨H, i1, i2, i3, i4, (linOf_opSol_iff hm hq hqm S H).mpr ⟨X, hX⟩⟩

theorem linOf_hasFinOpSol_iff {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m)
    (S : LinSys q) : (linOf m S).HasFinOpSol ↔ S.HasFinOpSol := by
  constructor
  · rintro ⟨H, i1, i2, i3, i5, i4, Y, hY⟩
    exact ⟨H, i1, i2, i3, i5, i4, (linOf_opSol_iff hm hq hqm S H).mp ⟨Y, hY⟩⟩
  · rintro ⟨H, i1, i2, i3, i5, i4, X, hX⟩
    exact ⟨H, i1, i2, i3, i5, i4, (linOf_opSol_iff hm hq hqm S H).mpr ⟨X, hX⟩⟩

theorem toLin_hasOpSol_iff {m : ℕ} (h3 : 3 ≤ m) (P : FinPres) (w : Word P.n) :
    (toLin m P w).HasOpSol ↔ (reduce (Nat.minFac m) P w).HasOpSol :=
  linOf_hasOpSol_iff (by omega) (Nat.minFac_pos m) (Nat.minFac_dvd m) _

theorem toLin_hasFinOpSol_iff {m : ℕ} (h3 : 3 ≤ m) (P : FinPres) (w : Word P.n) :
    (toLin m P w).HasFinOpSol ↔ (reduce (Nat.minFac m) P w).HasFinOpSol :=
  linOf_hasFinOpSol_iff (by omega) (Nat.minFac_pos m) (Nat.minFac_dvd m) _

end B0040
