module

public import B0040.Main.LinM
public import B0040.CubeSystem.Filtration

@[expose] public section

namespace B0040

open scoped commutatorElement

theorem ite_comm_eq {α β : Type*} [DecidableEq α] (a b : α) (x y : β) :
    (if a = b then x else y) = (if b = a then x else y) := by
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

section Coeff

variable {V : Type} [Fintype V] [DecidableEq V] {G : Type*} [Group G] {m : ℕ}

omit [DecidableEq V] in
theorem allList_nodup :
    ((List.finRange (Fintype.card V)).map (Fintype.equivFin V).symm).Nodup :=
  (List.nodup_finRange _).map (Fintype.equivFin V).symm.injective

omit [DecidableEq V] in
theorem mem_allList (v : V) :
    v ∈ (List.finRange (Fintype.card V)).map (Fintype.equivFin V).symm :=
  List.mem_map.mpr ⟨Fintype.equivFin V v, List.mem_finRange _, by simp⟩

theorem prod_coeff_zero (Y : V → G) (x : V) :
    ((List.finRange (Fintype.card V)).map fun j =>
      Y ((Fintype.equivFin V).symm j) ^ (LinCons.zero (m := m) x).coeff
        ((Fintype.equivFin V).symm j)).prod = Y x := by
  have e : ((List.finRange (Fintype.card V)).map fun j =>
      Y ((Fintype.equivFin V).symm j) ^ (LinCons.zero (m := m) x).coeff
        ((Fintype.equivFin V).symm j)) =
      ((List.finRange (Fintype.card V)).map (Fintype.equivFin V).symm).map
        fun v => Y v ^ (if v = x then (1 : ℤ) else 0) := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, LinCons.coeff]
    rw [ite_comm_eq]
  rw [e, list_prod_single Y x 1 _ allList_nodup (mem_allList x), zpow_one]

theorem prod_coeff_tri (Y : V → G) (x y z : V) (c : ZMod m) (hxy : Commute (Y x) (Y y))
    (hyz : Commute (Y y) (Y z)) (hxz : Commute (Y x) (Y z)) :
    ((List.finRange (Fintype.card V)).map fun j =>
      Y ((Fintype.equivFin V).symm j) ^ (LinCons.tri x y z c).coeff
        ((Fintype.equivFin V).symm j)).prod = Y x * Y y * Y z := by
  set L := (List.finRange (Fintype.card V)).map (Fintype.equivFin V).symm with hL
  let f : V → G := fun v => if v = x ∨ v = y ∨ v = z then Y v else 1
  have hf1 : ∀ a, f a = if a = x ∨ a = y ∨ a = z then Y a else 1 := fun a => rfl
  have hfx : f x = Y x := by rw [hf1, ite_eq_left (Or.inl rfl)]
  have hfy : f y = Y y := by rw [hf1, ite_eq_left (Or.inr (Or.inl rfl))]
  have hfz : f z = Y z := by rw [hf1, ite_eq_left (Or.inr (Or.inr rfl))]
  have key : ∀ a, a = x ∨ a = y ∨ a = z → ∀ b, b = x ∨ b = y ∨ b = z →
      Commute (Y a) (Y b) := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl)
    all_goals first
      | exact Commute.refl _
      | exact hxy
      | exact hxy.symm
      | exact hyz
      | exact hyz.symm
      | exact hxz
      | exact hxz.symm
  have hcomm : ∀ a b, Commute (f a) (f b) := by
    intro a b
    rw [hf1 a, hf1 b]
    split_ifs with ha hb hb
    · exact key a ha b hb
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _
  have pt : ∀ v, Y v ^ (LinCons.tri x y z c).coeff v = f v ^ ((if v = x then (1 : ℤ) else 0) +
      (if v = y then 1 else 0) + (if v = z then 1 else 0)) := by
    intro v
    simp only [LinCons.coeff]
    rw [ite_comm_eq x v, ite_comm_eq y v, ite_comm_eq z v, hf1 v]
    by_cases h : v = x ∨ v = y ∨ v = z
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, one_zpow]
      push Not at h
      rw [ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2]
      simp
  have e : ((List.finRange (Fintype.card V)).map fun j =>
      Y ((Fintype.equivFin V).symm j) ^ (LinCons.tri x y z c).coeff
        ((Fintype.equivFin V).symm j)) =
      L.map fun v => f v ^ ((if v = x then (1 : ℤ) else 0) + (if v = y then 1 else 0) +
        (if v = z then 1 else 0)) := by
    rw [hL, List.map_map]
    exact List.map_congr_left fun j _ => pt _
  rw [e, ← list_prod_mul_comm f hcomm, ← list_prod_mul_comm f hcomm,
    list_prod_single f x 1 L allList_nodup (mem_allList x),
    list_prod_single f y 1 L allList_nodup (mem_allList y),
    list_prod_single f z 1 L allList_nodup (mem_allList z), zpow_one, zpow_one, zpow_one,
    hfx, hfy, hfz]

omit [Fintype V] in
theorem coeff_tri_x (x y z : V) (c : ZMod m) : (LinCons.tri x y z c).coeff x ≠ 0 := by
  simp only [LinCons.coeff]
  split_ifs <;> omega

omit [Fintype V] in
theorem coeff_tri_y (x y z : V) (c : ZMod m) : (LinCons.tri x y z c).coeff y ≠ 0 := by
  simp only [LinCons.coeff]
  split_ifs <;> omega

omit [Fintype V] in
theorem coeff_tri_z (x y z : V) (c : ZMod m) : (LinCons.tri x y z c).coeff z ≠ 0 := by
  simp only [LinCons.coeff]
  split_ifs <;> omega

end Coeff

namespace LinList

variable {m : ℕ} (L : LinList m)

theorem coeff_ne_zero_mem {c : LinCons L.V m} {v : L.V} (h : c.coeff v ≠ 0) :
    match c with
    | .zero x => v = x
    | .tri x y z _ => v = x ∨ v = y ∨ v = z := by
  cases c with
  | zero x =>
    simp only [LinCons.coeff] at h
    by_contra hv
    exact h (ite_eq_right (Ne.symm hv))
  | tri x y z c =>
    simp only [LinCons.coeff] at h
    by_contra hv
    push Not at hv
    apply h
    rw [ite_eq_right (Ne.symm hv.1), ite_eq_right (Ne.symm hv.2.1),
      ite_eq_right (Ne.symm hv.2.2)]
    rfl

theorem holds_comm {G : Type*} [Group G] {Y : L.V → G} {j : G} {c : LinCons L.V m}
    (hc : c.Holds Y j) {a b : L.V} (ha : c.coeff a ≠ 0) (hb : c.coeff b ≠ 0) :
    Commute (Y a) (Y b) := by
  have ma := L.coeff_ne_zero_mem ha
  have mb := L.coeff_ne_zero_mem hb
  cases c with
  | zero x =>
    simp only at ma mb
    rw [ma, mb]
  | tri x y z c =>
    obtain ⟨h1, h2, h3, -⟩ := (LinCons.holds_tri _ _ _ _ _ _).mp hc
    simp only at ma mb
    rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl
    all_goals first
      | exact Commute.refl _
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact h3
      | exact h3.symm

theorem holds_prod {G : Type*} [Group G] {Y : L.V → G} {j : G} {c : LinCons L.V m}
    (hc : c.Holds Y j) :
    ((List.finRange (Fintype.card L.V)).map fun i =>
      Y ((Fintype.equivFin L.V).symm i) ^ c.coeff ((Fintype.equivFin L.V).symm i)).prod =
      j ^ c.rhs := by
  cases c with
  | zero x =>
    rw [prod_coeff_zero]
    simp only [LinCons.rhs, zpow_zero]
    exact hc
  | tri x y z c =>
    obtain ⟨h1, h2, h3, h4⟩ := (LinCons.holds_tri _ _ _ _ _ _).mp hc
    rw [prod_coeff_tri Y x y z c h1 h2 h3, h4]
    simp [LinCons.rhs]

theorem rep_rels {H : Type*} [Group H] (Y : L.V → H) (u : H) (hY : ∀ v, Y v ^ m = 1)
    (hu : u ^ m = 1) (huc : ∀ v, Commute (Y v) u) (hc : ∀ c ∈ L.cons, c.Holds Y u) :
    ∀ r ∈ IntSys.rels m L.denseA L.denseB, FreeGroup.lift
      (fun o : Option (Fin (Fintype.card L.V)) => Option.elim o u
        fun j => Y ((Fintype.equivFin L.V).symm j)) r = 1 := by
  rintro _ ((((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨i, j, l, hj, hl, rfl⟩) | ⟨i, rfl⟩)
  · simpa using hu
  · simpa using hY _
  · simpa [commutatorElement_eq_one_iff_commute] using huc _
  · rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_commute]
    exact L.holds_comm (hc _ (getElem_fin_mem _ i)) hj hl
  · rw [map_mul, map_inv, mul_inv_eq_one, map_list_prod, map_zpow, List.map_map,
      FreeGroup.lift_apply_of]
    have h := L.holds_prod (hc _ (getElem_fin_mem _ i))
    refine Eq.trans ?_ h
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, map_zpow, FreeGroup.lift_apply_of, Option.elim]
    rfl

theorem holds_intSys {c : LinCons L.V m} (hc : c ∈ L.cons) :
    c.Holds (fun v => (PresentedGroup.of (some (Fintype.equivFin L.V v)) :
      IntSys.Γ m L.denseA L.denseB)) (IntSys.J m L.denseA L.denseB) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  set Yg : L.V → IntSys.Γ m L.denseA L.denseB :=
    fun v => PresentedGroup.of (some (Fintype.equivFin L.V v)) with hYg
  have hrow : ((List.finRange (Fintype.card L.V)).map fun j =>
      Yg ((Fintype.equivFin L.V).symm j) ^ L.cons[i].coeff ((Fintype.equivFin L.V).symm j)).prod =
      IntSys.J m L.denseA L.denseB ^ L.cons[i].rhs := by
    have h := IntSys.row_rel m L.denseA L.denseB ⟨i, hi⟩
    simpa [hYg, LinList.denseA, LinList.denseB] using h
  have hcomm : ∀ a b : L.V, L.cons[i].coeff a ≠ 0 → L.cons[i].coeff b ≠ 0 →
      Commute (Yg a) (Yg b) := by
    intro a b ha hb
    exact IntSys.comm_rel m L.denseA L.denseB (i := ⟨i, hi⟩) (j := Fintype.equivFin L.V a)
      (l := Fintype.equivFin L.V b) (by simpa [LinList.denseA] using ha)
      (by simpa [LinList.denseA] using hb)
  generalize L.cons[i] = c at hrow hcomm ⊢
  cases c with
  | zero x =>
    show Yg x = 1
    rw [prod_coeff_zero] at hrow
    simpa [LinCons.rhs] using hrow
  | tri x y z c =>
    have h1 := hcomm x y (coeff_tri_x x y z c) (coeff_tri_y x y z c)
    have h2 := hcomm y z (coeff_tri_y x y z c) (coeff_tri_z x y z c)
    have h3 := hcomm x z (coeff_tri_x x y z c) (coeff_tri_z x y z c)
    refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨h1, h2, h3, ?_⟩
    rw [prod_coeff_tri Yg x y z c h1 h2 h3] at hrow
    rw [hrow]
    simp [LinCons.rhs]

end LinList

theorem orderOf_ωU {m : ℕ} (hm : 0 < m) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] : orderOf (ωU m H) = m := by
  rw [orderOf_eq_iff hm]
  refine ⟨ωU_pow_self hm H, fun k hk hk0 h => ?_⟩
  have e2 := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) h
  change ((ωU m H ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1 at e2
  rw [ωU_pow_coe] at e2
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have e3 : ω m ^ k • v = v := congrArg (fun f : H →L[ℂ] H => f v) e2
  have e4 : (ω m ^ k - 1) • v = 0 := by rw [sub_smul, one_smul, e3, sub_self]
  rcases smul_eq_zero.mp e4 with h1 | h1
  · exact (ω_prim hm).pow_ne_one_of_pos_of_lt (by omega) hk (sub_eq_zero.mp h1)
  · exact hv h1

theorem lin_orderOf_J {m : ℕ} (hm : 0 < m) (L : LinList m) (h : L.HasOpSol) :
    orderOf (IntSys.J m L.denseA L.denseB) = m := by
  obtain ⟨H, _, _, _, _, Y, hY1, hY2⟩ := h
  have hrels := L.rep_rels Y (ωU m H) hY1 (ωU_pow_self hm H) (fun v => ωU_central H _) hY2
  have hφ : PresentedGroup.toGroup hrels (IntSys.J m L.denseA L.denseB) = ωU m H :=
    PresentedGroup.toGroup.of hrels
  have h1 : orderOf (IntSys.J m L.denseA L.denseB) ∣ m :=
    orderOf_dvd_of_pow_eq_one (IntSys.pow_J m _ _)
  have h2 : m ∣ orderOf (IntSys.J m L.denseA L.denseB) := by
    have := orderOf_map_dvd (PresentedGroup.toGroup hrels) (IntSys.J m L.denseA L.denseB)
    rwa [hφ, orderOf_ωU hm H] at this
  exact Nat.dvd_antisymm h1 h2

theorem lin_hom {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hqm : q ∣ m) (S : LinSys q) :
    ∃ f : S.Γ →* IntSys.Γ m (linOf m S).denseA (linOf m S).denseB,
      f S.J = IntSys.J m (linOf m S).denseA (linOf m S).denseB ^ (m / q) := by
  have hsol := S.restrict hm hq hqm
    (fun v => (PresentedGroup.of (some (Fintype.equivFin (linOf m S).V v)) :
      IntSys.Γ m (linOf m S).denseA (linOf m S).denseB))
    (IntSys.J m (linOf m S).denseA (linOf m S).denseB) (fun c hc => (linOf m S).holds_intSys hc)
    (IntSys.pow_J m _ _) (fun v => IntSys.comm_J m _ _ _)
  exact ⟨S.lift hsol, S.lift_J hsol⟩

end B0040
