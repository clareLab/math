module

public import B0040.CubeSystem.Filtration
public import B0040.Basic.Elementary

@[expose] public section

namespace B0040

open scoped commutatorElement

variable {D K : Type*} [Fintype D] [DecidableEq D] [Ring K]

theorem xg_zpow {i j : D} (h : i ≠ j) (u : K) (n : ℤ) : xg i j u ^ n = xg i j (n • u) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, xg_pow h, natCast_zsmul]
  | negSucc n => rw [zpow_negSucc, xg_pow h, xg_inv h, negSucc_zsmul]

theorem commute_one_add' {R : Type*} [Ring R] {X Y : R} (hxy : X * Y = 0) (hyx : Y * X = 0) :
    (1 + X) * (1 + Y) = (1 + Y) * (1 + X) := by
  simp only [add_mul, mul_add, one_mul, mul_one, hxy, hyx, add_zero]
  abel

theorem commute_one_add {R : Type*} [Ring R] {x1 x2 y1 y2 : R} (h12 : x1 * x2 = 0)
    (k12 : y1 * y2 = 0) (hxy : (x1 + x2) * (y1 + y2) = 0) (hyx : (y1 + y2) * (x1 + x2) = 0) :
    (1 + x1) * (1 + x2) * ((1 + y1) * (1 + y2)) =
      (1 + y1) * (1 + y2) * ((1 + x1) * (1 + x2)) := by
  have e1 : (1 + x1) * (1 + x2) = 1 + (x1 + x2) := by
    simp only [add_mul, mul_add, one_mul, mul_one, h12, add_zero]
    abel
  have e2 : (1 + y1) * (1 + y2) = 1 + (y1 + y2) := by
    simp only [add_mul, mul_add, one_mul, mul_one, k12, add_zero]
    abel
  rw [e1, e2]
  exact commute_one_add' hxy hyx

variable {p : ℕ}

theorem arr_ne (e : Arr p) : e.1.1 ≠ e.1.2 := ne_of_card_ne (by have := e.2; omega)

theorem tri_commute (t : Tri p) :
    Commute (xg t.ao.1.1 t.ao.1.2 (1 : ZMod p) * xg t.ab.1.1 t.ab.1.2 1)
      (xg t.od.1.1 t.od.1.2 1 * (xg t.bd.1.1 t.bd.1.2 1)⁻¹) := by
  obtain ⟨⟨a, b, d⟩, hab, hbd, hbo⟩ := t
  dsimp only at hab hbd hbo
  have hoc : (o p (a.card + 1)).card = a.card + 1 := card_o (by have := card_le_p d; omega)
  show xg a (o p (a.card + 1)) (1 : ZMod p) * xg a b 1 * (xg (o p (a.card + 1)) d 1 *
      (xg b d 1)⁻¹) = xg (o p (a.card + 1)) d 1 * (xg b d 1)⁻¹ *
      (xg a (o p (a.card + 1)) 1 * xg a b 1)
  have hao : a ≠ o p (a.card + 1) := ne_of_card_ne (by omega)
  have hab' : a ≠ b := ne_of_card_ne (by omega)
  have hod : o p (a.card + 1) ≠ d := ne_of_card_ne (by omega)
  have hbd' : b ≠ d := ne_of_card_ne (by omega)
  have hda : d ≠ a := ne_of_card_ne (by omega)
  rw [xg_inv hbd']
  refine Units.ext ?_
  simp only [Units.val_mul, coe_xg hao, coe_xg hab', coe_xg hod, coe_xg hbd', xm]
  refine commute_one_add (Matrix.single_mul_single_of_ne 1 a _ a (Ne.symm hao) 1)
    (Matrix.single_mul_single_of_ne 1 _ d b (Ne.symm hbd') (-1)) ?_ ?_
  · rw [add_mul, mul_add, mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne 1 a _ b (Ne.symm hbo) (-1),
      Matrix.single_mul_single_of_ne 1 a b _ hbo 1, Matrix.single_mul_single_same, mul_one,
      one_mul, add_zero, zero_add, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
  · simp only [add_mul, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ hda, add_zero]

theorem pi_rels : ∀ r ∈ gRels p,
    FreeGroup.lift (fun e : Arr p => xg e.1.1 e.1.2 (1 : ZMod p)) r = 1 := by
  rintro _ ((⟨e, rfl⟩ | ⟨e, e', h, rfl⟩) | ⟨t, rfl⟩)
  · rw [map_pow, FreeGroup.lift_apply_of, xg_pow (K := ZMod p) (arr_ne e), nsmul_eq_mul,
      mul_one, ZMod.natCast_self, xg_zero]
  · rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_commute]
    exact xg_commute (arr_ne e) (arr_ne e') (not_or.mp h).1 (Ne.symm (not_or.mp h).2) 1 1
  · simp only [map_commutatorElement, map_mul, map_inv, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_commute]
    exact tri_commute t

def piHom (p : ℕ) : G p →* GL (Co p) (ZMod p) := PresentedGroup.toGroup pi_rels

theorem piHom_y (e : Arr p) : piHom p (y e) = xg e.1.1 e.1.2 1 := PresentedGroup.toGroup.of _

theorem piHom_Y (hp : 3 ≤ p) : ∀ n, ∀ a b : Co p, b.card = a.card + n + 1 →
    piHom p (Y a b) = xg a b 1
  | 0, a, b, h => by rw [Y_arr (by omega), piHom_y]
  | n + 1, a, b, h => by
    have hc : (o p (a.card + 1)).card = a.card + 1 := card_o (by have := card_le_p b; omega)
    rw [Y_eq (by omega), map_commutatorElement, piHom_Y hp 0 a _ (by omega),
      piHom_Y hp n _ b (by omega), xg_comm (ne_of_card_ne (by omega)) (ne_of_card_ne (by omega))
      (ne_of_card_ne (by omega)), mul_one]

def filtGL (p k : ℕ) : Submonoid (GL (Co p) (ZMod p)) where
  carrier := {g | ∀ x y : Co p, y.card ≤ x.card + k →
    (g : Matrix (Co p) (Co p) (ZMod p)) x y = if x = y then 1 else 0}
  one_mem' := by
    intro x y _
    simp [Matrix.one_apply]
  mul_mem' := by
    intro g h hg hh x y hxy
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [hg x x (by omega), hh x y hxy]
      simp
    · intro z _ hzx
      by_cases hz : z.card ≤ x.card + k
      · rw [hg x z hz]
        simp [Ne.symm hzx]
      · rw [hh z y (by omega)]
        simp [ne_of_card_ne (show z.card ≠ y.card by omega)]
    · intro hx
      exact absurd (Finset.mem_univ x) hx

theorem xg_mem_filtGL {k : ℕ} {a b : Co p} (h : a.card + k < b.card) (t : ZMod p) :
    xg a b t ∈ filtGL p k := by
  intro x y hxy
  rw [coe_xg (ne_of_card_ne (by omega)), xm, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  have h' : ¬ (a = x ∧ b = y) := by
    rintro ⟨rfl, rfl⟩
    omega
  simp [h']

theorem xg_entry {k : ℕ} {a b c d : Co p} (h : a.card + k < b.card) (hcd : d.card = c.card + k + 1)
    (t : ZMod p) : (xg a b t : Matrix (Co p) (Co p) (ZMod p)) c d =
      if a = c ∧ b = d then t else 0 := by
  rw [coe_xg (ne_of_card_ne (by omega)), xm, Matrix.add_apply, Matrix.one_apply_ne
    (ne_of_card_ne (by omega)), zero_add, Matrix.single_apply]

theorem entry_mul {k : ℕ} {g h : GL (Co p) (ZMod p)} (hg : g ∈ filtGL p k) (hh : h ∈ filtGL p k)
    {a b : Co p} (hab : b.card = a.card + k + 1) :
    ((g * h : GL (Co p) (ZMod p)) : Matrix (Co p) (Co p) (ZMod p)) a b =
      (g : Matrix (Co p) (Co p) (ZMod p)) a b + (h : Matrix (Co p) (Co p) (ZMod p)) a b := by
  rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_add a b (ne_of_card_ne (by omega))]
  · rw [hg a a (by omega), hh b b (by omega)]
    simp [add_comm]
  · rintro z ⟨hza, hzb⟩
    by_cases hz : z.card ≤ a.card + k
    · rw [hg a z hz]
      simp [Ne.symm hza]
    · rw [hh z b (by omega)]
      simp [hzb]

theorem entry_list_prod {k : ℕ} {a b : Co p} (hab : b.card = a.card + k + 1) :
    ∀ l : List (GL (Co p) (ZMod p)), (∀ g ∈ l, g ∈ filtGL p k) →
      (l.prod : Matrix (Co p) (Co p) (ZMod p)) a b =
        (l.map fun g : GL (Co p) (ZMod p) => (g : Matrix (Co p) (Co p) (ZMod p)) a b).sum
  | [], _ => by
    simp [Matrix.one_apply_ne (ne_of_card_ne (show a.card ≠ b.card by omega))]
  | g :: l, hl => by
    rw [List.prod_cons, entry_mul (hl g List.mem_cons_self)
      (list_prod_mem fun x hx => hl x (List.mem_cons_of_mem g hx)) hab,
      entry_list_prod hab l fun x hx => hl x (List.mem_cons_of_mem g hx), List.map_cons,
      List.sum_cons]

theorem piHom_mem_filtGL (hp : 3 ≤ p) {m : ℕ} (hm : 1 ≤ m) {g : G p} (hg : g ∈ filtG p m) :
    piHom p g ∈ filtGL p (m - 1) := by
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨a, b, hab, hm', rfl⟩ := hx
    rw [piHom_Y hp (b.card - a.card - 1) a b (by omega)]
    exact xg_mem_filtGL (by omega) 1
  | inv_mem x hx =>
    obtain ⟨a, b, hab, hm', rfl⟩ := hx
    rw [map_inv, piHom_Y hp (b.card - a.card - 1) a b (by omega),
      xg_inv (ne_of_card_ne (by omega))]
    exact xg_mem_filtGL (by omega) _
  | one =>
    rw [map_one]
    exact one_mem _
  | mul x z _ _ hx hz =>
    rw [map_mul]
    exact mul_mem hx hz

theorem piHom_prodY (hp : 3 ≤ p) {m : ℕ} (hm : 1 ≤ m) (t : PL p m → ℤ) :
    piHom p (prodY m t) = ((Finset.univ : Finset (PL p m)).toList.map
      fun e => xg e.1.1 e.1.2 ((t e : ℤ) : ZMod p)).prod := by
  rw [prodY, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  have h := e.2
  rw [Function.comp_apply, map_zpow, piHom_Y hp (m - 1) _ _ (by omega),
    xg_zpow (ne_of_card_ne (by omega)), zsmul_eq_mul, mul_one]

theorem prodY_entry (hp : 3 ≤ p) {m : ℕ} (hm : 1 ≤ m) (t : PL p m → ℤ) (e₀ : PL p m) :
    (piHom p (prodY m t) : Matrix (Co p) (Co p) (ZMod p)) e₀.1.1 e₀.1.2 =
      ((t e₀ : ℤ) : ZMod p) := by
  have h0 := e₀.2
  rw [piHom_prodY hp hm, entry_list_prod (k := m - 1) (by omega)]
  · rw [List.map_map, Finset.sum_map_toList, Finset.sum_eq_single e₀]
    · rw [Function.comp_apply, xg_entry (k := m - 1) (by omega) (by omega)]
      simp
    · intro e _ he
      have h1 := e.2
      have hne : ¬ (e.1.1 = e₀.1.1 ∧ e.1.2 = e₀.1.2) := fun h' =>
        he (Subtype.ext (Prod.ext h'.1 h'.2))
      rw [Function.comp_apply, xg_entry (k := m - 1) (by omega) (by omega)]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ e₀) h
  · intro g hg
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
    have := e.2
    exact xg_mem_filtGL (by omega) _

theorem piHom_injective (hp : 3 ≤ p) : Function.Injective (piHom p) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have key : ∀ m, 1 ≤ m → m ≤ p + 1 → g ∈ filtG p m := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [filtG_top]
        exact Subgroup.mem_top g
      · obtain ⟨t, ht⟩ := filtG_rep hp hm (ih hm (by omega))
        have hk : piHom p (g * (prodY m t)⁻¹) ∈ filtGL p m := piHom_mem_filtGL hp (by omega) ht
        have hP : piHom p (prodY m t) ∈ filtGL p (m - 1) := by
          refine piHom_mem_filtGL hp hm ?_
          rw [prodY]
          refine list_prod_mem fun x hx => ?_
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
          exact zpow_mem (Y_mem_filtG (by have := e.2; omega) (by have := e.2; omega)) _
        have ht0 : ∀ e : PL p m, ((t e : ℤ) : ZMod p) = 0 := by
          intro e
          have he := e.2
          have h1 := entry_mul (k := m - 1) (a := e.1.1) (b := e.1.2)
            (fun x y hxy => hk x y (by omega)) hP (by omega)
          have hne : e.1.1 ≠ e.1.2 := ne_of_card_ne (by omega)
          rw [← map_mul, inv_mul_cancel_right, hg, Units.val_one, Matrix.one_apply_ne hne,
            hk e.1.1 e.1.2 (by omega), prodY_entry hp hm] at h1
          simpa [hne] using h1.symm
        have hY1 : prodY m t = 1 := by
          rw [prodY]
          refine List.prod_eq_one fun x hx => ?_
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
          obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t e) p).mp (ht0 e)
          rw [hc, zpow_mul, zpow_natCast, Y_pow hp (by have := e.2; omega), one_zpow]
        rw [hY1, inv_one, mul_one] at ht
        exact ht
  have h := key (p + 1) (by omega) le_rfl
  rwa [filtG_bot, Subgroup.mem_bot] at h

theorem toGroup_mk {α H : Type*} [Group H] {f : α → H} {rels : Set (FreeGroup α)}
    (h : ∀ r ∈ rels, FreeGroup.lift f r = 1) (x : FreeGroup α) :
    PresentedGroup.toGroup h (PresentedGroup.mk rels x) = FreeGroup.lift f x := by
  have e : (PresentedGroup.toGroup h).comp (PresentedGroup.mk rels) = FreeGroup.lift f :=
    FreeGroup.ext_hom _ _ fun a => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact PresentedGroup.toGroup.of h
  exact DFunLike.congr_fun e x

theorem rels_of {H : Type*} [Group H] {η : Arr p → H} (h0 : ∀ e, η e ^ p = 1)
    (h1 : ∀ e e' : Arr p, ¬ Adjacent e.1 e'.1 → Commute (η e) (η e'))
    (h2 : ∀ t : Tri p, Commute (η t.ao * η t.ab) (η t.od * (η t.bd)⁻¹)) :
    ∀ r ∈ gRels p, FreeGroup.lift η r = 1 := by
  rintro _ ((⟨e, rfl⟩ | ⟨e, e', h, rfl⟩) | ⟨t, rfl⟩)
  · rw [map_pow, FreeGroup.lift_apply_of, h0]
  · rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_commute]
    exact h1 e e' h
  · simp only [map_commutatorElement, map_mul, map_inv, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_commute]
    exact h2 t

theorem lift_eq_of_xg_lift_eq (hp : 3 ≤ p) {H : Type*} [Group H] {η : Arr p → H}
    (hη : ∀ r ∈ gRels p, FreeGroup.lift η r = 1) {u u' : FreeGroup (Arr p)}
    (h : FreeGroup.lift (fun e : Arr p => xg e.1.1 e.1.2 (1 : ZMod p)) u =
      FreeGroup.lift (fun e : Arr p => xg e.1.1 e.1.2 (1 : ZMod p)) u') :
    FreeGroup.lift η u = FreeGroup.lift η u' := by
  have hmk : PresentedGroup.mk (gRels p) u = PresentedGroup.mk (gRels p) u' := by
    apply piHom_injective hp
    rw [piHom, toGroup_mk, toGroup_mk]
    exact h
  rw [← toGroup_mk hη, ← toGroup_mk hη, hmk]

end B0040
