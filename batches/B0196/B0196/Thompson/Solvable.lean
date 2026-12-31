module

public import B0196.Statements.Main
public import B0191.Thompson.Cylinder
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

namespace B0196

open B0191 B0191.Statements Statements

open scoped commutatorElement

noncomputable section

namespace Thompson

def cons (c : Bool) (x : ℕ → Bool) : ℕ → Bool
  | 0 => c
  | i + 1 => x i

@[simp] theorem cons_zero (c : Bool) (x : ℕ → Bool) : cons c x 0 = c := rfl

@[simp] theorem cons_one (c : Bool) (x : ℕ → Bool) : cons c x 1 = x 0 := rfl

@[simp] theorem cons_succ (c : Bool) (x : ℕ → Bool) (i : ℕ) : cons c x (i + 1) = x i := rfl

theorem prefixAppend_cons (c : Bool) (p : List Bool) (y : ℕ → Bool) :
    prefixAppend (c :: p) y = cons c (prefixAppend p y) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [prefixAppend]

theorem exists_eq_cons (x : ℕ → Bool) : ∃ a a' x', x = cons a (cons a' x') :=
  ⟨x 0, x 1, fun i => x (i + 2), funext fun i => by rcases i with _ | _ | i <;> rfl⟩

theorem lex_lt_iff {x y : ℕ → Bool} :
    toLex x < toLex y ↔ ∃ i, (∀ j < i, x j = y j) ∧ x i = false ∧ y i = true := by
  change Pi.Lex (· < ·) (· < ·) x y ↔ _
  refine exists_congr fun i => and_congr Iff.rfl ?_
  generalize x i = a
  generalize y i = b
  cases a <;> cases b <;> simp

theorem cons_lt_cons {c : Bool} {x y : ℕ → Bool} :
    toLex (cons c x) < toLex (cons c y) ↔ toLex x < toLex y := by
  rw [lex_lt_iff, lex_lt_iff]
  constructor
  · rintro ⟨i, h, hx, hy⟩
    cases i with
    | zero =>
      rw [cons_zero] at hx hy
      rw [hx] at hy
      exact absurd hy Bool.false_ne_true
    | succ i => exact ⟨i, fun j hj => h (j + 1) (by omega), hx, hy⟩
  · rintro ⟨i, h, hx, hy⟩
    refine ⟨i + 1, fun j hj => ?_, hx, hy⟩
    cases j with
    | zero => rfl
    | succ j => exact h j (by omega)

theorem cons_false_lt_cons_true (x y : ℕ → Bool) : toLex (cons false x) < toLex (cons true y) :=
  lex_lt_iff.mpr ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), rfl, rfl⟩

theorem not_cons_true_lt_cons_false (x y : ℕ → Bool) :
    ¬ toLex (cons true x) < toLex (cons false y) := by
  rw [lex_lt_iff]
  rintro ⟨i, h, hx, hy⟩
  cases i with
  | zero => simp at hx
  | succ i =>
    have := h 0 (by omega)
    simp at this

theorem prefixAppend_lt_prefixAppend (p : List Bool) {x y : ℕ → Bool} :
    toLex (prefixAppend p x) < toLex (prefixAppend p y) ↔ toLex x < toLex y := by
  induction p with
  | nil => rw [prefixAppend_nil, prefixAppend_nil]
  | cons c p ih => rw [prefixAppend_cons, prefixAppend_cons, cons_lt_cons, ih]

theorem inCylinder_iff {p : List Bool} {x : ℕ → Bool} :
    InCylinder p x ↔ ∀ j (h : j < p.length), x j = p[j] := by
  constructor
  · rintro ⟨y, rfl⟩ j h
    exact prefixAppend_lt y h
  · intro h
    refine ⟨tailSeq p.length x, funext fun i => ?_⟩
    by_cases hi : i < p.length
    · rw [prefixAppend_lt _ hi, h i hi]
    · rw [prefixAppend_ge _ (Nat.le_of_not_lt hi)]
      simp only [tailSeq]
      congr 1
      omega

theorem lt_of_inCylinder_left {p : List Bool} {x y z : ℕ → Bool} (hx : InCylinder p x)
    (hy : ¬ InCylinder p y) (hxy : toLex x < toLex y) (hz : InCylinder p z) :
    toLex z < toLex y := by
  obtain ⟨i, h, h1, h2⟩ := lex_lt_iff.mp hxy
  rw [inCylinder_iff] at hx hz
  have hi : i < p.length := by
    by_contra hi
    exact hy (inCylinder_iff.mpr fun j hj => (h j (by omega)).symm.trans (hx j hj))
  have hzx : ∀ j (hj : j < p.length), z j = x j := fun j hj => (hz j hj).trans (hx j hj).symm
  exact lex_lt_iff.mpr ⟨i, fun j hj => (hzx j (by omega)).trans (h j hj),
    (hzx i hi).trans h1, h2⟩

theorem lt_of_inCylinder_right {p : List Bool} {x y z : ℕ → Bool} (hx : ¬ InCylinder p x)
    (hy : InCylinder p y) (hxy : toLex x < toLex y) (hz : InCylinder p z) :
    toLex x < toLex z := by
  obtain ⟨i, h, h1, h2⟩ := lex_lt_iff.mp hxy
  rw [inCylinder_iff] at hy hz
  have hi : i < p.length := by
    by_contra hi
    exact hx (inCylinder_iff.mpr fun j hj => (h j (by omega)).trans (hy j hj))
  have hzy : ∀ j (hj : j < p.length), z j = y j := fun j hj => (hz j hj).trans (hy j hj).symm
  exact lex_lt_iff.mpr ⟨i, fun j hj => (h j hj).trans (hzy j (by omega)).symm, h1,
    (hzy i hi).trans h2⟩

theorem prefixEmbedding_lt (p : List Bool) {σ : Equiv.Perm (ℕ → Bool)}
    (hσ : ∀ x y : ℕ → Bool, toLex x < toLex y → toLex (σ x) < toLex (σ y))
    (x y : ℕ → Bool) (h : toLex x < toLex y) :
    toLex (prefixEmbedding p σ x) < toLex (prefixEmbedding p σ y) := by
  by_cases hx : InCylinder p x <;> by_cases hy : InCylinder p y
  · obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    rw [prefixEmbedding_prefixAppend, prefixEmbedding_prefixAppend, prefixAppend_lt_prefixAppend]
    exact hσ x' y' ((prefixAppend_lt_prefixAppend p).mp h)
  · rw [prefixEmbedding_of_not σ hy]
    obtain ⟨x', rfl⟩ := hx
    rw [prefixEmbedding_prefixAppend]
    exact lt_of_inCylinder_left (inCylinder_prefixAppend p x') hy h (inCylinder_prefixAppend _ _)
  · rw [prefixEmbedding_of_not σ hx]
    obtain ⟨y', rfl⟩ := hy
    rw [prefixEmbedding_prefixAppend]
    exact lt_of_inCylinder_right hx (inCylinder_prefixAppend p y') h (inCylinder_prefixAppend _ _)
  · rw [prefixEmbedding_of_not σ hx, prefixEmbedding_of_not σ hy]
    exact h

theorem isPrefixReplacement_prefixEmbedding (p : List Bool) {σ : Equiv.Perm (ℕ → Bool)}
    (hσ : IsPrefixReplacement σ) : IsPrefixReplacement (prefixEmbedding p σ) := by
  classical
  obtain ⟨T, hT, hr⟩ := hσ
  let C : List (List Bool × List Bool) := (List.finRange p.length).map fun i =>
    (p.take i.1 ++ [!p[i.1]'i.2], p.take i.1 ++ [!p[i.1]'i.2])
  refine ⟨T.map (fun t => (p ++ t.1, p ++ t.2)) ++ C, fun x => ?_, ?_⟩
  · by_cases hx : InCylinder p x
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨t, ht, w, rfl⟩ := hT y
      exact ⟨(p ++ t.1, p ++ t.2), List.mem_append_left _ (List.mem_map_of_mem ht), w,
        prefixAppend_append p t.1 w⟩
    · have hex : ∃ j, ∃ h : j < p.length, x j ≠ p[j] := by
        by_contra hne
        push Not at hne
        exact hx (inCylinder_iff.mpr hne)
      obtain ⟨hj, hne⟩ := Nat.find_spec hex
      have hmin : ∀ k < Nat.find hex, ∀ hk : k < p.length, x k = p[k] := fun k hk hk' => by
        by_contra hc
        exact Nat.find_min hex hk ⟨hk', hc⟩
      refine ⟨(p.take (Nat.find hex) ++ [!p[Nat.find hex]],
        p.take (Nat.find hex) ++ [!p[Nat.find hex]]), List.mem_append_right _
        (List.mem_map.mpr ⟨⟨Nat.find hex, hj⟩, List.mem_finRange _, rfl⟩), ?_⟩
      refine inCylinder_iff.mpr fun k hk => ?_
      have hlen : (p.take (Nat.find hex)).length = Nat.find hex := by
        rw [List.length_take]
        omega
      simp only [List.length_append, hlen, List.length_singleton] at hk
      by_cases hkj : k < Nat.find hex
      · rw [List.getElem_append_left (by rw [hlen]; exact hkj), List.getElem_take]
        exact hmin k hkj (by omega)
      · obtain rfl : k = Nat.find hex := by omega
        rw [List.getElem_append_right (by rw [hlen])]
        simp only [hlen, Nat.sub_self, List.getElem_singleton]
        revert hne
        generalize x (Nat.find hex) = a
        generalize p[Nat.find hex] = b
        cases a <;> cases b <;> decide
  · intro t ht y
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact replacesPrefix_prefixEmbedding (hr s hs) p y
    · obtain ⟨⟨j, hj⟩, -, rfl⟩ := List.mem_map.mp ht
      refine prefixEmbedding_of_not σ fun hc => ?_
      dsimp only at hc
      have h1 := (inCylinder_iff.mp hc) j hj
      have hlen : (p.take j).length = j := by
        rw [List.length_take]
        omega
      have h2 : prefixAppend (p.take j ++ [!p[j]]) y j = !p[j] := by
        rw [prefixAppend_lt _ (by rw [List.length_append, hlen]; simp)]
        rw [List.getElem_append_right (by rw [hlen])]
        simp [hlen]
      rw [h2] at h1
      revert h1
      generalize p[j] = b
      cases b <;> decide

def xZeroFun (x : ℕ → Bool) : ℕ → Bool :=
  if x 0 then cons true (cons true fun i => x (i + 1))
  else if x 1 then cons true (cons false fun i => x (i + 2)) else cons false fun i => x (i + 2)

def xZeroInvFun (y : ℕ → Bool) : ℕ → Bool :=
  if y 0 then
    (if y 1 then cons true fun i => y (i + 2) else cons false (cons true fun i => y (i + 2)))
  else cons false (cons false fun i => y (i + 1))

def xZero : Equiv.Perm (ℕ → Bool) where
  toFun := xZeroFun
  invFun := xZeroInvFun
  left_inv x := by
    obtain ⟨a, a', x', rfl⟩ := exists_eq_cons x
    funext i
    cases a <;> cases a' <;> rcases i with _ | _ | i <;> simp [xZeroFun, xZeroInvFun]
  right_inv y := by
    obtain ⟨a, a', y', rfl⟩ := exists_eq_cons y
    funext i
    cases a <;> cases a' <;> rcases i with _ | _ | i <;> simp [xZeroFun, xZeroInvFun]

theorem xZero_cons_true (s : ℕ → Bool) : xZero (cons true s) = cons true (cons true s) := by
  simp [xZero, xZeroFun]

theorem xZero_cons_false_true (s : ℕ → Bool) :
    xZero (cons false (cons true s)) = cons true (cons false s) := by
  simp [xZero, xZeroFun]

theorem xZero_cons_false_false (s : ℕ → Bool) :
    xZero (cons false (cons false s)) = cons false s := by
  simp [xZero, xZeroFun]

theorem xZero_lt (x y : ℕ → Bool) (h : toLex x < toLex y) : toLex (xZero x) < toLex (xZero y) := by
  obtain ⟨a, a', x', rfl⟩ := exists_eq_cons x
  obtain ⟨c, c', y', rfl⟩ := exists_eq_cons y
  cases a <;> cases a' <;> cases c <;> cases c' <;>
    simp_all [xZero_cons_true, xZero_cons_false_true, xZero_cons_false_false, cons_lt_cons,
      cons_false_lt_cons_true, not_cons_true_lt_cons_false]

theorem xZero_ne_one : xZero ≠ 1 := by
  intro h
  have := congrFun (congrArg (fun σ : Equiv.Perm (ℕ → Bool) =>
    σ (cons false (cons true fun _ => false))) h) 0
  simp [xZero_cons_false_true] at this

theorem isPrefixReplacement_xZero : IsPrefixReplacement xZero := by
  refine ⟨[([false, false], [false]), ([false, true], [true, false]), ([true], [true, true])],
    fun x => ?_, ?_⟩
  · obtain ⟨a, a', x', rfl⟩ := exists_eq_cons x
    cases a
    · cases a'
      · exact ⟨([false, false], [false]), by simp, x', by simp [prefixAppend_cons,
          prefixAppend_nil]⟩
      · exact ⟨([false, true], [true, false]), by simp, x', by simp [prefixAppend_cons,
          prefixAppend_nil]⟩
    · exact ⟨([true], [true, true]), by simp, cons a' x', by simp [prefixAppend_cons,
        prefixAppend_nil]⟩
  · intro t ht y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp [prefixAppend_cons, prefixAppend_nil, xZero_cons_true, xZero_cons_false_true,
        xZero_cons_false_false]

theorem prefixEmbedding_xZero_mem (p : List Bool) : prefixEmbedding p xZero ∈ thompsonF :=
  Subgroup.subset_closure ⟨isPrefixReplacement_prefixEmbedding p isPrefixReplacement_xZero,
    prefixEmbedding_lt p xZero_lt⟩

def IsLocallyPrefixReplacement (g : Equiv.Perm (ℕ → Bool)) : Prop :=
  ∀ x, ∃ a b, InCylinder a x ∧ ReplacesPrefix g a b

def locallyPrefixSubgroup : Subgroup (Equiv.Perm (ℕ → Bool)) where
  carrier := {g | IsLocallyPrefixReplacement g}
  one_mem' x := ⟨[], [], ⟨x, (prefixAppend_nil x).symm⟩, replacesPrefix_one []⟩
  mul_mem' {g h} hg hh x := by
    obtain ⟨a, b, ⟨y, rfl⟩, hab⟩ := hh x
    obtain ⟨c, d, ⟨w, hw⟩, hcd⟩ := hg (prefixAppend b y)
    rcases le_total b.length c.length with hl | hl
    · obtain ⟨r, rfl, rfl⟩ := exists_eq_append_of_prefixAppend_eq hw hl
      exact ⟨a ++ r, d, ⟨w, prefixAppend_append a r w⟩, (hab.append r).mul hcd⟩
    · obtain ⟨r, rfl, rfl⟩ := exists_eq_append_of_prefixAppend_eq hw.symm hl
      exact ⟨a, d ++ r, ⟨y, rfl⟩, hab.mul (hcd.append r)⟩
  inv_mem' {g} hg x := by
    obtain ⟨a, b, ⟨y, hy⟩, hab⟩ := hg (g⁻¹ x)
    refine ⟨b, a, ⟨y, ?_⟩, hab.inv⟩
    rw [← hab y, ← hy, perm_apply_inv_self]

theorem thompsonF_le : thompsonF ≤ locallyPrefixSubgroup := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro σ ⟨⟨T, hT, hr⟩, -⟩
  show IsLocallyPrefixReplacement σ
  intro x
  obtain ⟨t, ht, y, hy⟩ := hT x
  exact ⟨t.1, t.2, ⟨y, hy⟩, hr t ht⟩

theorem perm_inv_eq_of_eq {g : Equiv.Perm (ℕ → Bool)} {x : ℕ → Bool} (h : g x = x) :
    g⁻¹ x = x := by
  rw [Equiv.Perm.inv_eq_iff_eq, h]

theorem exists_mem_derivedSeries (k : ℕ) (p : List Bool) :
    ∃ g : thompsonF, g ∈ Subgroup.derivedSeries thompsonF k ∧ (g : Equiv.Perm (ℕ → Bool)) ≠ 1 ∧
        ∀ x, ¬ InCylinder p x → (g : Equiv.Perm (ℕ → Bool)) x = x := by
  induction k generalizing p with
  | zero =>
    refine ⟨⟨prefixEmbedding p xZero, prefixEmbedding_xZero_mem p⟩, Subgroup.mem_top _, ?_,
      fun x hx => prefixEmbedding_of_not _ hx⟩
    intro h
    exact xZero_ne_one (prefixEmbedding_injective p (h.trans (map_one _).symm))
  | succ k ih =>
    obtain ⟨u, hu, hu1, hus⟩ := ih p
    obtain ⟨w, hw⟩ : ∃ w, (u : Equiv.Perm (ℕ → Bool)) w ≠ w := by
      by_contra hc
      push Not at hc
      exact hu1 (Equiv.ext hc)
    have hwp : InCylinder p w := by
      by_contra h
      exact hw (hus w h)
    obtain ⟨c, c', hc, hcc⟩ := (thompsonF_le u.2 : IsLocallyPrefixReplacement _) w
    obtain ⟨i, hi⟩ : ∃ i, (u : Equiv.Perm (ℕ → Bool)) w i ≠ w i := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have hm1 := le_max_left p.length c.length
    have hm2 := le_max_right p.length c.length
    set N := max p.length c.length + i + 1 with hN
    set q := initialSegment N w
    have hwq : w = prefixAppend q (tailSeq N w) := (prefixAppend_initialSegment N w).symm
    have hql : q.length = N := length_initialSegment N w
    have hcq : c <+: q := by
      rw [hwq] at hc
      exact (inCylinder_iff_prefix _ (by rw [hql]; omega)).mp hc
    have hpq : p <+: q := by
      rw [hwq] at hwp
      exact (inCylinder_iff_prefix _ (by rw [hql]; omega)).mp hwp
    obtain ⟨r, hr⟩ := hcq
    have hrep : ReplacesPrefix u q (c' ++ r) := by
      rw [← hr]
      exact hcc.append r
    have huw : (u : Equiv.Perm (ℕ → Bool)) w = prefixAppend (c' ++ r) (tailSeq N w) := by
      conv_lhs => rw [hwq]
      exact hrep _
    have hrl : c.length + r.length = N := by
      rw [← hql, ← hr, List.length_append]
    have hiq : i < q.length := by omega
    have hiq' : i < (c' ++ r).length := by
      rw [List.length_append]
      omega
    have hinc : Incomparable q (c' ++ r) := by
      have e1 : w i = q[i] := by
        conv_lhs => rw [hwq]
        exact prefixAppend_lt _ hiq
      have e2 : (u : Equiv.Perm (ℕ → Bool)) w i = (c' ++ r)[i] := by
        rw [huw]
        exact prefixAppend_lt _ hiq'
      refine ⟨fun h => hi ?_, fun h => hi ?_⟩
      · rw [e1, e2]
        obtain ⟨s, hs⟩ := h
        simp only [← hs]
        rw [List.getElem_append_left hiq]
      · rw [e1, e2]
        obtain ⟨s, hs⟩ := h
        simp only [← hs]
        rw [List.getElem_append_left hiq']
    have hqp : ∀ x, InCylinder q x → InCylinder p x := by
      obtain ⟨s, hs⟩ := hpq
      intro x hx
      rw [← hs] at hx
      exact inCylinder_append hx
    obtain ⟨g, hg, hg1, hgs⟩ := ih q
    refine ⟨⁅u, g⁆, ?_, ?_, ?_⟩
    · rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hu hg
    · obtain ⟨s, hs⟩ : ∃ s, (g : Equiv.Perm (ℕ → Bool)) s ≠ s := by
        by_contra hc
        push Not at hc
        exact hg1 (Equiv.ext hc)
      have hsq : InCylinder q s := by
        by_contra h
        exact hs (hgs s h)
      have hsq' : ¬ InCylinder (c' ++ r) s := hinc.not_inCylinder hsq
      have hus' : ¬ InCylinder q ((u : Equiv.Perm (ℕ → Bool))⁻¹ s) := hrep.not_inCylinder hsq'
      intro h1
      have h2 := congrArg (fun π : Equiv.Perm (ℕ → Bool) => π ((g : Equiv.Perm (ℕ → Bool)) s)) h1
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv,
        Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq, perm_inv_apply_self] at h2
      rw [hgs _ hus', perm_apply_inv_self] at h2
      exact hs h2.symm
    · intro x hx
      have hxq : ¬ InCylinder q x := fun h => hx (hqp x h)
      have hgx := hgs x hxq
      have hux := hus x hx
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv,
        Equiv.Perm.mul_apply]
      rw [perm_inv_eq_of_eq hgx, perm_inv_eq_of_eq hux, hgx, hux]

theorem not_isSolvable_thompsonF : ¬ Group.IsSolvable thompsonF := by
  rintro ⟨n, hn⟩
  obtain ⟨g, hg, hg1, -⟩ := exists_mem_derivedSeries n []
  rw [hn, Subgroup.mem_bot] at hg
  exact hg1 (by rw [hg]; rfl)

end Thompson

end

end B0196
