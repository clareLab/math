module

public import B0040.Reduction.Construction

@[expose] public section

namespace B0040

open scoped commutatorElement

variable {p : ℕ} {P : FinPres} {w : Word P.n}

theorem FinPres.rel_mem_prefixes (P : FinPres) (w : Word P.n) {r : Word P.n}
    (h : r ∈ P.relWords) : r ∈ P.prefixes w :=
  P.mem_prefixes.2 ⟨r, List.mem_append_left _ h, List.prefix_refl r⟩

section Conj

variable {H : Type*} [Group H]

def cj (g x : H) : H := g * x * g⁻¹

theorem cj_mul (g h x : H) : cj (g * h) x = cj g (cj h x) := by
  simp only [cj]
  group

theorem cj_one (x : H) : cj 1 x = x := by
  simp [cj]

theorem cj_comm {g h : H} (hc : Commute g h) (x : H) : cj g (cj h x) = cj h (cj g x) := by
  rw [← cj_mul, ← cj_mul, hc.eq]

theorem cj_of_commute {g x : H} (hc : Commute g x) : cj g x = x := by
  rw [cj, hc.eq, mul_inv_cancel_right]

theorem cj_eq_comm_mul (g x : H) : cj g x = ⁅g, x⁆ * x := conj_eq_comm_mul g x

theorem cj_hom (g x y : H) : cj g (x * y) = cj g x * cj g y := by
  simp only [cj]
  group

theorem cj_prod_six {u v u' g0 g1 g2 g3 : H}
    (huv : Commute u v) (hvu' : Commute v u')
    (h0 : Commute g0 u) (h0' : ⁅g0, v⁆ = u⁻¹) (h1 : ⁅g1, u⁆ = v)
    (h2 : Commute g2 u') (h2' : ⁅g2, v⁆ = u') (h3 : Commute g3 v) (h3' : ⁅g3, u'⁆ = v⁻¹) :
    cj (g2 * g3 * g2 * g0 * g1 * g0) u = u' := by
  have e0 : cj g0 u = u := cj_of_commute h0
  have e1 : cj g1 u = v * u := by rw [cj_eq_comm_mul, h1]
  have e2 : cj g0 (v * u) = v := by
    rw [cj_hom, e0, cj_eq_comm_mul, h0', mul_assoc, ← huv.eq, inv_mul_cancel_left]
  have e3 : cj g2 v = u' * v := by rw [cj_eq_comm_mul, h2']
  have e4 : cj g3 (u' * v) = u' := by
    rw [cj_hom, cj_of_commute h3, cj_eq_comm_mul, h3', mul_assoc, hvu'.symm.eq,
      inv_mul_cancel_left]
  have e5 : cj g2 u' = u' := cj_of_commute h2
  rw [cj_mul, cj_mul, cj_mul, cj_mul, cj_mul, e0, e1, e2, e3, e4, e5]

end Conj

section Action

variable {H : Type*} [Group H]

def leftWord {n : ℕ} (L : Fin n × Bool → H) (b : List (Fin n × Bool)) : H := (b.map L).prod

def rightWord {n : ℕ} (R : Fin n × Bool → H) (b : List (Fin n × Bool)) : H :=
  (b.reverse.map R).prod

theorem rightWord_cons {n : ℕ} (R : Fin n × Bool → H) (l : Fin n × Bool)
    (b : List (Fin n × Bool)) : rightWord R (l :: b) = rightWord R b * R l := by
  simp [rightWord]

theorem rightWord_concat {n : ℕ} (R : Fin n × Bool → H) (b : List (Fin n × Bool))
    (l : Fin n × Bool) : rightWord R (b ++ [l]) = R l * rightWord R b := by
  simp [rightWord]

structure PrefixAction (L R : P.Letter → H) (x : P.Pref w → H) : Prop where
  comm : ∀ l l', Commute (L l) (R l')
  left : ∀ l, cj (L l) (x (P.nilPref w)) = x ⟨[l], P.single_mem_prefixes w l⟩
  right : ∀ d : P.NPref w, cj (R (d.1.1.getLast d.2)) (x (CInst.right d 0).src) = x d.1
  rel : ∀ r (hr : r ∈ P.relWords), r ≠ [] → x ⟨r, P.rel_mem_prefixes w hr⟩ = x (P.nilPref w)

def orbit (R : P.Letter → H) (x : P.Pref w → H) : Set H :=
  Set.range fun b : Word P.n => cj (rightWord R b) (x (P.nilPref w))

namespace PrefixAction

variable {L R : P.Letter → H} {x : P.Pref w → H}

theorem comm_rightWord (h : PrefixAction L R x) (l : P.Letter) (b : Word P.n) :
    Commute (L l) (rightWord R b) :=
  Commute.list_prod_right _ _ fun g hg => by
    obtain ⟨l', -, rfl⟩ := List.mem_map.mp hg
    exact h.comm l l'

theorem leftWord_comm_rightWord (h : PrefixAction L R x) (a b : Word P.n) :
    Commute (leftWord L a) (rightWord R b) :=
  Commute.list_prod_left _ _ fun g hg => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hg
    exact h.comm_rightWord l b

theorem cj_left_eq_right (h : PrefixAction L R x) (l : P.Letter) :
    cj (L l) (x (P.nilPref w)) = cj (R l) (x (P.nilPref w)) := by
  rw [h.left]
  have e := h.right ⟨⟨[l], P.single_mem_prefixes w l⟩, by simp⟩
  have hsrc : (CInst.right (P := P) (w := w) ⟨⟨[l], P.single_mem_prefixes w l⟩, by simp⟩ 0).src =
      P.nilPref w := Subtype.ext rfl
  rw [hsrc] at e
  exact e.symm

theorem cj_leftWord_eq_rightWord (h : PrefixAction L R x) :
    ∀ b : Word P.n, cj (leftWord L b) (x (P.nilPref w)) = cj (rightWord R b) (x (P.nilPref w))
  | [] => by simp [leftWord, rightWord, cj_one]
  | l :: b => by
    have hL : leftWord L (l :: b) = L l * leftWord L b := by simp [leftWord]
    rw [rightWord_cons, cj_mul, hL, cj_mul, cj_leftWord_eq_rightWord h b,
      cj_comm (h.comm_rightWord l b), h.cj_left_eq_right l]

theorem cj_rightWord_prefix (h : PrefixAction L R x) :
    ∀ (b : Word P.n) (hb : b ∈ P.prefixes w), cj (rightWord R b) (x (P.nilPref w)) = x ⟨b, hb⟩ := by
  intro b
  induction b using List.reverseRecOn with
  | nil => intro hb; simp [rightWord, cj_one, FinPres.nilPref]
  | append_singleton b l ih =>
    intro hb
    have hb' : b ∈ P.prefixes w := by
      have := P.dropLast_mem_prefixes hb
      rwa [List.dropLast_concat] at this
    have hne : b ++ [l] ≠ [] := by simp
    have e := h.right ⟨⟨b ++ [l], hb⟩, hne⟩
    have hsrc : (CInst.right (P := P) (w := w) ⟨⟨b ++ [l], hb⟩, hne⟩ 0).src = ⟨b, hb'⟩ :=
      Subtype.ext (List.dropLast_concat)
    have hl : (b ++ [l]).getLast hne = l := List.getLast_concat
    rw [hsrc] at e
    simp only [hl] at e
    rw [rightWord_concat, cj_mul, ih hb', e]

theorem rel_fix (h : PrefixAction L R x) {r : Word P.n} (hr : r ∈ P.relWords) (b : Word P.n) :
    cj (leftWord L r) (cj (rightWord R b) (x (P.nilPref w))) =
      cj (rightWord R b) (x (P.nilPref w)) := by
  rw [cj_comm (h.leftWord_comm_rightWord r b), h.cj_leftWord_eq_rightWord r,
    h.cj_rightWord_prefix r (P.rel_mem_prefixes w hr)]
  by_cases hr0 : r = []
  · subst hr0
    rfl
  · rw [h.rel r hr hr0]

theorem orbit_mem (h : PrefixAction L R x) (l : P.Letter) {y : H} (hy : y ∈ orbit R x) :
    cj (L l) y ∈ orbit R x := by
  obtain ⟨b, rfl⟩ := hy
  refine ⟨l :: b, ?_⟩
  show cj (rightWord R (l :: b)) (x (P.nilPref w)) =
    cj (L l) (cj (rightWord R b) (x (P.nilPref w)))
  rw [← h.cj_leftWord_eq_rightWord, ← h.cj_leftWord_eq_rightWord, ← cj_mul]
  simp [leftWord]

theorem orbit_inv (h : PrefixAction L R x) (i : Fin P.n) (s : Bool) {y : H}
    (hy : y ∈ orbit R x) : cj (L (i, s)) (cj (L (i, !s)) y) = y := by
  obtain ⟨b, rfl⟩ := hy
  have hr : [(i, s), (i, !s)] ∈ P.relWords := by
    cases s <;> simp [FinPres.relWords]
  have e := h.rel_fix hr b
  simp only [leftWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    cj_mul] at e
  exact e

noncomputable def genPerm (h : PrefixAction L R x) (i : Fin P.n) : Equiv.Perm (orbit R x) where
  toFun y := ⟨cj (L (i, true)) y, h.orbit_mem _ y.2⟩
  invFun y := ⟨cj (L (i, false)) y, h.orbit_mem _ y.2⟩
  left_inv y := Subtype.ext (h.orbit_inv i false y.2)
  right_inv y := Subtype.ext (h.orbit_inv i true y.2)

theorem genPerm_word (h : PrefixAction L R x) :
    ∀ (b : Word P.n) (y : orbit R x),
      ((FreeGroup.lift h.genPerm (FreeGroup.mk b) y : orbit R x) : H) = cj (leftWord L b) y
  | [], y => by simp [leftWord, cj_one, ← FreeGroup.one_eq_mk]
  | (i, s) :: b, y => by
    have e : FreeGroup.mk ((i, s) :: b) = FreeGroup.mk [(i, s)] * FreeGroup.mk b := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [e, map_mul, Equiv.Perm.mul_apply]
    have hb := genPerm_word h b y
    cases s with
    | true =>
      rw [FreeGroup.mk_eq_of, FreeGroup.lift_apply_of]
      show cj (L (i, true)) _ = _
      rw [hb]
      simp only [leftWord, List.map_cons, List.prod_cons, cj_mul]
    | false =>
      rw [FreeGroup.mk_eq_inv_of, map_inv, FreeGroup.lift_apply_of, Equiv.Perm.inv_def]
      show cj (L (i, false)) _ = _
      rw [hb]
      simp only [leftWord, List.map_cons, List.prod_cons, cj_mul]

theorem exists_perm_hom (h : PrefixAction L R x) :
    ∃ (O : Set H) (ψ : P.Grp →* Equiv.Perm O),
      ψ (P.word w) = 1 → x ⟨w, P.w_mem_prefixes w⟩ = x (P.nilPref w) := by
  have hrels : ∀ r ∈ P.relSet, FreeGroup.lift h.genPerm r = 1 := by
    rintro _ ⟨u, hu, rfl⟩
    refine Equiv.ext fun y => Subtype.ext ?_
    rw [h.genPerm_word u y, Equiv.Perm.one_apply]
    obtain ⟨b, hb⟩ := y.2
    rw [← hb]
    exact h.rel_fix (List.mem_append_left _ hu) b
  refine ⟨orbit R x, PresentedGroup.toGroup hrels, fun hw => ?_⟩
  have hx0 : x (P.nilPref w) ∈ orbit R x := ⟨[], by simp [rightWord, cj_one]⟩
  have e1 := congrArg (fun σ : Equiv.Perm (orbit R x) => (σ ⟨_, hx0⟩ : H)) hw
  simp only [FinPres.word] at e1
  rw [toGroup_mk, h.genPerm_word w] at e1
  simp only [Equiv.Perm.coe_one, id_eq] at e1
  rwa [h.cj_leftWord_eq_rightWord, h.cj_rightWord_prefix w (P.w_mem_prefixes w)] at e1

end PrefixAction

end Action

section PermHom

variable {H : Type*} [Group H] {X : GVar p P w → H} {j : H}

def chainNest (X : GVar p P w → H) (σ : Side) (l : P.Letter) (k : Fin 4) : H :=
  rnest ((List.finRange (p - 1)).map fun i => X (.chain σ ⟨l, k, i⟩))

theorem zpow_sgn_of {a b : H} (hp : 3 ≤ p) (ha : a ^ p = 1) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : b * a ^ (((-s : ℤ) : ZMod p)).val = 1) : b = a ^ s := by
  rcases hs with rfl | rfl
  · rw [Int.cast_neg, Int.cast_one, val_neg_one_of (by omega)] at h
    rw [zpow_one]
    exact eq_of_mul_pow_pred (by omega) ha h
  · rw [neg_neg, Int.cast_one, val_one_of (by omega), pow_one, mul_eq_one_iff_eq_inv] at h
    rw [h, zpow_neg_one]

omit [Group H] in
theorem letters_left_eq (hp : 2 ≤ p) (l : P.Letter) (k : Fin 4) :
    (List.finRange p).map (fun t => X ((Inst.chain (CInst.left l k)).letters p t)) =
      (List.finRange (p - 1)).map (fun i => X (.chain .L ⟨l, k, i⟩)) ++
        [X (.pref (CInst.left (w := w) l k).incoming)] := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton]
    omega
  · intro n h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    by_cases hn : n < p - 1
    · rw [List.getElem_append_left (by simpa using hn)]
      simp [Inst.letters, CInst.letters, CInst.side, CInst.letter, CInst.idx, hn]
    · have hn' : n = p - 1 := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp [Inst.letters, CInst.letters, CInst.side, hn']

omit [Group H] in
theorem letters_right_eq (hp : 2 ≤ p) (d : P.NPref w) (k : Fin 4) :
    (List.finRange p).map (fun t => X ((Inst.chain (CInst.right d k)).letters p t)) =
      X (.pref (CInst.right d k).incoming) ::
        (List.finRange (p - 1)).map (fun i => X (.chain .R ⟨(CInst.right d k).letter, k, i⟩)) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_cons]
    omega
  · intro n h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    cases n with
    | zero => simp [Inst.letters, CInst.letters, CInst.side]
    | succ m =>
      simp [Inst.letters, CInst.letters, CInst.side, CInst.idx]

theorem chainNest_rel [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j) (ι : CInst P w) :
    Commute (chainNest X ι.side ι.letter ι.idx) (X (.pref ι.fixed)) ∧
    ⁅chainNest X ι.side ι.letter ι.idx, X (.pref ι.incoming)⁆ = X (.pref ι.fixed) ^ ι.sign := by
  have hfix : Commute (X (.pref ι.fixed)) (chainNest X ι.side ι.letter ι.idx) := by
    refine commute_rnest fun g hg => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact (sol_comm h3 h (.fx ι i) (.chain ι.side ⟨ι.letter, ι.idx, i⟩, 1) (by simp [GRow.row])
      (.pref ι.fixed, 1) (by simp [GRow.row])).symm
  refine ⟨hfix.symm, ?_⟩
  have hrow := sol_prod h3 h (.link (.chain ι))
  simp only [GRow.row, GRow.rhs, ZMod.val_zero, pow_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, val_one_of (by omega : 2 ≤ p), pow_one] at hrow
  have hz := zpow_sgn_of h3 (h.pow_X _) (CInst.sgn_cases ι) hrow
  obtain ⟨hA, hB⟩ := sol_cube h3 h (.chain ι)
  rw [Inst.θ_z] at hA hB
  have hne :
      (List.finRange (p - 1)).map (fun i => X (.chain ι.side ⟨ι.letter, ι.idx, i⟩)) ≠ [] := by
    simp only [ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
    omega
  cases ι with
  | left l k =>
    have e := hB _ _ (letters_left_eq (by omega) l k)
    rw [hz] at e
    exact e.symm
  | right d k =>
    have hne' : (List.finRange (p - 1)).map
        (fun i => X (.chain .R ⟨(CInst.right d k).letter, k, i⟩)) ≠ [] := by
      simp only [ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
      omega
    rw [letters_right_eq (by omega) d k, rnest_cons hne', hz] at hA
    show ⁅rnest ((List.finRange (p - 1)).map
        fun i => X (.chain .R ⟨(CInst.right d k).letter, k, i⟩)),
      X (.pref (CInst.right d k).incoming)⁆ =
      X (.pref (CInst.right d k).fixed) ^ (CInst.right d k).sign
    rw [← commutatorElement_inv, ← hA]
    simp only [CInst.sgn, CInst.side, zpow_neg, inv_inv]

theorem pref_comm [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j) (x y : PrefVar P w) :
    Commute (X (.pref x)) (X (.pref y)) := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact sol_comm h3 h (.lc ⟨(x, y), hxy⟩) (.pref x, 1) (by simp [GRow.row]) (.pref y, 1)
      (by simp [GRow.row])

def letterOp (X : GVar p P w → H) (σ : Side) (l : P.Letter) : H :=
  chainNest X σ l 2 * chainNest X σ l 3 * chainNest X σ l 2 * chainNest X σ l 0 *
    chainNest X σ l 1 * chainNest X σ l 0

theorem cj_letterOp_left [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j)
    (l : P.Letter) :
    cj (letterOp X .L l) (X (.pref ⟨0, 0, P.nilPref w⟩)) =
      X (.pref ⟨0, 0, ⟨[l], P.single_mem_prefixes w l⟩⟩) := by
  obtain ⟨a0, b0⟩ := chainNest_rel h3 h (.left l 0)
  obtain ⟨-, b1⟩ := chainNest_rel h3 h (.left l 1)
  obtain ⟨a2, b2⟩ := chainNest_rel h3 h (.left l 2)
  obtain ⟨a3, b3⟩ := chainNest_rel h3 h (.left l 3)
  exact cj_prod_six (pref_comm h3 h _ _) (pref_comm h3 h _ _) a0 (b0.trans (zpow_neg_one _))
    (b1.trans (zpow_one _)) a2 (b2.trans (zpow_one _)) a3 (b3.trans (zpow_neg_one _))

theorem cj_letterOp_right [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j)
    (d : P.NPref w) :
    cj (letterOp X .R (d.1.1.getLast d.2)) (X (.pref ⟨0, 0, (CInst.right d 0).src⟩)) =
      X (.pref ⟨0, 0, d.1⟩) := by
  obtain ⟨a0, b0⟩ := chainNest_rel h3 h (.right d 0)
  obtain ⟨-, b1⟩ := chainNest_rel h3 h (.right d 1)
  obtain ⟨a2, b2⟩ := chainNest_rel h3 h (.right d 2)
  obtain ⟨a3, b3⟩ := chainNest_rel h3 h (.right d 3)
  exact cj_prod_six (pref_comm h3 h _ _) (pref_comm h3 h _ _) a0 (b0.trans (zpow_neg_one _))
    (b1.trans (zpow_one _)) a2 (b2.trans (zpow_one _)) a3 (b3.trans (zpow_neg_one _))

theorem letterOp_left_comm_right [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j)
    (l l' : P.Letter) :
    Commute (letterOp X .L l) (letterOp X .R l') := by
  have hS : ∀ k k' : Fin 4, Commute (chainNest X .L l k) (chainNest X .R l' k') := by
    intro k k'
    refine commute_rnest fun g hg => ?_
    obtain ⟨i', -, rfl⟩ := List.mem_map.mp hg
    refine (commute_rnest fun g' hg' => ?_).symm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg'
    exact (sol_comm h3 h (.lr ⟨l, k, i⟩ ⟨l', k', i'⟩) (.chain .L ⟨l, k, i⟩, 1) (by simp [GRow.row])
      (.chain .R ⟨l', k', i'⟩, 1) (by simp [GRow.row])).symm
  have hL : ∀ k : Fin 4, Commute (chainNest X .L l k) (letterOp X .R l') := fun k => by
    simp only [letterOp]
    exact (((((hS k 2).mul_right (hS k 3)).mul_right (hS k 2)).mul_right (hS k 0)).mul_right
      (hS k 1)).mul_right (hS k 0)
  simp only [letterOp]
  exact (((((hL 2).mul_left (hL 3)).mul_left (hL 2)).mul_left (hL 0)).mul_left (hL 1)).mul_left
    (hL 0)

theorem prefixAction [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j) :
    PrefixAction (letterOp X .L) (letterOp X .R) fun u => X (.pref ⟨0, 0, u⟩) where
  comm := letterOp_left_comm_right h3 h
  left := cj_letterOp_left h3 h
  right := cj_letterOp_right h3 h
  rel r hr hr0 := by
    have e := sol_prod h3 h (.rel ⟨⟨r, P.rel_mem_prefixes w hr⟩, hr, hr0⟩)
    simp only [GRow.row, GRow.rhs, ZMod.val_zero, pow_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, val_one_of (by omega : 2 ≤ p), pow_one,
      val_neg_one_of (by omega : 1 ≤ p)] at e
    exact eq_of_mul_pow_pred (by omega) (h.pow_X _) e

theorem exists_perm_hom [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j) :
    ∃ (O : Set H) (ψ : P.Grp →* Equiv.Perm O), ψ (P.word w) = 1 → j = 1 := by
  obtain ⟨O, ψ, hψ⟩ := (prefixAction h3 h).exists_perm_hom
  refine ⟨O, ψ, fun hw => ?_⟩
  have e1 := hψ hw
  have hend : ∀ β : Bool, X (.endpt β) =
      rnest ((List.finRange p).map fun t => X ((Inst.endpt β).letters p t)) := by
    intro β
    have e := sol_prod h3 h (.link (.endpt β))
    simp only [GRow.row, GRow.rhs, ZMod.val_zero, pow_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, val_one_of (by omega : 2 ≤ p), pow_one,
      val_neg_one_of (by omega : 1 ≤ p)] at e
    rw [← eq_of_mul_pow_pred (by omega) (h.pow_X _) e]
    have := (sol_cube h3 h (.endpt β)).1
    rw [Inst.θ_z] at this
    exact this
  have hlist : (List.finRange p).map (fun t => X ((Inst.endpt true).letters p t)) =
      (List.finRange p).map (fun t => X ((Inst.endpt false).letters p t)) := by
    refine List.map_congr_left fun t _ => ?_
    simp only [Inst.letters]
    by_cases ht : t.val = 1
    · rw [ite_eq_left ht, ite_eq_left ht]
      exact e1
    · rw [ite_eq_right ht, ite_eq_right ht]
  have hread := sol_prod h3 h .final
  simp only [GRow.row, GRow.rhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, val_one_of (by omega : 2 ≤ p), pow_one, val_neg_one_of (by omega : 1 ≤ p)] at hread
  rw [hend false, ← hlist, ← hend true, ← pow_succ', Nat.sub_add_cancel (by omega)] at hread
  exact hread.symm.trans (h.pow_X _)

end PermHom

theorem J_eq_one_of_word [Fact p.Prime] (h3 : 3 ≤ p) (hw : P.word w = 1) :
    (reduce p P w).J = 1 := by
  obtain ⟨O, ψ, hψ⟩ := exists_perm_hom h3 (X := (reduce p P w).x) (reduce p P w).isSol_canonical
  exact hψ (by rw [hw, map_one])

theorem nontrivialInFiniteQuotient_word_of_J [Fact p.Prime] (h3 : 3 ≤ p)
    (h : NontrivialInFiniteQuotient (reduce p P w).J) : NontrivialInFiniteQuotient (P.word w) := by
  obtain ⟨F, _, _, φ, hφ⟩ := h
  obtain ⟨O, ψ, hψ⟩ := exists_perm_hom h3 (X := φ ∘ (reduce p P w).x)
    ((reduce p P w).isSol_canonical.map _ φ)
  have : Finite (Equiv.Perm O) :=
    Finite.of_injective (fun σ : Equiv.Perm O => (σ : O → O)) DFunLike.coe_injective
  exact ⟨Equiv.Perm O, inferInstance, this, ψ, fun h1 => hφ (hψ h1)⟩

end B0040
