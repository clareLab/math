module

public import B0040.CubeSystem.Layers
public import B0040.Basic.Commutator

@[expose] public section

namespace B0040

open scoped commutatorElement

variable {p : ℕ}

def gRels (p : ℕ) : Set (FreeGroup (Arr p)) :=
  Set.range (fun e : Arr p => FreeGroup.of e ^ p) ∪
    {g | ∃ e e' : Arr p, ¬ Adjacent e.1 e'.1 ∧ g = ⁅FreeGroup.of e, FreeGroup.of e'⁆} ∪
    Set.range (fun t : Tri p => ⁅FreeGroup.of t.ao * FreeGroup.of t.ab,
      FreeGroup.of t.od * (FreeGroup.of t.bd)⁻¹⁆)

abbrev G (p : ℕ) := PresentedGroup (gRels p)

def y (e : Arr p) : G p := PresentedGroup.of e

theorem y_pow (e : Arr p) : y e ^ p = 1 := by
  rw [y, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨e, rfl⟩))

theorem y_commute {e e' : Arr p} (h : ¬ Adjacent e.1 e'.1) : Commute (y e) (y e') := by
  rw [← commutatorElement_eq_one_iff_commute, y, y, PresentedGroup.of, PresentedGroup.of,
    ← map_commutatorElement]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨e, e', h, rfl⟩))

theorem y_tri (t : Tri p) : Commute (y t.ao * y t.ab) (y t.od * (y t.bd)⁻¹) := by
  rw [← commutatorElement_eq_one_iff_commute]
  have h := PresentedGroup.one_of_mem (rels := gRels p) (Or.inr ⟨t, rfl⟩)
  rwa [map_commutatorElement, map_mul, map_mul, map_inv] at h

def yLen : ℕ → Co p → Co p → G p
  | 0, _, _ => 1
  | 1, a, b => if h : b.card = a.card + 1 then y ⟨(a, b), h⟩ else 1
  | k + 2, a, b => ⁅yLen 1 a (o p (a.card + 1)), yLen (k + 1) (o p (a.card + 1)) b⁆

def Y (a b : Co p) : G p := yLen (b.card - a.card) a b

theorem Y_arr {a b : Co p} (h : b.card = a.card + 1) : Y a b = y ⟨(a, b), h⟩ := by
  simp [Y, yLen, h]

theorem Y_eq {a b : Co p} (h : a.card + 2 ≤ b.card) :
    Y a b = ⁅Y a (o p (a.card + 1)), Y (o p (a.card + 1)) b⁆ := by
  have hc : (o p (a.card + 1)).card = a.card + 1 := card_o (by have := card_le_p b; omega)
  obtain ⟨k, hk⟩ : ∃ k, b.card - a.card = k + 2 := ⟨b.card - a.card - 2, by omega⟩
  calc Y a b = yLen (k + 2) a b := by rw [Y, hk]
    _ = ⁅yLen 1 a (o p (a.card + 1)), yLen (k + 1) (o p (a.card + 1)) b⁆ := by simp only [yLen]
    _ = _ := by
      rw [Y, Y, hc, Nat.add_sub_cancel_left, show b.card - (a.card + 1) = k + 1 by omega]

theorem len_two (hp : 3 ≤ p) {a b d : Co p} (hab : b.card = a.card + 1)
    (hbd : d.card = b.card + 1) :
    ⁅Y a b, Y b d⁆ = Y a d ∧ Commute (Y a d) (Y a b) ∧ Commute (Y a d) (Y b d) := by
  have hoc : (o p (a.card + 1)).card = a.card + 1 := card_o (by have := card_le_p d; omega)
  have hY : Y a d = ⁅Y a (o p (a.card + 1)), Y (o p (a.card + 1)) d⁆ := Y_eq (by omega)
  have key : ∀ b' : Co p, b'.card = a.card + 1 → b' ≠ o p (a.card + 1) →
      ⁅Y a b', Y b' d⁆ = Y a d ∧ Commute (Y a d) (Y a (o p (a.card + 1))) ∧
        Commute (Y a d) (Y (o p (a.card + 1)) d) ∧ Commute (Y a d) (Y a b') ∧
        Commute (Y a d) (Y b' d) := by
    intro b' hb' hne
    let t : Tri p := ⟨(a, b', d), hb', by show d.card = b'.card + 1; omega, hne⟩
    have e1 : Y a (o p (a.card + 1)) = y t.ao := Y_arr hoc
    have e2 : Y a b' = y t.ab := Y_arr hb'
    have e3 : Y (o p (a.card + 1)) d = y t.od := Y_arr (by omega)
    have e4 : Y b' d = y t.bd := Y_arr (by omega)
    have h := comm_eq_of_commute_mul (α := y t.ao) (α' := y t.ab) (β := y t.od) (β' := y t.bd)
      (y_commute (not_or.mpr ⟨ne_of_card_ne (show (o p (a.card + 1)).card ≠ a.card by omega),
        ne_of_card_ne (show a.card ≠ b'.card by omega)⟩))
      (y_commute (not_or.mpr ⟨ne_of_card_ne (show d.card ≠ b'.card by omega),
        ne_of_card_ne (show (o p (a.card + 1)).card ≠ d.card by omega)⟩))
      (y_commute (not_or.mpr ⟨fun h' => hne h'.symm,
        ne_of_card_ne (show a.card ≠ d.card by omega)⟩))
      (y_commute (not_or.mpr ⟨hne, ne_of_card_ne (show a.card ≠ d.card by omega)⟩))
      (y_tri t)
    rw [hY, e1, e2, e3, e4]
    exact h
  obtain ⟨b', hb', hne, -⟩ := exists_avoid hp (k := a.card + 1) (by omega)
    (by have := card_le_p d; omega) (o p (a.card + 1)) (o p (a.card + 1))
  obtain ⟨-, k1, k2, -, -⟩ := key b' hb' hne
  by_cases hb : b = o p (a.card + 1)
  · subst hb
    exact ⟨hY.symm, k1, k2⟩
  · obtain ⟨h1, -, -, h4, h5⟩ := key b hab hb
    exact ⟨h1, h4, h5⟩

def SteinbergCommRel (p m : ℕ) : Prop :=
  ∀ a b c : Co p, a.card < c.card → c.card < b.card → b.card ≤ a.card + m →
    ⁅Y a c, Y c b⁆ = Y a b

def DisjointCommute (p m : ℕ) : Prop :=
  ∀ a b c d : Co p, a.card < b.card → c.card < d.card → b.card ≤ a.card + m →
    d.card ≤ c.card + m → b ≠ c → a ≠ d → Commute (Y a b) (Y c d)

theorem disjointCommute_of_steinbergCommRel (hp : 3 ≤ p) {m : ℕ} (h3 : SteinbergCommRel p m) :
    DisjointCommute p m := by
  suffices h : ∀ n, ∀ a b c d : Co p, b.card - a.card + (d.card - c.card) ≤ n →
      a.card < b.card → c.card < d.card → b.card ≤ a.card + m → d.card ≤ c.card + m →
      b ≠ c → a ≠ d → Commute (Y a b) (Y c d) from fun a b c d => h _ a b c d le_rfl
  intro n
  induction n with
  | zero =>
    intro a b c d hn hab
    omega
  | succ n ih =>
    intro a b c d hn hab hcd hm1 hm2 hbc had
    by_cases h1 : b.card = a.card + 1
    · by_cases h2 : d.card = c.card + 1
      · rw [Y_arr h1, Y_arr h2]
        exact y_commute (not_or.mpr ⟨hbc, had⟩)
      · obtain ⟨e, he, hea, heb⟩ := exists_avoid hp (k := c.card + 1) (by omega)
          (by have := card_le_p d; omega) a b
        rw [← h3 c d e (by omega) (by omega) hm2]
        exact commute_comm (ih a b c e (by omega) hab (by omega) hm1 (by omega) hbc (Ne.symm hea))
          (ih a b e d (by omega) hab (by omega) hm1 (by omega) (Ne.symm heb) had)
    · obtain ⟨e, he, hec, hed⟩ := exists_avoid hp (k := a.card + 1) (by omega)
        (by have := card_le_p b; omega) c d
      rw [← h3 a b e (by omega) (by omega) hm1]
      exact (commute_comm (ih a e c d (by omega) (by omega) hcd (by omega) hm2 hec had).symm
        (ih e b c d (by omega) (by omega) hcd (by omega) hm2 hbc hed).symm).symm

theorem comm_mid_eq_comm_mid {m : ℕ} (h3 : SteinbergCommRel p m) (h2 : DisjointCommute p m)
    {a b c e : Co p}
    (hac : a.card < c.card) (hce : c.card < e.card) (heb : e.card < b.card)
    (hm : b.card ≤ a.card + (m + 1)) : ⁅Y a c, Y c b⁆ = ⁅Y a e, Y e b⁆ := by
  have hD : ⁅Y a c, Y c e⁆ = Y a e := h3 a e c hac hce (by omega)
  have hE : ⁅Y c e, Y e b⁆ = Y c b := h3 c b e hce heb (by omega)
  have hAC : Commute (Y a c) (Y e b) := h2 a c e b hac heb (by omega) (by omega)
    (ne_of_card_ne (by omega)) (ne_of_card_ne (by omega))
  have hDE : Commute ⁅Y a c, Y c e⁆ ⁅Y c e, Y e b⁆ := by
    rw [hD, hE]
    exact h2 a e c b (by omega) (by omega) (by omega) (by omega) (ne_of_card_ne (by omega))
      (ne_of_card_ne (by omega))
  have hEC : Commute ⁅Y c e, Y e b⁆ (Y e b) := by
    rw [hE]
    exact h2 c b e b (by omega) heb (by omega) (by omega) (ne_of_card_ne (by omega))
      (ne_of_card_ne (by omega))
  have h := comm_comm_eq_comm_comm hAC hDE hEC
  rwa [hE, hD] at h

theorem steinbergCommRel_all (hp : 3 ≤ p) : ∀ m, SteinbergCommRel p m := by
  intro m
  induction m with
  | zero =>
    intro a b c hac hcb hm
    omega
  | succ m ih =>
    intro a b c hac hcb hm
    by_cases hlt : b.card ≤ a.card + m
    · exact ih a b c hac hcb hlt
    · rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · have hm1 : m = 1 := by omega
        subst hm1
        exact (len_two hp (b := c) (by omega) (by omega)).1
      · have h2 := disjointCommute_of_steinbergCommRel hp ih
        have hc : (o p (a.card + 1)).card = a.card + 1 := card_o (by have := card_le_p b; omega)
        rw [Y_eq (show a.card + 2 ≤ b.card by omega)]
        by_cases hca : a.card + 1 < c.card
        · exact (comm_mid_eq_comm_mid (a := a) (b := b) (c := o p (a.card + 1)) (e := c) ih h2
            (by omega) (by omega) hcb (by omega)).symm
        · have he : (o p (a.card + 2)).card = a.card + 2 := card_o (by have := card_le_p b; omega)
          rw [comm_mid_eq_comm_mid (a := a) (b := b) (c := c) (e := o p (a.card + 2)) ih h2 hac
            (by omega) (by omega) (by omega),
            comm_mid_eq_comm_mid (a := a) (b := b) (c := o p (a.card + 1)) (e := o p (a.card + 2))
            ih h2
            (by omega) (by omega) (by omega) (by omega)]

theorem Y_mid (hp : 3 ≤ p) {a b c : Co p} (hac : a.card < c.card) (hcb : c.card < b.card) :
    ⁅Y a c, Y c b⁆ = Y a b :=
  steinbergCommRel_all hp p a b c hac hcb (by have := card_le_p b; omega)

theorem Y_commute (hp : 3 ≤ p) {a b c d : Co p} (hab : a.card < b.card) (hcd : c.card < d.card)
    (hbc : b ≠ c) (had : a ≠ d) : Commute (Y a b) (Y c d) :=
  disjointCommute_of_steinbergCommRel hp (steinbergCommRel_all hp p) a b c d hab hcd
    (by have := card_le_p b; omega)
    (by have := card_le_p d; omega) hbc had

theorem Y_pow (hp : 3 ≤ p) {a b : Co p} (hab : a.card < b.card) : Y a b ^ p = 1 := by
  by_cases h1 : b.card = a.card + 1
  · rw [Y_arr h1]
    exact y_pow _
  · have hc : (o p (a.card + 1)).card = a.card + 1 := card_o (by have := card_le_p b; omega)
    rw [Y_eq (show a.card + 2 ≤ b.card by omega)]
    refine comm_pow_eq_one ?_ (by rw [Y_arr hc]; exact y_pow _)
    rw [← Y_eq (show a.card + 2 ≤ b.card by omega)]
    exact Y_commute hp hab (by omega) (ne_of_card_ne (by omega)) (ne_of_card_ne (by omega))

end B0040
