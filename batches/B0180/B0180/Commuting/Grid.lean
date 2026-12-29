module

public import B0180.Commuting.Tiles
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ}

def cutsIn (F : Finset (Fin d)) (K : Finset (Fin d × ℤ)) (lo hi : Fin d → ℤ) :
    Finset (Fin d × ℤ) :=
  K.filter fun κ => κ.1 ∈ F ∧ lo κ.1 < κ.2 ∧ κ.2 ≤ hi κ.1

def cutCount (F : Finset (Fin d)) (K : Finset (Fin d × ℤ)) (lo hi : Fin d → ℤ) (t : Fin d) :
    ℕ :=
  ((cutsIn F K lo hi).filter fun κ => κ.1 = t).card

theorem unsplit_of_cutsIn_eq_empty {F : Finset (Fin d)} {K : Finset (Fin d × ℤ)}
    {lo hi : Fin d → ℤ} (h : cutsIn F K lo hi = ∅) : AvoidsCuts F K lo hi := by
  intro κ hκ hF
  by_contra hc
  push Not at hc
  have hm : κ ∈ cutsIn F K lo hi := mem_filter.2 ⟨hκ, hF, hc.1, hc.2⟩
  rw [h] at hm
  exact notMem_empty κ hm

theorem cutCount_le (F : Finset (Fin d)) (K : Finset (Fin d × ℤ)) (lo hi : Fin d → ℤ)
    (t : Fin d) : cutCount F K lo hi t ≤ K.card :=
  (card_filter_le _ _).trans (card_filter_le _ _)

theorem commApprox_grid {T : Fin d → (Fin d → ℤ) → Fin d → ℤ} (F : Finset (Fin d))
    (R : Finset (Fin d → ℤ)) (c : ℕ) (K : Finset (Fin d × ℤ)) (m : ℕ) :
    ∀ lo hi : Fin d → ℤ, (cutsIn F K lo hi).card ≤ m →
      (∀ lo' hi', SubBox F lo' hi' lo hi → AvoidsCuts F K lo' hi' →
        CommApprox T (R.filter (InBox F lo' hi')) c) →
      CommApprox T (R.filter (InBox F lo hi)) ((∏ t ∈ F, (cutCount F K lo hi t + 1)) * c) := by
  classical
  have base : ∀ lo hi : Fin d → ℤ, cutsIn F K lo hi = ∅ →
      (∀ lo' hi', SubBox F lo' hi' lo hi → AvoidsCuts F K lo' hi' →
        CommApprox T (R.filter (InBox F lo' hi')) c) →
      CommApprox T (R.filter (InBox F lo hi)) ((∏ t ∈ F, (cutCount F K lo hi t + 1)) * c) := by
    intro lo hi h0 H
    refine (H lo hi (fun t _ => ⟨le_rfl, le_rfl⟩) (unsplit_of_cutsIn_eq_empty h0)).mono ?_
    exact Nat.le_mul_of_pos_left _ (prod_pos fun t _ => Nat.succ_pos _)
  induction m with
  | zero =>
    intro lo hi hm H
    exact base lo hi (card_eq_zero.1 (Nat.le_zero.1 hm)) H
  | succ m ih =>
    intro lo hi hm H
    by_cases hne : (cutsIn F K lo hi).Nonempty
    · obtain ⟨κ, hκ⟩ := hne
      obtain ⟨hκK, hF, h1, h2⟩ := mem_filter.1 hκ
      set hi₁ := Function.update hi κ.1 (κ.2 - 1) with hhi₁
      set lo₂ := Function.update lo κ.1 κ.2 with hlo₂
      have hhi : ∀ t, hi₁ t ≤ hi t := by
        intro t
        by_cases htk : t = κ.1
        · rw [hhi₁, htk, Function.update_self]
          omega
        · rw [hhi₁, Function.update_of_ne htk]
      have hlo : ∀ t, lo t ≤ lo₂ t := by
        intro t
        by_cases htk : t = κ.1
        · rw [hlo₂, htk, Function.update_self]
          omega
        · rw [hlo₂, Function.update_of_ne htk]
      have hhik : hi₁ κ.1 = κ.2 - 1 := by rw [hhi₁, Function.update_self]
      have hlok : lo₂ κ.1 = κ.2 := by rw [hlo₂, Function.update_self]
      have e : R.filter (InBox F lo hi) = R.filter (InBox F lo hi₁) ∪
          R.filter (InBox F lo₂ hi) := by
        ext z
        simp only [mem_filter, mem_union, InBox]
        constructor
        · rintro ⟨hz, hb⟩
          by_cases hz1 : z κ.1 ≤ κ.2 - 1
          · refine Or.inl ⟨hz, fun t ht => ?_⟩
            by_cases htk : t = κ.1
            · rw [htk, hhik]
              exact ⟨(hb κ.1 hF).1, hz1⟩
            · rw [hhi₁, Function.update_of_ne htk]
              exact hb t ht
          · refine Or.inr ⟨hz, fun t ht => ?_⟩
            by_cases htk : t = κ.1
            · rw [htk, hlok]
              exact ⟨by omega, (hb κ.1 hF).2⟩
            · rw [hlo₂, Function.update_of_ne htk]
              exact hb t ht
        · rintro (⟨hz, hb⟩ | ⟨hz, hb⟩)
          · exact ⟨hz, fun t ht => ⟨(hb t ht).1, (hb t ht).2.trans (hhi t)⟩⟩
          · exact ⟨hz, fun t ht => ⟨(hlo t).trans (hb t ht).1, (hb t ht).2⟩⟩
      have hd : Disjoint (R.filter (InBox F lo hi₁)) (R.filter (InBox F lo₂ hi)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have a := ((mem_filter.1 hz1).2 κ.1 hF).2
        have b := ((mem_filter.1 hz2).2 κ.1 hF).1
        rw [hhik] at a
        rw [hlok] at b
        omega
      have hs₁ : cutsIn F K lo hi₁ ⊆ cutsIn F K lo hi := by
        intro κ' h'
        obtain ⟨a, b, c', e'⟩ := mem_filter.1 h'
        exact mem_filter.2 ⟨a, b, c', e'.trans (hhi _)⟩
      have hs₂ : cutsIn F K lo₂ hi ⊆ cutsIn F K lo hi := by
        intro κ' h'
        obtain ⟨a, b, c', e'⟩ := mem_filter.1 h'
        exact mem_filter.2 ⟨a, b, (hlo _).trans_lt c', e'⟩
      have hn₁ : κ ∉ cutsIn F K lo hi₁ := by
        intro h'
        have := (mem_filter.1 h').2.2.2
        rw [hhik] at this
        omega
      have hn₂ : κ ∉ cutsIn F K lo₂ hi := by
        intro h'
        have := (mem_filter.1 h').2.2.1
        rw [hlok] at this
        omega
      have hc₁ : (cutsIn F K lo hi₁).card ≤ m := by
        have := card_lt_card ((ssubset_iff_of_subset hs₁).2 ⟨κ, hκ, hn₁⟩)
        omega
      have hc₂ : (cutsIn F K lo₂ hi).card ≤ m := by
        have := card_lt_card ((ssubset_iff_of_subset hs₂).2 ⟨κ, hκ, hn₂⟩)
        omega
      have c₁ := ih lo hi₁ hc₁ fun lo' hi' hs hu =>
        H lo' hi' (fun t ht => ⟨(hs t ht).1, (hs t ht).2.trans (hhi t)⟩) hu
      have c₂ := ih lo₂ hi hc₂ fun lo' hi' hs hu =>
        H lo' hi' (fun t ht => ⟨(hlo t).trans (hs t ht).1, (hs t ht).2⟩) hu
      have hq₁ : ∀ t ∈ F.erase κ.1, cutCount F K lo hi₁ t = cutCount F K lo hi t := by
        intro t ht
        have htk : t ≠ κ.1 := ne_of_mem_erase ht
        unfold cutCount cutsIn
        rw [filter_filter, filter_filter]
        refine congrArg card (filter_congr fun κ' _ => ?_)
        by_cases e' : κ'.1 = t
        · have h' : hi₁ κ'.1 = hi κ'.1 := by rw [hhi₁, e', Function.update_of_ne htk]
          rw [h']
        · simp [e']
      have hq₂ : ∀ t ∈ F.erase κ.1, cutCount F K lo₂ hi t = cutCount F K lo hi t := by
        intro t ht
        have htk : t ≠ κ.1 := ne_of_mem_erase ht
        unfold cutCount cutsIn
        rw [filter_filter, filter_filter]
        refine congrArg card (filter_congr fun κ' _ => ?_)
        by_cases e' : κ'.1 = t
        · have h' : lo₂ κ'.1 = lo κ'.1 := by rw [hlo₂, e', Function.update_of_ne htk]
          rw [h']
        · simp [e']
      set Q := ∏ t ∈ F.erase κ.1, (cutCount F K lo hi t + 1) with hQ
      have eP₁ : ∏ t ∈ F, (cutCount F K lo hi₁ t + 1) = (cutCount F K lo hi₁ κ.1 + 1) * Q := by
        rw [← mul_prod_erase F _ hF, hQ]
        congr 1
        exact prod_congr rfl fun t ht => by rw [hq₁ t ht]
      have eP₂ : ∏ t ∈ F, (cutCount F K lo₂ hi t + 1) = (cutCount F K lo₂ hi κ.1 + 1) * Q := by
        rw [← mul_prod_erase F _ hF, hQ]
        congr 1
        exact prod_congr rfl fun t ht => by rw [hq₂ t ht]
      have eP : ∏ t ∈ F, (cutCount F K lo hi t + 1) = (cutCount F K lo hi κ.1 + 1) * Q := by
        rw [← mul_prod_erase F _ hF, hQ]
      have hab : cutCount F K lo hi₁ κ.1 + cutCount F K lo₂ hi κ.1 + 1 ≤
          cutCount F K lo hi κ.1 := by
        unfold cutCount
        set S₁ := (cutsIn F K lo hi₁).filter fun κ' => κ'.1 = κ.1
        set S₂ := (cutsIn F K lo₂ hi).filter fun κ' => κ'.1 = κ.1
        have hdis : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro κ' a b
          obtain ⟨a1, a2⟩ := mem_filter.1 a
          obtain ⟨b1, b2⟩ := mem_filter.1 b
          have u := (mem_filter.1 a1).2.2.2
          have v := (mem_filter.1 b1).2.2.1
          rw [a2, hhik] at u
          rw [b2, hlok] at v
          omega
        have hnot : κ ∉ S₁ ∪ S₂ := by
          intro h'
          rcases mem_union.1 h' with h' | h'
          · exact hn₁ (mem_filter.1 h').1
          · exact hn₂ (mem_filter.1 h').1
        have hsub : insert κ (S₁ ∪ S₂) ⊆ (cutsIn F K lo hi).filter fun κ' => κ'.1 = κ.1 := by
          intro κ' h'
          rcases mem_insert.1 h' with rfl | h'
          · exact mem_filter.2 ⟨hκ, rfl⟩
          · rcases mem_union.1 h' with h' | h'
            · exact mem_filter.2 ⟨hs₁ (mem_filter.1 h').1, (mem_filter.1 h').2⟩
            · exact mem_filter.2 ⟨hs₂ (mem_filter.1 h').1, (mem_filter.1 h').2⟩
        have := card_le_card hsub
        rw [card_insert_of_notMem hnot, card_union_of_disjoint hdis] at this
        exact this
      rw [e]
      refine (commApprox_union hd c₁ c₂).mono ?_
      rw [eP₁, eP₂, eP]
      calc (cutCount F K lo hi₁ κ.1 + 1) * Q * c + (cutCount F K lo₂ hi κ.1 + 1) * Q * c =
          (cutCount F K lo hi₁ κ.1 + cutCount F K lo₂ hi κ.1 + 1 + 1) * Q * c := by ring
        _ ≤ (cutCount F K lo hi κ.1 + 1) * Q * c :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [not_nonempty_iff_eq_empty] at hne
      exact base lo hi hne H

def cclGrid (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, N, lam => (2 * N + 1) ^ d * d * (2 * d * (1 + Bs d d) * lam ^ (d - 1))
  | i + 1, N, lam => (2 * N + 1) ^ (d - (i + 1)) * (d - (i + 1)) *
      (2 * d * (1 + Bs d d) * lam ^ (d - (i + 1) - 1) +
        (2 * sgB d + 1) * (lam + 1) ^ (d - (i + 1) - 1) * muB d * cclGrid d i (nD d N) (2 * tau d))

variable [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

theorem commApprox_cells_grid {i : ℕ} (h : IsSection Λ i) (hout : ∀ m < i, Out Λ (Wc Λ m)) {L : ℕ}
    (hL : ∀ j < i, cl Λ j ≤ L) {lo hi : Fin d → ℤ} {A : Finset (Cut d)}
    {R : Finset (Fin d → ℤ)} (hA : ∀ a ∈ A, a.2.1 ∉ Piv Λ i)
    (hR : CutSet (prism Λ i lo hi) A (cutHolds Λ i) R) (cp cs : ℕ)
    (hp : ∀ lo' hi', SubBox (Piv Λ i)ᶜ lo' hi' lo hi →
      CommApprox (stepS Λ i) (prism Λ i lo' hi') cp)
    (hs : ∀ lo' hi', SubBox (Piv Λ i)ᶜ lo' hi' lo hi → (∀ t ∉ Piv Λ i, lo' t ≤ hi' t) →
      ∀ a ∈ A, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ) ≤ lo' a.2.1 →
        hi' a.2.1 < a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ) →
        CommApprox (stepS Λ i) (R.filter (InBox (Piv Λ i)ᶜ lo' hi')) cs) :
    CommApprox (stepS Λ i) R ((2 * A.card + 1) ^ (Piv Λ i)ᶜ.card * (cp + cs)) := by
  classical
  set K : Finset (Fin d × ℤ) := A.biUnion fun a =>
    {(a.2.1, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ)),
      (a.2.1, a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ))} with hK
  have hKc : K.card ≤ 2 * A.card := by
    refine card_biUnion_le.trans ((sum_le_sum fun a _ => card_le_two).trans ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  have hRe : R.filter (InBox (Piv Λ i)ᶜ lo hi) = R :=
    filter_true_of_mem fun z hz => ((mem_prism Λ h).1 (hR.1 hz)).2
  rw [← hRe]
  refine (commApprox_grid (Piv Λ i)ᶜ R (cp + cs) K _ lo hi le_rfl fun lo' hi' hsb hu => ?_).mono
    (Nat.mul_le_mul_right _ ?_)
  · by_cases hne : ∀ t ∉ Piv Λ i, lo' t ≤ hi' t
    · by_cases hst : ∃ a ∈ A, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ) ≤ lo' a.2.1 ∧
          hi' a.2.1 < a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ)
      · obtain ⟨a, ha, h1, h2⟩ := hst
        exact (hs lo' hi' hsb hne a ha h1 h2).mono (Nat.le_add_left _ _)
      · push Not at hst
        have hc : ∀ a ∈ A,
            a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ) ≤ lo' a.2.1 ∨
              hi' a.2.1 < a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ) := by
          intro a ha
          have hq := mem_compl.2 (hA a ha)
          have u1 := hu _ (mem_biUnion.2 ⟨a, ha, mem_insert_self _ _⟩) hq
          have u2 := hu _ (mem_biUnion.2 ⟨a, ha, mem_insert_of_mem (mem_singleton_self _)⟩) hq
          have := hst a ha
          dsimp only at u1 u2
          omega
        have hconst : ∀ a ∈ A, ∀ z ∈ prism Λ i lo' hi', ∀ z' ∈ prism Λ i lo' hi',
            (cutHolds Λ i a z ↔ cutHolds Λ i a z') := by
          intro a ha z hz z' hz'
          obtain ⟨hzc, hzb⟩ := (mem_prism Λ h).1 hz
          obtain ⟨hzc', hzb'⟩ := (mem_prism Λ h).1 hz'
          have hq := mem_compl.2 (hA a ha)
          have b1 := hzb _ hq
          have b2 := hzb' _ hq
          rcases hc a ha with h1 | h1
          · exact ⟨fun _ => h.cut_true hout hL a hzc' (by omega),
              fun _ => h.cut_true hout hL a hzc (by omega)⟩
          · exact ⟨fun h2 => absurd h2 (h.cut_false hout hL a hzc (by omega)),
              fun h2 => absurd h2 (h.cut_false hout hL a hzc' (by omega))⟩
        by_cases hem : (R.filter (InBox (Piv Λ i)ᶜ lo' hi')).Nonempty
        · obtain ⟨z0, hz0⟩ := hem
          obtain ⟨hz0R, hz0b⟩ := mem_filter.1 hz0
          have hz0p : z0 ∈ prism Λ i lo' hi' :=
            (mem_prism Λ h).2 ⟨((mem_prism Λ h).1 (hR.1 hz0R)).1, hz0b⟩
          have he : R.filter (InBox (Piv Λ i)ᶜ lo' hi') = prism Λ i lo' hi' := by
            ext z
            constructor
            · intro hz
              obtain ⟨hzR, hzb⟩ := mem_filter.1 hz
              exact (mem_prism Λ h).2 ⟨((mem_prism Λ h).1 (hR.1 hzR)).1, hzb⟩
            · intro hz
              obtain ⟨hzc, hzb⟩ := (mem_prism Λ h).1 hz
              have hzP : z ∈ prism Λ i lo hi := (mem_prism Λ h).2 ⟨hzc, fun t ht =>
                ⟨(hsb t ht).1.trans (hzb t ht).1, (hzb t ht).2.trans (hsb t ht).2⟩⟩
              exact mem_filter.2 ⟨hR.2 z0 (hR.1 hz0R) z hzP
                (fun a ha => hconst a ha z0 hz0p z hz) hz0R, hzb⟩
          rw [he]
          exact (hp lo' hi' hsb).mono (Nat.le_add_right _ _)
        · rw [not_nonempty_iff_eq_empty] at hem
          exact commApprox_of_eq_empty hem _
    · push Not at hne
      obtain ⟨t, ht, hlt⟩ := hne
      refine commApprox_of_eq_empty (eq_empty_of_forall_notMem fun z hz => ?_) _
      obtain ⟨-, hb⟩ := mem_filter.1 hz
      obtain ⟨a, b⟩ := hb t (mem_compl.2 ht)
      omega
  · exact prod_le_pow_card _ _ _ fun t _ => by
      have := cutCount_le (Piv Λ i)ᶜ K lo hi t
      omega

theorem commApprox_of_cuts_grid (i : ℕ) : ∀ (N lam r : ℕ) (lo hi : Fin d → ℤ) (A : Finset (Cut d))
    (R : Finset (Fin d → ℤ)), (∀ m < i, Out Λ (Wc Λ m)) → 1 ≤ r → (∀ j < i, cl Λ j ≤ r) →
    A.card ≤ N → (∀ a ∈ A, a.2.1 ∉ Piv Λ i) → (∀ t ∉ Piv Λ i, hi t - lo t + 1 ≤ lam * r) →
    CutSet (prism Λ i lo hi) A (cutHolds Λ i) R →
    CommApprox (stepS Λ i) R (cclGrid d i N lam * ms Λ i * r ^ (d - i - 1)) := by
  induction i with
  | zero =>
    intro N lam r lo hi A R hout hr hcl hN hA hside hR
    have h := secOK_zero Λ
    have key := commApprox_cells_grid Λ h hout (L := 0) (fun j hj => absurd hj (Nat.not_lt_zero j))
      hA hR (2 * d * (d - 0) * (1 + Bs d d) * ms Λ 0 * (lam * r) ^ (d - 0 - 1)) 0
      (fun lo' hi' hsb => commApprox_prism h hout (lam * r) fun t ht => by
        have a := hsb t (mem_compl.2 ht)
        have b := hside t ht
        push_cast
        omega)
      (fun lo' hi' _ hne a ha h1 h2 => by
        have := hne a.2.1 (hA a ha)
        simp only [mul_zero, Nat.cast_zero, sub_zero, add_zero] at h1 h2
        exfalso
        omega)
    refine key.mono ?_
    have hc : (Piv Λ 0)ᶜ.card = d := by
      rw [card_free Λ (fun m hm => absurd hm (Nat.not_lt_zero m)), Nat.sub_zero]
    have h4 : (2 * A.card + 1) ^ (Piv Λ 0)ᶜ.card ≤ (2 * N + 1) ^ d := by
      rw [hc]
      exact Nat.pow_le_pow_left (by omega) d
    calc (2 * A.card + 1) ^ (Piv Λ 0)ᶜ.card *
          (2 * d * (d - 0) * (1 + Bs d d) * ms Λ 0 * (lam * r) ^ (d - 0 - 1) + 0)
        ≤ (2 * N + 1) ^ d *
          (2 * d * (d - 0) * (1 + Bs d d) * ms Λ 0 * (lam * r) ^ (d - 0 - 1) + 0) :=
          Nat.mul_le_mul_right _ h4
      _ = cclGrid d 0 N lam * ms Λ 0 * r ^ (d - 0 - 1) := by
          simp only [cclGrid, Nat.sub_zero, add_zero, mul_pow]
          ring
  | succ i ih =>
    intro N lam r lo hi A R hout hr hcl hN hA hside hR
    have ho := hout i (Nat.lt_succ_self i)
    have h := secOK Λ i fun m hm => hout m (by omega)
    have h' := h.succ ho
    have hg := hasPivots_succ ho
    have hid := lt_d_of_out Λ ho
    have hl1 : 1 ≤ cl Λ i := one_le_cl Λ ho
    have hlr : cl Λ i ≤ r := hcl i (Nat.lt_succ_self i)
    have hLi : ∀ j < i + 1, cl Λ j ≤ cl Λ i := fun j hj => cl_mono Λ (by omega) ho
    have hprism := fun lo' hi' (hsb : SubBox (Piv Λ (i + 1))ᶜ lo' hi' lo hi) =>
      commApprox_prism h' hout (lam * r) (lo := lo') (hi := hi') fun t ht => by
        have a := hsb t (mem_compl.2 ht)
        have b := hside t ht
        push_cast
        omega
    by_cases hf0 : d - (i + 1) = 0
    · have hAe : A = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => ?_
        have hc : (Piv Λ (i + 1))ᶜ.card = 0 := by rw [card_free Λ hg]; omega
        rw [card_eq_zero] at hc
        have := mem_compl.2 (hA a ha)
        rw [hc] at this
        exact notMem_empty _ this
      subst hAe
      have key := commApprox_cells_grid Λ h' hout (L := cl Λ i) hLi hA hR 0 0
        (fun lo' hi' hsb => (hprism lo' hi' hsb).mono (by rw [hf0]; simp))
        (fun _ _ _ _ a ha => absurd ha (notMem_empty a))
      exact key.mono (by simp)
    · set f := d - (i + 1) with hf
      have hf1 : 1 ≤ f := by omega
      have hfc : (Piv Λ (i + 1))ᶜ.card = f := card_free Λ hg
      set ct := cclGrid d i (nD d N) (2 * tau d) * ms Λ i * cl Λ i ^ (d - i - 1) with hct
      have hdi : d - i - 1 = f := by omega
      have key := commApprox_cells_grid Λ h' hout (L := cl Λ i) hLi hA hR
        (2 * d * f * (1 + Bs d d) * ms Λ (i + 1) * (lam * r) ^ (f - 1))
        (2 * sgB d * ((lam + 1) * r) ^ (f - 1) * (cclGrid d i (nD d N) (2 * tau d) * muB d *
          ms Λ (i + 1))) hprism ?_
      · refine key.mono ?_
        have h4 : (2 * A.card + 1) ^ (Piv Λ (i + 1))ᶜ.card ≤ (2 * N + 1) ^ f := by
          rw [hfc]
          exact Nat.pow_le_pow_left (by omega) f
        have hsg : 2 * sgB d * ((lam + 1) * r) ^ (f - 1) *
            (cclGrid d i (nD d N) (2 * tau d) * muB d * ms Λ (i + 1)) ≤
            f * ((2 * sgB d + 1) * (lam + 1) ^ (f - 1) * muB d *
              cclGrid d i (nD d N) (2 * tau d)) * ms Λ (i + 1) * r ^ (f - 1) := by
          have e : 2 * sgB d * ((lam + 1) * r) ^ (f - 1) *
              (cclGrid d i (nD d N) (2 * tau d) * muB d * ms Λ (i + 1)) =
              1 * (2 * sgB d * (lam + 1) ^ (f - 1) * muB d * cclGrid d i (nD d N) (2 * tau d)) *
                ms Λ (i + 1) * r ^ (f - 1) := by
            rw [mul_pow]
            ring
          rw [e]
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hf1 ?_))
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
          omega
        calc (2 * A.card + 1) ^ (Piv Λ (i + 1))ᶜ.card *
              (2 * d * f * (1 + Bs d d) * ms Λ (i + 1) * (lam * r) ^ (f - 1) +
                2 * sgB d * ((lam + 1) * r) ^ (f - 1) *
                  (cclGrid d i (nD d N) (2 * tau d) * muB d * ms Λ (i + 1)))
            ≤ (2 * N + 1) ^ f *
                (f * (2 * d * (1 + Bs d d) * lam ^ (f - 1)) * ms Λ (i + 1) * r ^ (f - 1) +
                  f * ((2 * sgB d + 1) * (lam + 1) ^ (f - 1) * muB d *
                    cclGrid d i (nD d N) (2 * tau d)) * ms Λ (i + 1) * r ^ (f - 1)) := by
              refine Nat.mul_le_mul h4 (Nat.add_le_add (le_of_eq ?_) hsg)
              rw [mul_pow]
              ring
          _ = cclGrid d (i + 1) N lam * ms Λ (i + 1) * r ^ (d - (i + 1) - 1) := by
              rw [← hf]
              simp only [cclGrid]
              rw [← hf]
              ring
      · intro lo' hi' hsb hne a ha h1 h2
        have hq0 : a.2.1 ∈ (Piv Λ (i + 1))ᶜ := mem_compl.2 (hA a ha)
        set M : Fin d → ℕ := fun t => ((hi' t - lo' t + 1).toNat + cl Λ i - 1) / cl Λ i with hM
        have hMge : ∀ t ∈ (Piv Λ (i + 1))ᶜ, hi' t - lo' t + 1 ≤ (M t : ℤ) * cl Λ i := by
          intro t ht
          have a1 := hne t (mem_compl.1 ht)
          have a2 := ceil_mul_ge (s := (hi' t - lo' t + 1).toNat) hl1
          have a3 : (((hi' t - lo' t + 1).toNat : ℕ) : ℤ) ≤ ((M t * cl Λ i : ℕ) : ℤ) := by
            exact_mod_cast a2
          push_cast at a3
          omega
        have hMle : ∀ t, M t * cl Λ i ≤ (hi' t - lo' t + 1).toNat + cl Λ i - 1 := fun t =>
          Nat.div_mul_le_self _ _
        refine (commApprox_tiles (Piv Λ (i + 1))ᶜ R lo' hi' (cl Λ i) hl1 M hMge ct
          fun k hk => ?_).mono ?_
        · set lk : Fin d → ℤ := fun t => lo' t + k t * cl Λ i with hlk
          set hk' : Fin d → ℤ := fun t => min (hi' t) (lo' t + k t * cl Λ i + cl Λ i - 1)
            with hhk'
          have hsub : ∀ t ∉ Piv Λ (i + 1), lo t ≤ lk t ∧ hk' t ≤ hi t := by
            intro t ht
            have a1 := hsb t (mem_compl.2 ht)
            have a2 : 0 ≤ k t * cl Λ i := mul_nonneg (hk t (mem_compl.2 ht)).1 (by positivity)
            refine ⟨?_, (min_le_left _ _).trans a1.2⟩
            simp only [hlk]
            omega
          have hsat := sat_descend Λ hout hsub hR
          have hR' : ∀ z ∈ R.filter (InBox (Piv Λ (i + 1))ᶜ lk hk'), z ∈ canS Λ (i + 1) :=
            fun z hz => ((mem_prism Λ h').1 (hR.1 (mem_filter.1 hz).1)).1
          refine commApprox_lift h h' hR' ?_
          have hτ : tau i * cl Λ i + 1 ≤ 2 * tau d * cl Λ i := by
            have b1 : tau i * cl Λ i ≤ tau d * cl Λ i := Nat.mul_le_mul_right _ (tau_mono hid.le)
            have b2 : 1 ≤ tau d * cl Λ i := by simpa using Nat.mul_le_mul (one_le_tau d) hl1
            nlinarith
          have hl2 : cl Λ i ≤ 2 * tau d * cl Λ i := by
            have b2 : 1 ≤ tau d := one_le_tau d
            nlinarith
          refine ih (nD d N) (2 * tau d) (cl Λ i) (Function.update lk (pv (cv Λ) i) 0)
            (Function.update hk' (pv (cv Λ) i) ((tau i * cl Λ i : ℕ) : ℤ)) (descA Λ i A) _
            (fun m hm => hout m (by omega)) hl1 (fun j hj => cl_mono Λ hj.le ho)
            ((card_descA_le Λ i A).trans (nD_mono d hN)) (descA_free Λ hg hA) ?_ hsat
          intro t ht
          by_cases htp : t = pv (cv Λ) i
          · rw [htp, Function.update_self, Function.update_self]
            have : (((tau i * cl Λ i : ℕ) : ℤ)) + 1 ≤ ((2 * tau d * cl Λ i : ℕ) : ℤ) := by
              exact_mod_cast hτ
            push_cast at this ⊢
            linarith
          · rw [Function.update_of_ne htp, Function.update_of_ne htp]
            have a1 : min (hi' t) (lo' t + k t * cl Λ i + cl Λ i - 1) ≤
                lo' t + k t * cl Λ i + cl Λ i - 1 := min_le_right _ _
            have a2 : ((cl Λ i : ℕ) : ℤ) ≤ ((2 * tau d * cl Λ i : ℕ) : ℤ) := by
              exact_mod_cast hl2
            simp only [hhk', hlk]
            push_cast at a2 ⊢
            omega
        · have hq0side : hi' a.2.1 - lo' a.2.1 + 1 ≤ 2 * ((sgB d * cl Λ i : ℕ) : ℤ) := by omega
          have hM0 : M a.2.1 ≤ 2 * sgB d := by
            have a1 := hMle a.2.1
            have a2 : (hi' a.2.1 - lo' a.2.1 + 1).toNat ≤ 2 * (sgB d * cl Λ i) := by
              have : ((2 * (sgB d * cl Λ i) : ℕ) : ℤ) = 2 * ((sgB d * cl Λ i : ℕ) : ℤ) := by
                push_cast
                ring
              omega
            have a3 : M a.2.1 * cl Λ i < (2 * sgB d + 1) * cl Λ i := by
              have : (2 * sgB d + 1) * cl Λ i = 2 * (sgB d * cl Λ i) + cl Λ i := by ring
              omega
            exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right a3)
          have hMt : ∀ t ∈ (Piv Λ (i + 1))ᶜ, t ≠ a.2.1 → M t * cl Λ i ≤ (lam + 1) * r := by
            intro t ht _
            have a1 := hMle t
            have a2 := hsb t ht
            have a3 := hside t (mem_compl.1 ht)
            have a4 : (hi' t - lo' t + 1).toNat ≤ lam * r := by
              have : ((lam * r : ℕ) : ℤ) = (lam : ℤ) * r := by push_cast; ring
              omega
            have : (lam + 1) * r = lam * r + r := by ring
            omega
          have hP := prod_tiles_le hq0 M (cl Λ i) (2 * sgB d) ((lam + 1) * r) hM0 hMt
          rw [hfc] at hP
          have hm := ms_mul_cl_le Λ hout
          rw [hct, hdi]
          calc (∏ t ∈ (Piv Λ (i + 1))ᶜ, M t) *
                (cclGrid d i (nD d N) (2 * tau d) * ms Λ i * cl Λ i ^ f)
              = ((∏ t ∈ (Piv Λ (i + 1))ᶜ, M t) * cl Λ i ^ (f - 1)) *
                  (cclGrid d i (nD d N) (2 * tau d) * (ms Λ i * cl Λ i)) := by
                rw [show cl Λ i ^ f = cl Λ i ^ (f - 1) * cl Λ i by
                  rw [← pow_succ]
                  congr 1
                  omega]
                ring
            _ ≤ (2 * sgB d * ((lam + 1) * r) ^ (f - 1)) *
                  (cclGrid d i (nD d N) (2 * tau d) * (muB d * ms Λ (i + 1))) :=
                Nat.mul_le_mul hP (Nat.mul_le_mul_left _ hm)
            _ = 2 * sgB d * ((lam + 1) * r) ^ (f - 1) * (cclGrid d i (nD d N) (2 * tau d) *
                  muB d * ms Λ (i + 1)) := by ring

end B0180
