module

public import B0180.Commuting.GridWitness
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

def tileIndex (F : Finset (Fin d)) (lo : Fin d → ℤ) (l : ℕ) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun t => if t ∈ F then (z t - lo t) / l else 0

theorem approximatedBy_tiles {T : Fin d → (Fin d → ℤ) → Fin d → ℤ} (F : Finset (Fin d))
    (R : Finset (Fin d → ℤ)) (lo hi : Fin d → ℤ) (l : ℕ) (hl : 1 ≤ l) (M : Fin d → ℕ)
    (hM : ∀ t ∈ F, hi t - lo t + 1 ≤ (M t : ℤ) * l) (c : ℕ)
    (W : (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ)
    (H : ∀ k : Fin d → ℤ, (∀ t ∈ F, 0 ≤ k t ∧ k t < M t) →
      ApproximatedBy T (R.filter (InBox F (fun t => lo t + k t * l)
        (fun t => min (hi t) (lo t + k t * l + l - 1)))) c (W k)) :
    ApproximatedBy T (R.filter (InBox F lo hi)) ((∏ t ∈ F, M t) * c) (fiberMap
          (tileIndex F lo l) W) := by
  classical
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  set S := Fintype.piFinset fun t => if t ∈ F then Ico (0 : ℤ) (M t) else ({0} : Finset ℤ)
    with hS
  have hcard : S.card = ∏ t ∈ F, M t := by
    rw [hS, Fintype.card_piFinset]
    rw [show (∏ t, (if t ∈ F then Ico (0 : ℤ) (M t) else ({0} : Finset ℤ)).card) =
        ∏ t, (if t ∈ F then M t else 1) from prod_congr rfl fun t _ => by
          split_ifs <;> simp [Int.card_Ico]]
    rw [prod_ite_mem univ F, univ_inter]
  have hmaps : ∀ z ∈ R.filter (InBox F lo hi), tileIndex F lo l z ∈ S := by
    intro z hz
    obtain ⟨-, hb⟩ := mem_filter.1 hz
    rw [hS, Fintype.mem_piFinset]
    intro t
    by_cases ht : t ∈ F
    · simp only [tileIndex, ite_eq_left ht, mem_Ico]
      obtain ⟨a, b⟩ := hb t ht
      refine ⟨Int.ediv_nonneg (by omega) hl'.le, (Int.ediv_lt_iff_lt_mul hl').2 ?_⟩
      have := hM t ht
      omega
    · simp [tileIndex, ht]
  have hfib : ∀ k ∈ S,
      ApproximatedBy T ((R.filter (InBox F lo hi)).filter fun z => tileIndex F lo l
            z = k) c (W k) := by
    intro k hk
    have hk' : ∀ t ∈ F, 0 ≤ k t ∧ k t < M t := by
      intro t ht
      have := Fintype.mem_piFinset.1 hk t
      rw [ite_eq_left ht, mem_Ico] at this
      exact this
    have hk0 : ∀ t ∉ F, k t = 0 := by
      intro t ht
      have := Fintype.mem_piFinset.1 hk t
      rw [ite_eq_right ht, mem_singleton] at this
      exact this
    have e : ((R.filter (InBox F lo hi)).filter fun z => tileIndex F lo l z = k) =
        R.filter (InBox F (fun t => lo t + k t * l)
          (fun t => min (hi t) (lo t + k t * l + l - 1))) := by
      ext z
      simp only [mem_filter, InBox]
      constructor
      · rintro ⟨⟨hz, hb⟩, hfz⟩
        refine ⟨hz, fun t ht => ?_⟩
        have e1 : (z t - lo t) / l = k t := by
          have := congrFun hfz t
          simp only [tileIndex, ite_eq_left ht] at this
          exact this
        have a1 : k t * l ≤ z t - lo t := (Int.le_ediv_iff_mul_le hl').1 e1.ge
        have a2 : z t - lo t < (k t + 1) * l := (Int.ediv_lt_iff_lt_mul hl').1 (by omega)
        rw [add_mul, one_mul] at a2
        exact ⟨by omega, le_min (hb t ht).2 (by omega)⟩
      · rintro ⟨hz, hb⟩
        have hle : ∀ t ∈ F, lo t ≤ z t ∧ z t ≤ hi t := by
          intro t ht
          obtain ⟨a, b⟩ := hb t ht
          have h0 : 0 ≤ k t * l := mul_nonneg (hk' t ht).1 hl'.le
          exact ⟨by omega, b.trans (min_le_left _ _)⟩
        refine ⟨⟨hz, hle⟩, funext fun t => ?_⟩
        by_cases ht : t ∈ F
        · simp only [tileIndex, ite_eq_left ht]
          obtain ⟨a, b⟩ := hb t ht
          have b' := b.trans (min_le_right _ _)
          refine le_antisymm ?_ ((Int.le_ediv_iff_mul_le hl').2 (by omega))
          have : (z t - lo t) / l < k t + 1 := (Int.ediv_lt_iff_lt_mul hl').2 (by
            rw [add_mul, one_mul]
            omega)
          omega
        · simp only [tileIndex, ite_eq_right ht]
          exact (hk0 t ht).symm
    rw [e]
    exact H k hk'
  have key := approximatedBy_fibers (tileIndex F lo l) (fun _ => c) W S _ hmaps hfib
  rwa [sum_const, hcard, smul_eq_mul] at key

variable [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

noncomputable def cutsOf (i L : ℕ) (A : Finset (Cut d)) : Finset (Fin d × ℤ) :=
  A.biUnion fun a =>
    {(a.2.1, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ)),
      (a.2.1, a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ))}

def StripCell (i L : ℕ) (A : Finset (Cut d)) (lo hi : Fin d → ℤ) : Prop :=
  ∃ a ∈ A, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ) ≤ lo a.2.1 ∧
    hi a.2.1 < a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ)

open Classical in
noncomputable def cellChoice (i L : ℕ) (A : Finset (Cut d))
    (ws : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ) (lo hi : Fin d → ℤ) :
    Fin d → (Fin d → ℤ) → Fin d → ℤ :=
  if StripCell Λ i L A lo hi then ws lo hi else repMap Λ i lo hi

noncomputable def cellsMap (i L : ℕ) (A : Finset (Cut d)) (lo hi : Fin d → ℤ)
    (ws : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ) :
    Fin d → (Fin d → ℤ) → Fin d → ℤ :=
  fiberMap (cellLower (Piv Λ i)ᶜ (cutsOf Λ i L A) lo hi) fun a =>
    cellChoice Λ i L A ws a (cellUpper (Piv Λ i)ᶜ (cutsOf Λ i L A) lo hi a)

theorem approximatedBy_cells_grid {i : ℕ} (h : IsSection Λ i) (hout : ∀ m < i, Out Λ (Wc Λ m)) {L
      : ℕ}
    (hL : ∀ j < i, cl Λ j ≤ L) {lo hi : Fin d → ℤ} {A : Finset (Cut d)}
    {R : Finset (Fin d → ℤ)} (hA : ∀ a ∈ A, a.2.1 ∉ Piv Λ i)
    (hR : CutSet (prism Λ i lo hi) A (cutHolds Λ i) R) (cp cs : ℕ)
    (hp : ∀ lo' hi', SubBox (Piv Λ i)ᶜ lo' hi' lo hi →
      ApproximatedBy (stepS Λ i) (prism Λ i lo' hi') cp (repMap Λ i lo' hi'))
    (ws : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ)
    (hs : ∀ lo' hi', SubBox (Piv Λ i)ᶜ lo' hi' lo hi → (∀ t ∉ Piv Λ i, lo' t ≤ hi' t) →
      ∀ a ∈ A, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ) ≤ lo' a.2.1 →
        hi' a.2.1 < a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ) →
        ApproximatedBy (stepS Λ i) (R.filter (InBox (Piv Λ i)ᶜ lo' hi')) cs (ws lo' hi')) :
    ApproximatedBy (stepS Λ i) R ((2 * A.card + 1) ^ (Piv Λ i)ᶜ.card * (cp + cs))
      (cellsMap Λ i L A lo hi ws) := by
  classical
  have hKc : (cutsOf Λ i L A).card ≤ 2 * A.card := by
    refine card_biUnion_le.trans ((sum_le_sum fun a _ => card_le_two).trans ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  have hRe : R.filter (InBox (Piv Λ i)ᶜ lo hi) = R :=
    filter_true_of_mem fun z hz => ((mem_prism Λ h).1 (hR.1 hz)).2
  have key := approximatedBy_grid (T := stepS Λ i) (Piv Λ i)ᶜ R (cp + cs) (cutsOf Λ i L A) lo hi
    (cellChoice Λ i L A ws) (fun lo' hi' hsb hu => ?_)
  · rw [hRe] at key
    refine key.mono (Nat.mul_le_mul_right _ ?_)
    exact prod_le_pow_card _ _ _ fun t _ => by
      have := cutCount_le (Piv Λ i)ᶜ (cutsOf Λ i L A) lo hi t
      omega
  · unfold cellChoice
    by_cases hne : ∀ t ∉ Piv Λ i, lo' t ≤ hi' t
    · by_cases hst : StripCell Λ i L A lo' hi'
      · rw [ite_eq_left hst]
        obtain ⟨a, ha, h1, h2⟩ := hst
        exact (hs lo' hi' hsb hne a ha h1 h2).mono (Nat.le_add_left _ _)
      · rw [ite_eq_right hst]
        unfold StripCell at hst
        push Not at hst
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
          exact approximatedBy_of_eq_empty hem _ _
    · push Not at hne
      obtain ⟨t, ht, hlt⟩ := hne
      refine approximatedBy_of_eq_empty (eq_empty_of_forall_notMem fun z hz => ?_) _ _
      obtain ⟨-, hb⟩ := mem_filter.1 hz
      obtain ⟨a, b⟩ := hb t (mem_compl.2 ht)
      omega

noncomputable def tileMap : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → Finset (Cut d) →
    Fin d → (Fin d → ℤ) → Fin d → ℤ
  | 0, lo, hi, A => cellsMap Λ 0 0 A lo hi fun lo' hi' => repMap Λ 0 lo' hi'
  | i + 1, lo, hi, A => cellsMap Λ (i + 1) (cl Λ i) A lo hi fun lo' hi' =>
      fiberMap (tileIndex (Piv Λ (i + 1))ᶜ lo' (cl Λ i)) fun k =>
        tileMap i (Function.update (fun t => lo' t + k t * cl Λ i) (pv (cv Λ) i) 0)
          (Function.update (fun t => min (hi' t) (lo' t + k t * cl Λ i + cl Λ i - 1))
            (pv (cv Λ) i) ((tau i * cl Λ i : ℕ) : ℤ))
          (descA Λ i A)

theorem approximatedBy_of_cuts (i : ℕ) : ∀ (N lam r : ℕ) (lo hi : Fin d → ℤ)
    (A : Finset (Cut d)) (R : Finset (Fin d → ℤ)), (∀ m < i, Out Λ (Wc Λ m)) → 1 ≤ r →
    (∀ j < i, cl Λ j ≤ r) → A.card ≤ N → (∀ a ∈ A, a.2.1 ∉ Piv Λ i) →
    (∀ t ∉ Piv Λ i, hi t - lo t + 1 ≤ lam * r) → CutSet (prism Λ i lo hi) A (cutHolds Λ i) R →
    ApproximatedBy (stepS Λ i) R (cclGrid d i N lam * ms Λ i * r ^ (d - i - 1))
      (tileMap Λ i lo hi A) := by
  induction i with
  | zero =>
    intro N lam r lo hi A R hout hr hcl hN hA hside hR
    have h := secOK_zero Λ
    rw [tileMap]
    have key := approximatedBy_cells_grid Λ h hout (L := 0) (fun j hj => absurd hj
          (Nat.not_lt_zero j))
      hA hR (2 * d * (d - 0) * (1 + Bs d d) * ms Λ 0 * (lam * r) ^ (d - 0 - 1)) 0
      (fun lo' hi' hsb => approximatedBy_prism h hout (lam * r) fun t ht => by
        have a := hsb t (mem_compl.2 ht)
        have b := hside t ht
        push_cast
        omega)
      (fun lo' hi' => repMap Λ 0 lo' hi')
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
      approximatedBy_prism h' hout (lam * r) (lo := lo') (hi := hi') fun t ht => by
        have a := hsb t (mem_compl.2 ht)
        have b := hside t ht
        push_cast
        omega
    rw [tileMap]
    by_cases hf0 : d - (i + 1) = 0
    · have hAe : A = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => ?_
        have hc : (Piv Λ (i + 1))ᶜ.card = 0 := by rw [card_free Λ hg]; omega
        rw [card_eq_zero] at hc
        have := mem_compl.2 (hA a ha)
        rw [hc] at this
        exact notMem_empty _ this
      subst hAe
      exact (approximatedBy_cells_grid Λ h' hout (L := cl Λ i) hLi hA hR 0 0
        (fun lo' hi' hsb => (hprism lo' hi' hsb).mono (by rw [hf0]; simp)) _
        (fun _ _ _ _ a ha => absurd ha (notMem_empty a))).mono (by simp)
    · set f := d - (i + 1) with hf
      have hf1 : 1 ≤ f := by omega
      have hfc : (Piv Λ (i + 1))ᶜ.card = f := card_free Λ hg
      set ct := cclGrid d i (nD d N) (2 * tau d) * ms Λ i * cl Λ i ^ (d - i - 1) with hct
      have hdi : d - i - 1 = f := by omega
      refine (approximatedBy_cells_grid Λ h' hout (L := cl Λ i) hLi hA hR
        (2 * d * f * (1 + Bs d d) * ms Λ (i + 1) * (lam * r) ^ (f - 1))
        (2 * sgB d * ((lam + 1) * r) ^ (f - 1) * (cclGrid d i (nD d N) (2 * tau d) * muB d *
          ms Λ (i + 1))) hprism _ ?_).mono ?_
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
        refine (approximatedBy_tiles (Piv Λ (i + 1))ᶜ R lo' hi' (cl Λ i) hl1 M hMge ct _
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
          refine approximatedBy_lift h h' hR' ?_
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
      · have h4 : (2 * A.card + 1) ^ (Piv Λ (i + 1))ᶜ.card ≤ (2 * N + 1) ^ f := by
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

end B0180
