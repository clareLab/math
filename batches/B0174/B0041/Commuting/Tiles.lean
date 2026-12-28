module

public import B0041.Commuting.Descent

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ}

def SubBox (F : Finset (Fin d)) (lo' hi' lo hi : Fin d → ℤ) : Prop :=
  ∀ t ∈ F, lo t ≤ lo' t ∧ hi' t ≤ hi t

def AvoidsCuts (F : Finset (Fin d)) (K : Finset (Fin d × ℤ)) (lo hi : Fin d → ℤ) : Prop :=
  ∀ κ ∈ K, κ.1 ∈ F → κ.2 ≤ lo κ.1 ∨ hi κ.1 < κ.2

theorem commApprox_split {T : Fin d → (Fin d → ℤ) → Fin d → ℤ} (F : Finset (Fin d))
    (R : Finset (Fin d → ℤ)) (c : ℕ) (K : Finset (Fin d × ℤ)) :
    ∀ lo hi : Fin d → ℤ, (∀ lo' hi', SubBox F lo' hi' lo hi → AvoidsCuts F K lo' hi' →
      CommApprox T (R.filter (InBox F lo' hi')) c) →
      CommApprox T (R.filter (InBox F lo hi)) (2 ^ K.card * c) := by
  induction K using Finset.induction_on with
  | empty =>
    intro lo hi H
    rw [card_empty, pow_zero, one_mul]
    exact H lo hi (fun t _ => ⟨le_rfl, le_rfl⟩) (fun κ hκ => absurd hκ (notMem_empty κ))
  | insert κ K hκ ih =>
    intro lo hi H
    rw [card_insert_of_notMem hκ, pow_succ]
    by_cases hin : κ.1 ∈ F ∧ lo κ.1 < κ.2 ∧ κ.2 ≤ hi κ.1
    · obtain ⟨hF, h1, h2⟩ := hin
      have hhi : ∀ t, Function.update hi κ.1 (κ.2 - 1) t ≤ hi t := by
        intro t
        by_cases htk : t = κ.1
        · rw [htk, Function.update_self]
          omega
        · rw [Function.update_of_ne htk]
      have hlo : ∀ t, lo t ≤ Function.update lo κ.1 κ.2 t := by
        intro t
        by_cases htk : t = κ.1
        · rw [htk, Function.update_self]
          omega
        · rw [Function.update_of_ne htk]
      have e : R.filter (InBox F lo hi) = R.filter (InBox F lo (Function.update hi κ.1 (κ.2 - 1))) ∪
          R.filter (InBox F (Function.update lo κ.1 κ.2) hi) := by
        ext z
        simp only [mem_filter, mem_union, InBox]
        constructor
        · rintro ⟨hz, hb⟩
          by_cases hz1 : z κ.1 ≤ κ.2 - 1
          · refine Or.inl ⟨hz, fun t ht => ?_⟩
            by_cases htk : t = κ.1
            · rw [htk, Function.update_self]
              exact ⟨(hb κ.1 hF).1, hz1⟩
            · rw [Function.update_of_ne htk]
              exact hb t ht
          · refine Or.inr ⟨hz, fun t ht => ?_⟩
            by_cases htk : t = κ.1
            · rw [htk, Function.update_self]
              exact ⟨by omega, (hb κ.1 hF).2⟩
            · rw [Function.update_of_ne htk]
              exact hb t ht
        · rintro (⟨hz, hb⟩ | ⟨hz, hb⟩)
          · exact ⟨hz, fun t ht => ⟨(hb t ht).1, (hb t ht).2.trans (hhi t)⟩⟩
          · exact ⟨hz, fun t ht => ⟨(hlo t).trans (hb t ht).1, (hb t ht).2⟩⟩
      have hd : Disjoint (R.filter (InBox F lo (Function.update hi κ.1 (κ.2 - 1))))
          (R.filter (InBox F (Function.update lo κ.1 κ.2) hi)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have a := ((mem_filter.1 hz1).2 κ.1 hF).2
        have b := ((mem_filter.1 hz2).2 κ.1 hF).1
        rw [Function.update_self] at a b
        omega
      rw [e, show 2 ^ K.card * 2 * c = 2 ^ K.card * c + 2 ^ K.card * c by ring]
      refine commApprox_union hd (ih lo _ fun lo' hi' hs hu => H lo' hi' (fun t ht =>
        ⟨(hs t ht).1, (hs t ht).2.trans (hhi t)⟩) ?_) (ih _ hi fun lo' hi' hs hu =>
          H lo' hi' (fun t ht => ⟨(hlo t).trans (hs t ht).1, (hs t ht).2⟩) ?_)
      · intro κ' hκ' hF'
        rcases mem_insert.1 hκ' with rfl | hκ''
        · right
          have := (hs κ'.1 hF').2
          rw [Function.update_self] at this
          omega
        · exact hu κ' hκ'' hF'
      · intro κ' hκ' hF'
        rcases mem_insert.1 hκ' with rfl | hκ''
        · left
          have := (hs κ'.1 hF').1
          rw [Function.update_self] at this
          exact this
        · exact hu κ' hκ'' hF'
    · refine (ih lo hi fun lo' hi' hs hu => H lo' hi' hs fun κ' hκ' hF' => ?_).mono
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by norm_num)))
      rcases mem_insert.1 hκ' with rfl | hκ''
      · have hs1 := hs κ'.1 hF'
        by_cases h3 : κ'.2 ≤ lo κ'.1
        · exact Or.inl (h3.trans hs1.1)
        · right
          have : ¬ (κ'.2 ≤ hi κ'.1) := fun h4 => hin ⟨hF', by omega, h4⟩
          omega
      · exact hu κ' hκ'' hF'

theorem commApprox_tiles {T : Fin d → (Fin d → ℤ) → Fin d → ℤ} (F : Finset (Fin d))
    (R : Finset (Fin d → ℤ)) (lo hi : Fin d → ℤ) (l : ℕ) (hl : 1 ≤ l) (M : Fin d → ℕ)
    (hM : ∀ t ∈ F, hi t - lo t + 1 ≤ (M t : ℤ) * l) (c : ℕ)
    (H : ∀ k : Fin d → ℤ, (∀ t ∈ F, 0 ≤ k t ∧ k t < M t) →
      CommApprox T (R.filter (InBox F (fun t => lo t + k t * l)
        (fun t => min (hi t) (lo t + k t * l + l - 1)))) c) :
    CommApprox T (R.filter (InBox F lo hi)) ((∏ t ∈ F, M t) * c) := by
  classical
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  set f : (Fin d → ℤ) → Fin d → ℤ := fun z t => if t ∈ F then (z t - lo t) / l else 0 with hf
  set S := Fintype.piFinset fun t => if t ∈ F then Ico (0 : ℤ) (M t) else ({0} : Finset ℤ)
    with hS
  have hcard : S.card = ∏ t ∈ F, M t := by
    rw [hS, Fintype.card_piFinset]
    rw [show (∏ t, (if t ∈ F then Ico (0 : ℤ) (M t) else ({0} : Finset ℤ)).card) =
        ∏ t, (if t ∈ F then M t else 1) from prod_congr rfl fun t _ => by
          split_ifs <;> simp [Int.card_Ico]]
    rw [prod_ite_mem univ F, univ_inter]
  have hmaps : ∀ z ∈ R.filter (InBox F lo hi), f z ∈ S := by
    intro z hz
    obtain ⟨-, hb⟩ := mem_filter.1 hz
    rw [hS, Fintype.mem_piFinset]
    intro t
    by_cases ht : t ∈ F
    · simp only [hf, ite_eq_left ht, mem_Ico]
      obtain ⟨a, b⟩ := hb t ht
      refine ⟨Int.ediv_nonneg (by omega) hl'.le, (Int.ediv_lt_iff_lt_mul hl').2 ?_⟩
      have := hM t ht
      omega
    · simp [hf, ht]
  have hfib : ∀ k ∈ S, CommApprox T ((R.filter (InBox F lo hi)).filter fun z => f z = k) c := by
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
    have e : ((R.filter (InBox F lo hi)).filter fun z => f z = k) =
        R.filter (InBox F (fun t => lo t + k t * l)
          (fun t => min (hi t) (lo t + k t * l + l - 1))) := by
      ext z
      simp only [mem_filter, InBox]
      constructor
      · rintro ⟨⟨hz, hb⟩, hfz⟩
        refine ⟨hz, fun t ht => ?_⟩
        have e1 : (z t - lo t) / l = k t := by
          have := congrFun hfz t
          simp only [hf, ite_eq_left ht] at this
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
        · simp only [hf, ite_eq_left ht]
          obtain ⟨a, b⟩ := hb t ht
          have b' := b.trans (min_le_right _ _)
          refine le_antisymm ?_ ((Int.le_ediv_iff_mul_le hl').2 (by omega))
          have : (z t - lo t) / l < k t + 1 := (Int.ediv_lt_iff_lt_mul hl').2 (by
            rw [add_mul, one_mul]
            omega)
          omega
        · simp only [hf, ite_eq_right ht]
          exact (hk0 t ht).symm
    rw [e]
    exact H k hk'
  have key := commApprox_fibers f (fun _ => c) S _ hmaps hfib
  rwa [sum_const, hcard, smul_eq_mul] at key

theorem prod_tiles_le {F : Finset (Fin d)} {q0 : Fin d} (hq0 : q0 ∈ F) (M : Fin d → ℕ)
    (l A B : ℕ) (h0 : M q0 ≤ A) (h1 : ∀ t ∈ F, t ≠ q0 → M t * l ≤ B) :
    (∏ t ∈ F, M t) * l ^ (F.card - 1) ≤ A * B ^ (F.card - 1) := by
  classical
  rw [← mul_prod_erase F M hq0, ← card_erase_of_mem hq0, ← prod_const, mul_assoc,
    ← prod_mul_distrib, ← prod_const]
  exact Nat.mul_le_mul h0 (prod_le_prod fun t ht => h1 t (mem_of_mem_erase ht) (ne_of_mem_erase ht))

theorem ceil_mul_ge {s l : ℕ} (hl : 1 ≤ l) : s ≤ (s + l - 1) / l * l := by
  have := Nat.lt_div_mul_add (a := s + l - 1) (b := l) (by omega)
  omega

def commBound (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, N, lam => 4 ^ N * d * (2 * d * (1 + dispBound d d) * lam ^ (d - 1))
  | i + 1, N, lam => 4 ^ N * (d - (i + 1)) *
      (2 * d * (1 + dispBound d d) * lam ^ (d - (i + 1) - 1) +
        (2 * sgB d + 1) * (lam + 1) ^ (d - (i + 1) - 1) * muB d *
          commBound d i (nD d N) (2 * tau d))

variable [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

theorem commApprox_cells {i : ℕ} (h : IsSection Λ i) (hout : ∀ m < i, Out Λ (chainSpan Λ m)) {L : ℕ}
    (hL : ∀ j < i, cl Λ j ≤ L) {lo hi : Fin d → ℤ} {A : Finset (Threshold d)}
    {R : Finset (Fin d → ℤ)} (hA : ∀ a ∈ A, a.2.1 ∉ pivots Λ i)
    (hR : IsDefinedBy (prism Λ i lo hi) A (ThresholdHolds Λ i) R) (cp cs : ℕ)
    (hp : ∀ lo' hi', SubBox (pivots Λ i)ᶜ lo' hi' lo hi →
      CommApprox (stepS Λ i) (prism Λ i lo' hi') cp)
    (hs : ∀ lo' hi', SubBox (pivots Λ i)ᶜ lo' hi' lo hi → (∀ t ∉ pivots Λ i, lo' t ≤ hi' t) →
      ∀ a ∈ A, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ) ≤ lo' a.2.1 →
        hi' a.2.1 < a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ) →
        CommApprox (stepS Λ i) (R.filter (InBox (pivots Λ i)ᶜ lo' hi')) cs) :
    CommApprox (stepS Λ i) R (4 ^ A.card * (cp + cs)) := by
  classical
  set K : Finset (Fin d × ℤ) := A.biUnion fun a =>
    {(a.2.1, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ)),
      (a.2.1, a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ))} with hK
  have hKc : K.card ≤ 2 * A.card := by
    refine card_biUnion_le.trans ((sum_le_sum fun a _ => card_le_two).trans ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  have hRe : R.filter (InBox (pivots Λ i)ᶜ lo hi) = R :=
    filter_true_of_mem fun z hz => ((mem_prism Λ h).1 (hR.1 hz)).2
  rw [← hRe]
  refine (commApprox_split (pivots Λ i)ᶜ R (cp + cs) K lo hi fun lo' hi' hsb hu => ?_).mono
    (Nat.mul_le_mul_right _ ?_)
  · by_cases hne : ∀ t ∉ pivots Λ i, lo' t ≤ hi' t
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
            (ThresholdHolds Λ i a z ↔ ThresholdHolds Λ i a z') := by
          intro a ha z hz z' hz'
          obtain ⟨hzc, hzb⟩ := (mem_prism Λ h).1 hz
          obtain ⟨hzc', hzb'⟩ := (mem_prism Λ h).1 hz'
          have hq := mem_compl.2 (hA a ha)
          have b1 := hzb _ hq
          have b2 := hzb' _ hq
          rcases hc a ha with h1 | h1
          · exact ⟨fun _ => h.threshold_true hout hL a hzc' (by omega),
              fun _ => h.threshold_true hout hL a hzc (by omega)⟩
          · exact ⟨fun h2 => absurd h2 (h.threshold_false hout hL a hzc (by omega)),
              fun h2 => absurd h2 (h.threshold_false hout hL a hzc' (by omega))⟩
        by_cases hem : (R.filter (InBox (pivots Λ i)ᶜ lo' hi')).Nonempty
        · obtain ⟨z0, hz0⟩ := hem
          obtain ⟨hz0R, hz0b⟩ := mem_filter.1 hz0
          have hz0p : z0 ∈ prism Λ i lo' hi' :=
            (mem_prism Λ h).2 ⟨((mem_prism Λ h).1 (hR.1 hz0R)).1, hz0b⟩
          have he : R.filter (InBox (pivots Λ i)ᶜ lo' hi') = prism Λ i lo' hi' := by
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
  · calc 2 ^ K.card ≤ 2 ^ (2 * A.card) := Nat.pow_le_pow_right (by norm_num) hKc
      _ = 4 ^ A.card := by rw [pow_mul]; norm_num

theorem commApprox_of_isDefinedBy (i : ℕ) : ∀ (N lam r : ℕ) (lo hi : Fin d → ℤ)
    (A : Finset (Threshold d))
    (R : Finset (Fin d → ℤ)), (∀ m < i, Out Λ (chainSpan Λ m)) → 1 ≤ r → (∀ j < i, cl Λ j ≤ r) →
    A.card ≤ N → (∀ a ∈ A, a.2.1 ∉ pivots Λ i) → (∀ t ∉ pivots Λ i, hi t - lo t + 1 ≤ lam * r) →
    IsDefinedBy (prism Λ i lo hi) A (ThresholdHolds Λ i) R →
    CommApprox (stepS Λ i) R (commBound d i N lam * ms Λ i * r ^ (d - i - 1)) := by
  induction i with
  | zero =>
    intro N lam r lo hi A R hout hr hcl hN hA hside hR
    have h := isSection_zero Λ
    have key := commApprox_cells Λ h hout (L := 0) (fun j hj => absurd hj (Nat.not_lt_zero j)) hA hR
      (2 * d * d * (1 + dispBound d d) * ms Λ 0 * (lam * r) ^ (d - 1)) 0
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
    have h4 : 4 ^ A.card ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    calc 4 ^ A.card * (2 * d * d * (1 + dispBound d d) * ms Λ 0 * (lam * r) ^ (d - 1) + 0)
        ≤ 4 ^ N * (2 * d * d * (1 + dispBound d d) * ms Λ 0 * (lam * r) ^ (d - 1)) :=
          Nat.mul_le_mul_right _ h4
      _ = commBound d 0 N lam * ms Λ 0 * r ^ (d - 1) := by
          simp only [commBound, mul_pow]
          ring
  | succ i ih =>
    intro N lam r lo hi A R hout hr hcl hN hA hside hR
    have ho := hout i (Nat.lt_succ_self i)
    have h := isSection Λ i fun m hm => hout m (by omega)
    have h' := h.succ ho
    have hg := hasPivots_succ ho
    have hid := lt_d_of_out Λ ho
    have hl1 : 1 ≤ cl Λ i := one_le_cl Λ ho
    have hlr : cl Λ i ≤ r := hcl i (Nat.lt_succ_self i)
    have hLi : ∀ j < i + 1, cl Λ j ≤ cl Λ i := fun j hj => cl_mono Λ (by omega) ho
    have hprism := fun lo' hi' (hsb : SubBox (pivots Λ (i + 1))ᶜ lo' hi' lo hi) =>
      commApprox_prism h' hout (lam * r) (lo := lo') (hi := hi') fun t ht => by
        have a := hsb t (mem_compl.2 ht)
        have b := hside t ht
        push_cast
        omega
    by_cases hf0 : d - (i + 1) = 0
    · have hAe : A = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => ?_
        have hc : (pivots Λ (i + 1))ᶜ.card = 0 := by rw [card_free Λ hg]; omega
        rw [card_eq_zero] at hc
        have := mem_compl.2 (hA a ha)
        rw [hc] at this
        exact notMem_empty _ this
      subst hAe
      have key := commApprox_cells Λ h' hout (L := cl Λ i) hLi hA hR 0 0
        (fun lo' hi' hsb => (hprism lo' hi' hsb).mono (by rw [hf0]; simp))
        (fun _ _ _ _ a ha => absurd ha (notMem_empty a))
      exact key.mono (by simp)
    · set f := d - (i + 1) with hf
      have hf1 : 1 ≤ f := by omega
      have hfc : (pivots Λ (i + 1))ᶜ.card = f := card_free Λ hg
      set ct := commBound d i (nD d N) (2 * tau d) * ms Λ i * cl Λ i ^ (d - i - 1) with hct
      have hdi : d - i - 1 = f := by omega
      have key := commApprox_cells Λ h' hout (L := cl Λ i) hLi hA hR
        (2 * d * f * (1 + dispBound d d) * ms Λ (i + 1) * (lam * r) ^ (f - 1))
        (2 * sgB d * ((lam + 1) * r) ^ (f - 1) * (commBound d i (nD d N) (2 * tau d) * muB d *
          ms Λ (i + 1))) hprism ?_
      · refine key.mono ?_
        have h4 : 4 ^ A.card ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hN
        have hsg : 2 * sgB d * ((lam + 1) * r) ^ (f - 1) *
            (commBound d i (nD d N) (2 * tau d) * muB d * ms Λ (i + 1)) ≤
            f * ((2 * sgB d + 1) * (lam + 1) ^ (f - 1) * muB d *
                commBound d i (nD d N) (2 * tau d)) *
              ms Λ (i + 1) * r ^ (f - 1) := by
          have e : 2 * sgB d * ((lam + 1) * r) ^ (f - 1) *
              (commBound d i (nD d N) (2 * tau d) * muB d * ms Λ (i + 1)) =
              1 * (2 * sgB d * (lam + 1) ^ (f - 1) * muB d * commBound d i (nD d N) (2 * tau d)) *
                ms Λ (i + 1) * r ^ (f - 1) := by
            rw [mul_pow]
            ring
          rw [e]
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hf1 ?_))
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
          omega
        calc 4 ^ A.card * (2 * d * f * (1 + dispBound d d) * ms Λ (i + 1) * (lam * r) ^ (f - 1) +
              2 * sgB d * ((lam + 1) * r) ^ (f - 1) *
                (commBound d i (nD d N) (2 * tau d) * muB d * ms Λ (i + 1)))
            ≤ 4 ^ N * (f * (2 * d * (1 + dispBound d d) * lam ^ (f - 1)) * ms Λ (i + 1) *
                  r ^ (f - 1) +
              f * ((2 * sgB d + 1) * (lam + 1) ^ (f - 1) * muB d *
                commBound d i (nD d N) (2 * tau d)) * ms Λ (i + 1) * r ^ (f - 1)) := by
              refine Nat.mul_le_mul h4 (Nat.add_le_add (le_of_eq ?_) hsg)
              rw [mul_pow]
              ring
          _ = commBound d (i + 1) N lam * ms Λ (i + 1) * r ^ (d - (i + 1) - 1) := by
              rw [← hf]
              simp only [commBound]
              rw [← hf]
              ring
      · intro lo' hi' hsb hne a ha h1 h2
        have hq0 : a.2.1 ∈ (pivots Λ (i + 1))ᶜ := mem_compl.2 (hA a ha)
        set M : Fin d → ℕ := fun t => ((hi' t - lo' t + 1).toNat + cl Λ i - 1) / cl Λ i with hM
        have hMge : ∀ t ∈ (pivots Λ (i + 1))ᶜ, hi' t - lo' t + 1 ≤ (M t : ℤ) * cl Λ i := by
          intro t ht
          have a1 := hne t (mem_compl.1 ht)
          have a2 := ceil_mul_ge (s := (hi' t - lo' t + 1).toNat) hl1
          have a3 : (((hi' t - lo' t + 1).toNat : ℕ) : ℤ) ≤ ((M t * cl Λ i : ℕ) : ℤ) := by
            exact_mod_cast a2
          push_cast at a3
          omega
        have hMle : ∀ t, M t * cl Λ i ≤ (hi' t - lo' t + 1).toNat + cl Λ i - 1 := fun t =>
          Nat.div_mul_le_self _ _
        refine (commApprox_tiles (pivots Λ (i + 1))ᶜ R lo' hi' (cl Λ i) hl1 M hMge ct
          fun k hk => ?_).mono ?_
        · set lk : Fin d → ℤ := fun t => lo' t + k t * cl Λ i with hlk
          set hk' : Fin d → ℤ := fun t => min (hi' t) (lo' t + k t * cl Λ i + cl Λ i - 1)
            with hhk'
          have hsub : ∀ t ∉ pivots Λ (i + 1), lo t ≤ lk t ∧ hk' t ≤ hi t := by
            intro t ht
            have a1 := hsb t (mem_compl.2 ht)
            have a2 : 0 ≤ k t * cl Λ i := mul_nonneg (hk t (mem_compl.2 ht)).1 (by positivity)
            refine ⟨?_, (min_le_left _ _).trans a1.2⟩
            simp only [hlk]
            omega
          have hdefn := isDefinedBy_descend Λ hout hsub hR
          have hR' : ∀ z ∈ R.filter (InBox (pivots Λ (i + 1))ᶜ lk hk'), z ∈ canS Λ (i + 1) :=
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
            ((card_descA_le Λ i A).trans (nD_mono d hN)) (descA_free Λ hg hA) ?_ hdefn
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
            have a2 : ((cl Λ i : ℕ) : ℤ) ≤ ((2 * tau d * cl Λ i : ℕ) : ℤ) := by exact_mod_cast hl2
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
          have hMt : ∀ t ∈ (pivots Λ (i + 1))ᶜ, t ≠ a.2.1 → M t * cl Λ i ≤ (lam + 1) * r := by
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
          calc (∏ t ∈ (pivots Λ (i + 1))ᶜ, M t) *
                (commBound d i (nD d N) (2 * tau d) * ms Λ i * cl Λ i ^ f)
              = ((∏ t ∈ (pivots Λ (i + 1))ᶜ, M t) * cl Λ i ^ (f - 1)) *
                  (commBound d i (nD d N) (2 * tau d) * (ms Λ i * cl Λ i)) := by
                rw [show cl Λ i ^ f = cl Λ i ^ (f - 1) * cl Λ i by
                  rw [← pow_succ]
                  congr 1
                  omega]
                ring
            _ ≤ (2 * sgB d * ((lam + 1) * r) ^ (f - 1)) *
                  (commBound d i (nD d N) (2 * tau d) * (muB d * ms Λ (i + 1))) :=
                Nat.mul_le_mul hP (Nat.mul_le_mul_left _ hm)
            _ = 2 * sgB d * ((lam + 1) * r) ^ (f - 1) *
                (commBound d i (nD d N) (2 * tau d) * muB d *
                  ms Λ (i + 1)) := by ring

end B0041
