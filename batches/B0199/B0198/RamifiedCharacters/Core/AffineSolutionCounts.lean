module

public import B0198.RamifiedCharacters.Core.MatchingExpansion

public section

namespace B0198.Moment

open scoped Classical in
theorem card_solutions_mul_prod {κ P : Type} [Fintype κ] [AddCommGroup P] [Fintype P]
    {W : κ → Type} [∀ t, AddCommGroup (W t)] [∀ t, Module (ZMod 2) (W t)]
    [∀ t, Fintype (W t →+ ZMod 2)] (A : ∀ t, P →+ W t) (H : ∀ t, AddSubgroup (W t))
    (c : ∀ t, W t)
    (hrank : ∀ l : ∀ t, W t →+ ZMod 2, (∀ t, ∀ h ∈ H t, l t h = 0) →
      (∀ q, ∑ t, l t (A t q) = 0) → l = 0) :
    ((Finset.univ.filter fun q => ∀ t, A t q - c t ∈ H t).card : ℝ) *
      ∏ t, ((Finset.univ.filter fun l : W t →+ ZMod 2 => ∀ h ∈ H t, l h = 0).card : ℝ) =
    Fintype.card P := by
  have h := card_conditions_mul_prod Finset.univ Finset.univ H (fun t q => A t q - c t)
  simp only [Finset.mem_univ, true_implies] at h
  rw [h]
  simp only [Finset.prod_univ_sum, prod_sign_eq]
  rw [Finset.sum_comm]
  have h0 : (0 : ∀ t, W t →+ ZMod 2) ∈ Fintype.piFinset fun t => Finset.univ.filter
      fun l : W t →+ ZMod 2 => ∀ h ∈ H t, l h = 0 := by
    simp
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · simp
  · intro l hl hl0
    have hmem : ∀ t, ∀ h ∈ H t, l t h = 0 := fun t =>
      (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl t)).2
    let L : P →+ ZMod 2 := AddMonoidHom.mk' (fun q => ∑ t, l t (A t q)) fun x y => by
      simp only [map_add, Finset.sum_add_distrib]
    have hLq : ∀ q, L q = ∑ t, l t (A t q) := fun _ => rfl
    have hL : L ≠ 0 := by
      intro e
      exact hl0 (hrank l hmem fun q => by
        rw [← hLq, e, AddMonoidHom.zero_apply])
    rw [← sum_sign_of_ne_zero L hL (-∑ t, l t (c t))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hLq, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    simp only [map_sub]

open scoped Classical in
theorem card_affine_labels_le {P V : Type} [Fintype P] [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Fintype (V →+ ZMod 2)] (split small : P → Prop) [DecidablePred split]
    [DecidablePred small] (Sol : P → Finset V) (w : P → ℕ)
    (hSol : ∀ p, ¬ split p → (Sol p).card ≤ w p)
    (hsplit : ∀ p, split p → w p = Fintype.card V) (H : P → AddSubgroup V)
    (hw : ∀ t, small t →
      (Finset.univ.filter fun l : V →+ ZMod 2 => ∀ h ∈ H t, l h = 0).card = w t)
    (g : P → (P → V) → V) (B : P → P → V →+ V)
    (hg : ∀ t, small t → ∀ m m' : P → V, (∀ p, ¬ split p → m p = m' p) →
      g t m - g t m' = ∑ i ∈ Finset.univ.filter split, B t i (m i - m' i))
    (hrank : ∀ l : P → V →+ ZMod 2, (∀ t, small t → ∀ h ∈ H t, l t h = 0) →
      (∀ i, split i → ∀ s, ∑ t ∈ Finset.univ.filter small, l t (B t i s) = 0) →
      ∀ t, small t → l t = 0) :
    (({m : P → V | (∀ p, m p ∈ Sol p) ∧ ∀ t, small t → g t m ∈ H t}.ncard : ℕ) : ℝ) *
      ∏ t ∈ Finset.univ.filter small, (w t : ℝ) ≤ ∏ p, (w p : ℝ) := by
  rw [show {m : P → V | (∀ p, m p ∈ Sol p) ∧ ∀ t, small t → g t m ∈ H t} =
      ↑(Finset.univ.filter fun m : P → V =>
        (∀ p, m p ∈ Sol p) ∧ ∀ t, small t → g t m ∈ H t) by
    ext m
    simp, Set.ncard_coe_finset]
  set T := Finset.univ.filter fun m : P → V => (∀ p, m p ∈ Sol p) ∧ ∀ t, small t → g t m ∈ H t
  let r : (P → V) → ({p // ¬ split p} → V) := fun m p => m p.1
  let q : (P → V) → ({i // split i} → V) := fun m i => m i.1
  let A : ∀ t : {t // small t}, ({i // split i} → V) →+ V := fun t =>
    AddMonoidHom.mk' (fun x => ∑ i, B t.1 i.1 (x i)) fun x y => by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  have hA : ∀ t x, A t x = ∑ i, B t.1 i.1 (x i) := fun _ _ => rfl
  have hsplitsum : ∀ (t : P) (x : P → V), ∑ i ∈ Finset.univ.filter split, B t i (x i) =
      ∑ i : {i // split i}, B t i.1 (x i.1) := fun t x =>
    Finset.sum_subtype (p := split) _ (fun i => by simp) (fun i => B t i (x i))
  have hrank' : ∀ l : ∀ t : {t // small t}, V →+ ZMod 2, (∀ t, ∀ h ∈ H t.1, l t h = 0) →
      (∀ x, ∑ t, l t (A t x) = 0) → l = 0 := by
    intro l hl hlA
    let l' : P → V →+ ZMod 2 := fun t => if h : small t then l ⟨t, h⟩ else 0
    have hl'v : ∀ t (h : small t), l' t = l ⟨t, h⟩ := fun t h => dite_eq_left_of_eq_true (eq_true h)
    have hsum : ∀ y : P → V, ∑ t ∈ Finset.univ.filter small, l' t (y t) =
        ∑ t : {t // small t}, l t (y t.1) := fun y => by
      rw [Finset.sum_subtype (p := small) _ (fun t => by simp) (fun t => l' t (y t))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hl'v t.1 t.2]
    have h0 := hrank l' (fun t ht h hh => by rw [hl'v t ht]; exact hl ⟨t, ht⟩ h hh)
      (fun i hi s => by
        rw [hsum (fun t => B t i s)]
        have e := hlA (Pi.single ⟨i, hi⟩ s)
        rw [← e]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hA, Finset.sum_eq_single ⟨i, hi⟩]
        · rw [Pi.single_eq_same]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, map_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h)
    funext t
    have e := h0 t.1 t.2
    rw [hl'v t.1 t.2] at e
    exact e
  have hfib : ∀ u ∈ T.image r, ((T.filter fun m => r m = u).card : ℝ) *
      ∏ t : {t // small t}, (w t.1 : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card {i // split i} := by
    intro u hu
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.1 hu
    let c : ∀ t : {t // small t}, V := fun t => A t (q m₀) - g t.1 m₀
    have hsol := card_solutions_mul_prod A (fun t => H t.1) c hrank'
    have hcard : ((T.filter fun m => r m = r m₀).card : ℝ) ≤
        ((Finset.univ.filter fun x => ∀ t, A t x - c t ∈ H t.1).card : ℝ) := by
      have : (T.filter fun m => r m = r m₀).card ≤
          (Finset.univ.filter fun x => ∀ t, A t x - c t ∈ H t.1).card := by
        refine Finset.card_le_card_of_injOn q ?_ ?_
        · intro m hm
          rw [Finset.mem_coe, Finset.mem_filter] at hm ⊢
          refine ⟨Finset.mem_univ _, fun t => ?_⟩
          have hgm := (Finset.mem_filter.1 hm.1).2.2 t.1 t.2
          have hagree : ∀ p, ¬ split p → m p = m₀ p := fun p hp => congrFun hm.2 ⟨p, hp⟩
          have hd := hg t.1 t.2 m m₀ hagree
          have e : A t (q m) - c t = g t.1 m := by
            simp only [c, hA, q]
            rw [hsplitsum] at hd
            simp only [map_sub, Finset.sum_sub_distrib] at hd
            rw [eq_sub_iff_add_eq] at hd
            rw [← hd]
            abel
          rw [e]
          exact hgm
        · intro m hm m' hm' e
          rw [Finset.mem_coe, Finset.mem_filter] at hm hm'
          funext p
          by_cases hp : split p
          · exact congrFun e ⟨p, hp⟩
          · exact (congrFun hm.2 ⟨p, hp⟩).trans (congrFun hm'.2 ⟨p, hp⟩).symm
      exact_mod_cast this
    have hw' : ∏ t : {t // small t}, (w t.1 : ℝ) = ∏ t : {t // small t},
        ((Finset.univ.filter fun l : V →+ ZMod 2 => ∀ h ∈ H t.1, l h = 0).card : ℝ) :=
      Finset.prod_congr rfl fun t _ => by rw [hw t.1 t.2]
    rw [hw']
    calc _ ≤ ((Finset.univ.filter fun x => ∀ t, A t x - c t ∈ H t.1).card : ℝ) *
          ∏ t : {t // small t},
            ((Finset.univ.filter fun l : V →+ ZMod 2 => ∀ h ∈ H t.1, l h = 0).card : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = (Fintype.card ({i // split i} → V) : ℝ) := by convert hsol
      _ = _ := by rw [Fintype.card_fun]; push_cast; rfl
  have himage : ((T.image r).card : ℝ) ≤ ∏ p ∈ Finset.univ.filter (fun p => ¬ split p),
      (w p : ℝ) := by
    have hsub : T.image r ⊆ Fintype.piFinset fun p : {p // ¬ split p} => Sol p.1 := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hu
      exact Fintype.mem_piFinset.2 fun p => (Finset.mem_filter.1 hm).2.1 p.1
    have h1 := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at h1
    have h2 : ((T.image r).card : ℝ) ≤ ∏ p : {p // ¬ split p}, ((Sol p.1).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans ?_
    calc ∏ p : {p // ¬ split p}, ((Sol p.1).card : ℝ) ≤ ∏ p : {p // ¬ split p}, (w p.1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
            fun p _ => by exact_mod_cast hSol p.1 p.2
      _ = ∏ p ∈ Finset.univ.filter (fun p => ¬ split p), (w p : ℝ) :=
          (Finset.prod_subtype (p := fun p => ¬ split p) _ (fun p => by simp)
            (fun p => (w p : ℝ))).symm
  have hsmallprod : ∏ t ∈ Finset.univ.filter small, (w t : ℝ) =
      ∏ t : {t // small t}, (w t.1 : ℝ) :=
    Finset.prod_subtype (p := small) _ (fun t => by simp) (fun t => (w t : ℝ))
  have hT : (T.card : ℝ) = ∑ u ∈ T.image r, ((T.filter fun m => r m = u).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image r T
  rw [hsmallprod, hT, Finset.sum_mul]
  calc _ ≤ ∑ _u ∈ T.image r, (Fintype.card V : ℝ) ^ Fintype.card {i // split i} :=
        Finset.sum_le_sum hfib
    _ = ((T.image r).card : ℝ) * (Fintype.card V : ℝ) ^ Fintype.card {i // split i} := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ p ∈ Finset.univ.filter (fun p => ¬ split p), (w p : ℝ)) *
        (Fintype.card V : ℝ) ^ Fintype.card {i // split i} :=
        mul_le_mul_of_nonneg_right himage (pow_nonneg (Nat.cast_nonneg _) _)
    _ = ∏ p, (w p : ℝ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ split, mul_comm]
        congr 1
        rw [Fintype.card_subtype, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun p hp => by
          rw [hsplit p (Finset.mem_filter.1 hp).2]

end B0198.Moment
