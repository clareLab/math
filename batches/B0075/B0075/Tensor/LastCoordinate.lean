module

public import B0075.Tensor.Increment
public import B0075.Tensor.System

@[expose] public section

namespace B0075

open Finset Module

def coeDual (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Module.Dual F V →ₗ[F] (V → F) where
  toFun φ := ⇑φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
theorem card_filter_mem_submodule {F M : Type*} [Field F] [Fintype F] [AddCommGroup M]
    [Module F M] [Fintype M] (W : Submodule F M) :
    (univ.filter (· ∈ W)).card = Fintype.card F ^ finrank F W := by
  rw [← Nat.card_eq_finsetCard, ← card_eq_pow_finrank (K := F) (V := W),
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun y => ⟨y.1, (mem_filter.1 y.2).2⟩
      invFun := fun z => ⟨z.1, mem_filter.2 ⟨mem_univ _, z.2⟩⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl }

variable {α : Type*} [LinearOrder α] [Fintype α]

def sliceMap {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (e : α) (t : α → V) :
    ((α → V) → F) →ₗ[F] (V → F) where
  toFun r y := r (Function.update t e y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] in
theorem forms_piecewise_erase {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Finset α} {e : α} {f : (α → V) → F} (hf : f ∈ forms S) (t u : α → V) :
    f ((S.erase e).piecewise t u) = f (Function.update t e (u e)) := by
  refine forms_apply_eq hf fun i hi => ?_
  by_cases hie : i = e
  · subst hie
    rw [Function.update_self, Finset.piecewise_eq_of_notMem _ _ _ (notMem_erase i S)]
  · rw [Function.update_of_ne hie, Finset.piecewise_eq_of_mem _ _ _ (mem_erase.2 ⟨hie, hi⟩)]

theorem exists_lastCoordinate_distribution {S : Finset α} {e : α} (he : e ∈ S)
    (hS : ExistsLowRankDistribution (S.erase e)) (q L : ℕ) :
    ∃ G k : ℕ, ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
      ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V] (B : Finset (α → V)),
        Fintype.card (α → V) ≤ L * B.card → ∃ w : (α → V) → ℝ, IsProbability w ∧
          (∀ u, w u ≠ 0 → InBoundedSpan (F := F) S (↑B) 4 u) ∧ ∃ W : Submodule F ((α → V) → F),
            W ≤ forms S ∧ finrank F W ≤ k ∧ ∀ r ∈ forms S, 7 / 8 ≤ vanishingProb w r →
              ∃ x ∈ W, IsDegenerate S e G (r - x) := by
  set κ := q * (2 * (2 * L) ^ 2)
  obtain ⟨G, hG⟩ := isDegenerate_of_card_le he hS q (4 * L * q ^ (4 * κ))
  refine ⟨G, 4 * κ, fun F _ _ hq V _ _ _ B hB => ?_⟩
  classical
  let A : (α → V) → Finset V := fun t => univ.filter fun y => Function.update t e y ∈ B
  let D : Finset (α → V) := univ.filter fun t => Fintype.card V ≤ 2 * L * (A t).card
  have hD : Fintype.card (α → V) ≤ 2 * L * D.card := by
    refine card_le_two_mul_card_filter (fun t => (A t).card) Fintype.card_pos
      (fun t => card_le_univ _) ?_
    have h1 : ∑ t, (A t).card = B.card * Fintype.card V := by
      rw [← card_update_mem e B, card_filter, Fintype.sum_prod_type, sum_comm]
      exact sum_congr rfl fun t _ => card_filter _ _
    rw [h1]
    calc Fintype.card (α → V) * Fintype.card V ≤ L * B.card * Fintype.card V :=
          Nat.mul_le_mul_right _ hB
      _ = L * (B.card * Fintype.card V) := by ring
  have hDne : D.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro h0
    rw [h0, card_empty, mul_zero] at hD
    exact absurd hD (Nat.not_le.2 Fintype.card_pos)
  have hU : ∀ t, ∃ U : Submodule F V, t ∈ D → finrank F V ≤ finrank F U + κ ∧
      ∀ y ∈ U, ∃ a ∈ A t, ∃ b ∈ A t, ∃ c ∈ A t, ∃ d ∈ A t, a + b - c - d = y := by
    intro t
    by_cases ht : t ∈ D
    · obtain ⟨U, hU1, hU2⟩ := exists_subspace_subset_sumset (F := F) (A t) (mem_filter.1 ht).2
      rw [hq] at hU1
      exact ⟨U, fun _ => ⟨hU1, hU2⟩⟩
    · exact ⟨⊤, fun h => absurd h ht⟩
  choose U hU using hU
  let X : (α → V) → Finset V := fun t => univ.filter (· ∈ U t)
  have hXne : ∀ t, (X t).Nonempty := fun t => ⟨0, by simp [X]⟩
  let w0 := uniform D
  let ws : (α → V) → V → ℝ := fun t => uniform (X t)
  let w := pushforward (fun p : (α → V) × V => Function.update p.1 e p.2) (compProd w0 ws)
  have hw0 : IsProbability w0 := isProbability_uniform hDne
  have hw : IsProbability w :=
    isProbability_pushforward _
      (isProbability_compProd hw0 fun t _ => isProbability_uniform (hXne t))
  have hz : ∀ r : (α → V) → F,
      vanishingProb w r = ∑ t, w0 t * mass (ws t) fun y => r (Function.update t e y) = 0 := by
    intro r
    rw [vanishingProb, mass_pushforward, mass_compProd]
  refine ⟨w, hw, fun u hu => ?_, ?_⟩
  · obtain ⟨p, rfl, hp⟩ := exists_of_pushforward_ne_zero hu
    obtain ⟨h1, h2⟩ := compProd_ne_zero hp
    have ht : p.1 ∈ D := mem_of_uniform_ne_zero h1
    have hy : p.2 ∈ U p.1 := (mem_filter.1 (mem_of_uniform_ne_zero h2)).2
    obtain ⟨a, ha, b, hb, c, hc, d, hd, habcd⟩ := (hU p.1 ht).2 p.2 hy
    have hA : ∀ y ∈ A p.1, Function.update p.1 e y ∈ B := fun y hy => (mem_filter.1 hy).2
    refine (inBoundedSpan_update he ![a, b, c, d] ![1, 1, -1, -1] ?_
      fun j => inBoundedSpan_self ?_).mono
      (le_of_eq (mul_one 4)) subset_rfl
    · rw [Function.update_self, ← habcd, Fin.sum_univ_four]
      simp [sub_eq_add_neg, add_assoc]
    · fin_cases j <;> simp [hA a ha, hA b hb, hA c hc, hA d hd]
  let Λ : (α → V) → ((α → V) → F) →ₗ[F] (V → F) := fun t => sliceMap e t
  let Ann : (α → V) → Submodule F (V → F) := fun t => (U t).dualAnnihilator.map (coeDual F V)
  have hAnn : ∀ t ∈ D, finrank F (Ann t) ≤ κ := by
    intro t ht
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (U t)
    have h2 := Submodule.finrank_map_le (coeDual F V) (U t).dualAnnihilator
    have h3 := (hU t ht).1
    simp only [Ann]
    omega
  have hmemAnn : ∀ r ∈ forms S, ∀ t,
      Λ t r ∈ Ann t ↔ ∀ y ∈ U t, r (Function.update t e y) = 0 := by
    intro r hr t
    constructor
    · rintro ⟨φ, hφ, hφr⟩ y hy
      exact (congrFun hφr y).symm.trans ((Submodule.mem_dualAnnihilator φ).1 hφ y hy)
    · intro h
      exact ⟨coordinateSlice hr he t, (Submodule.mem_dualAnnihilator _).2 fun y hy => h y hy, rfl⟩
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hDne.card_pos
  have hbad : ∀ r : (α → V) → F, r ∈ forms S → 7 / 8 ≤ vanishingProb w r →
      (D.filter fun t => ¬ ∀ y ∈ U t, r (Function.update t e y) = 0).card * 4 ≤ D.card := by
    intro r hr hz7
    set f : (α → V) → ℝ := fun t => mass (ws t) fun y => r (Function.update t e y) = 0
    have hf1 : ∀ t, w0 t ≠ 0 → f t ≤ 1 := fun t _ => mass_le_one (isProbability_uniform (hXne t)) _
    have hm := mass_mul_le hw0 f hf1 (ε := 1 / 2) (η := 1 / 8) (by rw [← hz r]; linarith)
    have hle : mass w0 (fun t => ¬ ∀ y ∈ U t, r (Function.update t e y) = 0) ≤
        mass w0 (fun t => f t ≤ 1 - 1 / 2) := by
      refine mass_le_mass hw0.1 fun t _ hbt => ?_
      push Not at hbt
      obtain ⟨y, hyU, hy⟩ := hbt
      have h1 : f t ≤ 1 / 2 := mass_uniform_le_half (U t) (coordinateSlice hr he t) ⟨y, hyU, hy⟩
      linarith
    have hcard : mass w0 (fun t => ¬ ∀ y ∈ U t, r (Function.update t e y) = 0) * D.card =
        ((D.filter fun t => ¬ ∀ y ∈ U t, r (Function.update t e y) = 0).card : ℝ) := by
      convert mass_uniform_mul D (fun t => ¬ ∀ y ∈ U t, r (Function.update t e y) = 0)
    have h2 : ((D.filter fun t => ¬ ∀ y ∈ U t, r (Function.update t e y) = 0).card : ℝ) * 4 ≤
        D.card := by
      rw [← hcard]
      nlinarith
    exact_mod_cast h2
  let Φ : Submodule F ((α → V) → F) → ℝ := fun W =>
    ∑ t ∈ D, (finrank F ↥(Ann t ⊓ W.map (Λ t)) : ℝ)
  let P : Submodule F ((α → V) → F) → Prop := fun W => ∀ r ∈ forms S, 7 / 8 ≤ vanishingProb w r →
    D.card ≤ 2 * (D.filter fun t => Λ t r ∈ W.map (Λ t)).card
  have hBΦ : ∀ W : Submodule F ((α → V) → F), W ≤ forms S → Φ W ≤ κ * D.card := by
    intro W _
    refine (sum_le_sum fun t ht => ?_).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])
    exact_mod_cast (Submodule.finrank_mono inf_le_left).trans (hAnn t ht)
  have hstep : ∀ W : Submodule F ((α → V) → F), W ≤ forms S → ¬ P W → ∃ W',
      W' ≤ forms S ∧ finrank F W' ≤ finrank F W + 1 ∧ Φ W + D.card / 4 ≤ Φ W' := by
    intro W hW hnP
    simp only [P] at hnP
    push Not at hnP
    obtain ⟨r, hr, hz7, hlt⟩ := hnP
    set W' := W ⊔ Submodule.span F {r}
    refine ⟨W', sup_le hW (Submodule.span_le.2 (Set.singleton_subset_iff.2 hr)), ?_, ?_⟩
    · refine (Submodule.finrank_add_le_finrank_add_finrank W _).trans
        (Nat.add_le_add_left ((finrank_span_le_card ({r} : Set _)).trans (by simp)) _)
    · set bad := D.filter fun t => ¬ ∀ y ∈ U t, r (Function.update t e y) = 0
      set inW := D.filter fun t => Λ t r ∈ W.map (Λ t)
      set good := D.filter fun t => Λ t r ∈ Ann t ∧ Λ t r ∉ W.map (Λ t)
      have hsub : D ⊆ bad ∪ inW ∪ good := by
        intro t ht
        by_cases hb : ¬ ∀ y ∈ U t, r (Function.update t e y) = 0
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ht, hb⟩))
        · push Not at hb
          by_cases hi : Λ t r ∈ W.map (Λ t)
          · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ht, hi⟩))
          · exact mem_union_right _ (mem_filter.2 ⟨ht, (hmemAnn r hr t).2 hb, hi⟩)
      have hc1 : D.card ≤ bad.card + inW.card + good.card :=
        (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
      have hc2 : bad.card * 4 ≤ D.card := hbad r hr hz7
      have hc3 : D.card < 4 * good.card := by omega
      have hterm : ∀ t ∈ D, (finrank F ↥(Ann t ⊓ W.map (Λ t)) : ℝ) +
          (if t ∈ good then 1 else 0) ≤ finrank F ↥(Ann t ⊓ W'.map (Λ t)) := by
        intro t _
        have hmono : Ann t ⊓ W.map (Λ t) ≤ Ann t ⊓ W'.map (Λ t) :=
          inf_le_inf_left _ (Submodule.map_mono le_sup_left)
        split_ifs with hg
        · have hg' := (mem_filter.1 hg).2
          have hlt' : Ann t ⊓ W.map (Λ t) < Ann t ⊓ W'.map (Λ t) := by
            refine lt_of_le_of_ne hmono fun heq => hg'.2 ?_
            have hin : Λ t r ∈ Ann t ⊓ W'.map (Λ t) := Submodule.mem_inf.2 ⟨hg'.1,
              Submodule.mem_map_of_mem (Submodule.mem_sup_right
                (Submodule.mem_span_singleton_self r))⟩
            rw [← heq] at hin
            exact (Submodule.mem_inf.1 hin).2
          have := Submodule.finrank_lt_finrank_of_lt hlt'
          exact_mod_cast this
        · rw [add_zero]
          exact_mod_cast Submodule.finrank_mono hmono
      have hsum := sum_le_sum hterm
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 (filter_subset _ _), sum_const,
        nsmul_eq_mul, mul_one] at hsum
      have hc3' : (D.card : ℝ) / 4 ≤ good.card := by
        have : (D.card : ℝ) < 4 * good.card := by exact_mod_cast hc3
        linarith
      simp only [Φ]
      linarith
  obtain ⟨W, hWS, hWP, hWfin⟩ := exists_of_energy_increment (F := F) (fun W => W ≤ forms S) P Φ
    (B := κ * D.card) (c := D.card / 4) 1 (by positivity) hBΦ bot_le
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) hstep
  refine ⟨W, hWS, ?_, fun r hr hz7 => ?_⟩
  · have h1 : (D.card : ℝ) / 4 * finrank F W ≤ 4 * κ * (D.card / 4) := by
      rw [Nat.cast_one, one_mul] at hWfin
      linarith
    have h2 : (finrank F W : ℝ) ≤ 4 * κ := by
      have h3 : (0 : ℝ) < D.card / 4 := by positivity
      nlinarith
    exact_mod_cast h2
  · have hP := hWP r hr hz7
    set D₂ := D.filter fun t => Λ t r ∈ W.map (Λ t)
    have hex : ∀ t ∈ D₂, ∃ v ∈ W, Λ t v = Λ t r := fun t ht =>
      Submodule.mem_map.1 (mem_filter.1 ht).2
    choose! v hvW hvΛ using hex
    set Wset := univ.filter (· ∈ W)
    have hWne : Wset.Nonempty := ⟨0, mem_filter.2 ⟨mem_univ _, W.zero_mem⟩⟩
    have hmaps : ∀ t ∈ D₂, v t ∈ Wset := fun t ht => mem_filter.2 ⟨mem_univ _, hvW t ht⟩
    have hsum := card_eq_sum_card_fiberwise hmaps
    obtain ⟨x, hxW, hx⟩ := exists_le_of_sum_le hWne
      (f := fun _ => D₂.card) (g := fun x => Wset.card * (D₂.filter fun t => v t = x).card)
      (by rw [sum_const, smul_eq_mul, ← mul_sum, ← hsum])
    have hxW' : x ∈ W := (mem_filter.1 hxW).2
    set fib := D₂.filter fun t => v t = x
    have hcontract : ∀ t ∈ fib, contract (S.erase e) t (r - x) = 0 := by
      intro t ht
      have ht' := mem_filter.1 ht
      funext u
      rw [contract_apply, forms_piecewise_erase (sub_mem hr (hWS hxW')), Pi.sub_apply,
        Pi.zero_apply, ← ht'.2]
      have := congrFun (hvΛ t ht'.1) (u e)
      exact sub_eq_zero.2 this.symm
    have hWcard : Wset.card ≤ q ^ (4 * κ) := by
      rw [card_filter_mem_submodule, hq]
      have hfin : finrank F W ≤ 4 * κ := by
        have h1 : (D.card : ℝ) / 4 * finrank F W ≤ 4 * κ * (D.card / 4) := by
          rw [Nat.cast_one, one_mul] at hWfin
          linarith
        have h3 : (0 : ℝ) < D.card / 4 := by positivity
        have h2 : (finrank F W : ℝ) ≤ 4 * κ := by nlinarith
        exact_mod_cast h2
      exact Nat.pow_le_pow_right (hq ▸ Fintype.card_pos) hfin
    have hdens : Fintype.card (α → V) ≤ 4 * L * q ^ (4 * κ) * fib.card := by
      calc Fintype.card (α → V) ≤ 2 * L * D.card := hD
        _ ≤ 2 * L * (2 * D₂.card) := Nat.mul_le_mul_left _ hP
        _ ≤ 2 * L * (2 * (Wset.card * fib.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx)
        _ ≤ 2 * L * (2 * (q ^ (4 * κ) * fib.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hWcard))
        _ = 4 * L * q ^ (4 * κ) * fib.card := by ring
    exact ⟨x, hxW', hG F hq V (r - x) (sub_mem hr (hWS hxW')) fib hcontract hdens⟩

end B0075
