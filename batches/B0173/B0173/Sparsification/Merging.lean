module

public import B0173.Sparsification.Pushforward
public import B0173.Sparsification.BoundedRatio
public import B0173.Sparsification.EdgeMove
public import B0173.Sparsification.PathComparison
public import B0173.Graph.ComponentCount

@[expose] public section

namespace B0173

open Finset Matrix

noncomputable section

variable {n : ℕ}

theorem boundedRatioConstant_pos (K : ℝ) (m : ℕ) : 0 < boundedRatioConstant K m := by
  have h0 : 0 ≤ blockConstant K := by
    unfold blockConstant
    have := one_le_comparisonConstant K
    have : (0 : ℝ) ≤ comparisonConstant K := by linarith
    positivity
  unfold boundedRatioConstant
  positivity

theorem le_add_of_sqrt_le_sqrt_add {a b Δ F ζ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : Δ ^ 2 ≤ F) (_hΔ : 0 ≤ Δ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (h : Real.sqrt b ≤ Real.sqrt a + Δ) : b ≤ (1 + ζ) * a + 2 * F / ζ := by
  have hr0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hra : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hb' : b ≤ (Real.sqrt a + Δ) ^ 2 := by
    have h1 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    rw [← h1]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg b) h 2
  clear h
  generalize Real.sqrt a = r at hb' hr0 hra
  subst hra
  have key : ζ * (r + Δ) ^ 2 ≤ ζ * (1 + ζ) * r ^ 2 + 2 * F := by
    nlinarith [sq_nonneg (ζ * r - Δ), mul_le_mul_of_nonneg_right hζ1 (sq_nonneg Δ)]
  have hdiv : 2 * F / ζ * ζ = 2 * F := div_mul_cancel₀ _ hζ.ne'
  refine le_of_mul_le_mul_left ?_ hζ
  nlinarith [mul_le_mul_of_nonneg_left hb' hζ.le]

theorem biasedEnergy_move_le {L : Finset (Fin n)} {α β K : ℝ} (hα : 1 ≤ α ∧ α ≤ K)
    (hβ : 1 ≤ β ∧ β ≤ K) (ψ : (Fin n → Fin 2) → ℂ) {x x' y y' : Fin n} (hx : x ∈ L)
    (hx' : x' ∈ L) (hy : y ∉ L) (hy' : y' ∉ L) {D ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hD1 : biasedEnergy (sideField L α β) ψ x x' ≤ D)
    (hD2 : biasedEnergy (sideField L α β) ψ y y' ≤ D) :
    biasedEnergy (sideField L α β) ψ x' y' ≤
      (1 + ζ) * biasedEnergy (sideField L α β) ψ x y + 64 * K ^ 2 * D / ζ := by
  have h := sqrt_biasedEnergy_move_le hα hβ ψ hx hx' hy hy'
  have hn1 := biasedEnergy_nonneg (sideField L α β) ψ x x'
  have hn2 := biasedEnergy_nonneg (sideField L α β) ψ y y'
  have h0 : 0 ≤ 16 * K ^ 2 * (biasedEnergy (sideField L α β) ψ x x' +
      biasedEnergy (sideField L α β) ψ y y') := by positivity
  have hF : Real.sqrt (16 * K ^ 2 * (biasedEnergy (sideField L α β) ψ x x' +
      biasedEnergy (sideField L α β) ψ y y')) ^ 2 ≤ 32 * K ^ 2 * D := by
    rw [Real.sq_sqrt h0]
    nlinarith [sq_nonneg K]
  have := le_add_of_sqrt_le_sqrt_add (biasedEnergy_nonneg _ _ _ _)
    (biasedEnergy_nonneg _ _ _ _) hF (Real.sqrt_nonneg _) hζ hζ1 h
  calc _ ≤ _ := this
    _ = _ := by ring

theorem class_error_chain {ε Q Qe Qi Qb Qb' Q' T E D : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hQ : Q = Qe + Qi) (hQi0 : 0 ≤ Qi) (hQi : Qi ≤ T * D) (hQe0 : 0 ≤ Qe) (hQb0 : 0 ≤ Qb)
    (h1 : Qb ≤ (1 + ε / 100) * Qe + T * E) (h2 : Qe ≤ (1 + ε / 100) * Qb + T * E)
    (h3 : (1 - ε / 10) * Qb ≤ Qb') (h4 : Qb' ≤ (1 + ε / 10) * Qb)
    (h5 : Q' ≤ (1 + ε / 100) * Qb' + 2 * T * E) (h6 : Qb' ≤ (1 + ε / 100) * Q' + 2 * T * E)
    (hT : 0 ≤ T) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    (1 - ε / 4) * Q - T * (D + 4 * E) ≤ Q' ∧ Q' ≤ (1 + ε / 4) * Q + T * (D + 4 * E) := by
  have hTE : 0 ≤ T * E := mul_nonneg hT hE
  have hTD : 0 ≤ T * D := mul_nonneg hT hD
  constructor
  · have b2 : (1 - ε / 4) * (1 + ε / 100) * (1 + ε / 100) ≤ 1 - ε / 10 := by
      nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε]
    have b3 : (1 - ε / 4) * (1 + ε / 100) * (1 + ε / 100) * Qb ≤ (1 - ε / 10) * Qb :=
      mul_le_mul_of_nonneg_right b2 hQb0
    have hz : 0 < 1 + ε / 100 := by linarith
    have b5 : (1 - ε / 4) * (1 + ε / 100) * Qb - Q' - 2 * T * E ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos hz hc
      nlinarith [mul_nonneg (mul_nonneg hε.le hT) hE]
    have b1 : (1 - ε / 4) * Q ≤ (1 - ε / 4) * ((1 + ε / 100) * Qb + T * E + T * D) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b6 : (1 - ε / 4) * (T * E + T * D) ≤ T * E + T * D := by
      nlinarith [mul_nonneg hε.le (add_nonneg hTE hTD)]
    linarith
  · have hz : 0 ≤ 1 + ε / 100 := by linarith
    have a1 : (1 + ε / 100) * Qb' ≤ (1 + ε / 100) * ((1 + ε / 10) * Qb) :=
      mul_le_mul_of_nonneg_left h4 hz
    have a2 : (1 + ε / 100) * (1 + ε / 10) * Qb ≤
        (1 + ε / 100) * (1 + ε / 10) * ((1 + ε / 100) * Qe + T * E) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have a3 : (1 + ε / 100) * (1 + ε / 10) * (1 + ε / 100) ≤ 1 + ε / 4 := by
      nlinarith [mul_pos hε hε, mul_lt_mul_of_pos_left hε1 hε,
        mul_lt_mul_of_pos_left hε1 (mul_pos hε hε)]
    have a4 : (1 + ε / 100) * (1 + ε / 10) ≤ 2 := by
      nlinarith [mul_pos hε hε, mul_lt_mul_of_pos_left hε1 hε]
    have a5 : (1 + ε / 100) * (1 + ε / 10) * (1 + ε / 100) * Qe ≤ (1 + ε / 4) * Qe :=
      mul_le_mul_of_nonneg_right a3 hQe0
    have a6 : (1 + ε / 100) * (1 + ε / 10) * (T * E) ≤ 2 * (T * E) :=
      mul_le_mul_of_nonneg_right a4 hTE
    have a7 : (1 + ε / 4) * Qe ≤ (1 + ε / 4) * Q :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

open scoped Classical in
def externalEndpoints (G : SimpleGraph (Fin n)) (w : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n) :=
  univ.filter fun x => ∃ y, (w x y ≠ 0 ∨ w y x ≠ 0) ∧ ¬ G.Reachable x y

theorem sideField_bounds {L : Finset (Fin n)} {α β K : ℝ} (hα : 1 ≤ α ∧ α ≤ K)
    (hβ : 1 ≤ β ∧ β ≤ K) (i : Fin n) : 1 ≤ sideField L α β i ∧ sideField L α β i ≤ K := by
  unfold sideField
  split_ifs
  · exact hα
  · exact hβ

set_option maxHeartbeats 3200000 in
theorem exists_class_sparsifier {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (α β : Fin m → ℝ)
    (hαβ : ∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) (ν₀ : Fin m) (hn : 2 ≤ n)
    {L : Finset (Fin n)} (G : SimpleGraph (Fin n)) (D : Fin m → ((Fin n → Fin 2) → ℂ) → ℝ)
    (hD : ∀ ν ψ x y, G.Reachable x y → biasedEnergy (sideField L (α ν) (β ν)) ψ x y ≤ D ν ψ)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hwL : ∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) {θ t R : ℝ} (hθ : 0 < θ)
    (hwθ : ∀ i j, w i j ≠ 0 → θ ≤ w i j) (hwt : ∀ i j, w i j ≤ t)
    (hR : (n : ℝ) ^ 2 * t ≤ R * θ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      (supportCount w' : ℝ) ≤ boundedRatioConstant K m *
        (2 * (G.connectedComponentMk '' (externalEndpoints G w : Set (Fin n))).ncard) *
        Real.log (2 * n) ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) / (ε / 10) ^ 2 ∧
      ∀ ν ψ, (1 - ε / 4) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ -
            30000 * K ^ 2 * n ^ 2 * t * D ν ψ / ε ≤
          bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ∧
        bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ≤
          (1 + ε / 4) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ +
            30000 * K ^ 2 * n ^ 2 * t * D ν ψ / ε := by
  classical
  set ext : Finset (Fin n × Fin n) :=
    univ.filter fun e => w e.1 e.2 ≠ 0 ∧ ¬ G.Reachable e.1 e.2 with hextdef
  set mv : Fin n × Fin n → Fin n × Fin n :=
    fun e => (componentRep G L e.1, componentRep G Lᶜ e.2) with hmvdef
  set c : Fin n × Fin n → ℝ := fun e => w e.1 e.2 with hcdef
  set wb := pushforwardWeight ext mv c with hwbdef
  have hext : ∀ e ∈ ext, w e.1 e.2 ≠ 0 ∧ ¬ G.Reachable e.1 e.2 := fun e he =>
    (mem_filter.1 he).2
  have hmv : ∀ e ∈ ext, (mv e).1 ∈ L ∧ (mv e).2 ∉ L ∧ G.Reachable e.1 (mv e).1 ∧
      G.Reachable e.2 (mv e).2 := by
    intro e he
    obtain ⟨h1, h2⟩ := hwL _ _ (hext e he).1
    have a := componentRep_spec G L h1
    have b := componentRep_spec G Lᶜ (mem_compl.2 h2)
    exact ⟨a.1, mem_compl.1 b.1, a.2, b.2⟩
  have hc0 : ∀ e ∈ ext, 0 ≤ c e := fun e _ => hw0 _ _
  have hwb0 : ∀ i j, 0 ≤ wb i j := pushforwardWeight_nonneg mv hc0
  have hwbne : ∀ i j, wb i j ≠ 0 → ∃ e ∈ ext, mv e = (i, j) := fun i j h => by
    obtain ⟨e, he, hm, _⟩ := exists_of_pushforwardWeight_ne_zero h
    exact ⟨e, he, hm⟩
  have hwbL : ∀ i j, wb i j ≠ 0 → i ∈ L ∧ j ∉ L := fun i j h => by
    obtain ⟨e, he, hm⟩ := hwbne i j h
    have := hmv e he
    rw [hm] at this
    exact ⟨this.1, this.2.1⟩
  have ht0 : 0 ≤ t := by
    have := hwt ⟨0, by omega⟩ ⟨0, by omega⟩
    linarith [hw0 ⟨0, by omega⟩ ⟨0, by omega⟩]
  have hT0 : 0 ≤ (n : ℝ) ^ 2 * t := mul_nonneg (by positivity) ht0
  have hsumw : ∑ e : Fin n × Fin n, w e.1 e.2 ≤ (n : ℝ) ^ 2 * t := by
    calc _ ≤ ∑ _e : Fin n × Fin n, t := sum_le_sum fun e _ => hwt _ _
      _ = (n : ℝ) ^ 2 * t := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hsumext : ∑ e ∈ ext, c e ≤ (n : ℝ) ^ 2 * t :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hw0 _ _).trans hsumw
  have hwbθ : ∀ i j, wb i j ≠ 0 → θ ≤ wb i j ∧ wb i j ≤ R * θ := fun i j h => by
    obtain ⟨e, he, hm⟩ := hwbne i j h
    constructor
    · have := le_pushforwardWeight mv hc0 he
      rw [hm] at this
      exact (hwθ _ _ (hext e he).1).trans this
    · exact ((pushforwardWeight_le_sum mv hc0 i j).trans hsumext).trans hR
  obtain ⟨wb', hwb'0, hwb'z, hwb'c, hwb'E⟩ := exists_bounded_ratio_sparsifier hK α β hαβ hn
    hwb0 hwbL hθ hwbθ (ε := ε / 10) (by positivity) (by linarith)
  set S' : Finset (Fin n × Fin n) := univ.filter fun p => wb' p.1 p.2 ≠ 0 with hS'def
  have hS'wb : ∀ p ∈ S', wb p.1 p.2 ≠ 0 := fun p hp h0 =>
    (mem_filter.1 hp).2 (hwb'z _ _ h0)
  set es : Fin n × Fin n → Fin n × Fin n :=
    fun p => if h : ∃ e ∈ ext, mv e = p then h.choose else p with hesdef
  have hes : ∀ p ∈ S', es p ∈ ext ∧ mv (es p) = p := by
    intro p hp
    obtain ⟨e, he, hm⟩ := hwbne _ _ (hS'wb p hp)
    have h3 : ∃ e ∈ ext, mv e = p := ⟨e, he, hm⟩
    simp only [hesdef, dite_eq_left h3]
    exact h3.choose_spec
  set c' : Fin n × Fin n → ℝ := fun p => wb' p.1 p.2 with hc'def
  have hc'0 : ∀ p ∈ S', 0 ≤ c' p := fun p _ => hwb'0 _ _
  refine ⟨pushforwardWeight S' es c', pushforwardWeight_nonneg es hc'0, fun i j hij => ?_, ?_,
    fun ν ψ => ?_⟩
  · by_contra h
    obtain ⟨p, hp, hfp, _⟩ := exists_of_pushforwardWeight_ne_zero h
    have := (hext _ (hes p hp).1).1
    rw [hfp] at this
    exact this hij
  · have hc1 : supportCount (pushforwardWeight S' es c') ≤ supportCount wb' := by
      refine (supportCount_pushforwardWeight_le S' es c').trans ?_
      unfold supportCount
      refine card_le_card fun p hp => ?_
      refine mem_filter.2 ⟨mem_univ _, fun h => ?_, (mem_filter.1 hp).2⟩
      have := hwbL _ _ (hS'wb p hp)
      rw [h] at this
      exact this.2 this.1
    have hvs : (vertexSupport wb).card ≤
        2 * (G.connectedComponentMk '' (externalEndpoints G w : Set (Fin n))).ncard := by
      set X := externalEndpoints G w with hX
      have hsub : vertexSupport wb ⊆ ((X.filter fun x => x ∈ L).image (componentRep G L)) ∪
          ((X.filter fun x => x ∈ Lᶜ).image (componentRep G Lᶜ)) := by
        intro x hx
        obtain ⟨y, hy⟩ := (mem_filter.1 hx).2
        rcases hy with hy | hy
        · obtain ⟨e, he, hm⟩ := hwbne x y hy
          have h1 : (mv e).1 = x := by rw [hm]
          refine mem_union_left _ (mem_image.2 ⟨e.1, mem_filter.2 ⟨?_, ?_⟩, h1⟩)
          · exact mem_filter.2 ⟨mem_univ _, e.2, Or.inl (hext e he).1, (hext e he).2⟩
          · exact (hwL _ _ (hext e he).1).1
        · obtain ⟨e, he, hm⟩ := hwbne y x hy
          have h1 : (mv e).2 = x := by rw [hm]
          refine mem_union_right _ (mem_image.2 ⟨e.2, mem_filter.2 ⟨?_, ?_⟩, h1⟩)
          · exact mem_filter.2 ⟨mem_univ _, e.1, Or.inr (hext e he).1,
              fun h => (hext e he).2 h.symm⟩
          · exact mem_compl.2 (hwL _ _ (hext e he).1).2
      have h1 := card_le_card hsub
      have h2 := card_union_le ((X.filter fun x => x ∈ L).image (componentRep G L))
        ((X.filter fun x => x ∈ Lᶜ).image (componentRep G Lᶜ))
      have h3 : ((X.filter fun x => x ∈ L).image (componentRep G L)).card ≤
          (G.connectedComponentMk '' (X : Set (Fin n))).ncard := by
        rw [← Set.ncard_coe_finset, coe_image]
        exact ncard_image_componentRep_le G L X
      have h4 : ((X.filter fun x => x ∈ Lᶜ).image (componentRep G Lᶜ)).card ≤
          (G.connectedComponentMk '' (X : Set (Fin n))).ncard := by
        rw [← Set.ncard_coe_finset, coe_image]
        exact ncard_image_componentRep_le G Lᶜ X
      omega
    have hC9 := boundedRatioConstant_pos K m
    have hL1 := one_le_log_two_mul hn
    have hfac : 0 ≤ boundedRatioConstant K m * Real.log (2 * n) ^ 6 *
        (Nat.log 2 ⌊R⌋₊ + 1) / (ε / 10) ^ 2 := by
      have : 0 ≤ Real.log (2 * n) := by linarith
      positivity
    have hvsR : ((vertexSupport wb).card : ℝ) ≤
        2 * ((G.connectedComponentMk '' (externalEndpoints G w : Set (Fin n))).ncard : ℝ) := by
      exact_mod_cast hvs
    calc (supportCount (pushforwardWeight S' es c') : ℝ) ≤ supportCount wb' := by
          exact_mod_cast hc1
      _ ≤ _ := hwb'c
      _ = boundedRatioConstant K m * Real.log (2 * n) ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) /
            (ε / 10) ^ 2 * (vertexSupport wb).card := by ring
      _ ≤ boundedRatioConstant K m * Real.log (2 * n) ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) /
            (ε / 10) ^ 2 *
            (2 * ((G.connectedComponentMk '' (externalEndpoints G w : Set (Fin n))).ncard)) :=
          mul_le_mul_of_nonneg_left hvsR hfac
      _ = _ := by ring
  · set s := sideField L (α ν) (β ν) with hsdef
    obtain ⟨hα1, hα2, hβ1, hβ2⟩ := hαβ ν
    set d : Fin n × Fin n → ℝ := fun e => biasedEnergy s ψ e.1 e.2 with hddef
    have hd0 : ∀ e, 0 ≤ d e := fun e => biasedEnergy_nonneg _ _ _ _
    set Dv := D ν ψ with hDv
    have hDv0 : 0 ≤ Dv := (biasedEnergy_nonneg s ψ ⟨0, by omega⟩ ⟨0, by omega⟩).trans
      (hD ν ψ _ _ (SimpleGraph.Reachable.refl _))
    set ζ : ℝ := ε / 100 with hζ
    have hζ0 : 0 < ζ := by rw [hζ]; positivity
    have hζ1 : ζ ≤ 1 := by linarith
    set E : ℝ := 64 * K ^ 2 * Dv / ζ with hEdef
    have hE0 : 0 ≤ E := div_nonneg (mul_nonneg (by positivity) hDv0) hζ0.le
    have hm1 : ∀ e ∈ ext, d (mv e) ≤ (1 + ζ) * d e + E := by
      intro e he
      obtain ⟨a1, a2, a3, a4⟩ := hmv e he
      obtain ⟨b1, b2⟩ := hwL _ _ (hext e he).1
      exact biasedEnergy_move_le ⟨hα1, hα2⟩ ⟨hβ1, hβ2⟩ ψ b1 a1 b2 a2 hζ0 hζ1
        (hD ν ψ _ _ a3) (hD ν ψ _ _ a4)
    have hm2 : ∀ e ∈ ext, d e ≤ (1 + ζ) * d (mv e) + E := by
      intro e he
      obtain ⟨a1, a2, a3, a4⟩ := hmv e he
      obtain ⟨b1, b2⟩ := hwL _ _ (hext e he).1
      exact biasedEnergy_move_le ⟨hα1, hα2⟩ ⟨hβ1, hβ2⟩ ψ a1 b1 a2 b2 hζ0 hζ1
        (hD ν ψ _ _ a3.symm) (hD ν ψ _ _ a4.symm)
    have hQ : bipartiteEnergy s w ψ = ∑ e ∈ ext, c e * d e +
        ∑ e ∈ univ.filter (fun e => ¬ (w e.1 e.2 ≠ 0 ∧ ¬ G.Reachable e.1 e.2)), c e * d e := by
      rw [bipartiteEnergy_eq_sum_pairs]
      exact (sum_filter_add_sum_filter_not univ _ _).symm
    have hQi : ∑ e ∈ univ.filter (fun e => ¬ (w e.1 e.2 ≠ 0 ∧ ¬ G.Reachable e.1 e.2)),
        c e * d e ≤ (n : ℝ) ^ 2 * t * Dv := by
      calc _ ≤ ∑ e ∈ univ.filter (fun e => ¬ (w e.1 e.2 ≠ 0 ∧ ¬ G.Reachable e.1 e.2)),
            c e * Dv := by
            refine sum_le_sum fun e he => ?_
            have h := (mem_filter.1 he).2
            by_cases hw : w e.1 e.2 = 0
            · simp only [hcdef, hw, zero_mul, le_refl]
            · have hr : G.Reachable e.1 e.2 := by
                by_contra hr
                exact h ⟨hw, hr⟩
              exact mul_le_mul_of_nonneg_left (hD ν ψ _ _ hr) (hw0 _ _)
        _ ≤ ∑ e : Fin n × Fin n, c e * Dv :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
              mul_nonneg (hw0 _ _) hDv0
        _ = (∑ e : Fin n × Fin n, w e.1 e.2) * Dv := by rw [sum_mul]
        _ ≤ (n : ℝ) ^ 2 * t * Dv := mul_le_mul_of_nonneg_right hsumw hDv0
    have hQi0 : 0 ≤ ∑ e ∈ univ.filter (fun e => ¬ (w e.1 e.2 ≠ 0 ∧ ¬ G.Reachable e.1 e.2)),
        c e * d e := sum_nonneg fun e _ => mul_nonneg (hw0 _ _) (hd0 e)
    have hQe0 : 0 ≤ ∑ e ∈ ext, c e * d e := sum_nonneg fun e _ => mul_nonneg (hw0 _ _) (hd0 e)
    have hQb : bipartiteEnergy s wb ψ = ∑ e ∈ ext, c e * d (mv e) :=
      bipartiteEnergy_pushforwardWeight s ext mv c ψ
    have hQb0 : 0 ≤ bipartiteEnergy s wb ψ := bipartiteEnergy_nonneg s hwb0 ψ
    have h1 : bipartiteEnergy s wb ψ ≤ (1 + ζ) * ∑ e ∈ ext, c e * d e + (n : ℝ) ^ 2 * t * E := by
      rw [hQb]
      calc _ ≤ ∑ e ∈ ext, c e * ((1 + ζ) * d e + E) :=
            sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hm1 e he) (hw0 _ _)
        _ = (1 + ζ) * ∑ e ∈ ext, c e * d e + (∑ e ∈ ext, c e) * E := by
            rw [mul_sum, sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun e _ => by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hsumext hE0]
    have h2 : ∑ e ∈ ext, c e * d e ≤ (1 + ζ) * bipartiteEnergy s wb ψ + (n : ℝ) ^ 2 * t * E := by
      rw [hQb]
      calc _ ≤ ∑ e ∈ ext, c e * ((1 + ζ) * d (mv e) + E) :=
            sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hm2 e he) (hw0 _ _)
        _ = (1 + ζ) * ∑ e ∈ ext, c e * d (mv e) + (∑ e ∈ ext, c e) * E := by
            rw [mul_sum, sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun e _ => by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hsumext hE0]
    obtain ⟨h3, h4⟩ := hwb'E ν ψ
    have hQb' : bipartiteEnergy s wb' ψ = ∑ p ∈ S', c' p * d p := by
      rw [bipartiteEnergy_eq_sum_pairs]
      refine (sum_filter_of_ne fun p _ hp => ?_).symm
      intro h0
      exact hp (by rw [h0, zero_mul])
    have hQ' : bipartiteEnergy s (pushforwardWeight S' es c') ψ = ∑ p ∈ S', c' p * d (es p) :=
      bipartiteEnergy_pushforwardWeight s S' es c' ψ
    have hsum' : ∑ p ∈ S', c' p ≤ 2 * ((n : ℝ) ^ 2 * t) := by
      have hall : ∑ p ∈ S', c' p = ∑ e : Fin n × Fin n, wb' e.1 e.2 :=
        sum_filter_ne_zero univ
      have hwb'L : ∀ i j, wb' i j ≠ 0 → i ∈ L ∧ j ∉ L := fun i j h =>
        hwbL i j fun h0 => h (hwb'z i j h0)
      have hE2 := (hwb'E ν₀ (sideState L)).2
      rw [bipartiteEnergy_sideState _ _ hwb'L, bipartiteEnergy_sideState _ _ hwbL, hwbdef,
        sum_pushforwardWeight] at hE2
      have ha0 : 0 < α ν₀ ^ 2 := pow_pos (by linarith [(hαβ ν₀).1]) 2
      have hle : ∑ e : Fin n × Fin n, wb' e.1 e.2 ≤ (1 + ε / 10) * ∑ e ∈ ext, c e := by
        by_contra hc
        rw [not_le] at hc
        have := mul_lt_mul_of_pos_left hc ha0
        nlinarith
      rw [hall]
      calc _ ≤ _ := hle
        _ ≤ 2 * ∑ e ∈ ext, c e := by
          have := sum_nonneg hc0
          nlinarith
        _ ≤ _ := by linarith
    have h5 : bipartiteEnergy s (pushforwardWeight S' es c') ψ ≤
        (1 + ζ) * bipartiteEnergy s wb' ψ + 2 * ((n : ℝ) ^ 2 * t) * E := by
      rw [hQ', hQb']
      calc _ ≤ ∑ p ∈ S', c' p * ((1 + ζ) * d p + E) := by
            refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hc'0 p hp)
            have := hm2 (es p) (hes p hp).1
            rw [(hes p hp).2] at this
            exact this
        _ = (1 + ζ) * ∑ p ∈ S', c' p * d p + (∑ p ∈ S', c' p) * E := by
            rw [mul_sum, sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun e _ => by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hsum' hE0]
    have h6 : bipartiteEnergy s wb' ψ ≤
        (1 + ζ) * bipartiteEnergy s (pushforwardWeight S' es c') ψ +
          2 * ((n : ℝ) ^ 2 * t) * E := by
      rw [hQ', hQb']
      calc _ ≤ ∑ p ∈ S', c' p * ((1 + ζ) * d (es p) + E) := by
            refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hc'0 p hp)
            have := hm1 (es p) (hes p hp).1
            rw [(hes p hp).2] at this
            exact this
        _ = (1 + ζ) * ∑ p ∈ S', c' p * d (es p) + (∑ p ∈ S', c' p) * E := by
            rw [mul_sum, sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun e _ => by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hsum' hE0]
    have hchain := class_error_chain hε hε1 hQ hQi0 hQi hQe0 hQb0 h1 h2 h3 h4 h5 h6 hT0 hE0 hDv0
    have herr : (n : ℝ) ^ 2 * t * (Dv + 4 * E) ≤ 30000 * K ^ 2 * n ^ 2 * t * Dv / ε := by
      have hEε : E * ε = 6400 * K ^ 2 * Dv := by
        rw [hEdef, hζ]
        field_simp
        ring
      rw [le_div_iff₀ hε]
      have a : (n : ℝ) ^ 2 * t * (Dv + 4 * E) * ε =
          (n : ℝ) ^ 2 * t * Dv * ε + 4 * ((n : ℝ) ^ 2 * t) * (E * ε) := by ring
      rw [a, hEε]
      have hnt : 0 ≤ (n : ℝ) ^ 2 * t * Dv := mul_nonneg hT0 hDv0
      have hK2 : ε ≤ 4400 * K ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hK2 hnt]
    constructor
    · linarith [hchain.1]
    · linarith [hchain.2]

end

end B0173
