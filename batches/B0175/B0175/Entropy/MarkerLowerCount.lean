module

public import B0175.Entropy.MarkerGoodCount

@[expose] public section

namespace B0175

open MeasureTheory

section Phase

variable {A B : Type*} [Fintype A] [Fintype B]

open Classical in
theorem exists_two_mul_card_fibre_ge [Nonempty A] (S : Finset (A × B))
    (hS : Fintype.card (A × B) ≤ 2 * S.card) :
    ∃ a : A, ∃ T : Finset B, (∀ b ∈ T, (a, b) ∈ S) ∧ Fintype.card B ≤ 2 * T.card := by
  classical
  suffices h : ∃ a : A, Fintype.card B ≤ 2 * (Finset.univ.filter fun b => (a, b) ∈ S).card by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, _, fun b hb => (Finset.mem_filter.mp hb).2, ha⟩
  by_contra h
  push Not at h
  have hsum : S.card = ∑ a : A, (Finset.univ.filter fun b => (a, b) ∈ S).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.card_bij (fun e _ => e.2) (fun e he => ?_) (fun e he e' he' h => ?_)
      (fun b hb => ⟨(a, b), ?_, rfl⟩)
    · have he' := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← he'.2]
      exact he'.1
    · have h1 := (Finset.mem_filter.mp he).2
      have h2 := (Finset.mem_filter.mp he').2
      exact Prod.ext (h1.trans h2.symm) h
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩
  have hlt : 2 * S.card < Fintype.card A * Fintype.card B := by
    rw [hsum, Finset.mul_sum]
    calc ∑ a : A, 2 * (Finset.univ.filter fun b => (a, b) ∈ S).card
        < ∑ _a : A, Fintype.card B :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
      _ = Fintype.card A * Fintype.card B := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_prod] at hS
  omega

end Phase

section Count

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [Countable Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (hL : ∀ i κ, L i κ ≤ M) (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
  (hYc : ∀ i κ, IsClosed (Y i κ : Set (L i κ → Fin d → ZMod p)))
  (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)
  (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] (j J : ℕ)
  (C : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p))
  (hCinv : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ C i κ, (fun l => y (l₀ * l)) ∈ C i κ)
  (hCper : ∀ i κ, ∀ y ∈ C i κ, ∀ m : L i κ, (m : Γ) ∈ N → ∀ l, y (m * l) = y l)
  {W : Finset Γ} (hpat : ∀ i (κ : classesBelow (p := p) J),
    (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (C i κ : Set _) =
      (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (Y i κ : Set _))

open Classical in
include hL hψ hY hCinv hCper hpat in
theorem log_card_measureMicrostates_ge [Fintype (MarkerRandomness M N j L C J)] (hJ : J ≤ j)
    {δ : ℝ} (hδ : 0 < δ)
    (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0) {σ : M}
    (hσ : psiResidue (p := p) ψ j σ = 1) (hCfin : ∀ i κ, Finite (C i κ))
    (hsepB : ∀ a ∈ windowBlocks M W, ∀ b ∈ windowBlocks M W, a ≠ b → a.out⁻¹ * b.out ∉ M ⊔ N)
    (hsepL : ∀ i (κ : classesBelow (p := p) J), ∀ a ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)),
      ∀ b ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)), a ≠ b → a.out⁻¹ * b.out ∉ L i κ ⊔ N)
    [Fintype (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p))]
    (herr : 4 * (W.card : ℝ) / ((p : ℝ) ^ 2) ^ J ≤ δ)
    (hlines : 16 * (Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 *
      (W.card : ℝ) ^ 2 ≤ δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) :
    ∑ i, ∑ κ ∈ classesBelow (p := p) J, (Fintype.card (Γ ⧸ N) : ℝ) /
        ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
        (Real.log (Nat.card (C i κ)) / (N.subgroupOf (L i κ)).index) - Real.log 2 ≤
      Real.log (Nat.card (measureMicrostates (markerMeasure ψ L Y hYc) N W δ)) := by
  have hgood := card_le_two_mul_card_good ψ hL hψ hYc hY N j J C hCinv hCper hpat hJ hδ hψN
    hsepB hsepL herr hlines
  have : Finite ((i : Λ) → (κ : classesBelow (p := p) J) → exactSubgroup N (L i κ) (C i κ)) :=
    Finite.of_injective (fun y => ((0 : MulAction.orbitRel.Quotient M (Γ ⧸ N) →
      ZMod (p ^ (2 * j))), y) : _ → MarkerRandomness M N j L C J)
      fun _ _ h => (Prod.mk.inj h).2
  let : Fintype ((i : Λ) → (κ : classesBelow (p := p) J) → exactSubgroup N (L i κ) (C i κ)) :=
    Fintype.ofFinite _
  have : Finite (MulAction.orbitRel.Quotient M (Γ ⧸ N)) := Quotient.finite _
  let : Fintype (MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j))) :=
    Fintype.ofFinite _
  have hcardE : Fintype.card ((MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j))) ×
      ((i : Λ) → (κ : classesBelow (p := p) J) → exactSubgroup N (L i κ) (C i κ))) =
      Fintype.card (MarkerRandomness M N j L C J) := Fintype.card_congr (Equiv.refl _)
  obtain ⟨ζ, GV, hGV, hζ⟩ := exists_two_mul_card_fibre_ge
    (Finset.univ.filter fun e : MarkerRandomness M N j L C J => markerMicrostate ψ N j L C J e ∈
      measureMicrostates (markerMeasure ψ L Y hYc) N W δ)
    (by
      convert (show Fintype.card (MarkerRandomness M N j L C J) ≤ 2 * _ by exact_mod_cast hgood)
        using 1
      simp only [Fintype.card_eq_nat_card])
  let r : ((i : Λ) → (κ : classesBelow (p := p) J) → exactSubgroup N (L i κ) (C i κ)) →+
      ((i : Λ) → (κ : classesBelow (p := p) J) → classPoints ψ N j ζ κ → Fin d → ZMod p) :=
    AddMonoidHom.mk' (fun y i κ u => ((y i κ : exactSubgroup N (L i κ) (C i κ)) :
      Γ ⧸ N → Fin d → ZMod p) u) fun _ _ => rfl
  have hread : ∀ y i (κ : classesBelow (p := p) J) (u : classPoints ψ N j ζ κ),
      r y i κ u = (markerMicrostate ψ N j L C J (ζ, y) u).2 i := by
    intro y i κ u
    have hu := (mem_classPoints ψ N j).mp u.2
    simp only [markerMicrostate]
    rw [classValue_of_mem hu, dite_eq_left κ.2]
    rfl
  have hΩf : (measureMicrostates (markerMeasure ψ L Y hYc) N W δ).Finite := Set.toFinite _
  have h1 : (GV.image r).card ≤ Nat.card (measureMicrostates (markerMeasure ψ L Y hYc) N W δ) := by
    have hsub : GV.image r ⊆ (GV.image fun y => markerMicrostate ψ N j L C J (ζ, y)).image
        (fun φ i (κ : classesBelow (p := p) J) (u : classPoints ψ N j ζ κ) => (φ u).2 i) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hy,
        funext fun i => funext fun κ => funext fun u => (hread y i κ u).symm⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Nat.card_eq_card_finite_toFinset hΩf]
    refine Finset.card_le_card fun φ hφ => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hφ
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (hGV y hy)).2
  have h2 : (Finset.univ.image r).card ≤ 2 * (GV.image r).card :=
    card_image_le_two_mul r GV hζ
  have hrange : ∀ i (κ : classesBelow (p := p) J),
      Nat.card (C i κ) ^ (orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card ≤
        Nat.card (Set.range fun y : exactSubgroup N (L i κ) (C i κ) =>
          fun u : classPoints ψ N j ζ κ => (y : Γ ⧸ N → Fin d → ZMod p) u) :=
    fun i κ => pow_le_natCard_range_restrict (hCinv i κ) (hCper i κ) _
      fun u hu l => smul_mem_classPoints hψN (hL i κ) (hψ i κ) hu l
  have hsurj : ∀ x : (i : Λ) → (κ : classesBelow (p := p) J) →
      Set.range (fun y : exactSubgroup N (L i κ) (C i κ) =>
        fun u : classPoints ψ N j ζ κ => (y : Γ ⧸ N → Fin d → ZMod p) u),
      (fun i (κ : classesBelow (p := p) J) =>
        (x i κ : classPoints ψ N j ζ κ → Fin d → ZMod p)) ∈
        Finset.univ.image r := by
    intro x
    choose y hy using fun i κ => (x i κ).2
    exact Finset.mem_image.mpr ⟨fun i κ => y i κ, Finset.mem_univ _,
      funext fun i => funext fun κ => hy i κ⟩
  have h3 : ∏ i, ∏ κ : classesBelow (p := p) J,
      Nat.card (C i κ) ^ (orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card ≤
        (Finset.univ.image r).card := by
    calc _ ≤ ∏ i, ∏ κ : classesBelow (p := p) J, Nat.card (Set.range
          fun y : exactSubgroup N (L i κ) (C i κ) =>
            fun u : classPoints ψ N j ζ κ => (y : Γ ⧸ N → Fin d → ZMod p) u) :=
          Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun κ _ => hrange i κ
      _ = Nat.card ((i : Λ) → (κ : classesBelow (p := p) J) → Set.range
          fun y : exactSubgroup N (L i κ) (C i κ) =>
            fun u : classPoints ψ N j ζ κ => (y : Γ ⧸ N → Fin d → ZMod p) u) := by
          rw [Nat.card_pi]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Nat.card_pi]
      _ ≤ Nat.card (Finset.univ.image r) :=
          Nat.card_le_card_of_injective (fun x => ⟨_, hsurj x⟩) fun x x' h =>
            funext fun i => funext fun κ => Subtype.ext
              (congrFun (congrFun (congrArg Subtype.val h) i) κ)
      _ = (Finset.univ.image r).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hΩpos : 0 < Nat.card (measureMicrostates (markerMeasure ψ L Y hYc) N W δ) := by
    have hV : 0 < Fintype.card ((i : Λ) → (κ : classesBelow (p := p) J) →
        exactSubgroup N (L i κ) (C i κ)) := Fintype.card_pos
    have : 0 < GV.card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp this
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem r hy⟩) h1
  have hcomb : ((∏ i, ∏ κ : classesBelow (p := p) J,
      Nat.card (C i κ) ^ (orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card : ℕ) : ℝ) ≤
        2 * Nat.card (measureMicrostates (markerMeasure ψ L Y hYc) N W δ) := by
    exact_mod_cast h3.trans (h2.trans (Nat.mul_le_mul_left 2 h1))
  have hC1 : ∀ i κ, (1 : ℝ) ≤ Nat.card (C i κ) := fun i κ => by
    have := hCfin i κ
    exact Nat.one_le_cast.mpr Nat.card_pos
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hprodpos : (0 : ℝ) < ∏ i, ∏ κ : classesBelow (p := p) J,
      (Nat.card (C i κ) : ℝ) ^ (orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun (κ : classesBelow (p := p) J) _ =>
      pow_pos (lt_of_lt_of_le one_pos (hC1 i κ)) _
  have hlogprod : Real.log (∏ i, ∏ κ : classesBelow (p := p) J,
      (Nat.card (C i κ) : ℝ) ^ (orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card) =
      ∑ i, ∑ κ : classesBelow (p := p) J,
        ((orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card : ℝ) *
          Real.log (Nat.card (C i κ)) := by
    rw [Real.log_prod (s := Finset.univ) (f := fun i => ∏ κ : classesBelow (p := p) J,
      (Nat.card (C i κ) : ℝ) ^ (orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card)
      (fun i _ => (Finset.prod_pos fun (κ : classesBelow (p := p) J) _ =>
        pow_pos (lt_of_lt_of_le one_pos (hC1 i κ)) _).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_prod (s := Finset.univ) (f := fun κ : classesBelow (p := p) J =>
      (Nat.card (C i κ) : ℝ) ^ (orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card)
      (fun (κ : classesBelow (p := p) J) _ =>
        (pow_pos (lt_of_lt_of_le one_pos (hC1 i κ)) _).ne')]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Real.log_pow]
  have hlog : ∑ i, ∑ κ : classesBelow (p := p) J,
      ((orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card : ℝ) *
        Real.log (Nat.card (C i κ)) ≤
      Real.log 2 + Real.log (Nat.card (measureMicrostates (markerMeasure ψ L Y hYc) N W δ)) := by
    rw [← hlogprod, ← Real.log_mul two_ne_zero (Nat.cast_pos.mpr hΩpos).ne']
    refine Real.log_le_log hprodpos ?_
    exact_mod_cast hcomb
  have hk : ∀ i (κ : classesBelow (p := p) J), (Fintype.card (Γ ⧸ N) : ℝ) /
      ((p : ℝ) ^ 2) ^ ((κ : MarkerClass p).1.1 + 1) *
        (Real.log (Nat.card (C i κ)) / (N.subgroupOf (L i κ)).index) ≤
      ((orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card : ℝ) *
        Real.log (Nat.card (C i κ)) := by
    intro i κ
    have hki := card_orbitsIn_mul_index (Lk := L i κ) (classPoints ψ N j ζ κ)
      fun u hu l => smul_mem_classPoints hψN (hL i κ) (hψ i κ) hu l
    have hS := card_classPoints_ge hψN hσ ζ (κ : MarkerClass p)
      (lt_of_lt_of_le (mem_classesBelow.mp κ.2) hJ)
    have hidx : (0 : ℝ) < (N.subgroupOf (L i κ)).index :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    have hlogC : 0 ≤ Real.log (Nat.card (C i κ)) := Real.log_nonneg (hC1 i κ)
    have hβ : (0 : ℝ) < ((p : ℝ) ^ 2) ^ ((κ : MarkerClass p).1.1 + 1) := by
      have : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      positivity
    have hS' : (Fintype.card (Γ ⧸ N) : ℝ) ≤ ((p : ℝ) ^ 2) ^ ((κ : MarkerClass p).1.1 + 1) *
        (classPoints ψ N j ζ (κ : MarkerClass p)).card := by
      rw [← pow_mul]
      exact_mod_cast hS
    have hki' : ((orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card : ℝ) *
        (N.subgroupOf (L i κ)).index = (classPoints ψ N j ζ (κ : MarkerClass p)).card := by
      exact_mod_cast hki
    have h1 : (Fintype.card (Γ ⧸ N) : ℝ) / ((p : ℝ) ^ 2) ^ ((κ : MarkerClass p).1.1 + 1) /
        (N.subgroupOf (L i κ)).index ≤ (orbitsIn (Lk := L i κ) (classPoints ψ N j ζ κ)).card := by
      rw [div_div, div_le_iff₀ (mul_pos hβ hidx)]
      nlinarith
    calc _ = (Fintype.card (Γ ⧸ N) : ℝ) / ((p : ℝ) ^ 2) ^ ((κ : MarkerClass p).1.1 + 1) /
          (N.subgroupOf (L i κ)).index * Real.log (Nat.card (C i κ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hlogC
  have hconv : ∑ i, ∑ κ ∈ classesBelow (p := p) J, (Fintype.card (Γ ⧸ N) : ℝ) /
      ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
        (Real.log (Nat.card (C i κ)) / (N.subgroupOf (L i κ)).index) =
      ∑ i, ∑ κ : classesBelow (p := p) J, (Fintype.card (Γ ⧸ N) : ℝ) /
        ((p : ℝ) ^ 2) ^ ((κ : MarkerClass p).1.1 + 1) *
        (Real.log (Nat.card (C i κ)) / (N.subgroupOf (L i κ)).index) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_coe_sort (classesBelow (p := p) J) _).symm
  rw [hconv]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) => hk i κ
  linarith

end Count

end B0175
