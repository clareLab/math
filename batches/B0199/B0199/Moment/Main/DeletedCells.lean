module

public import B0199.Moment.Main.ShapeDeletion

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

variable {D : Datum}

set_option linter.deprecated false in
open scoped Classical in
theorem sum_offMatchingOn_eq_sum_shapePairTerm (d : LowDatum D)
    (Ks : List (IntermediateField D.F D.L)) (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ) {H : ℝ}
    (hb : 0 < Real.log (Real.log H)) {Dstar : ℝ} (hD : 0 < Dstar)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (Zf : Finset (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p))
    (hZ : ∀ z, z ∈ Zf ↔ IsUnramifiedCocycle d z) (𝒢 : Finset (PrimeIdeal D.F →₀ ZMod D.p))
    (h𝒢 : ∀ g, g ∈ 𝒢 ↔ g ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H) :
    ∑ᶠ g ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H,
      ∑ᶠ zS ∈ {z | IsUnramifiedCocycle d z},
        offMatchingOn d H g.support g Dstar a zS /
          ∏ i : LargePosition H g.support, (kernelCard d i.1.1 : ℝ) =
      ∑ g ∈ 𝒢, ∑ p ∈ g.support, ∑ q ∈ g.support.erase p,
        shapePairTerm d H Dstar a Zf g p q := by
  have e𝒢 : lowShapes D H ∩ regularShapes Ks Is C₀ w H = ↑𝒢 := by
    ext g
    rw [Finset.mem_coe, h𝒢]
  have eZ : {z | IsUnramifiedCocycle d z} = ↑Zf := by
    ext z
    simp only [Set.mem_setOf_eq, Finset.mem_coe, hZ]
  rw [e𝒢, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [eZ, finsum_mem_coe_finset]
  have hreg := ((h𝒢 g).1 hg).1.2.2.1
  unfold shapePairTerm
  simp only [offMatchingOn_eq_sum_firstPairTerm d H g.support g hD a _ (logLevel_injOn hreg hb),
    Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Finset.sum_comm

def cellIndex {F : Type} [Field F] [NumberField F] (H : ℝ) (q : PrimeIdeal F) : ℤ :=
  ⌊Real.log (primeNorm q / Real.exp (Real.log (Real.log H) ^ 8)) /
    Real.log (1 + Real.exp (-Real.log (Real.log H) ^ 2))⌋

def cellSet (H : ℝ) : Finset ℤ :=
  Finset.Icc 0 ⌊Real.log H / Real.log (1 + Real.exp (-Real.log (Real.log H) ^ 2))⌋

theorem log_cellBase_pos (H : ℝ) : 0 < Real.log (1 + Real.exp (-Real.log (Real.log H) ^ 2)) :=
  Real.log_pos (by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)])

theorem cellIndex_mem_cellSet {F : Type} [Field F] [NumberField F] {H : ℝ} {q : PrimeIdeal F}
    (hq : IsLargePrime H q) (hH : primeNorm q ≤ H) : cellIndex H q ∈ cellSet H := by
  have hZ1 : 1 ≤ Real.exp (Real.log (Real.log H) ^ 8) :=
    Real.one_le_exp (by positivity)
  have hZ0 : 0 < Real.exp (Real.log (Real.log H) ^ 8) := Real.exp_pos _
  have hq' : Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q := hq
  have hN0 : 0 < primeNorm q := hZ0.trans hq'
  have hθ := log_cellBase_pos H
  refine Finset.mem_Icc.2 ⟨Int.floor_nonneg.2 (div_nonneg (Real.log_nonneg ?_) hθ.le),
    Int.floor_mono (div_le_div_of_nonneg_right ?_ hθ.le)⟩
  · rw [le_div_iff₀ hZ0, one_mul]
    exact hq'.le
  · exact Real.log_le_log (div_pos hN0 hZ0) ((div_le_self hN0.le hZ1).trans hH)

theorem sum_eq_sum_cells {α : Type} (B : Finset α) (L : α → Prop) [DecidablePred L]
    (key : α → ℤ) (C : Finset ℤ) (hC : ∀ p ∈ B, L p → key p ∈ C) (f : α → ℝ)
    (hf : ∀ p ∈ B, f p ≠ 0 → L p) :
    ∑ p ∈ B, f p = ∑ c ∈ C, ∑ p ∈ B with L p ∧ key p = c, f p := by
  rw [← Finset.sum_filter_of_ne hf, ← Finset.sum_fiberwise_of_maps_to (g := key) (t := C)
    (fun p hp => hC p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]

theorem abs_sum_sum_le_cells {α : Type} (B : Finset α) (L : α → Prop) [DecidablePred L]
    (key : α → ℤ) (C : Finset ℤ) (hC : ∀ p ∈ B, L p → key p ∈ C) (f : α → α → ℝ)
    (hf : ∀ p q, f p q ≠ 0 → L p ∧ L q) :
    |∑ p ∈ B, ∑ q ∈ B, f p q| ≤
      ∑ c₁ ∈ C, ∑ c₂ ∈ C,
        |∑ p ∈ B with L p ∧ key p = c₁, ∑ q ∈ B with L q ∧ key q = c₂, f p q| := by
  have inner : ∀ p, ∑ q ∈ B, f p q = ∑ c₂ ∈ C, ∑ q ∈ B with L q ∧ key q = c₂, f p q :=
    fun p => sum_eq_sum_cells B L key C hC _ fun q _ h => (hf p q h).2
  rw [Finset.sum_congr rfl fun p _ => inner p]
  rw [sum_eq_sum_cells B L key C hC _ fun p _ h => ?_]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c₁ _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.abs_sum_le_sum_abs _ _
  · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact (hf p q hq).1

open scoped Classical in
theorem pairDeletionTerm_ne_zero_large {d : LowDatum D} {H Dstar : ℝ}
    {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ}
    {a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop} {g : PrimeIdeal D.F →₀ ZMod D.p}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    {t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1}
    {t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
      (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p)}
    {γ : ZMod D.p × ZMod D.p} {p q : PrimeIdeal D.F}
    (h : pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q ≠ 0) :
    IsLargePrime H p ∧ IsLargePrime H q := by
  unfold pairDeletionTerm at h
  split_ifs at h with h1 h2 h3
  · obtain ⟨-, -, hpL, hqL, -⟩ := h3.2.2.2.2.1
    exact ⟨hpL, hqL⟩
  · exact absurd (by rw [zero_div]) h
  · exact absurd rfl h
  · exact absurd rfl h

open scoped Classical in
theorem abs_sum_offMatchingOn_le_cells (d : LowDatum D)
    (Ks : List (IntermediateField D.F D.L)) (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ) {H : ℝ}
    (hb : 0 < Real.log (Real.log H)) {Dstar : ℝ} (hD : 0 < Dstar)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (Zf : Finset (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p))
    (hZ : ∀ z, z ∈ Zf ↔ IsUnramifiedCocycle d z) (𝒢 : Finset (PrimeIdeal D.F →₀ ZMod D.p))
    (h𝒢 : ∀ g, g ∈ 𝒢 ↔ g ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H) :
    |∑ᶠ g ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H,
      ∑ᶠ zS ∈ {z | IsUnramifiedCocycle d z},
        offMatchingOn d H g.support g Dstar a zS /
          ∏ i : LargePosition H g.support, (kernelCard d i.1.1 : ℝ)| ≤
      ∑ g ∈ shapesAfterDeletion 𝒢, ∑ γ : ZMod D.p × ZMod D.p, ∑ zS ∈ Zf,
        ∑ t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 ×
          Residue D d.lattice 1,
        ∑ t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
            (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p),
          ∑ c₁ ∈ cellSet H, ∑ c₂ ∈ cellSet H,
            |∑ p ∈ 𝒢.biUnion Finsupp.support with IsLargePrime H p ∧ cellIndex H p = c₁,
              ∑ q ∈ 𝒢.biUnion Finsupp.support with IsLargePrime H q ∧ cellIndex H q = c₂,
                pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q| := by
  rw [sum_offMatchingOn_eq_sum_shapePairTerm d Ks Is C₀ w hb hD a Zf hZ 𝒢 h𝒢]
  refine (abs_sum_shapePairTerm_le d H Dstar Ks Is C₀ w a Zf 𝒢 h𝒢).trans ?_
  have hB : ∀ p ∈ 𝒢.biUnion Finsupp.support, IsLargePrime H p → cellIndex H p ∈ cellSet H := by
    intro p hp hL
    obtain ⟨g, hg, hpg⟩ := Finset.mem_biUnion.1 hp
    exact cellIndex_mem_cellSet hL ((primeNorm_le_setNorm hpg).trans ((h𝒢 g).1 hg).1.2.1)
  refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun zS _ =>
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  exact abs_sum_sum_le_cells _ _ _ _ hB _ fun p q h => pairDeletionTerm_ne_zero_large h

open scoped Classical in
def CellRectangleP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (Ks : List (IntermediateField D.F D.L))
    (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ), ∃ (n : ℕ) (E K R : ℝ), 0 ≤ E ∧ 0 ≤ K ∧ 1 ≤ R ∧
    ∀ H Dstar : ℝ, Real.log (2 * (E + 1)) ≤ Dstar → 1 ≤ Real.log (Real.log H) → 1 ≤ H →
    ∀ (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop) (g : PrimeIdeal D.F →₀ ZMod D.p)
      (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
      (t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1)
      (t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
        (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p))
      (γ : ZMod D.p × ZMod D.p) (B : Finset (PrimeIdeal D.F)) (c₁ c₂ : ℤ),
      (∀ q ∈ B, primeNorm q ≤ H) →
      |∑ p ∈ B with IsLargePrime H p ∧ cellIndex H p = c₁,
        ∑ q ∈ B with IsLargePrime H q ∧ cellIndex H q = c₂,
          pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q| ≤
        K * R ^ g.support.card * (H / Arith.setNorm g.support) * (1 + Real.log H) ^ n /
          Real.sqrt (Real.exp (Real.log (Real.log H) ^ 8))

end B0199.Moment.Main
