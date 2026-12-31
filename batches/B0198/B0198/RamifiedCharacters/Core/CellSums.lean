module

public import B0198.RamifiedCharacters.Core.CellRectangle

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

def cellSet (X : ℕ) : Finset ℤ :=
  Finset.Icc 0 ⌊Real.log X / Real.log (1 + Real.exp (-bOf X))⌋

theorem cellIndex_mem_cellSet {F : Type} [Field F] [NumberField F] {X : ℕ} (hb : 0 < bOf X)
    {p : PrimeIdeal F} (hp : Real.exp (bOf X ^ 8) < primeNorm p) (hX : primeNorm p ≤ X) :
    cellIndex X p ∈ cellSet X := by
  refine Finset.mem_Icc.2 ⟨cellIndex_nonneg hb hp, Int.floor_mono ?_⟩
  have hN : 0 < primeNorm p := zero_lt_one.trans_le (one_le_primeNorm p)
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (one_lt_cellBase hb)).le
  refine Real.log_le_log (div_pos hN (Real.exp_pos _)) ?_
  refine (div_le_self hN.le ?_).trans hX
  exact Real.one_le_exp (pow_nonneg (by linarith) 8)

theorem card_cellSet_le {X : ℕ} (hb : 0 < bOf X) (hX : (1 : ℝ) ≤ X) :
    ((cellSet X).card : ℝ) ≤ Real.log X / Real.log (1 + Real.exp (-bOf X)) + 1 := by
  have hq : 0 ≤ Real.log X / Real.log (1 + Real.exp (-bOf X)) :=
    div_nonneg (Real.log_nonneg hX) (Real.log_pos (one_lt_cellBase hb)).le
  have hM : (0 : ℤ) ≤ ⌊Real.log X / Real.log (1 + Real.exp (-bOf X))⌋ := Int.floor_nonneg.2 hq
  unfold cellSet
  rw [Int.card_Icc, sub_zero]
  have e : (((⌊Real.log X / Real.log (1 + Real.exp (-bOf X))⌋ + 1).toNat : ℤ) : ℝ) =
      ((⌊Real.log X / Real.log (1 + Real.exp (-bOf X))⌋ + 1 : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg (by linarith)]
  have e' : (((⌊Real.log X / Real.log (1 + Real.exp (-bOf X))⌋ + 1).toNat : ℕ) : ℝ) =
      (((⌊Real.log X / Real.log (1 + Real.exp (-bOf X))⌋ + 1).toNat : ℤ) : ℝ) := by
    norm_cast
  rw [e', e]
  push_cast
  linarith [Int.floor_le (Real.log X / Real.log (1 + Real.exp (-bOf X)))]

variable {D : Datum}

open scoped Classical in
theorem pairDeletionTerm_ne_zero_rows {d : LowDatum D} {X : ℕ} {Dstar : ℝ}
    {U : Finset (PrimeIdeal D.F)} {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    {t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2)}
    {t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)} {P : Finset (PrimeIdeal D.F)} {p q : PrimeIdeal D.F}
    (hpP : p ∈ P) (hqP : q ∈ P) (h : pairDeletionTerm d X Dstar U zS t t' p q ≠ 0) :
    p ∈ pairRows d X U t.2.1 t'.2.1 P (cellIndex X p) ∧
      q ∈ pairRows d X U t.2.2 t'.2.2 P (cellIndex X q) := by
  unfold pairDeletionTerm at h
  by_cases h1 : p ∉ U ∧ q ∉ U ∧ p ≠ q
  · simp only [dite_eq_left h1] at h
    by_cases h2 : insert p (insert q U) ∈ regularSupports D X
    · simp only [ite_eq_left h2] at h
      have hreal := h2.1
      by_cases hc : (insertPairEquiv U h1.1 h1.2.1 h1.2.2).symm t ∈ fullLabelsOn d
            (insert p (insert q U)) (largePrimes D X (supportTwist D (insert p (insert q U)))) zS ∧
          (insertPairEquiv U h1.1 h1.2.1 h1.2.2).symm t' ∈ zeroExtendedDualTuples d
            (insert p (insert q U)) (largePrimes D X (supportTwist D (insert p (insert q U)))) ∧
          IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U))
            (largePrimes D X (supportTwist D (insert p (insert q U)))) Dstar
            ((insertPairEquiv U h1.1 h1.2.1 h1.2.2).symm t)
            ((insertPairEquiv U h1.1 h1.2.1 h1.2.2).symm t')) p q
      · obtain ⟨hpQ, hqQ, -⟩ := offendingOn_insertPair h1.1 h1.2.1 h1.2.2 hc.2.2.2.1
        rw [largePrimes_supportTwist hreal X] at hpQ hqQ hc
        have hpZ := hpQ.2
        have hqZ := hqQ.2
        obtain ⟨hlp, hlq, -⟩ := (fullLabelsOn_insertPair_iff d zS U h1.1 h1.2.1 h1.2.2
          (fun x => Real.exp (bOf X ^ 8) < primeNorm x) hpZ hqZ t).1 hc.1
        obtain ⟨hdp, hdq, -⟩ := (zeroExtendedDualTuples_insertPair_iff d U h1.1 h1.2.1 h1.2.2
          (fun x => Real.exp (bOf X ^ 8) < primeNorm x) hpZ hqZ t').1 hc.2.1
        obtain ⟨a, ha⟩ := hreal
        have hpS : p ∉ enlargedSet D := ((Set.ext_iff.1 ha p).2 (Finset.mem_insert_self p _)).1
        have hqS : q ∉ enlargedSet D := ((Set.ext_iff.1 ha q).2
          (Finset.mem_insert_of_mem (Finset.mem_insert_self q U))).1
        exact ⟨mem_pairRows.2 ⟨hpP, h1.1, hpS, hpZ, rfl, hlp, hdp⟩,
          mem_pairRows.2 ⟨hqP, h1.2.1, hqS, hqZ, rfl, hlq, hdq⟩⟩
      · exfalso
        apply h
        rw [ite_eq_right hc, zero_div, mul_zero]
    · simp only [ite_eq_right h2] at h
      exact absurd rfl h
  · simp only [dite_eq_right h1] at h
    exact absurd rfl h

theorem sum_eq_sum_cells {α : Type} [DecidableEq α] (P : Finset α) (key : α → ℤ) (C : Finset ℤ)
    (rows : ℤ → Finset α) (hrows : ∀ c, ∀ p, p ∈ rows c ↔ p ∈ P ∧ p ∈ rows (key p) ∧ key p = c)
    (hC : ∀ p ∈ P, p ∈ rows (key p) → key p ∈ C) (f : α → ℝ)
    (hf : ∀ p ∈ P, f p ≠ 0 → p ∈ rows (key p)) :
    ∑ p ∈ P, f p = ∑ c ∈ C, ∑ p ∈ rows c, f p := by
  rw [← Finset.sum_filter_of_ne (p := fun p => p ∈ rows (key p)) hf]
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := C)
    (fun p hp => hC p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  rw [Finset.mem_filter, Finset.mem_filter, hrows c p]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

open scoped Classical in
theorem abs_sum_pairDeletion_le_cells (d : LowDatum D) {X : ℕ} (hb : 0 < bOf X) (Dstar : ℝ)
    (U : Finset (PrimeIdeal D.F)) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) (P : Finset (PrimeIdeal D.F))
    (hP : ∀ p ∈ P, primeNorm p ≤ X) :
    |∑ p ∈ P, ∑ q ∈ P, pairDeletionTerm d X Dstar U zS t t' p q| ≤
      ∑ cp ∈ cellSet X, ∑ cq ∈ cellSet X,
        |∑ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
          pairDeletionTerm d X Dstar U zS t t' p q| := by
  have hrows : ∀ (s : Residue D d.lattice 1 × ZMod 2) (k : Residue D d.lattice 1 →+ ZMod 2) c p,
      p ∈ pairRows d X U s k P c ↔
        p ∈ P ∧ p ∈ pairRows d X U s k P (cellIndex X p) ∧ cellIndex X p = c := by
    intro s k c p
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mem_pairRows.1 h
      exact ⟨h1, mem_pairRows.2 ⟨h1, h2, h3, h4, rfl, h6, h7⟩, h5⟩
    · rintro ⟨-, h, rfl⟩
      exact h
  have hC : ∀ (s : Residue D d.lattice 1 × ZMod 2) (k : Residue D d.lattice 1 →+ ZMod 2),
      ∀ p ∈ P, p ∈ pairRows d X U s k P (cellIndex X p) → cellIndex X p ∈ cellSet X :=
    fun s k p hp h => cellIndex_mem_cellSet hb (mem_pairRows.1 h).2.2.2.1 (hP p hp)
  have e : ∑ p ∈ P, ∑ q ∈ P, pairDeletionTerm d X Dstar U zS t t' p q =
      ∑ cp ∈ cellSet X, ∑ cq ∈ cellSet X,
        ∑ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
          pairDeletionTerm d X Dstar U zS t t' p q := by
    have inner : ∀ p ∈ P, ∑ q ∈ P, pairDeletionTerm d X Dstar U zS t t' p q =
        ∑ cq ∈ cellSet X, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
          pairDeletionTerm d X Dstar U zS t t' p q := fun p hp =>
      sum_eq_sum_cells P (cellIndex X) (cellSet X) (fun c => pairRows d X U t.2.2 t'.2.2 P c)
        (hrows _ _) (hC _ _) _ fun q hq hne => (pairDeletionTerm_ne_zero_rows hp hq hne).2
    rw [Finset.sum_congr rfl inner]
    rw [sum_eq_sum_cells P (cellIndex X) (cellSet X) (fun c => pairRows d X U t.2.1 t'.2.1 P c)
      (hrows _ _) (hC _ _) _ ?_]
    · refine Finset.sum_congr rfl fun cp _ => ?_
      exact Finset.sum_comm
    · intro p hp hne
      obtain ⟨cq, -, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨q, hq, hne''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (pairDeletionTerm_ne_zero_rows hp (mem_pairRows.1 hq).1 hne'').1
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cp _ => ?_)
  exact Finset.abs_sum_le_sum_abs _ _

end B0198.Moment
