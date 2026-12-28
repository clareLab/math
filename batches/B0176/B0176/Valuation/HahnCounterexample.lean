module

public import B0176.Coherence.RingEquiv
public import B0176.Series.Equivalences
public import B0176.Series.PrincipalDimension
public import B0176.Valuation.Incoherence
public import B0176.Valuation.SphericalCriterion
public import B0176.Valuation.ValuationRing
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

noncomputable section

namespace B0176

open Filter

universe u v w

section Transport

variable {S : Type u} {T : Type v} [Ring S] [Ring T]

theorem WeakDimensionLETwo.of_ringEquiv (e : S ≃+* T) (h : WeakDimensionLETwo S) :
    WeakDimensionLETwo T := by
  intro a b A m n Z R hAZ hZR
  obtain ⟨l, U, D, h1, h2, h3⟩ := h (A.map e.symm) m n (Z.map e.symm) (R.map e.symm)
    (by rw [← Matrix.map_mul, hAZ, Matrix.map_zero _ (map_zero e.symm)])
    (by rw [← Matrix.map_mul, hZR, Matrix.map_zero _ (map_zero e.symm)])
  refine ⟨l, U.map e, D.map e, ?_, ?_, ?_⟩
  · rw [← map_symm_map e A, ← Matrix.map_mul, h1, Matrix.map_zero _ (map_zero e)]
  · rw [← map_symm_map e Z, h2, Matrix.map_mul]
  · rw [← map_symm_map e R, ← Matrix.map_mul, h3, Matrix.map_zero _ (map_zero e)]

theorem HasWeakGlobalDimension.of_ringEquiv (e : S ≃+* T) {n : ℕ}
    (h : HasWeakGlobalDimension S n) : HasWeakGlobalDimension T n := by
  rcases h with ⟨hn, h0⟩ | ⟨hn, h1, h0⟩ | ⟨hn, h2, h1⟩
  · exact Or.inl ⟨hn, h0.of_ringEquiv e⟩
  · exact Or.inr (Or.inl ⟨hn, h1.of_ringEquiv e, fun h => h0 (h.of_ringEquiv e.symm)⟩)
  · exact Or.inr (Or.inr ⟨hn, h2.of_ringEquiv e, fun h => h1 (h.of_ringEquiv e.symm)⟩)

end Transport

section Hahn

variable (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (k : Type u)
  [Field k]

theorem mem_closedBall_addVal (c x : HahnSeries Γ k) (γ : Γ) :
    x ∈ closedBall (HahnSeries.addVal Γ k) c γ ↔ ∀ g < γ, x.coeff g = c.coeff g := by
  show (γ : WithTop Γ) ≤ HahnSeries.addVal Γ k (x - c) ↔ _
  rw [HahnSeries.addVal_apply, HahnSeries.le_orderTop_iff_forall]
  constructor
  · intro h g hg
    have h1 := h g (WithTop.coe_lt_coe.mpr hg)
    rwa [HahnSeries.coeff_sub, sub_eq_zero] at h1
  · intro h j hj
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    exact h j (WithTop.coe_lt_coe.mp hj)

theorem isSphericallyComplete_addVal : IsSphericallyComplete (HahnSeries.addVal Γ k) := by
  classical
  intro T hT
  have hself : ∀ p : HahnSeries Γ k × Γ, p.1 ∈ closedBall (HahnSeries.addVal Γ k) p.1 p.2 :=
    fun p => (mem_closedBall_addVal Γ k _ _ _).mpr fun _ _ => rfl
  have hcons : ∀ p ∈ T, ∀ q ∈ T, ∀ g, g < p.2 → g < q.2 → p.1.coeff g = q.1.coeff g := by
    intro p hp q hq g hgp hgq
    by_cases hpq : p = q
    · rw [hpq]
    rcases hT hp hq hpq with h | h
    · exact (mem_closedBall_addVal Γ k _ _ _).mp (h (hself p)) g hgq
    · exact ((mem_closedBall_addVal Γ k _ _ _).mp (h (hself q)) g hgp).symm
  let f : Γ → k := fun g => if h : ∃ p ∈ T, g < p.2 then h.choose.1.coeff g else 0
  have hf : ∀ p ∈ T, ∀ g < p.2, f g = p.1.coeff g := by
    intro p hp g hg
    have h : ∃ p ∈ T, g < p.2 := ⟨p, hp, hg⟩
    simp only [f, dite_eq_left h]
    exact hcons _ h.choose_spec.1 p hp g h.choose_spec.2 hg
  have hsupp : (Function.support f).IsPWO := by
    rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
    intro s hs
    have h0 : f (s 0) ≠ 0 := hs 0
    have hex : ∃ p ∈ T, s 0 < p.2 := by
      by_contra hne
      exact h0 (by simp only [f, dite_eq_right hne])
    obtain ⟨p, hp, hp0⟩ := hex
    by_cases hle : ∃ n, 0 < n ∧ s 0 ≤ s n
    · obtain ⟨n, hn, hn'⟩ := hle
      exact ⟨0, n, hn, hn'⟩
    push Not at hle
    have hmem : ∀ n, s (n + 1) ∈ Function.support p.1.coeff := by
      intro n
      have h1 : s (n + 1) < p.2 := (hle (n + 1) (Nat.succ_pos n)).trans hp0
      show p.1.coeff (s (n + 1)) ≠ 0
      rw [← hf p hp _ h1]
      exact hs (n + 1)
    obtain ⟨m, n, hmn, h⟩ := p.1.isPWO_support.exists_lt hmem
    exact ⟨m + 1, n + 1, by omega, h⟩
  refine ⟨⟨f, hsupp⟩, fun p hp => (mem_closedBall_addVal Γ k _ _ _).mpr fun g hg => ?_⟩
  exact hf p hp g hg

theorem addVal_single (γ : Γ) : HahnSeries.addVal Γ k (HahnSeries.single γ 1) = γ := by
  rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]

theorem addVal_surjective (γ : Γ) : ∃ x, HahnSeries.addVal Γ k x = γ :=
  ⟨_, addVal_single Γ k γ⟩

end Hahn

section Ultrapower

variable (U : Ultrafilter ℕ)

theorem lt_mem_ultrafilter (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U) (i : ℕ) : {n | i < n} ∈ U := by
  have h : {n | n ≤ i} ∉ U := by
    intro h
    obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_le_nat i) h
    exact hU x (by rw [hx]; exact Ultrafilter.mem_pure.mpr rfl)
  have h2 := Ultrafilter.compl_mem_iff_notMem.mpr h
  convert h2 using 1
  ext n
  simp

theorem interpolationOver_germ (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U) :
    InterpolationOver (Germ (U : Filter ℕ) ℤ) ℕ := by
  classical
  intro α β hαβ
  have ha : ∀ i, ∃ a : ℕ → ℤ, (a : Germ (U : Filter ℕ) ℤ) = α i :=
    fun i => Germ.inductionOn (α i) fun a => ⟨a, rfl⟩
  have hb : ∀ j, ∃ b : ℕ → ℤ, (b : Germ (U : Filter ℕ) ℤ) = β j :=
    fun j => Germ.inductionOn (β j) fun b => ⟨b, rfl⟩
  choose a ha using ha
  choose b hb using hb
  have hle : ∀ i j, ∀ᶠ n in (U : Filter ℕ), a i n ≤ b j n := by
    intro i j
    have h := hαβ i j
    rw [← ha i, ← hb j] at h
    exact Germ.coe_le.mp h
  let P : ℕ → ℕ → Prop := fun n m => ∀ i < m, ∀ j < m, a i n ≤ b j n
  let M : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have hM : ∀ n, P n (M n) := fun n =>
    Nat.findGreatest_spec (P := P n) (Nat.zero_le n) fun i hi => absurd hi (Nat.not_lt_zero _)
  have hev : ∀ i, ∀ᶠ n in (U : Filter ℕ), i < M n := by
    intro i
    have h1 : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ Finset.range (i + 1) ×ˢ Finset.range (i + 1),
        a p.1 n ≤ b p.2 n := (eventually_all_finset _).mpr fun p _ => hle p.1 p.2
    filter_upwards [h1, lt_mem_ultrafilter U hU i] with n hn hn'
    have hP : P n (i + 1) := fun i' hi' j' hj' =>
      hn (i', j') (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi', Finset.mem_range.mpr hj'⟩)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_findGreatest hn' hP)
  let c : ℕ → ℤ := fun n => if h : 0 < M n then
    (Finset.range (M n)).inf' ⟨0, Finset.mem_range.mpr h⟩ fun j => b j n else 0
  refine ⟨(c : Germ (U : Filter ℕ) ℤ), fun i => ?_, fun j => ?_⟩
  · rw [← ha i]
    refine Germ.coe_le.mpr ?_
    filter_upwards [hev i] with n hn
    have h0 : 0 < M n := lt_of_le_of_lt (Nat.zero_le i) hn
    simp only [c, dite_eq_left h0]
    exact Finset.le_inf' _ _ fun j hj => hM n i hn j (Finset.mem_range.mp hj)
  · rw [← hb j]
    refine Germ.coe_le.mpr ?_
    filter_upwards [hev j] with n hn
    have h0 : 0 < M n := lt_of_le_of_lt (Nat.zero_le j) hn
    simp only [c, dite_eq_left h0]
    exact Finset.inf'_le _ (Finset.mem_range.mpr hn)

theorem nsmul_lt_germ (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U) (n : ℕ) :
    n • ((fun _ => (1 : ℤ) : ℕ → ℤ) : Germ (U : Filter ℕ) ℤ) <
      ((fun i => (i : ℤ) : ℕ → ℤ) : Germ (U : Filter ℕ) ℤ) := by
  rw [← Germ.coe_smul, Germ.coe_lt]
  filter_upwards [lt_mem_ultrafilter U hU n] with i hi
  simp only [Pi.smul_apply, nsmul_eq_mul, mul_one]
  exact_mod_cast hi

theorem germ_pos : (0 : Germ (U : Filter ℕ) ℤ) < ((fun _ => (1 : ℤ) : ℕ → ℤ)) := by
  rw [Germ.coe_pos]
  exact Eventually.of_forall fun _ => one_pos

end Ultrapower

theorem hahnCounterexample : Statements.HahnCounterexample := by
  intro k _ U hU v
  let Γ := Germ (U : Filter ℕ) ℤ
  let δ : Γ := ((fun _ => (1 : ℤ) : ℕ → ℤ) : Γ)
  let lam : Γ := ((fun i => (i : ℤ) : ℕ → ℤ) : Γ)
  let c : HahnSeries Γ k := HahnSeries.single δ 1
  let a : HahnSeries Γ k := HahnSeries.single lam 1
  have hvc : v c = δ := addVal_single Γ k δ
  have hva : v a = lam := addVal_single Γ k lam
  have ha0 : a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hc : 0 < v c := by
    rw [hvc]
    exact WithTop.coe_lt_coe.mpr (germ_pos U)
  have hcTop : v c ≠ ⊤ := by
    rw [hvc]
    exact WithTop.coe_ne_top
  have hac : ∀ n : ℕ, n • v c < v a := by
    intro n
    rw [hvc, hva, ← WithTop.coe_nsmul]
    exact WithTop.coe_lt_coe.mpr (nsmul_lt_germ U hU n)
  have hsph := isSphericallyComplete_addVal Γ k
  have hsurj := addVal_surjective Γ k
  have hinc := higherRankIncoherence (HahnSeries Γ k) Γ v a c ha0 hc hac
  refine ⟨isRightCoherent_integer v, hasWeakGlobalDimension_integer v hc hcTop, ?_, hinc.1,
    fun X _ _ => ?_⟩
  · have hI : AlphabetInterpolation Γ Unit :=
      (interpolationOver_germ U hU).alphabetInterpolation Unit
    exact (Series.hasWeakGlobalDimension_integer hsph hsurj hI).of_ringEquiv Series.toPowerSeries
  · have hI : AlphabetInterpolation Γ X := (interpolationOver_germ U hU).alphabetInterpolation X
    exact ⟨Series.hasWeakGlobalDimension_integer hsph hsurj hI,
      Series.isSylvesterDomain_integer hsph hsurj hI, Series.innerRanksPreserved hsph hsurj hI,
      (hinc.2 X).1, (hinc.2 X).2⟩

end B0176
