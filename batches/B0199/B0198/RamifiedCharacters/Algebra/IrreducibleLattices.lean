module

public import B0198.RamifiedCharacters.Algebra.LatticeScaling
public import B0198.RamifiedCharacters.Algebra.PadicLatticeBasis
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.SpecificLimits.Normed

public section

namespace B0198.RamifiedCharacters

open Pointwise

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isCompact_of_fg {T : Submodule ℤ_[p] (Fin n → ℚ_[p])} (hT : T.FG) :
    IsCompact (T : Set (Fin n → ℚ_[p])) := by
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hT
  have e : (T : Set (Fin n → ℚ_[p])) = Set.range fun c : Fin k → ℤ_[p] => ∑ i, c i • s i := by
    ext x
    rw [← hs, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun ℤ_[p], Set.mem_range]
  rw [e]
  refine isCompact_range (continuous_finsetSum _ fun i _ => ?_)
  have h : (fun c : Fin k → ℤ_[p] => c i • s i) = fun c => ((c i : ℚ_[p])) • s i := by
    funext c
    exact padicInt_smul_eq _ _
  rw [h]
  have hc : Continuous (fun z : ℤ_[p] => (z : ℚ_[p])) :=
    (Isometry.of_dist_eq (f := fun z : ℤ_[p] => (z : ℚ_[p])) fun _ _ => rfl).continuous
  exact (hc.comp (continuous_apply i)).smul continuous_const

theorem exists_pow_smul_mem_ball (x : Fin n → ℚ_[p]) :
    ∃ a : ℕ, ∀ i, ‖(p : ℚ_[p]) ^ a * x i‖ ≤ 1 := by
  choose f hf using fun i => exists_pow_mul_norm_le_one (x i)
  refine ⟨Finset.univ.sup f, fun i => ?_⟩
  have hle : f i ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ i)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, norm_mul]
  calc ‖(p : ℚ_[p]) ^ (Finset.univ.sup f - f i)‖ * ‖(p : ℚ_[p]) ^ f i * x i‖ ≤ 1 * 1 := by
        gcongr
        · rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
        · exact hf i
    _ = 1 := one_mul 1

theorem exists_bound_of_fg {T : Submodule ℤ_[p] (Fin n → ℚ_[p])} (hT : T.FG) :
    ∃ e : ℕ, ∀ z ∈ T, ∀ i, ‖z i‖ ≤ (p : ℝ) ^ e := by
  obtain ⟨⟨B, hB, -, -⟩, -⟩ := padic_lattice_basis p n
  have span : ∀ y ∈ T, y ∈ Submodule.span ℚ_[p] (B : Set (Fin n → ℚ_[p])) := by
    intro y _
    obtain ⟨a, ha⟩ := exists_pow_smul_mem_ball y
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have mem : (p : ℚ_[p]) ^ a • y ∈ (B : Set (Fin n → ℚ_[p])) := by
      rw [hB]
      exact ha
    have e : y = ((p : ℚ_[p]) ^ a)⁻¹ • ((p : ℚ_[p]) ^ a • y) := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span mem)
  obtain ⟨e, he⟩ := exists_pow_smul_le hT span
  refine ⟨e, fun z hz i => ?_⟩
  have h := he z hz
  rw [← SetLike.mem_coe, hB, padicInt_smul_eq, Set.mem_ofPred_eq] at h
  have hi := h i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, PadicInt.coe_pow, norm_pow,
    PadicInt.coe_natCast, Padic.norm_p, inv_pow, inv_mul_le_iff₀
      (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e),
    mul_one] at hi
  exact hi

theorem exists_not_dvd {T : Submodule ℤ_[p] (Fin n → ℚ_[p])} (hT : T.FG)
    {v : Fin n → ℚ_[p]} (hv : v ≠ 0) : ∃ j : ℕ, ∀ z ∈ T, v ≠ (p : ℤ_[p]) ^ j • z := by
  obtain ⟨e, he⟩ := exists_bound_of_fg hT
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have pos : 0 < ‖v i‖ := norm_pos_iff.mpr hi
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ e / ‖v i‖) hp
  refine ⟨j, fun z hz hvz => ?_⟩
  have hvi : v i = (p : ℚ_[p]) ^ j * z i := by
    rw [hvz, padicInt_smul_eq, Pi.smul_apply, smul_eq_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast]
  have hn : ‖v i‖ = ((p : ℝ) ^ j)⁻¹ * ‖z i‖ := by
    rw [hvi, norm_mul, norm_pow, Padic.norm_p, inv_pow]
  have hz' := he z hz i
  rw [div_lt_iff₀ pos] at hj
  have hpj : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by linarith) j
  have : (p : ℝ) ^ j * ‖v i‖ ≤ (p : ℝ) ^ e := by
    rw [hn, ← mul_assoc, mul_inv_cancel₀ hpj.ne', one_mul]
    exact hz'
  linarith

theorem exists_small_mem {W : Submodule ℚ_[p] (Fin n → ℚ_[p])}
    {T : Submodule ℤ_[p] (Fin n → ℚ_[p])}
    (hT : Submodule.span ℚ_[p] (T : Set (Fin n → ℚ_[p])) = W) (j : ℕ) :
    ∃ b : ℕ, ∀ y ∈ T, (∀ i, ‖y i‖ ≤ ((p : ℝ) ^ b)⁻¹) →
      ∃ z ∈ T, y = (p : ℤ_[p]) ^ j • z := by
  obtain ⟨⟨B, hB, -, fg⟩, -⟩ := padic_lattice_basis p n
  let N := B ⊓ W.restrictScalars ℤ_[p]
  have hN : N.FG := fg.of_le inf_le_left
  obtain ⟨c, hc⟩ := exists_pow_smul_le hN (fun y hy => by
    rw [hT]
    exact (Submodule.mem_inf.mp hy).2)
  refine ⟨j + c, fun y hy small => ?_⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpj : (0 : ℝ) < (p : ℝ) ^ (j + c) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact pow_pos this _
  let z : Fin n → ℚ_[p] := ((p : ℚ_[p]) ^ (j + c))⁻¹ • y
  have hzB : z ∈ B := by
    rw [← SetLike.mem_coe, hB, Set.mem_ofPred_eq]
    intro i
    simp only [z, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p,
      inv_pow, inv_inv]
    calc (p : ℝ) ^ (j + c) * ‖y i‖ ≤ (p : ℝ) ^ (j + c) * ((p : ℝ) ^ (j + c))⁻¹ := by
          gcongr
          exact small i
      _ = 1 := mul_inv_cancel₀ hpj.ne'
  have hzW : z ∈ W := by
    refine W.smul_mem _ ?_
    rw [← hT]
    exact Submodule.subset_span hy
  refine ⟨_, hc z (Submodule.mem_inf.mpr ⟨hzB, hzW⟩), ?_⟩
  rw [padicInt_smul_eq, padicInt_smul_eq, smul_smul]
  simp only [z, smul_smul]
  have h1 : (((p : ℤ_[p]) ^ j : ℤ_[p]) : ℚ_[p]) * (((p : ℤ_[p]) ^ c : ℤ_[p]) : ℚ_[p]) *
      ((p : ℚ_[p]) ^ (j + c))⁻¹ = 1 := by
    push_cast
    rw [← pow_add, mul_inv_cancel₀ (pow_ne_zero _ hp0)]
  rw [h1, one_smul]

theorem exists_uniform_orbit {G : Type} [Group G]
    (ρ : G →* (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p])) {W : Submodule ℚ_[p] (Fin n → ℚ_[p])}
    (simple : ∀ W' : Submodule ℚ_[p] (Fin n → ℚ_[p]), (∀ g, ∀ x ∈ W', ρ g x ∈ W') → W' ≤ W →
      W' = ⊥ ∨ W' = W)
    {T : Submodule ℤ_[p] (Fin n → ℚ_[p])} (hT : IsInvariantLattice ρ W T) :
    ∃ a : ℕ, ∀ x ∈ T, (¬ ∃ z ∈ T, x = (p : ℤ_[p]) • z) →
      ∀ t ∈ T, (p : ℤ_[p]) ^ a • t ∈ Submodule.span ℤ_[p] (Set.range fun g => ρ g x) := by
  classical
  obtain ⟨fg, span, stable⟩ := hT
  have orbit : ∀ x₀ ∈ T, (¬ ∃ z ∈ T, x₀ = (p : ℤ_[p]) • z) → ∃ a : ℕ, ∀ t ∈ T,
      (p : ℤ_[p]) ^ a • t ∈ Submodule.span ℤ_[p] (Set.range fun g => ρ g x₀) := by
    intro x₀ hx₀ prim
    have hOT : Submodule.span ℤ_[p] (Set.range fun g => ρ g x₀) ≤ T :=
      Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact stable g x₀ hx₀)
    have stO : ∀ g, ∀ y ∈ Submodule.span ℤ_[p] (Set.range fun g => ρ g x₀),
        ρ g y ∈ Submodule.span ℤ_[p] (Set.range fun g => ρ g x₀) := by
      intro g y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨h, rfl⟩ := hy
        exact Submodule.subset_span ⟨g * h, by simp only [map_mul, mul_apply_eq_comp]⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y y' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
      | smul r y _ h => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ r h
    let Wo := Submodule.span ℚ_[p]
      ((Submodule.span ℤ_[p] (Set.range fun g => ρ g x₀) : Submodule ℤ_[p] _) :
        Set (Fin n → ℚ_[p]))
    have stWo : ∀ g, ∀ y ∈ Wo, ρ g y ∈ Wo := by
      intro g y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (stO g y hy)
      | zero => rw [map_zero]; exact Wo.zero_mem
      | add y y' _ _ h h' => rw [map_add]; exact Wo.add_mem h h'
      | smul r y _ h => rw [map_smul]; exact Wo.smul_mem r h
    have leW : Wo ≤ W := by
      rw [← span]
      exact Submodule.span_mono hOT
    have mem : x₀ ∈ Wo :=
      Submodule.subset_span (Submodule.subset_span ⟨1, by simp only [map_one,
        one_apply_eq_self]⟩)
    have ne : x₀ ≠ 0 := by
      rintro rfl
      exact prim ⟨0, T.zero_mem, by rw [smul_zero]⟩
    have eq : Wo = W := by
      rcases simple Wo stWo leW with h | h
      · rw [h] at mem
        exact absurd ((Submodule.mem_bot _).mp mem) ne
      · exact h
    exact exists_pow_smul_le fg (fun t ht => by
      change t ∈ Wo
      rw [eq, ← span]
      exact Submodule.subset_span ht)
  choose! A hA using orbit
  choose Bd hBd using fun j : ℕ => exists_small_mem span j
  let O : (Fin n → ℚ_[p]) → Set (Fin n → ℚ_[p]) := fun x₀ =>
    {x | ∀ i, ‖x i - x₀ i‖ ≤ ((p : ℝ) ^ Bd (A x₀ + 1))⁻¹}
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have openO : ∀ x₀, IsOpen (O x₀) := by
    intro x₀
    have e : O x₀ = ⋂ i, (fun x : Fin n → ℚ_[p] => x i) ⁻¹'
        Metric.closedBall (x₀ i) ((p : ℝ) ^ Bd (A x₀ + 1))⁻¹ := by
      ext x
      simp [O, dist_eq_norm]
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      (IsUltrametricDist.isOpen_closedBall _ (inv_ne_zero (pow_ne_zero _ hp.ne'))).preimage
        (continuous_apply i)
  have cover : (T : Set (Fin n → ℚ_[p])) ⊆ ⋃ x₀ : T, O x₀ := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    show ∀ i, ‖x i - x i‖ ≤ ((p : ℝ) ^ Bd (A x + 1))⁻¹
    intro i
    rw [sub_self, norm_zero]
    exact inv_nonneg.mpr (pow_nonneg hp.le _)
  obtain ⟨s, hs⟩ := (isCompact_of_fg fg).elim_finite_subcover (fun x₀ : T => O x₀)
    (fun x₀ => openO x₀) cover
  refine ⟨s.sup fun x₀ => A x₀, fun x hx prim t ht => ?_⟩
  obtain ⟨x₀, hx₀s, hxO⟩ := Set.mem_iUnion₂.mp (hs hx)
  have hxO' : ∀ i, ‖(x - (x₀ : Fin n → ℚ_[p])) i‖ ≤ ((p : ℝ) ^ Bd (A x₀ + 1))⁻¹ := hxO
  obtain ⟨z, hz, hze⟩ := hBd (A x₀ + 1) (x - x₀) (T.sub_mem hx x₀.2) hxO'
  have prim₀ : ¬ ∃ z ∈ T, (x₀ : Fin n → ℚ_[p]) = (p : ℤ_[p]) • z := by
    rintro ⟨z₀, hz₀, e₀⟩
    apply prim
    refine ⟨z₀ + (p : ℤ_[p]) ^ A x₀ • z, T.add_mem hz₀ (T.smul_mem _ hz), ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', ← e₀, ← hze]
    abel
  have h := orbit_span_ge ρ fg stable hz (hA x₀ x₀.2 prim₀) hze t ht
  have hle : A x₀ ≤ s.sup fun x₀ => A x₀ := Finset.le_sup (f := fun x₀ : T => A x₀) hx₀s
  rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ h

theorem exists_primitive_scaling {G : Type} [Group G]
    {ρ : G →* (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p])} {W : Submodule ℚ_[p] (Fin n → ℚ_[p])}
    {T L : Submodule ℤ_[p] (Fin n → ℚ_[p])} (hT : IsInvariantLattice ρ W T)
    (hL : IsInvariantLattice ρ W L) (hW : W ≠ ⊥) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ (∀ y ∈ L, c • y ∈ T) ∧ ∃ y ∈ L, ¬ ∃ z ∈ T, c • y = (p : ℤ_[p]) • z := by
  classical
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, hm⟩ := exists_pow_smul_le hL.1 (fun y hy => by rw [hT.2.1]; exact hL.le y hy)
  obtain ⟨y₀, hy₀, ne⟩ : ∃ y₀ ∈ L, y₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hW
    rw [← hL.2.1, Submodule.span_eq_bot]
    exact h
  have hv : (p : ℤ_[p]) ^ m • y₀ ≠ 0 := by
    rw [padicInt_smul_eq]
    exact smul_ne_zero (by push_cast; exact pow_ne_zero _ hp0) ne
  obtain ⟨j₁, hj₁⟩ := exists_not_dvd hT.1 hv
  let P : ℕ → Prop := fun j => ∀ y ∈ L, ∃ z ∈ T, (p : ℤ_[p]) ^ m • y = (p : ℤ_[p]) ^ j • z
  have ex : ∃ j, ¬ P j := ⟨j₁, fun h => by
    obtain ⟨z, hz, e⟩ := h y₀ hy₀
    exact hj₁ z hz e⟩
  have P0 : P 0 := fun y hy => ⟨_, hm y hy, by rw [pow_zero, one_smul]⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := by
    rcases h : Nat.find ex with _ | k
    · exact absurd (h ▸ Nat.find_spec ex) (not_not.mpr P0)
    · exact ⟨k, rfl⟩
  have Pk : P k := by
    have := Nat.find_min ex (show k < Nat.find ex by omega)
    exact not_not.mp this
  have notP : ¬ P (k + 1) := hk ▸ Nat.find_spec ex
  let c : ℚ_[p] := (p : ℚ_[p]) ^ m * ((p : ℚ_[p]) ^ k)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) (inv_ne_zero (pow_ne_zero _ hp0))
  have rel : ∀ y z : Fin n → ℚ_[p], (p : ℤ_[p]) ^ m • y = (p : ℤ_[p]) ^ k • z → c • y = z := by
    intro y z e
    rw [padicInt_smul_eq, padicInt_smul_eq] at e
    push_cast at e
    simp only [c]
    rw [mul_comm, ← smul_smul, e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_smul]
  refine ⟨c, hc, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, e⟩ := Pk y hy
    rw [rel y z e]
    exact hz
  · simp only [P, not_forall] at notP
    obtain ⟨y, hy, hny⟩ := notP
    refine ⟨y, hy, ?_⟩
    rintro ⟨z, hz, e⟩
    apply hny
    refine ⟨z, hz, ?_⟩
    obtain ⟨z', hz', e'⟩ := Pk y hy
    rw [e', ← rel y z' e', e, smul_smul, ← pow_succ]

theorem irreducible_lattices {G : Type} [Group G]
    (ρ : G →* (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p])) {W : Submodule ℚ_[p] (Fin n → ℚ_[p])}
    (simple : ∀ W' : Submodule ℚ_[p] (Fin n → ℚ_[p]), (∀ g, ∀ x ∈ W', ρ g x ∈ W') → W' ≤ W →
      W' = ⊥ ∨ W' = W)
    {T : Submodule ℤ_[p] (Fin n → ℚ_[p])} (hT : IsInvariantLattice ρ W T) :
    ∃ a : ℕ, ∀ L, IsInvariantLattice ρ W L → ∃ c : ℚ_[p], c ≠ 0 ∧ (∀ y ∈ L, c • y ∈ T) ∧
      ∀ t ∈ T, ∃ y ∈ L, (p : ℤ_[p]) ^ a • t = c • y := by
  by_cases hW : W = ⊥
  · refine ⟨0, fun L hL => ⟨1, one_ne_zero, fun y hy => ?_, fun t ht => ?_⟩⟩
    · have : y = 0 := (Submodule.mem_bot _).mp (hW ▸ hL.le y hy)
      rw [this, smul_zero]
      exact T.zero_mem
    · have : t = 0 := (Submodule.mem_bot _).mp (hW ▸ hT.le t ht)
      exact ⟨0, L.zero_mem, by rw [this, smul_zero, smul_zero]⟩
  obtain ⟨a, ha⟩ := exists_uniform_orbit ρ simple hT
  refine ⟨a, fun L hL => ?_⟩
  obtain ⟨c, hc, sub, y, hy, prim⟩ := exists_primitive_scaling hT hL hW
  refine ⟨c, hc, sub, fun t ht => ?_⟩
  have h := ha (c • y) (sub y hy) prim t ht
  let Lc : Submodule ℤ_[p] (Fin n → ℚ_[p]) :=
    L.map ((c • LinearMap.id : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p])).restrictScalars ℤ_[p])
  have le : Submodule.span ℤ_[p] (Set.range fun g => ρ g (c • y)) ≤ Lc := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨ρ g y, hL.2.2 g y hy, by simp⟩
  obtain ⟨y', hy', e⟩ := le h
  refine ⟨y', hy', ?_⟩
  rw [← e]
  simp

end B0198.RamifiedCharacters
