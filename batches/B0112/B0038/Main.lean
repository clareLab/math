module

public import B0038.Blocks.Torsion
public import B0038.Statements.Main

@[expose] public section

namespace B0038

open Module Filter

universe u

noncomputable section

namespace System

variable {σ : Setting.{u}}

theorem isRankStable_of_admissible (S : System σ) (hS : S.Admissible) : S.IsRankStable := by
  classical
  refine S.isRankStable_of_forall fun τ hτ => ?_
  obtain ⟨one, -⟩ : ∃ one : σ.PolySeq, ∀ i, one.1 i = 1 :=
    ⟨⟨fun _ => 1, ⟨0, Eventually.of_forall fun _ => ⟨BoxLE.one 0, one_ne_zero⟩⟩⟩, fun _ => rfl⟩
  have hne : (Set.range S.kerDensity).Nonempty := ⟨_, one, rfl⟩
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := exists_lt_of_lt_csSup hne
    (show sSup (Set.range S.kerDensity) - τ / 4 < sSup (Set.range S.kerDensity) by linarith)
  obtain ⟨N, hN⟩ := f.2
  have hfbox : ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE N (f.1 i) := hN.mono fun i hi => hi.1
  obtain ⟨V, θ, hθ, hVdef, hVdisj, hdec⟩ := S.fitting_decomp
    (fun i => ev2 (S.A i) (S.B i) (f.1 i)) (S.negl_comm_ev2 _ _ hfbox)
  have hAV : σ.Negl fun i => (defect (S.A i) (V i) : ℝ) :=
    (hVdef.left fun _ => Nat.cast_nonneg _).left fun _ => Nat.cast_nonneg _
  have hBV : σ.Negl fun i => (defect (S.B i) (V i) : ℝ) :=
    (hVdef.left fun _ => Nat.cast_nonneg _).right fun _ => Nat.cast_nonneg _
  obtain ⟨J, hJ1, hθJ⟩ : ∃ J, 1 ≤ J ∧ θ J < τ / 8 := by
    obtain ⟨J, hJ⟩ := ((hθ.eventually (gt_mem_nhds (show (0 : ℝ) < τ / 8 by positivity))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨J, hJ.2, hJ.1⟩
  obtain ⟨Z, C₀, hZ₁, hV₁, hZeq, hZdef, hC₀⟩ := hdec J hJ1
  have hAZ : σ.Negl fun i => (defect (S.A i) (Z i) : ℝ) := hZdef.left fun _ => Nat.cast_nonneg _
  have hBZ : σ.Negl fun i => (defect (S.B i) (Z i) : ℝ) := hZdef.right fun _ => Nat.cast_nonneg _
  have hsel := S.bivariate_selection f (τ / 4) hf V (fun i => Z i ⊔ C₀ i) hV₁ hAV hBV
    (by filter_upwards [hVdisj 1 le_rfl] with i hi; simpa using hi)
  obtain ⟨L, hL⟩ := exists_nat_gt (8 / τ)
  have hLpos : (0 : ℝ) < L := lt_trans (by positivity) hL
  have hL1 : 1 ≤ L := by exact_mod_cast hLpos
  have hRV := (S.restrict V (fun i => Z i ⊔ C₀ i) hV₁ hAV hBV).free_blocks (τ / 4)
    (fun g => (hsel g).le) L hL1 (τ / 8) (by positivity)
  obtain ⟨fJ, hfJ⟩ : ∃ fJ : σ.PolySeq, ∀ i, fJ.1 i = f.1 i ^ J :=
    ⟨⟨fun i => f.1 i ^ J, ⟨J * N, hN.mono fun i hi => ⟨hi.1.pow J, pow_ne_zero _ hi.2⟩⟩⟩,
      fun _ => rfl⟩
  have hRZ : (S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).IsRankStable := by
    refine (S.restrict Z _ hZ₁ hAZ hBZ).torsion_blocks
      (S.restrict_admissible hS Z _ hZ₁ hAZ hBZ) fJ ?_
    have h0 : σ.Negl fun i => (rk (compress (hZ₁ i)
        (ev2 (S.A i) (S.B i) (f.1 i) ^ J)) : ℝ) := by
      refine (Setting.negl_zero (σ := σ)).mono ?_
      filter_upwards [hZeq] with i hi
      have e : compress (hZ₁ i) (ev2 (S.A i) (S.B i) (f.1 i) ^ J) = 0 := by
        refine LinearMap.ext fun z => ?_
        rw [compress_apply, LinearMap.zero_apply]
        have hz : ((z : S.X i) : S.X i) ∈ LinearMap.ker (ev2 (S.A i) (S.B i) (f.1 i) ^ J) := by
          rw [← hi]
          exact z.2
        rw [LinearMap.mem_ker.1 hz, map_zero]
      rw [e, rk_zero]
      simp
    have h1 := S.negl_rk_ev2_compress_pow Z _ hZ₁ S.A S.B hAZ hBZ f.1 _ hfbox J h0
    have h2 := (S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).comm_negl
    refine (h1.add_fun (h2.const_mul ((J * ((J * N) * (J * N + 1) ^ 4) : ℕ) : ℝ)
      (Nat.cast_nonneg _))).mono ?_
    filter_upwards [hfbox] with i hi
    have h3 := rk_ev2_pow_sub_le (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i)) hi J
    have h4 := rk_sub_le_rk_sub_add (ev2 (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i))
      (f.1 i ^ J)) (ev2 (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i)) (f.1 i) ^ J) 0
    rw [sub_zero, sub_zero] at h4
    have e : J * ((J * N) * (J * N + 1) ^ 4 *
        rk (comm (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i)))) =
        J * ((J * N) * (J * N + 1) ^ 4) *
          rk (comm (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i))) := by ring
    rw [e] at h3
    show (rk (ev2 (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i)) (fJ.1 i)) : ℝ) ≤ _
    rw [hfJ]
    have h5 : rk (ev2 (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i)) (f.1 i ^ J)) ≤
        rk (ev2 (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i)) (f.1 i) ^ J) +
          J * ((J * N) * (J * N + 1) ^ 4) *
            rk (comm (compress (hZ₁ i) (S.A i)) (compress (hZ₁ i) (S.B i))) := by omega
    exact_mod_cast h5
  refine ⟨_, ?_, S.hasCommApprox_dsum V Z C₀ hV₁ hZ₁ hAV hBV hAZ hBZ _ (τ / 8) (θ J + τ / 8) hRV
    (hRZ (τ / 8) (by positivity)) (hC₀ (τ / 8) (by positivity)) (τ / 8) (by positivity)⟩
  have h1 : (1 : ℝ) / L ≤ τ / 8 := by
    rw [div_le_iff₀ hLpos]
    rw [div_lt_iff₀ hτ] at hL
    linarith
  linarith

end System

theorem rk_toLinAlgEquiv' {k : Type u} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    rk (Matrix.toLinAlgEquiv' M) = M.rank := by
  have : (Matrix.toLinAlgEquiv' M : Module.End k (Fin n → k)) = Matrix.toLin' M :=
    LinearMap.ext fun v => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply]
  unfold rk
  rw [this, Matrix.toLin'_apply']
  rfl

theorem commuting_pairs_rank_stable : Statements.CommutingPairsRankStable.{u} := by
  intro ε hε
  by_contra hcon
  have hcex : ∀ i : ℕ, ∃ (k : Type u) (_ : Field k) (n : ℕ) (A B : Matrix (Fin n) (Fin n) k),
      ((A * B - B * A).rank : ℝ) < 1 / ((i : ℝ) + 1) * n ∧
      ¬ ∃ A' B' : Matrix (Fin n) (Fin n) k, A' * B' = B' * A' ∧ ((A - A').rank : ℝ) < ε * n ∧
        ((B - B').rank : ℝ) < ε * n ∧ (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B') := by
    intro i
    by_contra h
    apply hcon
    refine ⟨1 / ((i : ℝ) + 1), by positivity, ?_⟩
    intro k _ n A B hAB
    by_contra h'
    exact h ⟨k, inferInstance, n, A, B, hAB, h'⟩
  choose k fld n A B hAB hbad using hcex
  have hrk : ∀ i, 1 ≤ (A i * B i - B i * A i).rank := by
    intro i
    by_contra h0
    have h0' : (A i * B i - B i * A i).rank = 0 := by omega
    have hzero : A i * B i - B i * A i = 0 := by
      have h1 := eq_zero_of_rk_eq_zero (Matrix.toLinAlgEquiv' (A i * B i - B i * A i))
        (by rw [rk_toLinAlgEquiv']; exact h0')
      exact (Matrix.toLinAlgEquiv' (R := k i) (n := Fin (n i))).injective
        (h1.trans (map_zero _).symm)
    have hn : (0 : ℝ) < n i := by
      have h1 := hAB i
      rw [h0', Nat.cast_zero] at h1
      have h2 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      by_contra hle
      have h3 : (n i : ℝ) ≤ 0 := not_lt.1 hle
      nlinarith
    apply hbad i
    refine ⟨A i, B i, sub_eq_zero.1 hzero, ?_, ?_, id, id⟩
    · rw [sub_self, Matrix.rank_zero, Nat.cast_zero]
      positivity
    · rw [sub_self, Matrix.rank_zero, Nat.cast_zero]
      positivity
  have hnlt : ∀ i, i + 1 < n i := by
    intro i
    have h1 := hAB i
    have h2 : (1 : ℝ) ≤ (A i * B i - B i * A i).rank := by exact_mod_cast hrk i
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have e : ((i : ℝ) + 1) * (1 / ((i : ℝ) + 1) * n i) = n i := by field_simp
    have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 h1) hpos
    rw [e, mul_one] at h3
    exact_mod_cast h3
  set ω : Ultrafilter ℕ := Ultrafilter.of (cofinite : Filter ℕ) with hωdef
  have hω : (ω : Filter ℕ) ≤ cofinite := Ultrafilter.of_le _
  have hn : Tendsto n (ω : Filter ℕ) atTop := by
    refine Tendsto.mono_left ?_ hω
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hnlt i).le) tendsto_id
  set σ : Setting.{u} := ⟨k, n, ω, hω, hn, ∀ᶠ i in (ω : Filter ℕ), IsUnit (A i),
    ∀ᶠ i in (ω : Filter ℕ), IsUnit (B i)⟩ with hσ
  have hsmall : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ i : ℕ in (ω : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε' := by
    intro ε' hε'
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε'
    filter_upwards [Setting.eventually_le_index (σ := σ) M] with i hi
    have : (M : ℝ) ≤ i := by exact_mod_cast hi
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hM.le
  let S : System σ :=
    { X := fun i => Fin (n i) → σ.k i
      A := fun i => Matrix.toLinAlgEquiv' (A i)
      B := fun i => Matrix.toLinAlgEquiv' (B i)
      dim_le := fun i => by rw [Module.finrank_fin_fun]
      comm_negl := by
        intro ε' hε'
        filter_upwards [hsmall ε' hε'] with i hi
        have e : comm (Matrix.toLinAlgEquiv' (A i)) (Matrix.toLinAlgEquiv' (B i)) =
            Matrix.toLinAlgEquiv' (A i * B i - B i * A i) := by
          rw [comm, map_sub, map_mul, map_mul]
        rw [e, rk_toLinAlgEquiv']
        have hn0 : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
        exact (hAB i).le.trans (mul_le_mul_of_nonneg_right hi hn0) }
  have hS : S.Admissible := by
    constructor
    · intro hα
      refine (Setting.negl_zero (σ := σ)).mono ?_
      filter_upwards [hα] with i hi
      have hu : IsUnit (Matrix.toLinAlgEquiv' (A i)) := hi.map _
      have hinj := ((Module.End.isUnit_iff _).1 hu).1
      have : LinearMap.ker (Matrix.toLinAlgEquiv' (A i) : Module.End (σ.k i) (Fin (n i) → σ.k i)) =
          ⊥ := LinearMap.ker_eq_bot.2 hinj
      show (finrank (σ.k i) (LinearMap.ker (Matrix.toLinAlgEquiv' (A i) :
        Module.End (σ.k i) (Fin (n i) → σ.k i))) : ℝ) ≤ 0
      rw [this, finrank_bot, Nat.cast_zero]
    · intro hβ
      refine (Setting.negl_zero (σ := σ)).mono ?_
      filter_upwards [hβ] with i hi
      have hu : IsUnit (Matrix.toLinAlgEquiv' (B i)) := hi.map _
      have hinj := ((Module.End.isUnit_iff _).1 hu).1
      have : LinearMap.ker (Matrix.toLinAlgEquiv' (B i) : Module.End (σ.k i) (Fin (n i) → σ.k i)) =
          ⊥ := LinearMap.ker_eq_bot.2 hinj
      show (finrank (σ.k i) (LinearMap.ker (Matrix.toLinAlgEquiv' (B i) :
        Module.End (σ.k i) (Fin (n i) → σ.k i))) : ℝ) ≤ 0
      rw [this, finrank_bot, Nat.cast_zero]
  have hrep := S.isRankStable_of_admissible hS (ε / 2) (by positivity)
  have hα' : ∀ᶠ i in (ω : Filter ℕ), IsUnit (A i) → σ.α := by
    by_cases ha : σ.α
    · exact Eventually.of_forall fun _ _ => ha
    · filter_upwards [Ultrafilter.eventually_not.2 ha] with i hi h
      exact absurd h hi
  have hβ' : ∀ᶠ i in (ω : Filter ℕ), IsUnit (B i) → σ.β := by
    by_cases hb : σ.β
    · exact Eventually.of_forall fun _ _ => hb
    · filter_upwards [Ultrafilter.eventually_not.2 hb] with i hi h
      exact absurd h hi
  obtain ⟨i, hi⟩ := (hrep.and (hα'.and hβ')).exists
  obtain ⟨⟨A', B', hc, hA', hB', uA, uB⟩, hai, hbi⟩ := hi
  apply hbad i
  have hpos : (0 : ℝ) < n i := by exact_mod_cast (show 0 < n i by have := hnlt i; omega)
  have hεn : 0 < ε * n i := mul_pos hε hpos
  refine ⟨LinearMap.toMatrixAlgEquiv' A', LinearMap.toMatrixAlgEquiv' B', ?_, ?_, ?_,
    fun h => (uA (hai h)).map _, fun h => (uB (hbi h)).map _⟩
  · rw [← map_mul, ← map_mul, hc]
  · have e : Matrix.toLinAlgEquiv' (A i - LinearMap.toMatrixAlgEquiv' A') =
        Matrix.toLinAlgEquiv' (A i) - A' := by
      rw [map_sub, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    rw [← rk_toLinAlgEquiv', e]
    have : (rk (Matrix.toLinAlgEquiv' (A i) - A') : ℝ) ≤ ε / 2 * n i := hA'
    linarith
  · have e : Matrix.toLinAlgEquiv' (B i - LinearMap.toMatrixAlgEquiv' B') =
        Matrix.toLinAlgEquiv' (B i) - B' := by
      rw [map_sub, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    rw [← rk_toLinAlgEquiv', e]
    have : (rk (Matrix.toLinAlgEquiv' (B i) - B') : ℝ) ≤ ε / 2 * n i := hB'
    linarith

end

end B0038
