module

public import B0038.Seq.System
public import B0038.Linear.Fitting
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace B0038

open Module Polynomial Filter

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem defect_le_of_le_sup [FiniteDimensional k V] (F : Module.End k V) {Vs I W : Submodule k V}
    (hVI : Vs ≤ I) (hI : I ≤ Vs ⊔ W) : defect F Vs ≤ defect F I + finrank k W := by
  have h1 : defect F Vs ≤ finrank k ↥((LinearMap.ker (I.mkQ ∘ₗ F ∘ₗ Vs.subtype)).map
      (Vs.mkQ ∘ₗ F ∘ₗ Vs.subtype)) +
      (finrank k Vs - finrank k (LinearMap.ker (I.mkQ ∘ₗ F ∘ₗ Vs.subtype))) :=
    finrank_map_add_le _ _
  have h2 : finrank k ↥((LinearMap.ker (I.mkQ ∘ₗ F ∘ₗ Vs.subtype)).map
      (Vs.mkQ ∘ₗ F ∘ₗ Vs.subtype)) ≤ finrank k W := by
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le Vs.mkQ W)
    rintro _ ⟨v, hv, rfl⟩
    have hFv : F v ∈ I := by
      have := LinearMap.mem_ker.1 hv
      simpa using this
    obtain ⟨a, ha, w, hw, haw⟩ := Submodule.mem_sup.1 (hI hFv)
    have ha0 : Vs.mkQ a = 0 := by simpa using ha
    refine ⟨w, hw, ?_⟩
    show Vs.mkQ w = Vs.mkQ (F v)
    rw [← haw, map_add, ha0, zero_add]
  have h3 : rk (I.mkQ ∘ₗ F ∘ₗ Vs.subtype) ≤ defect F I := by
    have : I.mkQ ∘ₗ F ∘ₗ Vs.subtype = (I.mkQ ∘ₗ F ∘ₗ I.subtype) ∘ₗ Submodule.inclusion hVI :=
      LinearMap.ext fun v => rfl
    rw [this]
    exact rk_comp_le_left _ _
  have h4 := rk_add_finrank_ker (I.mkQ ∘ₗ F ∘ₗ Vs.subtype)
  omega

theorem defect_bot [FiniteDimensional k V] (F : Module.End k V) : defect F ⊥ = 0 :=
  Nat.le_zero.1 ((defect_le_finrank F ⊥).trans_eq (finrank_bot k V))

theorem defect_range_pow_self [FiniteDimensional k V] (P : Module.End k V) (j : ℕ) :
    defect P (LinearMap.range (P ^ j)) = 0 := by
  have h := defect_range_le P (P ^ j)
  have e : comm (P ^ j) P = 0 := by rw [comm, ← pow_succ, ← pow_succ', sub_self]
  rw [e, rk_zero] at h
  omega

def fittingCompl (P : Module.End k V) (j : ℕ) : Submodule k V :=
  (Submodule.exists_isCompl (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j))).choose ⊓
    LinearMap.range (P ^ j)

theorem fittingCompl_le (P : Module.End k V) (j : ℕ) : fittingCompl P j ≤ LinearMap.range (P ^ j) :=
  inf_le_right

theorem fittingCompl_inf (P : Module.End k V) (j : ℕ) :
    fittingCompl P j ⊓ (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) = ⊥ := by
  have hW :=
    (Submodule.exists_isCompl (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j))).choose_spec
  refine eq_bot_iff.2 ?_
  calc fittingCompl P j ⊓ (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) ≤
        (Submodule.exists_isCompl (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j))).choose ⊓
          (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) := inf_le_inf_right _ inf_le_left
    _ = ⊥ := by rw [inf_comm]; exact hW.inf_eq_bot

theorem fittingCompl_sup_eq (P : Module.End k V) (j : ℕ) :
    fittingCompl P j ⊔ (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) =
      LinearMap.range (P ^ j) := by
  have hW :=
    (Submodule.exists_isCompl (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j))).choose_spec
  rw [sup_comm]
  unfold fittingCompl
  rw [← sup_inf_assoc_of_le _ inf_le_right, hW.sup_eq_top, top_inf_eq]

theorem fittingCompl_sup (P : Module.End k V) (j : ℕ) :
    LinearMap.range (P ^ j) ≤
      fittingCompl P j ⊔ (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) :=
  (fittingCompl_sup_eq P j).ge

theorem disjoint_ker_fittingCompl [FiniteDimensional k V] (P : Module.End k V) {J j : ℕ}
    (hJ : J ≤ j) :
    Disjoint (LinearMap.ker (P ^ J)) (fittingCompl P j) := by
  rw [disjoint_iff]
  refine eq_bot_iff.2 ?_
  calc LinearMap.ker (P ^ J) ⊓ fittingCompl P j ≤
        fittingCompl P j ⊓ (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) :=
        le_inf inf_le_right
          (le_inf (inf_le_left.trans (ker_pow_mono P hJ))
            (inf_le_right.trans (fittingCompl_le P j)))
    _ = ⊥ := fittingCompl_inf P j

theorem finrank_fittingCompl [FiniteDimensional k V] (P : Module.End k V) (j : ℕ) :
    finrank k (fittingCompl P j) + finrank k ↥(LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) =
      rk (P ^ j) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (fittingCompl P j)
    (LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j))
  rw [fittingCompl_inf, finrank_bot, add_zero, fittingCompl_sup_eq] at h
  unfold rk
  omega

theorem finrank_eq_fittingCompl [FiniteDimensional k V] (P : Module.End k V) (j : ℕ) :
    finrank k V = finrank k (fittingCompl P j) +
      finrank k ↥(LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) +
      finrank k (LinearMap.ker (P ^ j)) := by
  have h1 := finrank_fittingCompl P j
  have h2 := rk_add_finrank_ker (P ^ j)
  omega

theorem defect_fittingCompl_le [FiniteDimensional k V] (F P : Module.End k V) (j : ℕ) :
    defect F (fittingCompl P j) ≤ j * rk (comm P F) +
      finrank k ↥(LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) :=
  (defect_le_of_le_sup F (fittingCompl_le P j) (fittingCompl_sup P j)).trans
    (Nat.add_le_add_right ((defect_range_le F (P ^ j)).trans (rk_comm_pow_left_le P F j)) _)

theorem defect_fittingCompl_self_le [FiniteDimensional k V] (P : Module.End k V) (j : ℕ) :
    defect P (fittingCompl P j) ≤ finrank k ↥(LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) := by
  have := defect_le_of_le_sup P (fittingCompl_le P j) (fittingCompl_sup P j)
  rw [defect_range_pow_self, zero_add] at this
  exact this

end Finite

namespace System

variable {σ : Setting.{u}} (S : System σ)

def kerPowDensity (P : ∀ i, Module.End (σ.k i) (S.X i)) (J : ℕ) : ℝ :=
  limUnder (σ.ω : Filter ℕ) fun i => (finrank (σ.k i) (LinearMap.ker (P i ^ J)) : ℝ) / σ.n i

theorem kerPowDensity_mono (P : ∀ i, Module.End (σ.k i) (S.X i)) :
    Monotone (S.kerPowDensity P) := by
  intro J J' h
  refine Setting.limUnder_ratio_le (x := fun i => finrank (σ.k i) (LinearMap.ker (P i ^ J)))
    (y := fun i => finrank (σ.k i) (LinearMap.ker (P i ^ J'))) (fun i => S.finrank_le_n i _)
    (fun i => S.finrank_le_n i _) Setting.negl_zero (Eventually.of_forall fun i => ?_)
  show (finrank (σ.k i) (LinearMap.ker (P i ^ J)) : ℝ) ≤
    finrank (σ.k i) (LinearMap.ker (P i ^ J')) + 0
  rw [add_zero]
  exact_mod_cast Submodule.finrank_mono (ker_pow_mono (P i) h)

theorem kerPowDensity_le_one (P : ∀ i, Module.End (σ.k i) (S.X i)) (J : ℕ) :
    S.kerPowDensity P J ≤ 1 :=
  (Setting.limUnder_ratio_mem_Icc (x := fun i => finrank (σ.k i) (LinearMap.ker (P i ^ J)))
    fun i => S.finrank_le_n i _).2

theorem fitting_split (P : ∀ i, Module.End (σ.k i) (S.X i))
    (hP : σ.Negl fun i => (rk (comm (P i) (S.A i)) + rk (comm (P i) (S.B i)) : ℝ)) :
    ∃ V : ∀ i, Submodule (σ.k i) (S.X i),
      σ.Negl (fun i => (defect (S.A i) (V i) + defect (S.B i) (V i) + defect (P i) (V i) : ℝ)) ∧
      (∀ J, 1 ≤ J → ∀ᶠ i in (σ.ω : Filter ℕ), Disjoint (LinearMap.ker (P i ^ J)) (V i)) ∧
      ∃ θ : ℕ → ℝ, Tendsto θ atTop (nhds 0) ∧ ∀ J, 1 ≤ J → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in (σ.ω : Filter ℕ), (finrank (σ.k i) (S.X i) : ℝ) ≤
          finrank (σ.k i) (V i) + finrank (σ.k i) (LinearMap.ker (P i ^ J)) +
            (θ J + ε) * σ.n i := by
  have hxn : ∀ J i, finrank (σ.k i) (LinearMap.ker (P i ^ J)) ≤ σ.n i :=
    fun J i => S.finrank_le_n i _
  have hbdd : BddAbove (Set.range (S.kerPowDensity P)) :=
    ⟨1, by rintro _ ⟨J, rfl⟩; exact S.kerPowDensity_le_one P J⟩
  have hlim : Tendsto (S.kerPowDensity P) atTop (nhds (⨆ J, S.kerPowDensity P J)) :=
    tendsto_atTop_ciSup (S.kerPowDensity_mono P) hbdd
  have hle : ∀ J, S.kerPowDensity P J ≤ ⨆ J, S.kerPowDensity P J := fun J => le_ciSup hbdd J
  obtain ⟨κs, hκs⟩ : ∃ κs, (⨆ J, S.kerPowDensity P J) = κs := ⟨_, rfl⟩
  rw [hκs] at hlim hle
  have hδ : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hδmono : ∀ {M m : ℕ}, M ≤ m → 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
    intro M m h
    have : (M : ℝ) ≤ m := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hJ : ∀ m : ℕ, ∃ J, m + 1 ≤ J ∧ κs - 1 / ((m : ℝ) + 1) < S.kerPowDensity P J := by
    intro m
    have : κs - 1 / ((m : ℝ) + 1) < κs := by linarith [hδ m]
    rw [← hκs] at this
    obtain ⟨J, hJ⟩ := exists_lt_of_lt_ciSup this
    rw [hκs] at hJ
    exact ⟨max J (m + 1), le_max_right _ _, hJ.trans_le (S.kerPowDensity_mono P (le_max_left _ _))⟩
  choose Jm hJm1 hJm2 using hJ
  have hSm : ∀ m, {i | (finrank (σ.k i) (LinearMap.ker (P i ^ (2 * Jm m))) : ℝ) ≤
      (κs + 1 / ((m : ℝ) + 1)) * σ.n i ∧
      (κs - 1 / ((m : ℝ) + 1)) * σ.n i ≤ finrank (σ.k i) (LinearMap.ker (P i ^ Jm m)) ∧
      (Jm m : ℝ) * (rk (comm (P i) (S.A i)) + rk (comm (P i) (S.B i)) : ℝ) ≤
        1 / ((m : ℝ) + 1) * σ.n i} ∈ (σ.ω : Filter ℕ) := by
    intro m
    have h1 := Setting.eventually_lt_of_limUnder_ratio_lt
      (x := fun i => finrank (σ.k i) (LinearMap.ker (P i ^ (2 * Jm m)))) (hxn _)
      (show S.kerPowDensity P (2 * Jm m) < κs + 1 / ((m : ℝ) + 1) by
        linarith [hle (2 * Jm m), hδ m])
    have h2 := Setting.eventually_gt_of_lt_limUnder_ratio
      (x := fun i => finrank (σ.k i) (LinearMap.ker (P i ^ Jm m))) (hxn _) (hJm2 m)
    have h3 := (hP.const_mul (Jm m : ℝ) (Nat.cast_nonneg _)) (1 / ((m : ℝ) + 1)) (hδ m)
    filter_upwards [h1, h2, h3] with i hi1 hi2 hi3
    exact ⟨hi1, hi2, hi3⟩
  obtain ⟨mf, hmf⟩ := Setting.exists_diagonal _ hSm
  have key : ∀ M : ℕ, ∀ᶠ i in (σ.ω : Filter ℕ), M + 1 ≤ Jm (mf i) ∧
      (finrank (σ.k i) ↥(LinearMap.ker (P i ^ Jm (mf i)) ⊓ LinearMap.range (P i ^ Jm (mf i))) :
        ℝ) ≤ 2 * (1 / ((M : ℝ) + 1)) * σ.n i ∧
      (finrank (σ.k i) (LinearMap.ker (P i ^ Jm (mf i))) : ℝ) ≤
        (κs + 1 / ((M : ℝ) + 1)) * σ.n i ∧
      (Jm (mf i) : ℝ) * (rk (comm (P i) (S.A i)) + rk (comm (P i) (S.B i)) : ℝ) ≤
        1 / ((M : ℝ) + 1) * σ.n i := by
    intro M
    filter_upwards [hmf M] with i hi
    obtain ⟨hM, h1, h2, h3⟩ := hi
    have hδi := hδmono hM
    have hn : (0 : ℝ) ≤ σ.n i := Nat.cast_nonneg _
    have hδn := mul_le_mul_of_nonneg_right hδi hn
    have e := finrank_ker_pow_inf_range_pow (P i) (Jm (mf i))
    have e' : (finrank (σ.k i) ↥(LinearMap.ker (P i ^ Jm (mf i)) ⊓
        LinearMap.range (P i ^ Jm (mf i))) : ℝ) +
        finrank (σ.k i) (LinearMap.ker (P i ^ Jm (mf i))) =
        finrank (σ.k i) (LinearMap.ker (P i ^ (2 * Jm (mf i)))) := by exact_mod_cast e
    have hpos : (0 : ℝ) ≤ finrank (σ.k i) ↥(LinearMap.ker (P i ^ Jm (mf i)) ⊓
        LinearMap.range (P i ^ Jm (mf i))) := Nat.cast_nonneg _
    refine ⟨(Nat.add_le_add_right hM 1).trans (hJm1 (mf i)), ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  refine ⟨fun i => fittingCompl (P i) (Jm (mf i)), ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / 8 by positivity)
    filter_upwards [key M] with i hi
    obtain ⟨-, hKI, -, hc⟩ := hi
    have dA := defect_fittingCompl_le (S.A i) (P i) (Jm (mf i))
    have dB := defect_fittingCompl_le (S.B i) (P i) (Jm (mf i))
    have dP := defect_fittingCompl_self_le (P i) (Jm (mf i))
    have dA' : (defect (S.A i) (fittingCompl (P i) (Jm (mf i))) : ℝ) ≤
        (Jm (mf i) : ℝ) * rk (comm (P i) (S.A i)) +
        finrank (σ.k i) ↥(LinearMap.ker (P i ^ Jm (mf i)) ⊓ LinearMap.range (P i ^ Jm (mf i))) := by
      exact_mod_cast dA
    have dB' : (defect (S.B i) (fittingCompl (P i) (Jm (mf i))) : ℝ) ≤
        (Jm (mf i) : ℝ) * rk (comm (P i) (S.B i)) +
        finrank (σ.k i) ↥(LinearMap.ker (P i ^ Jm (mf i)) ⊓ LinearMap.range (P i ^ Jm (mf i))) := by
      exact_mod_cast dB
    have dP' : (defect (P i) (fittingCompl (P i) (Jm (mf i))) : ℝ) ≤
        finrank (σ.k i) ↥(LinearMap.ker (P i ^ Jm (mf i)) ⊓ LinearMap.range (P i ^ Jm (mf i))) := by
      exact_mod_cast dP
    have hn : (0 : ℝ) ≤ σ.n i := Nat.cast_nonneg _
    have hMn := mul_le_mul_of_nonneg_right hM.le hn
    have hεn : 0 ≤ ε * σ.n i := by positivity
    linarith
  · intro J hJ
    filter_upwards [key J] with i hi
    exact disjoint_ker_fittingCompl (P i) (by have := hi.1; omega)
  · refine ⟨fun J => κs - S.kerPowDensity P J, ?_, ?_⟩
    · have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => κs) atTop (nhds κs)).sub hlim
      rwa [sub_self] at this
    · intro J _ ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / 6 by positivity)
      have hlow := Setting.eventually_gt_of_lt_limUnder_ratio
        (x := fun i => finrank (σ.k i) (LinearMap.ker (P i ^ J))) (hxn J)
        (show S.kerPowDensity P J - ε / 2 < S.kerPowDensity P J by linarith)
      filter_upwards [key M, hlow] with i hi hl
      obtain ⟨-, hKI, hK, -⟩ := hi
      have e := finrank_eq_fittingCompl (P i) (Jm (mf i))
      have e' : (finrank (σ.k i) (S.X i) : ℝ) = finrank (σ.k i) (fittingCompl (P i) (Jm (mf i))) +
          finrank (σ.k i) ↥(LinearMap.ker (P i ^ Jm (mf i)) ⊓
            LinearMap.range (P i ^ Jm (mf i))) +
          finrank (σ.k i) (LinearMap.ker (P i ^ Jm (mf i))) := by exact_mod_cast e
      have hn : (0 : ℝ) ≤ σ.n i := Nat.cast_nonneg _
      have hMn := mul_le_mul_of_nonneg_right hM.le hn
      show (finrank (σ.k i) (S.X i) : ℝ) ≤ finrank (σ.k i) (fittingCompl (P i) (Jm (mf i))) +
          finrank (σ.k i) (LinearMap.ker (P i ^ J)) + (κs - S.kerPowDensity P J + ε) * σ.n i
      linarith

theorem fitting_decomp (P : ∀ i, Module.End (σ.k i) (S.X i))
    (hP : σ.Negl fun i => (rk (comm (P i) (S.A i)) + rk (comm (P i) (S.B i)) : ℝ)) :
    ∃ (V : ∀ i, Submodule (σ.k i) (S.X i)) (θ : ℕ → ℝ), Tendsto θ atTop (nhds 0) ∧
      σ.Negl (fun i => (defect (S.A i) (V i) + defect (S.B i) (V i) + defect (P i) (V i) : ℝ)) ∧
      (∀ J, 1 ≤ J → ∀ᶠ i in (σ.ω : Filter ℕ), Disjoint (LinearMap.ker (P i ^ J)) (V i)) ∧
      ∀ J, 1 ≤ J → ∃ Z C : ∀ i, Submodule (σ.k i) (S.X i),
        (∀ i, IsCompl (Z i) (V i ⊔ C i)) ∧ (∀ i, IsCompl (V i) (Z i ⊔ C i)) ∧
        (∀ᶠ i in (σ.ω : Filter ℕ), Z i = LinearMap.ker (P i ^ J)) ∧
        σ.Negl (fun i => (defect (S.A i) (Z i) + defect (S.B i) (Z i) : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ i in (σ.ω : Filter ℕ), (finrank (σ.k i) (C i) : ℝ) ≤ (θ J + ε) * σ.n i := by
  classical
  obtain ⟨V, hV, hdisj, θ, hθ, hdim⟩ := S.fitting_split P hP
  refine ⟨V, θ, hθ, hV, hdisj, fun J hJ => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ∀ i, Submodule (σ.k i) (S.X i), ∀ i,
      (Disjoint (LinearMap.ker (P i ^ J)) (V i) → Z i = LinearMap.ker (P i ^ J)) ∧
      (¬ Disjoint (LinearMap.ker (P i ^ J)) (V i) → Z i = ⊥) :=
    ⟨fun i => if Disjoint (LinearMap.ker (P i ^ J)) (V i) then LinearMap.ker (P i ^ J) else ⊥,
      fun i => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩
  have hZV : ∀ i, Disjoint (Z i) (V i) := by
    intro i
    by_cases h : Disjoint (LinearMap.ker (P i ^ J)) (V i)
    · rw [(hZ i).1 h]; exact h
    · rw [(hZ i).2 h]; exact disjoint_bot_left
  choose C hC using fun i => Submodule.exists_isCompl (Z i ⊔ V i)
  have h3 := fun i => isCompl_three (hZV i) (hC i)
  refine ⟨Z, C, fun i => (h3 i).1, fun i => (h3 i).2.1, ?_, ?_, ?_⟩
  · filter_upwards [hdisj J hJ] with i hi
    exact (hZ i).1 hi
  · refine (hP.const_mul (J : ℝ) (Nat.cast_nonneg _)).mono (Eventually.of_forall fun i => ?_)
    show (defect (S.A i) (Z i) + defect (S.B i) (Z i) : ℝ) ≤
      (J : ℝ) * (rk (comm (P i) (S.A i)) + rk (comm (P i) (S.B i)) : ℝ)
    by_cases h : Disjoint (LinearMap.ker (P i ^ J)) (V i)
    · rw [(hZ i).1 h]
      have a1 := (defect_ker_le (S.A i) (P i ^ J)).trans (rk_comm_pow_left_le (P i) (S.A i) J)
      have b1 := (defect_ker_le (S.B i) (P i ^ J)).trans (rk_comm_pow_left_le (P i) (S.B i) J)
      have a2 : (defect (S.A i) (LinearMap.ker (P i ^ J)) : ℝ) ≤
          (J : ℝ) * rk (comm (P i) (S.A i)) := by exact_mod_cast a1
      have b2 : (defect (S.B i) (LinearMap.ker (P i ^ J)) : ℝ) ≤
          (J : ℝ) * rk (comm (P i) (S.B i)) := by exact_mod_cast b1
      linarith
    · rw [(hZ i).2 h, defect_bot, defect_bot]
      simp only [Nat.cast_zero, add_zero]
      positivity
  · intro ε hε
    filter_upwards [hdisj J hJ, hdim J hJ ε hε] with i hi hd
    have e1 := Submodule.finrank_add_eq_of_isCompl (hC i)
    have e2 := Submodule.finrank_sup_add_finrank_inf_eq (Z i) (V i)
    rw [disjoint_iff.1 (hZV i), finrank_bot, add_zero] at e2
    have hZr : finrank (σ.k i) (Z i) = finrank (σ.k i) (LinearMap.ker (P i ^ J)) := by
      rw [(hZ i).1 hi]
    have e : finrank (σ.k i) (C i) + finrank (σ.k i) (V i) +
        finrank (σ.k i) (LinearMap.ker (P i ^ J)) = finrank (σ.k i) (S.X i) := by omega
    have e' : (finrank (σ.k i) (C i) : ℝ) + finrank (σ.k i) (V i) +
        finrank (σ.k i) (LinearMap.ker (P i ^ J)) = finrank (σ.k i) (S.X i) := by
      exact_mod_cast e
    linarith

end System

end

end B0038
