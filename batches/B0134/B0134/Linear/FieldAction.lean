module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import B0134.Linear.Rank
public import B0134.Statements.Main

@[expose] public section

namespace B0134

open Module B0038

universe u

noncomputable section

variable {K : Type u} [Field K]

def commutatorRankSum {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ}
    (X : Fin m → Module.End K V) : ℕ :=
  ∑ i, ∑ l ∈ Finset.Ioi i, rk (comm (X i) (X l))

theorem rk_comm_le_commutatorRankSum_of_lt {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ}
    (X : Fin m → Module.End K V) {i l : Fin m} (h : i < l) :
    rk (comm (X i) (X l)) ≤ commutatorRankSum X :=
  (Finset.single_le_sum (f := fun l => rk (comm (X i) (X l))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Ioi.2 h)).trans
    (Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.Ioi i, rk (comm (X i) (X l)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem rk_comm_le_commutatorRankSum {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m : ℕ} (X : Fin m → Module.End K V) {i l : Fin m} (h : i ≠ l) :
    rk (comm (X i) (X l)) ≤ commutatorRankSum X := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact rk_comm_le_commutatorRankSum_of_lt X h'
  · rw [rk_comm_symm]
    exact rk_comm_le_commutatorRankSum_of_lt X h'

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

section Extension

variable {L : Type*} [Field L] [Algebra K L]

theorem exists_extension_of_field_action (φ : L →ₐ[K] Module.End K W) (S : Submodule K W)
    (hS : ∀ l, ∀ w ∈ S, φ l w ∈ S) (g : S →ₗ[K] W)
    (hg : ∀ l (w : S), g ⟨φ l w, hS l w w.2⟩ = φ l (g w)) :
    ∃ B : Module.End K W, (∀ l, B * φ l = φ l * B) ∧ (∀ w : S, B w = g w) ∧
      (Function.Injective g → IsUnit B) := by
  let _ : Module L W := Module.compHom W φ.toRingHom
  have hsmul : ∀ (l : L) (w : W), l • w = φ l w := fun _ _ => rfl
  have : IsScalarTower K L W := ⟨fun c l w => by
    rw [hsmul, hsmul, map_smul]
    rfl⟩
  have : FiniteDimensional L W := Module.Finite.of_restrictScalars_finite K L W
  let SL : Submodule L W :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := fun l w hw => hS l w hw }
  let gL : SL →ₗ[L] W :=
    { toFun := fun w => g ⟨w.1, w.2⟩
      map_add' := fun v w => map_add g ⟨v.1, v.2⟩ ⟨w.1, w.2⟩
      map_smul' := fun l w => hg l ⟨w.1, w.2⟩ }
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl SL
  have key : ∃ BL : W →ₗ[L] W, (∀ w : SL, BL w = gL w) ∧
      (Function.Injective gL → Function.Injective BL) := by
    by_cases hinj : Function.Injective gL
    · obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (LinearMap.range gL)
      have h₁ := Submodule.finrank_add_eq_of_isCompl hC
      have h₂ := Submodule.finrank_add_eq_of_isCompl hC'
      have h₃ := LinearMap.finrank_range_of_inj hinj
      let e : C ≃ₗ[L] C' := LinearEquiv.ofFinrankEq C C' (by omega)
      refine ⟨LinearMap.ofIsCompl hC gL (C'.subtype ∘ₗ e.toLinearMap),
        fun w => LinearMap.ofIsCompl_apply_left hC w, fun _ => ?_⟩
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hv' : v ∈ SL ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv'
      rw [LinearMap.mem_ker, map_add, LinearMap.ofIsCompl_apply_left hC ⟨a, ha⟩,
        LinearMap.ofIsCompl_apply_right hC ⟨c, hc⟩] at hv
      have hga : gL ⟨a, ha⟩ ∈ LinearMap.range gL := ⟨_, rfl⟩
      have hec : ((e ⟨c, hc⟩ : C') : W) ∈ C' := (e ⟨c, hc⟩).2
      have hv₂ : gL ⟨a, ha⟩ + ((e ⟨c, hc⟩ : C') : W) = 0 := hv
      have h0 : gL ⟨a, ha⟩ = 0 := by
        have hmem : gL ⟨a, ha⟩ ∈ C' := by
          rw [eq_neg_of_add_eq_zero_left hv₂]
          exact C'.neg_mem hec
        exact (Submodule.disjoint_def.1 hC'.disjoint) _ hga hmem
      have ha0 : (⟨a, ha⟩ : SL) = 0 := hinj (h0.trans (map_zero gL).symm)
      rw [h0, zero_add] at hv₂
      have hc0 : (⟨c, hc⟩ : C) = 0 :=
        e.injective ((Subtype.ext hv₂ : e ⟨c, hc⟩ = 0).trans (map_zero e).symm)
      have ha' : a = 0 := congrArg Subtype.val ha0
      have hc' : c = 0 := congrArg Subtype.val hc0
      rw [ha', hc', add_zero]
    · exact ⟨LinearMap.ofIsCompl hC gL 0, fun w => LinearMap.ofIsCompl_apply_left hC w,
        fun h => absurd h hinj⟩
  obtain ⟨BL, hBL, hinjBL⟩ := key
  refine ⟨BL.restrictScalars K, fun l => ?_, fun w => hBL ⟨w.1, w.2⟩, fun hinj => ?_⟩
  · refine LinearMap.ext fun w => ?_
    show BL (l • w) = l • BL w
    exact map_smul BL l w
  · have hgL : Function.Injective gL := fun v w h =>
      Subtype.ext (congrArg Subtype.val (hinj h))
    have hBi := hinjBL hgL
    rw [Module.End.isUnit_iff]
    exact ⟨hBi, LinearMap.injective_iff_surjective.1 hBi⟩

end Extension

theorem exists_commuting_of_field_action {L : Type u} [Field L] [Algebra K L]
    (φ : L →ₐ[K] Module.End K W) {m : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hP : Statements.CommutingTuplesRankStable.{u} m ε δ)
    (X : Fin m → Module.End K W) (hX : ∀ i l, X i * φ l = φ l * X i) :
    ∃ X' : Fin m → Module.End K W, (∀ i l, X' i * X' l = X' l * X' i) ∧
      (∀ i l, X' i * φ l = φ l * X' i) ∧
      ∀ i, (rk (X i - X' i) : ℝ) ≤ ε * finrank K W + commutatorRankSum X / δ ∧
        (IsUnit (X i) → IsUnit (X' i)) := by
  classical
  have hS : (0 : ℝ) ≤ commutatorRankSum X / δ := div_nonneg (Nat.cast_nonneg _) hδ.le
  by_cases hgood : ∀ i l, (rk (comm (X i) (X l)) : ℝ) < δ * finrank K W
  · let _ : Module L W := Module.compHom W φ.toRingHom
    have hsmul : ∀ (l : L) (w : W), l • w = φ l w := fun _ _ => rfl
    have : IsScalarTower K L W := ⟨fun c l w => by
      rw [hsmul, hsmul, map_smul]
      rfl⟩
    have : FiniteDimensional L W := Module.Finite.of_restrictScalars_finite K L W
    let Y : Fin m → W →ₗ[L] W := fun i =>
      { toFun := X i
        map_add' := map_add (X i)
        map_smul' := fun l w => by
          rw [hsmul, hsmul, RingHom.id_apply, ← mul_apply_eq_comp, hX i l,
            mul_apply_eq_comp] }
    have hrk : ∀ f : W →ₗ[L] W,
        rk (f.restrictScalars K) = finrank K L * finrank L ↥(LinearMap.range f) := by
      intro f
      unfold rk
      rw [LinearMap.range_restrictScalars, Module.finrank_mul_finrank]
      exact LinearEquiv.finrank_eq
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hd : finrank K W = finrank K L * finrank L W := (Module.finrank_mul_finrank K L W).symm
    let b := Module.finBasis L W
    let M : Fin m → Matrix (Fin (finrank L W)) (Fin (finrank L W)) L :=
      fun i => LinearMap.toMatrix b b (Y i)
    have hrkM : ∀ f : W →ₗ[L] W,
        (LinearMap.toMatrix b b f).rank = finrank L ↥(LinearMap.range f) := fun f => by
      rw [Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix]
    have hcomm : ∀ i l, ((M i * M l - M l * M i).rank : ℝ) < δ * finrank L W := by
      intro i l
      have h₁ := hgood i l
      have e : M i * M l - M l * M i = LinearMap.toMatrix b b (Y i * Y l - Y l * Y i) := by
        simp only [M, map_sub, LinearMap.toMatrix_mul]
      have e₂ : comm (X i) (X l) = (Y i * Y l - Y l * Y i).restrictScalars K :=
        LinearMap.ext fun w => rfl
      rw [e, hrkM]
      rw [e₂, hrk, hd] at h₁
      push_cast at h₁
      have hk : (0 : ℝ) < finrank K L := by
        rcases Nat.eq_zero_or_pos (finrank K L) with h0 | h0
        · rw [h0] at h₁
          simp at h₁
        · exact_mod_cast h0
      have h₂ : (finrank K L : ℝ) * finrank L ↥(LinearMap.range (Y i * Y l - Y l * Y i)) <
          finrank K L * (δ * finrank L W) := by linarith
      exact lt_of_mul_lt_mul_left h₂ hk.le
    obtain ⟨M', hM'c, hM'⟩ := hP L (finrank L W) M hcomm
    refine ⟨fun i => (Matrix.toLin b b (M' i)).restrictScalars K, fun i l => ?_, fun i l => ?_,
      fun i => ⟨?_, fun hu => ?_⟩⟩
    · have h₁ : Matrix.toLin b b (M' i * M' l) = Matrix.toLin b b (M' l * M' i) := by
        rw [hM'c i l]
      rw [Matrix.toLin_mul b b b, Matrix.toLin_mul b b b] at h₁
      exact LinearMap.ext fun w => congrArg (fun F : W →ₗ[L] W => F w) h₁
    · refine LinearMap.ext fun w => ?_
      show Matrix.toLin b b (M' i) (l • w) = l • Matrix.toLin b b (M' i) w
      exact map_smul _ l w
    · have e : X i - (Matrix.toLin b b (M' i)).restrictScalars K =
          (Y i - Matrix.toLin b b (M' i)).restrictScalars K := LinearMap.ext fun w => rfl
      have e₂ : LinearMap.toMatrix b b (Y i - Matrix.toLin b b (M' i)) = M i - M' i := by
        rw [map_sub, LinearMap.toMatrix_toLin]
      have h₁ := (hM' i).1
      rw [e, hrk, ← hrkM, e₂]
      rw [hd]
      push_cast
      have hk : (0 : ℝ) ≤ finrank K L := Nat.cast_nonneg _
      have h₂ : (finrank K L : ℝ) * (M i - M' i).rank ≤ finrank K L * (ε * finrank L W) :=
        mul_le_mul_of_nonneg_left h₁.le hk
      linarith
    · have hY : IsUnit (Y i) := by
        rw [Module.End.isUnit_iff] at hu ⊢
        exact hu
      have hMu : IsUnit (M i) := (LinearMap.isUnit_toMatrix_iff b).2 hY
      have h₁ := (Matrix.isUnit_toLin_iff b).2 ((hM' i).2 hMu)
      rw [Module.End.isUnit_iff] at h₁ ⊢
      exact h₁
  · push Not at hgood
    obtain ⟨i₀, l₀, h₀⟩ := hgood
    have hδd : δ * finrank K W ≤ commutatorRankSum X := by
      by_cases hil : i₀ = l₀
      · subst hil
        have : comm (X i₀) (X i₀) = 0 := sub_self _
        rw [this, rk_zero, Nat.cast_zero] at h₀
        exact h₀.trans (Nat.cast_nonneg _)
      · exact h₀.trans (by exact_mod_cast rk_comm_le_commutatorRankSum X hil)
    have hd : (finrank K W : ℝ) ≤ commutatorRankSum X / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    refine ⟨fun _ => 1, fun _ _ => rfl, fun _ l => by rw [one_mul, mul_one], fun i => ⟨?_, ?_⟩⟩
    · have h₁ : (rk (X i - 1) : ℝ) ≤ finrank K W := by exact_mod_cast rk_le_finrank_dom _
      have h₂ : (0 : ℝ) ≤ ε * finrank K W := mul_nonneg hε (Nat.cast_nonneg _)
      linarith
    · exact fun _ => isUnit_one

end

end B0134
