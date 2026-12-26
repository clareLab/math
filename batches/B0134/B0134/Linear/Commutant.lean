module

public import Mathlib.Algebra.BigOperators.Field
public import B0134.Algebra.ReducedBlocks
public import B0134.Linear.FieldAction

@[expose] public section

namespace B0134

open Module B0038

universe u

noncomputable section

variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

section Averaging

variable {A : Type*} [CommRing A] [Algebra K A] (ψ : A →ₐ[K] Module.End K V)

theorem exists_invariant_subspace_commute (B : Finset (Module.End K V))
    (hB : ∀ a, ψ a ∈ Submodule.span K (B : Set (Module.End K V))) (X : Module.End K V) (η : ℕ)
    (hη : ∀ Y ∈ B, rk (comm X Y) ≤ η) :
    ∃ W : Submodule K V, (∀ a, ∀ w ∈ W, ψ a w ∈ W) ∧ (∀ a, ∀ w ∈ W, X (ψ a w) = ψ a (X w)) ∧
      finrank K V - finrank K W ≤ B.card ^ 2 * η := by
  classical
  let W₀ : Submodule K V := ⨅ a, LinearMap.ker (X * ψ a - ψ a * X)
  have hW₀ : ∀ v, v ∈ W₀ ↔ ∀ a, X (ψ a v) = ψ a (X v) := by
    intro v
    simp only [W₀, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      mul_apply_eq_comp, sub_eq_zero]
  let W₁ : Submodule K V := ⨅ a, W₀.comap (ψ a)
  have hW₁ : ∀ v, v ∈ W₁ ↔ ∀ a, ψ a v ∈ W₀ := by
    intro v
    simp only [W₁, Submodule.mem_iInf, Submodule.mem_comap]
  have h₀ : (⨅ Y : B, LinearMap.ker (comm X (Y : Module.End K V))) ≤ W₀ := by
    intro v hv
    rw [Submodule.mem_iInf] at hv
    refine (hW₀ v).2 fun a => ?_
    let T : Submodule K (Module.End K V) :=
      { carrier := {Z | X (Z v) = Z (X v)}
        add_mem' := fun {Z₁ Z₂} h₁ h₂ => by
          simp only [Set.mem_ofPred_eq, LinearMap.add_apply, map_add] at h₁ h₂ ⊢
          rw [h₁, h₂]
        zero_mem' := by simp
        smul_mem' := fun c Z h => by
          simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, map_smul] at h ⊢
          rw [h] }
    have hT : Submodule.span K (B : Set (Module.End K V)) ≤ T := by
      refine Submodule.span_le.2 fun Y hY => ?_
      have h := hv ⟨Y, hY⟩
      simp only [LinearMap.mem_ker, B0038.comm, LinearMap.sub_apply, mul_apply_eq_comp,
        sub_eq_zero] at h
      exact h
    exact hT (hB a)
  have h₁ : (⨅ Y : B, LinearMap.ker (W₀.mkQ ∘ₗ (Y : Module.End K V))) ≤ W₁ := by
    intro v hv
    rw [Submodule.mem_iInf] at hv
    refine (hW₁ v).2 fun a => ?_
    let T : Submodule K (Module.End K V) :=
      { carrier := {Z | Z v ∈ W₀}
        add_mem' := fun {Z₁ Z₂} h₁ h₂ => by
          simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at h₁ h₂ ⊢
          exact W₀.add_mem h₁ h₂
        zero_mem' := by simp
        smul_mem' := fun c Z h => by
          simp only [Set.mem_ofPred_eq, LinearMap.smul_apply] at h ⊢
          exact W₀.smul_mem c h }
    have hT : Submodule.span K (B : Set (Module.End K V)) ≤ T := by
      refine Submodule.span_le.2 fun Y hY => ?_
      have h := hv ⟨Y, hY⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at h
      exact h
    exact hT (hB a)
  have hc₀ : finrank K V - finrank K W₀ ≤ B.card * η := by
    have h₂ := finrank_sub_finrank_iInf_ker_le (W := fun _ : B => V)
      fun Y : B => comm X (Y : Module.End K V)
    have h₃ := Submodule.finrank_mono h₀
    have h₄ : ∑ Y : B, rk (comm X (Y : Module.End K V)) ≤ ∑ _Y : B, η :=
      Finset.sum_le_sum fun Y _ => hη Y Y.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h₄
    omega
  have hc₁ : finrank K V - finrank K W₁ ≤ B.card * (finrank K V - finrank K W₀) := by
    have h₂ := finrank_sub_finrank_iInf_ker_le (W := fun _ : B => V ⧸ W₀)
      fun Y : B => W₀.mkQ ∘ₗ (Y : Module.End K V)
    have h₃ := Submodule.finrank_mono h₁
    have h₄ : ∑ Y : B, rk (W₀.mkQ ∘ₗ (Y : Module.End K V)) ≤
        ∑ _Y : B, (finrank K V - finrank K W₀) :=
      Finset.sum_le_sum fun Y _ => rk_mkQ_comp_le W₀ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h₄
    omega
  refine ⟨W₁, fun a w hw => (hW₁ _).2 fun a' => ?_, fun a w hw => ?_, ?_⟩
  · rw [← mul_apply_eq_comp, ← map_mul]
    exact (hW₁ w).1 hw _
  · have h := (hW₁ w).1 hw 1
    rw [map_one, one_apply_eq_self] at h
    exact (hW₀ w).1 h a
  · calc finrank K V - finrank K W₁ ≤ B.card * (finrank K V - finrank K W₀) := hc₁
      _ ≤ B.card * (B.card * η) := Nat.mul_le_mul_left _ hc₀
      _ = B.card ^ 2 * η := by ring

end Averaging

variable {A : Type u} [CommRing A] [Algebra K A] [IsArtinianRing A] [IsReduced A]
  [Fintype (MaximalSpectrum A)] [DecidableEq (MaximalSpectrum A)] (ψ : A →ₐ[K] Module.End K V)

theorem exists_commute_extension (W : Submodule K V) (hW : ∀ a, ∀ w ∈ W, ψ a w ∈ W)
    (X : Module.End K V) (hX : ∀ a, ∀ w ∈ W, X (ψ a w) = ψ a (X w)) :
    ∃ X' : Module.End K V, (∀ a, X' * ψ a = ψ a * X') ∧ (∀ w ∈ W, X' w = X w) ∧
      (IsUnit X → IsUnit X') := by
  classical
  have hP := completeOrthogonalIdempotents_blockProjection ψ
  have hblock : ∀ 𝔪, ∃ B : Module.End K ↥(LinearMap.range (blockProjection ψ 𝔪)),
      (∀ l, B * residueAction ψ 𝔪 l = residueAction ψ 𝔪 l * B) ∧
      (∀ w : ↥(LinearMap.range (blockProjection ψ 𝔪)), (w : V) ∈ W → (B w : V) = X w) ∧
      (IsUnit X → IsUnit B) := by
    intro 𝔪
    let _ : Field (A ⧸ 𝔪.asIdeal) := Ideal.Quotient.field _
    let S : Submodule K ↥(LinearMap.range (blockProjection ψ 𝔪)) :=
      W.comap (LinearMap.range (blockProjection ψ 𝔪)).subtype
    have hS : ∀ l, ∀ w ∈ S, residueAction ψ 𝔪 l w ∈ S := by
      intro l w hw
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective l
      rw [residueAction_mk]
      exact hW a w hw
    have hmem : ∀ w : S, X (w : V) ∈ LinearMap.range (blockProjection ψ 𝔪) := by
      intro w
      have h₁ : blockProjection ψ 𝔪 (w : V) = w :=
        apply_of_mem_range hP (w : ↥(LinearMap.range (blockProjection ψ 𝔪))).2
      have h₂ : X (blockProjection ψ 𝔪 w) = blockProjection ψ 𝔪 (X w) :=
        hX (blockIdempotent 𝔪) w w.2
      exact ⟨X w, by rw [← h₂, h₁]⟩
    let g : S →ₗ[K] ↥(LinearMap.range (blockProjection ψ 𝔪)) :=
      { toFun := fun w => ⟨X w, hmem w⟩
        map_add' := fun v w => Subtype.ext (map_add X _ _)
        map_smul' := fun c w => Subtype.ext (map_smul X c _) }
    have hg : ∀ l (w : S), g ⟨residueAction ψ 𝔪 l w, hS l w w.2⟩ =
        residueAction ψ 𝔪 l (g w) := by
      intro l w
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective l
      refine Subtype.ext ?_
      show X ((residueAction ψ 𝔪 (Ideal.Quotient.mk 𝔪.asIdeal a) w : _) : V) =
        ((residueAction ψ 𝔪 (Ideal.Quotient.mk 𝔪.asIdeal a) (g w) : _) : V)
      rw [residueAction_mk, blockAction_apply, blockAction_apply]
      exact hX a w w.2
    obtain ⟨B, hBc, hBg, hBu⟩ := exists_extension_of_field_action (residueAction ψ 𝔪) S hS g hg
    refine ⟨B, hBc, fun w hw => congrArg Subtype.val (hBg ⟨w, hw⟩), fun hu => hBu ?_⟩
    rw [Module.End.isUnit_iff] at hu
    intro v w h
    exact Subtype.ext (Subtype.ext (hu.1 (congrArg Subtype.val h)))
  choose B hBc hBg hBu using hblock
  refine ⟨blockSum (blockProjection ψ) B, blockSum_commute_of_residueAction ψ B hBc,
    fun w hw => ?_, fun hu => isUnit_blockSum hP fun 𝔪 => hBu 𝔪 hu⟩
  rw [blockSum_apply]
  rw [Finset.sum_congr rfl fun 𝔪 _ => hBg 𝔪 ((blockProjection ψ 𝔪).rangeRestrict w)
    (hW (blockIdempotent 𝔪) w hw)]
  simp only [LinearMap.codRestrict_apply]
  rw [← map_sum, sum_idempotents_apply hP]

theorem exists_commute_rk_sub_le (B : Finset (Module.End K V))
    (hB : ∀ a, ψ a ∈ Submodule.span K (B : Set (Module.End K V))) (X : Module.End K V) (η : ℕ)
    (hη : ∀ Y ∈ B, rk (comm X Y) ≤ η) :
    ∃ X' : Module.End K V, (∀ a, X' * ψ a = ψ a * X') ∧ rk (X - X') ≤ B.card ^ 2 * η ∧
      (IsUnit X → IsUnit X') := by
  obtain ⟨W, hW, hWX, hWc⟩ := exists_invariant_subspace_commute ψ B hB X η hη
  obtain ⟨X', hX', hX'W, hX'U⟩ := exists_commute_extension ψ W hW X hWX
  refine ⟨X', hX', (rk_le_of_le_ker _ W fun w hw => ?_).trans hWc, hX'U⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, hX'W w hw, sub_self]

theorem exists_commuting_of_commute {m : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hCT : Statements.CommutingTuplesRankStable.{u} m ε δ) (X : Fin m → Module.End K V)
    (hX : ∀ i a, X i * ψ a = ψ a * X i) :
    ∃ X' : Fin m → Module.End K V, (∀ i l, X' i * X' l = X' l * X' i) ∧
      (∀ i a, X' i * ψ a = ψ a * X' i) ∧
      ∀ i, (rk (X i - X' i) : ℝ) ≤ ε * finrank K V + commutatorRankSum X / δ ∧
        (IsUnit (X i) → IsUnit (X' i)) := by
  classical
  have hP := completeOrthogonalIdempotents_blockProjection ψ
  have hXP : ∀ i 𝔪, X i * blockProjection ψ 𝔪 = blockProjection ψ 𝔪 * X i :=
    fun i 𝔪 => hX i _
  have hblock : ∀ 𝔪, ∃ B : Fin m → Module.End K ↥(LinearMap.range (blockProjection ψ 𝔪)),
      (∀ i l, B i * B l = B l * B i) ∧
      (∀ i l, B i * residueAction ψ 𝔪 l = residueAction ψ 𝔪 l * B i) ∧
      ∀ i, (rk (blockRestrict (blockProjection ψ) (X i) (hXP i) 𝔪 - B i) : ℝ) ≤
        ε * finrank K ↥(LinearMap.range (blockProjection ψ 𝔪)) +
          commutatorRankSum (fun i => blockRestrict (blockProjection ψ) (X i) (hXP i) 𝔪) / δ ∧
        (IsUnit (blockRestrict (blockProjection ψ) (X i) (hXP i) 𝔪) → IsUnit (B i)) := by
    intro 𝔪
    let _ : Field (A ⧸ 𝔪.asIdeal) := Ideal.Quotient.field _
    exact exists_commuting_of_field_action (residueAction ψ 𝔪) hε hδ hCT
      (fun i => blockRestrict (blockProjection ψ) (X i) (hXP i) 𝔪)
      fun i l => blockRestrict_commute_residueAction ψ (X i) (hX i) 𝔪 l
  choose B hBc hBψ hBb using hblock
  have hcomm : ∀ i l, comm (X i) (X l) = blockSum (blockProjection ψ) fun 𝔪 =>
      comm (blockRestrict (blockProjection ψ) (X i) (hXP i) 𝔪)
        (blockRestrict (blockProjection ψ) (X l) (hXP l) 𝔪) := by
    intro i l
    have e : (fun 𝔪 => comm (blockRestrict (blockProjection ψ) (X i) (hXP i) 𝔪)
        (blockRestrict (blockProjection ψ) (X l) (hXP l) 𝔪)) =
        blockRestrict (blockProjection ψ) (X i) (hXP i) *
          blockRestrict (blockProjection ψ) (X l) (hXP l) -
        blockRestrict (blockProjection ψ) (X l) (hXP l) *
          blockRestrict (blockProjection ψ) (X i) (hXP i) := rfl
    rw [e, blockSum_sub, ← blockSum_mul hP, ← blockSum_mul hP, blockSum_blockRestrict hP,
      blockSum_blockRestrict hP]
    rfl
  have hsum : ∑ 𝔪,
      commutatorRankSum (fun i => blockRestrict (blockProjection ψ) (X i) (hXP i) 𝔪)
      = commutatorRankSum X := by
    unfold commutatorRankSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcomm p l, rk_blockSum hP]
  refine ⟨fun i => blockSum (blockProjection ψ) fun 𝔪 => B 𝔪 i, fun i l => ?_,
    fun i a => blockSum_commute_of_residueAction ψ _ (fun 𝔪 l => hBψ 𝔪 i l) a,
    fun i => ⟨?_, fun hu => isUnit_blockSum hP fun 𝔪 => (hBb 𝔪 i).2
      (isUnit_blockRestrict (X i) (hXP i) 𝔪 hu)⟩⟩
  · rw [blockSum_mul hP, blockSum_mul hP]
    congr 1
    exact funext fun 𝔪 => hBc 𝔪 i l
  · have e : X i - blockSum (blockProjection ψ) (fun 𝔪 => B 𝔪 i) =
        blockSum (blockProjection ψ)
          (blockRestrict (blockProjection ψ) (X i) (hXP i) - fun 𝔪 => B 𝔪 i) := by
      rw [blockSum_sub, blockSum_blockRestrict hP]
    rw [e, rk_blockSum hP]
    have hd := finrank_eq_sum hP
    push_cast
    calc ∑ 𝔪, (rk ((blockRestrict (blockProjection ψ) (X i) (hXP i) - fun 𝔪 => B 𝔪 i) 𝔪) : ℝ)
        ≤ ∑ 𝔪, (ε * finrank K ↥(LinearMap.range (blockProjection ψ 𝔪)) +
            commutatorRankSum (fun i => blockRestrict (blockProjection ψ) (X i) (hXP i) 𝔪) /
              δ) :=
          Finset.sum_le_sum fun 𝔪 _ => (hBb 𝔪 i).1
      _ = ε * finrank K V + commutatorRankSum X / δ := by
          rw [hd, ← hsum]
          push_cast
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]

end

end B0134
