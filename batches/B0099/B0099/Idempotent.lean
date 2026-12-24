module

public import B0099.Rank.Inequalities

@[expose] public section

namespace B0099

open Module

variable {F : Type*} [Field F]

theorem finrank_range_le_of_idempotent {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (P W P' W' : Module.End F V) (hP : P * P = P) (hPW : P * W = 0)
    (hWP : W * P = W) (hc : P' * W' = W' * P') :
    finrank F (LinearMap.range W) ≤
      finrank F (LinearMap.range (P - P')) + finrank F (LinearMap.range ((W - W') * P)) := by
  obtain ⟨N, hN⟩ : ∃ N : Module.End F V, N = P' - 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Submodule F V, Y = LinearMap.ker (N ^ finrank F V) := ⟨_, rfl⟩
  have hNY : ∀ v, N v ∈ Y → v ∈ Y := by
    intro v hv
    rw [hY, LinearMap.mem_ker] at hv ⊢
    have h1 : v ∈ LinearMap.ker (N ^ (finrank F V + 1)) := by
      rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp]
      exact hv
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (Nat.le_succ _)] at h1
    exact LinearMap.mem_ker.mp h1
  have hWY : ∀ v ∈ Y, W' v ∈ Y := by
    intro v hv
    rw [hY, LinearMap.mem_ker] at hv ⊢
    have hcomm : Commute (N ^ finrank F V) W' := by
      rw [hN]
      exact ((show Commute P' W' from hc).sub_left (Commute.one_left W')).pow_left _
    rw [← mul_apply_eq_comp (N ^ finrank F V) W' v, hcomm.eq, mul_apply_eq_comp, hv, map_zero]
  have hPV : ∀ v ∈ LinearMap.range P, P v = v := by
    intro v hv
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv
    rw [← mul_apply_eq_comp P P u, hP]
  have hY0 : ∀ x ∈ Y, P' x = 0 → x = 0 := by
    intro x hxY hP'x
    have hNx : N x = (-1 : F) • x := by
      rw [hN, LinearMap.sub_apply, hP'x, one_apply_eq_self, zero_sub, neg_one_smul]
    have hpow : ∀ k : ℕ, (N ^ k) x = (-1 : F) ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, hNx, map_smul, ih, smul_smul, pow_succ, mul_comm]
    have h0 : (-1 : F) ^ finrank F V • x = 0 := by
      rw [← hpow]
      rw [hY] at hxY
      exact LinearMap.mem_ker.mp hxY
    exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule F V, Z = LinearMap.range P ⊓ Y := ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂⟩ : ∃ Z₂ : Submodule F V, Z₂ = LinearMap.ker P ⊓ Y := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Submodule F V, S = LinearMap.range P ⊔ Z₂ := ⟨_, rfl⟩
  have key : ∀ x ∈ S, (P - P') x = 0 → x ∈ Y ∧ P x ∈ Y := by
    intro x hx hΔ
    rw [hS] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [hZ₂] at hz
    have hPy : P y = y := hPV y hy
    have hPz : P z = 0 := LinearMap.mem_ker.mp hz.1
    have hPx : P (y + z) = y := by rw [map_add, hPy, hPz, add_zero]
    have hP'x : P' (y + z) = y := by
      rw [LinearMap.sub_apply, sub_eq_zero] at hΔ
      rw [← hΔ, hPx]
    have hNx : N (y + z) = -z := by
      rw [hN, LinearMap.sub_apply, hP'x, one_apply_eq_self]
      abel
    have hxY : y + z ∈ Y := hNY _ (by rw [hNx]; exact Y.neg_mem hz.2)
    refine ⟨hxY, ?_⟩
    rw [hPx, show y = y + z - z by abel]
    exact Y.sub_mem hxY hz.2
  have hS1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P) Z₂
  have hS2 : finrank F ↥(LinearMap.range P ⊓ Z₂) = 0 := by
    refine Submodule.finrank_eq_zero.mpr ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
    rw [Submodule.mem_inf, hZ₂, Submodule.mem_inf] at hx
    rw [← hPV x hx.1]
    exact LinearMap.mem_ker.mp hx.2.1
  rw [← hS] at hS1
  have hT := finrank_map_add_finrank_inf_ker (P - P') S
  have hT1 : finrank F ↥(S.map (P - P')) ≤ finrank F (LinearMap.range (P - P')) :=
    Submodule.finrank_mono (LinearMap.map_le_range)
  have hT2 := finrank_map_add_finrank_inf_ker P (S ⊓ LinearMap.ker (P - P'))
  have hT3 : finrank F ↥(S ⊓ LinearMap.ker (P - P') ⊓ LinearMap.ker P) = 0 := by
    refine Submodule.finrank_eq_zero.mpr ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
    rw [Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
    obtain ⟨⟨hxS, hΔ⟩, hPx⟩ := hx
    refine hY0 x (key x hxS hΔ).1 ?_
    rw [LinearMap.sub_apply, hPx, zero_sub, neg_eq_zero] at hΔ
    exact hΔ
  have hT4 : finrank F ↥((S ⊓ LinearMap.ker (P - P')).map P) ≤ finrank F Z := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hZ]
    exact ⟨LinearMap.mem_range.mpr ⟨x, rfl⟩, (key x hx.1 (LinearMap.mem_ker.mp hx.2)).2⟩
  have hrW : LinearMap.range W = (LinearMap.range P).map W := by
    conv_lhs => rw [← hWP]
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  have hf1 := finrank_map_add_finrank_inf_ker W (LinearMap.range P)
  have hf2 := finrank_map_add_finrank_inf_ker W Z
  have hf3 : finrank F ↥(Z ⊓ LinearMap.ker W) ≤ finrank F ↥(LinearMap.range P ⊓ LinearMap.ker W) :=
    Submodule.finrank_mono (inf_le_inf_right _ (by rw [hZ]; exact inf_le_left))
  have hq := finrank_map_add_finrank_inf_ker Y.mkQ (Z.map W)
  rw [Submodule.ker_mkQ] at hq
  have hq1 : finrank F ↥(Z.map W ⊓ Y) ≤ finrank F Z₂ := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨z, _, rfl⟩, hY'⟩
    rw [hZ₂]
    refine ⟨LinearMap.mem_ker.mpr ?_, hY'⟩
    rw [← mul_apply_eq_comp P W z, hPW, LinearMap.zero_apply]
  have hq2 : finrank F ↥((Z.map W).map Y.mkQ) ≤ finrank F ↥((Z.map (W - W')).map Y.mkQ) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(W - W') z, ⟨z, hz, rfl⟩, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hzY : z ∈ Y := by
      rw [hZ] at hz
      exact hz.2
    rw [show (W - W') z - W z = -(W' z) by rw [LinearMap.sub_apply]; abel]
    exact Y.neg_mem (hWY z hzY)
  have hq3 : finrank F ↥((Z.map (W - W')).map Y.mkQ) ≤ finrank F ↥(Z.map (W - W')) :=
    Submodule.finrank_map_le _ _
  have hq4 : finrank F ↥(Z.map (W - W')) ≤ finrank F (LinearMap.range ((W - W') * P)) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzP : z ∈ LinearMap.range P := by
      rw [hZ] at hz
      exact hz.1
    exact LinearMap.mem_range.mpr ⟨z, by rw [mul_apply_eq_comp, hPV z hzP]⟩
  rw [hrW]
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rank_eq_finrank_range_toLinAlgEquiv' (M : Matrix ι ι F) :
    M.rank = finrank F (LinearMap.range (Matrix.toLinAlgEquiv' M)) := by
  have h : Matrix.toLinAlgEquiv' M = M.mulVecLin := LinearMap.ext fun _ => rfl
  rw [h]
  rfl

theorem rank_le_rank_sub_add_rank_mul {P W P' W' : Matrix ι ι F} (hP : P * P = P)
    (hPW : P * W = 0) (hWP : W * P = W) (hc : P' * W' = W' * P') :
    W.rank ≤ (P - P').rank + ((W - W') * P).rank := by
  have h := finrank_range_le_of_idempotent (Matrix.toLinAlgEquiv' P) (Matrix.toLinAlgEquiv' W)
    (Matrix.toLinAlgEquiv' P') (Matrix.toLinAlgEquiv' W') (by rw [← map_mul, hP])
    (by rw [← map_mul, hPW, map_zero]) (by rw [← map_mul, hWP])
    (by rw [← map_mul, ← map_mul, hc])
  rw [← map_sub, ← map_sub, ← map_mul] at h
  rw [rank_eq_finrank_range_toLinAlgEquiv' W, rank_eq_finrank_range_toLinAlgEquiv' (P - P'),
    rank_eq_finrank_range_toLinAlgEquiv' ((W - W') * P)]
  exact h

theorem rank_pow_le_of_idempotent {A B A' B' : Matrix ι ι F} {p k : ℕ}
    (hP : A ^ p * A ^ p = A ^ p) (hPW : A ^ p * B ^ k = 0) (hWP : B ^ k * A ^ p = B ^ k)
    (hc : A' * B' = B' * A') :
    (B ^ k).rank ≤ p * (A - A').rank + k * (B - B').rank := by
  have h := rank_le_rank_sub_add_rank_mul hP hPW hWP
    ((show Commute A' B' from hc).pow_pow p k).eq
  have h1 := B0044.rank_pow_sub_pow_le A A' p
  have h2 := Matrix.rank_mul_le_left (B ^ k - B' ^ k) (A ^ p)
  have h3 := B0044.rank_pow_sub_pow_le B B' k
  omega

end B0099
