module

public import B0162.FacePattern
public import B0162.BinomialTail

@[expose] public section

namespace B0162

open Finset Matrix

theorem card_filter_mem_mul_card {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]
    [Fintype W] [DecidableEq W] (φ : V →+ W) (hφ : Function.Surjective φ) (S : Finset W) :
    (univ.filter fun x => φ x ∈ S).card * Fintype.card W = S.card * Fintype.card V := by
  classical
  have hfib : ∀ b, (univ.filter fun x => φ x = b).card = (univ.filter fun x => φ x = 0).card := by
    intro b
    obtain ⟨a, rfl⟩ := hφ b
    refine card_nbij' (fun x => x - a) (fun x => x + a) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [map_sub, hx, sub_self]
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [map_add, hx, zero_add]
    · intro x _
      simp
    · intro x _
      simp
  have hV : Fintype.card V = Fintype.card W * (univ.filter fun x => φ x = 0).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := φ) (t := univ) (fun _ _ => mem_univ _)]
    rw [sum_congr rfl fun b _ => hfib b, sum_const, card_univ, smul_eq_mul]
  have hS : (univ.filter fun x => φ x ∈ S).card = S.card * (univ.filter fun x => φ x = 0).card := by
    rw [card_eq_sum_card_fiberwise (f := φ) (s := univ.filter fun x => φ x ∈ S) (t := S)
      (fun x hx => by simpa using hx)]
    rw [sum_congr rfl fun b hb => ?_, sum_const, smul_eq_mul]
    rw [filter_filter, ← hfib b]
    congr 1
    refine filter_congr fun x _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hb, h⟩
  rw [hS, hV]
  ring

variable {N : ℕ} {I J : Type*}

theorem signType_neg_one_ne_one : (-1 : SignType) ≠ 1 := by decide

def vertexMatrixWithParity (κ : J → Fin N → SignType) : Matrix (Option (Fin N)) J (ZMod 2) :=
  Matrix.of fun o j => o.elim 1 fun k => vertexMatrix κ k j

variable {ι : I → Fin N → SignType} {κ : J → Fin N → SignType}

theorem vertexMatrixWithParity_mulVec_none [Fintype J] (z : J → ZMod 2) :
    (vertexMatrixWithParity κ *ᵥ z) none = ∑ j, z j := by
  simp [vertexMatrixWithParity, mulVec, dotProduct]

theorem vertexMatrixWithParity_mulVec_some [Fintype J] (z : J → ZMod 2) (k : Fin N) :
    (vertexMatrixWithParity κ *ᵥ z) (some k) = (vertexMatrix κ *ᵥ z) k := by
  simp [vertexMatrixWithParity, mulVec, dotProduct]

theorem vertexMatrixWithParity_surjective [Fintype J] [DecidableEq J] {j₀ : J}
    (h0 : κ j₀ = fun _ => -1) (h1 : ∀ k, ∃ j, κ j = Function.update (fun _ => -1) k 1) :
    Function.Surjective (vertexMatrixWithParity κ).mulVecLin := by
  classical
  have hcol : ∀ j o, (vertexMatrixWithParity κ *ᵥ Pi.single j 1) o =
      vertexMatrixWithParity κ o j := by
    intro j o
    rw [mulVec_single_one]
    rfl
  have hmem : ∀ o, Pi.single o 1 ∈ LinearMap.range (vertexMatrixWithParity κ).mulVecLin := by
    intro o
    cases o with
    | none =>
      refine ⟨Pi.single j₀ 1, ?_⟩
      rw [mulVecLin_apply]
      funext o
      rw [hcol]
      cases o with
      | none => simp [vertexMatrixWithParity]
      | some k =>
        simp [vertexMatrixWithParity, vertexMatrix, vertexVector, h0]
    | some k =>
      obtain ⟨j, hj⟩ := h1 k
      refine ⟨Pi.single j₀ 1 + Pi.single j 1, ?_⟩
      rw [mulVecLin_apply, mulVec_add]
      funext o
      rw [Pi.add_apply, hcol, hcol]
      cases o with
      | none =>
        simp only [vertexMatrixWithParity, of_apply, Option.elim_none]
        rw [Pi.single_eq_of_ne (by simp)]
        decide
      | some k' =>
        simp only [vertexMatrixWithParity, vertexMatrix, vertexVector, of_apply,
          Option.elim_some, h0, hj, Function.update_apply]
        by_cases hk : k' = k
        · subst hk
          simp
        · have hk' : some k' ≠ some k := fun h => hk (Option.some.inj h)
          simp [hk, hk']
  intro y
  have hy : y ∈ LinearMap.range (vertexMatrixWithParity κ).mulVecLin := by
    rw [pi_eq_sum_univ y]
    refine Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ ?_
    have e : (fun j => if o = j then (1 : ZMod 2) else 0) = Pi.single o 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [e]
    exact hmem o
  exact hy

theorem filter_indicatorVector (S : Finset (Fin N)) :
    (univ.filter fun k => indicatorVector S k ≠ 0) = S := by
  ext k
  by_cases h : k ∈ S <;> simp [indicatorVector, h]

theorem card_hammingNorm_le (N ρ : ℕ) (h : ρ ≤ N) :
    (univ.filter fun w : Fin N → ZMod 2 => hammingNorm w ≤ ρ).card =
      ∑ k ∈ range (ρ + 1), N.choose k := by
  rw [← card_finset_card_le_eq_sum h]
  refine card_nbij' (fun w => univ.filter fun k => w k ≠ 0) (fun S => indicatorVector S)
    ?_ ?_ ?_ ?_
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact hw
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
    unfold hammingNorm
    rw [filter_indicatorVector]
    exact hS
  · intro w _
    funext k
    simp only [indicatorVector, mem_filter, mem_univ, true_and]
    rcases zmod_two_cases (w k) with h | h <;> simp [h]
  · intro S _
    exact filter_indicatorVector S

theorem card_ball_option (N ρ : ℕ) (h : ρ ≤ N) :
    (univ.filter fun y : Option (Fin N) → ZMod 2 =>
      y none = 0 ∧ hammingNorm (fun k => y (some k)) ≤ ρ).card =
        ∑ k ∈ range (ρ + 1), N.choose k := by
  rw [← card_hammingNorm_le N ρ h]
  refine card_nbij' (fun y k => y (some k)) (fun w o => o.elim 0 w) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact hy.2
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact ⟨rfl, hw⟩
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
    funext o
    cases o with
    | none => exact hy.1.symm
    | some k => rfl
  · intro w _
    rfl

theorem card_fun_zmod_two (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (α → ZMod 2) = 2 ^ Fintype.card α := by
  simp

theorem card_facePattern_ball_mul [Fintype J] [DecidableEq J] {j₀ : J}
    (h0 : κ j₀ = fun _ => -1) (h1 : ∀ k, ∃ j, κ j = Function.update (fun _ => -1) k 1)
    (ρ : ℕ) (hρ : ρ ≤ N) :
    (univ.filter fun z : J → ZMod 2 => ∑ j, z j = 0 ∧
        hammingNorm (vertexMatrix κ *ᵥ z) ≤ ρ).card * 2 ^ (N + 1) =
      (∑ k ∈ range (ρ + 1), N.choose k) * 2 ^ Fintype.card J := by
  classical
  have h := card_filter_mem_mul_card (vertexMatrixWithParity κ).mulVecLin.toAddMonoidHom
    (vertexMatrixWithParity_surjective h0 h1)
    (univ.filter fun y : Option (Fin N) → ZMod 2 =>
      y none = 0 ∧ hammingNorm (fun k => y (some k)) ≤ ρ)
  rw [card_ball_option N ρ hρ, card_fun_zmod_two, card_fun_zmod_two, Fintype.card_option,
    Fintype.card_fin] at h
  rw [← h]
  congr 2
  ext z
  simp only [mem_filter, mem_univ, true_and, LinearMap.toAddMonoidHom_coe, mulVecLin_apply,
    vertexMatrixWithParity_mulVec_none]
  have : (fun k => (vertexMatrixWithParity κ *ᵥ z) (some k)) = vertexMatrix κ *ᵥ z := by
    funext k
    exact vertexMatrixWithParity_mulVec_some z k
  rw [this]

theorem exists_solutions_card_ge_facePattern [Fintype I] [Fintype J] [DecidableEq J] {t : ℕ}
    (htN : t + 1 ≤ N) (hι : ∀ i, ι i ≠ 0) (hsize : ∀ i, N - t ≤ hammingNorm (ι i)) {j₀ : J}
    (h0 : κ j₀ = fun _ => -1) (h1 : ∀ k, ∃ j, κ j = Function.update (fun _ => -1) k 1) :
    ∃ L : Finset (J → ZMod 2), (∀ x ∈ L, ∀ y ∈ L, x + y ∉ generatingSet (facePattern ι κ)) ∧
      (L.card : ℝ) = (∑ k ∈ range ((N - t - 1) / 2 + 1), (N.choose k : ℝ)) *
        2 ^ Fintype.card J / 2 ^ (N + 1) ∧
      (1 / 4 - (t + 1 : ℝ) / (4 * Real.sqrt N)) * 2 ^ Fintype.card J ≤ (L.card : ℝ) := by
  classical
  set ρ := (N - t - 1) / 2 with hρdef
  let L := univ.filter fun z : J → ZMod 2 => ∑ j, z j = 0 ∧
    hammingNorm (vertexMatrix κ *ᵥ z) ≤ ρ
  have hfib := card_facePattern_ball_mul h0 h1 ρ (by omega)
  have hfibR : (L.card : ℝ) * 2 ^ (N + 1) =
      (∑ k ∈ range (ρ + 1), (N.choose k : ℝ)) * 2 ^ Fintype.card J := by
    exact_mod_cast hfib
  have hpos : (0 : ℝ) < 2 ^ (N + 1) := by positivity
  have hL : (L.card : ℝ) = (∑ k ∈ range (ρ + 1), (N.choose k : ℝ)) * 2 ^ Fintype.card J /
      2 ^ (N + 1) := by
    rw [eq_div_iff hpos.ne', hfibR]
  refine ⟨L, fun z hz z' hz' => ?_, hL, ?_⟩
  · simp only [L, mem_filter, mem_univ, true_and] at hz hz'
    exact add_notMem_generatingSet (t := t) (ρ := ρ) hι hsize (by omega) (e := 0) (c := 0)
      (by simpa using hz)
      (by simpa using hz')
  · have hb := sum_choose_ge N t htN
    have hs : Real.sqrt N ≠ 0 :=
      (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))).ne'
    rw [hL]
    calc (1 / 4 - (t + 1 : ℝ) / (4 * Real.sqrt N)) * 2 ^ Fintype.card J =
        ((1 / 2 - (t + 1 : ℝ) / (2 * Real.sqrt N)) * 2 ^ N) * 2 ^ Fintype.card J /
          2 ^ (N + 1) := by
          rw [pow_succ]
          field_simp
          ring
      _ ≤ _ := by gcongr

theorem exists_solutions_ball_facePattern [Fintype I] [Fintype J] [DecidableEq J] {t : ℕ}
    (htN : t + 1 ≤ N) (hι : ∀ i, ι i ≠ 0) (hsize : ∀ i, N - t ≤ hammingNorm (ι i)) {j₀ : J}
    (h0 : κ j₀ = fun _ => -1) (h1 : ∀ k, ∃ j, κ j = Function.update (fun _ => -1) k 1) :
    ∃ M f, IsCompletion (facePattern ι κ) M ∧ Consistent (facePattern ι κ) f ∧
      (1 / 4 - (t + 1 : ℝ) / (4 * Real.sqrt N)) * 2 ^ Fintype.card J ≤
        (∑ k ∈ range ((N - t - 1) / 2 + 1), (N.choose k : ℝ)) * 2 ^ Fintype.card J /
          2 ^ (N + 1) ∧
      (∑ k ∈ range ((N - t - 1) / 2 + 1), (N.choose k : ℝ)) * 2 ^ Fintype.card J /
          2 ^ (N + 1) ≤ ((solutions M f).card : ℝ) := by
  obtain ⟨L, hind, hLeq, hL⟩ := exists_solutions_card_ge_facePattern htN hι hsize h0 h1
  obtain ⟨f, hf, hsub⟩ := exists_solutions_superset (facePattern ι κ) (L : Set _) hind
  refine ⟨_, f, isCompletion_canonicalCompletion _, hf, by rw [← hLeq]; exact hL, ?_⟩
  have hcard : L.card ≤ (solutions (canonicalCompletion (facePattern ι κ)) f).card :=
    card_le_card fun z hz => hsub z hz
  rw [← hLeq]
  exact_mod_cast hcard

theorem exists_solutions_facePattern [Fintype I] [Fintype J] [DecidableEq J] {t : ℕ}
    (htN : t + 1 ≤ N) (hι : ∀ i, ι i ≠ 0) (hsize : ∀ i, N - t ≤ hammingNorm (ι i)) {j₀ : J}
    (h0 : κ j₀ = fun _ => -1) (h1 : ∀ k, ∃ j, κ j = Function.update (fun _ => -1) k 1) :
    ∃ M f, IsCompletion (facePattern ι κ) M ∧ Consistent (facePattern ι κ) f ∧
      (1 / 4 - (t + 1 : ℝ) / (4 * Real.sqrt N)) * 2 ^ Fintype.card J ≤
        ((solutions M f).card : ℝ) := by
  obtain ⟨M, f, hM, hf, hb, hc⟩ := exists_solutions_ball_facePattern htN hι hsize h0 h1
  exact ⟨M, f, hM, hf, hb.trans hc⟩

end B0162
