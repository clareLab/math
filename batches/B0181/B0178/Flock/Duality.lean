module

public import B0178.Flock.CharacteristicSet
public import B0178.Flock.ValuatedMatroid
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

noncomputable section

namespace B0178

open Module

variable {K α : Type} [Field K] [Fintype α] [DecidableEq α]

theorem dotProduct_zeroAt (i : α) (y x : α → K) :
    zeroAt K i y ⬝ᵥ x = y ⬝ᵥ zeroAt K i x := by
  simp only [dotProduct, zeroAt_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem orthogonal_inf_ker {X Y : Submodule K (α → K)} {i : α}
    (h : Y ⊓ LinearMap.ker (LinearMap.proj i) = X.map (zeroAt K i)) :
    orthogonal X ⊓ LinearMap.ker (LinearMap.proj i) = (orthogonal Y).map (zeroAt K i) := by
  ext z
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply, Submodule.mem_map]
  constructor
  · rintro ⟨hz, hzi⟩
    have hzz : zeroAt K i z = z := by
      funext j
      rw [zeroAt_apply]
      split_ifs with hj
      · rw [hj, hzi]
      · rfl
    have hzY : ∀ u ∈ Y, u i = 0 → z ⬝ᵥ u = 0 := by
      intro u hu hui
      have hmem : u ∈ Y ⊓ LinearMap.ker (LinearMap.proj i) := ⟨hu, hui⟩
      rw [h] at hmem
      obtain ⟨x, hx, rfl⟩ := hmem
      rw [← dotProduct_zeroAt, hzz]
      exact mem_orthogonal.1 hz x hx
    by_cases hY : ∃ u₀ ∈ Y, u₀ i ≠ 0
    · obtain ⟨u₀, hu₀, hu₀i⟩ := hY
      refine ⟨z + (-(z ⬝ᵥ u₀) / u₀ i) • Pi.single i 1, ?_, ?_⟩
      · rw [mem_orthogonal]
        intro u hu
        have hk := hzY (u - (u i / u₀ i) • u₀) (Y.sub_mem hu (Y.smul_mem _ hu₀))
          (by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu₀i, sub_self])
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hk
        rw [add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
        linear_combination hk
      · funext j
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, hzz, zeroAt_apply]
        split_ifs with hj
        · simp
        · simp [hj]
    · push Not at hY
      refine ⟨z, ?_, hzz⟩
      rw [mem_orthogonal]
      intro u hu
      exact hzY u hu (hY u hu)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, by simp [zeroAt_apply]⟩
    rw [mem_orthogonal]
    intro x hx
    rw [dotProduct_zeroAt]
    have hmem : zeroAt K i x ∈ X.map (zeroAt K i) := ⟨x, hx, rfl⟩
    rw [← h] at hmem
    exact mem_orthogonal.1 hy _ hmem.1

variable {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ}

theorem isFlock_orthogonal (hV : IsFlock K r V) :
    IsFlock K (Fintype.card α - r) fun a => orthogonal (V (-a)) := by
  refine ⟨fun a => ?_, fun a i => ?_⟩
  · have := finrank_orthogonal_add_finrank (V (-a))
    rw [hV.1] at this
    show finrank K (orthogonal (V (-a))) = Fintype.card α - r
    omega
  · have h := hV.2 (-a - Pi.single i 1) i
    rw [sub_add_cancel] at h
    have e : -(a + Pi.single i 1) = -a - Pi.single i 1 := by abel
    show orthogonal (V (-a)) ⊓ _ = (orthogonal (V (-(a + Pi.single i 1)))).map _
    rw [e]
    exact orthogonal_inf_ker h

omit [DecidableEq α] in
theorem dotProduct_pow {p : ℕ} [Fact p.Prime] [CharP K p] (u w : α → K) :
    (u ⬝ᵥ w) ^ p = (fun j => u j ^ p) ⬝ᵥ (fun j => w j ^ p) := by
  simp only [dotProduct]
  rw [sum_pow_char]
  simp only [mul_pow]

theorem mem_orthogonal_iff_pow {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (hV : IsFrobeniusFlock K p r V) (a : α → ℤ) (u : α → K) :
    u ∈ orthogonal (V (-a)) ↔ (fun j => u j ^ p) ∈ orthogonal (V (-(a + 1))) := by
  have e : -a = -(a + 1) + 1 := by abel
  have hmem : ∀ w, w ∈ V (-a) ↔ (fun j => w j ^ p) ∈ V (-(a + 1)) := by
    intro w
    rw [e]
    exact hV.2.2 _ w
  simp only [mem_orthogonal]
  constructor
  · intro hu v hv
    obtain ⟨w, hw⟩ : ∃ w : α → K, (fun j => w j ^ p) = v :=
      ⟨fun j => (frobeniusEquiv K p).symm (v j), funext fun j => by
        rw [← frobenius_def, frobenius_apply_frobeniusEquiv_symm]⟩
    have hwV : w ∈ V (-a) := by
      rw [hmem, hw]
      exact hv
    have h₂ := dotProduct_pow (p := p) u w
    rw [hu w hwV, zero_pow (Fact.out : p.Prime).ne_zero, hw] at h₂
    exact h₂.symm
  · intro hu w hw
    have h₁ := hu _ ((hmem w).1 hw)
    have h₂ := dotProduct_pow (p := p) u w
    rw [← h₂] at h₁
    exact (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1 h₁

theorem bijective_restrictTo_orthogonal_iff_compl (W : Submodule K (α → K)) (B : Set α) :
    Function.Bijective (restrictTo (orthogonal W) B) ↔ Function.Bijective (restrictTo W Bᶜ) := by
  have := bijective_restrictTo_orthogonal_iff W Bᶜ
  rwa [compl_compl] at this

theorem dual_isBase_iff_exists_bijective {M : Matroid α} (hE : M.E = Set.univ)
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B)) (B : Set α) :
    M.dual.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (orthogonal (V (-a))) B) := by
  rw [Matroid.dual_isBase_iff (by rw [hE]; exact Set.subset_univ B), hE,
    ← Set.compl_eq_univ_sdiff, hM]
  simp only [bijective_restrictTo_orthogonal_iff_compl]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨-a, by rwa [neg_neg]⟩
  · rintro ⟨a, ha⟩
    exact ⟨-a, ha⟩

theorem exists_flock_dual {M : Matroid α} (hE : M.E = Set.univ) {p : ℕ} [Fact p.Prime]
    [CharP K p] [PerfectRing K p] (hV : IsFrobeniusFlock K p r V)
    (hM : ∀ B : Set α, M.IsBase B ↔
      ∃ a, Function.Bijective fun w : V a => fun j : B => (w : α → K) j) :
    ∃ W : (α → ℤ) → Submodule K (α → K), IsFlock K (Fintype.card α - r) W ∧
      (∀ a u, u ∈ W a ↔ (fun j => u j ^ p) ∈ W (a + 1)) ∧
      ∀ B : Set α, M.dual.IsBase B ↔
        ∃ a, Function.Bijective fun w : W a => fun j : B => (w : α → K) j := by
  refine ⟨fun a => orthogonal (V (-a)), isFlock_orthogonal hV.isFlock,
    fun a u => mem_orthogonal_iff_pow hV a u, fun B => ?_⟩
  exact dual_isBase_iff_exists_bijective hE hM B

theorem exists_flock_of_mem_algebraicCharacteristicSet_dual {M : Matroid α}
    (hE : M.E = Set.univ) {p : ℕ} (hp : p.Prime) (h : p ∈ algebraicCharacteristicSet M.dual) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p) (s : ℕ)
      (W : (α → ℤ) → Submodule L (α → L)), IsFlock L s W ∧
      (∀ a u, u ∈ W a ↔ (fun j => u j ^ p) ∈ W (a + 1)) ∧
      ∀ B : Set α, M.IsBase B ↔
        ∃ a, Function.Bijective fun w : W a => fun j : B => (w : α → L) j := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨-, L, _, hL, hc, r, V, hV, hM⟩ :=
    mem_flockCharacteristicSet_of_mem_algebraicCharacteristicSet hp h
  have : PerfectField L := IsAlgClosed.perfectField L
  have : PerfectRing L p := PerfectField.toPerfectRing p
  obtain ⟨W, hW, hWp, hWB⟩ :=
    exists_flock_dual (M := M.dual) (by rw [Matroid.dual_ground, hE]) hV hM
  refine ⟨L, inferInstance, hL, hc, _, W, hW, hWp, fun B => ?_⟩
  rw [← hWB B, Matroid.dual_dual]

theorem exists_isMatroidValuation_of_mem_flockCharacteristicSet {M : Matroid α} {p : ℕ}
    (h : p ∈ flockCharacteristicSet M) : ∃ ν : Finset α → ℤ, IsMatroidValuation M ν := by
  obtain ⟨-, L, _, _, _, r, V, hV, hM⟩ := h
  exact ⟨_, (exists_isMatroidValuation hV.isFlock hM).choose_spec.1⟩

theorem exists_isMatroidValuation_of_mem_algebraicCharacteristicSet_dual {M : Matroid α}
    (hE : M.E = Set.univ) {p : ℕ} (hp : p.Prime) (h : p ∈ algebraicCharacteristicSet M.dual) :
    ∃ ν : Finset α → ℤ, IsMatroidValuation M ν := by
  obtain ⟨L, _, _, _, s, W, hW, -, hM⟩ :=
    exists_flock_of_mem_algebraicCharacteristicSet_dual hE hp h
  exact ⟨_, (exists_isMatroidValuation hW hM).choose_spec.1⟩

end B0178
