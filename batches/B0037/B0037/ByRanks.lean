module

public import B0037.Main

@[expose] public section

namespace B0037

open Module Statements Filter Topology

noncomputable section

universe u v w w₁ w₂

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

section Copies

variable {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) {ι : Type*} [Fintype ι] (τ : ι → Fin t)

def mult (c : Fin t) : ℕ := (Finset.univ.filter fun i => τ i = c).card

omit [Fintype ι] in
theorem sum_copies [Fintype ι] (g : Fin t → ℕ) : ∑ i, g (τ i) = ∑ c, mult τ c * g c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ τ (fun i => g (τ i))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g c) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, smul_eq_mul]
  rfl

theorem sigmaU_eq_mult (U : ∀ c, Submodule K (A c).carrier) :
    sigmaU A τ U = ∑ c, mult τ c * finrank K (U c) :=
  sum_copies τ (fun c => finrank K (U c))

theorem finrank_Bs_eq : finrank K (Bs A τ) = ∑ c, mult τ c * (A c).dim := by
  rw [Module.finrank_pi_fintype]
  exact sum_copies τ (fun c => (A c).dim)

theorem finrank_Bs_sigma (m : Fin t → ℕ) :
    finrank K (Bs A (Sigma.fst : (Σ c, Fin (m c)) → Fin t)) = ∑ c, m c * (A c).dim := by
  rw [Module.finrank_pi_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  show ∑ _j : Fin (m c), finrank K (A c).carrier = m c * (A c).dim
  simp [FinMod.dim]

variable (Y : FinMod.{u, v, w₂} K R)

omit [Fintype ι] in
theorem iSupIndep_map_supported_single (F : Bs A τ →ₗ[R] Y.carrier) (S : Finset ι)
    (hF : ∀ x ∈ supported A τ S, F x = 0 → x = 0) (e : Fin S.card ≃ ↥S) :
    iSupIndep (fun k => (supported A τ {(e k).1}).map F) := by
  classical
  rw [iSupIndep_def]
  intro k
  rw [Submodule.disjoint_def]
  intro v hv hv'
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  have hle : (⨆ (k' : Fin S.card) (_ : k' ≠ k), (supported A τ {(e k').1}).map F) ≤
      (supported A τ (S.erase (e k).1)).map F := by
    refine iSup₂_le fun k' hk' => Submodule.map_mono (supported_mono A τ ?_)
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    refine Finset.mem_erase.mpr ⟨fun h => hk' (e.injective (Subtype.ext h)), (e k').2⟩
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp (hle hv')
  have hxS : x ∈ supported A τ S := supported_mono A τ (Finset.singleton_subset_iff.mpr (e k).2) hx
  have hyS : y ∈ supported A τ S := supported_mono A τ (Finset.erase_subset _ _) hy
  have hxy0 : x - y = 0 := hF (x - y) (Submodule.sub_mem _ hxS hyS) (by rw [map_sub, hxy, sub_self])
  have hx0 : x = 0 := by
    funext i
    by_cases hi : i = (e k).1
    · subst hi
      have h1 : y (e k).1 = 0 := (mem_supported A τ).mp hy _ (Finset.notMem_erase _ _)
      have h2 := congrFun hxy0 (e k).1
      simp only [Pi.sub_apply, Pi.zero_apply] at h2
      rw [h1, sub_zero] at h2
      exact h2
    · exact (mem_supported A τ).mp hx i (by simpa using hi)
  rw [hx0, map_zero]

theorem map_supported_le_iSup (F : Bs A τ →ₗ[R] Y.carrier) (S : Finset ι) (e : Fin S.card ≃ ↥S) :
    (supported A τ S).map F ≤ ⨆ k, (supported A τ {(e k).1}).map F := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  have hsum : x = ∑ i ∈ S, Pi.single i (x i) := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      rw [(mem_supported A τ).mp hx i hi, Pi.single_zero]), Finset.univ_sum_single]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  refine Submodule.mem_iSup_of_mem (e.symm ⟨i, hi⟩) ⟨Pi.single i (x i), ?_, rfl⟩
  rw [Equiv.apply_symm_apply]
  intro j hj
  rw [Finset.mem_singleton] at hj
  exact Pi.single_eq_of_ne hj _

omit [Fintype ι] in
theorem finrank_supported_single_le (i : ι) : finrank K (supported A τ {i}) ≤ (A (τ i)).dim := by
  classical
  refine LinearMap.finrank_le_finrank_of_injective
    (f := ((LinearMap.proj i : Bs A τ →ₗ[R] (A (τ i)).carrier).domRestrict
      (supported A τ {i})).restrictScalars K) ?_
  intro x y hxy
  refine Subtype.ext (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    exact hxy
  · rw [(mem_supported A τ).mp x.2 j (by simpa using hj),
      (mem_supported A τ).mp y.2 j (by simpa using hj)]

end Copies

theorem hyperfinite_by_ranks : Statements.HyperfiniteByRanks.{u, v, w₁, w₂} := by
  intro K R _ _ _ _ _ M N hM hN hlim hHM η hη
  classical
  obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = η / 3 := ⟨_, rfl⟩
  have hη' : 0 < η' := by rw [hη'def]; positivity
  have hηη : η = 3 * η' := by rw [hη'def]; ring
  obtain ⟨t, L, A, hA, hlist⟩ := Hyperfinite.exists_list (K := K) hHM (η := η') hη'
  obtain ⟨a, ha1, haL⟩ : ∃ a : ℕ, 1 ≤ a ∧ L ≤ a := ⟨max 1 L, le_max_left _ _, le_max_right _ _⟩
  have hAa : ∀ c, (A c).dim ≤ a := fun c => (hA c).trans haL
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  let c₀ : ℕ := Nat.card (∀ c, Submodule K (A c).carrier)
  have hc₀ : Nat.card (∀ c, Submodule K (A c).carrier) ≤ Nat.card K ^ c₀ :=
    (Nat.lt_pow_self Finite.one_lt_card).le
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = η' / (2 * a) := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; exact div_pos hη' (mul_pos two_pos ha0)
  have hγa : 2 * γ * a = η' := by
    rw [hγdef]
    field_simp
  have hev : ∀ᶠ n in atTop, ∀ U : ∀ c, Submodule K (A c).carrier,
      |normRank (M n) (toMat (jointRankMat A U)) - normRank (N n) (toMat (jointRankMat A U))| < γ ∧
      |normRank (M n) (toMat (homRankMat A U)) - normRank (N n) (toMat (homRankMat A U))| < γ := by
    rw [Filter.eventually_all]
    intro U
    have h1 := (hlim (toMat (jointRankMat A U))).eventually (Metric.ball_mem_nhds (0 : ℝ) hγ)
    have h2 := (hlim (toMat (homRankMat A U))).eventually (Metric.ball_mem_nhds (0 : ℝ) hγ)
    filter_upwards [h1, h2] with n hn1 hn2
    rw [Real.dist_eq, sub_zero] at hn1 hn2
    exact ⟨hn1, hn2⟩
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = a * (t + 1 + c₀) / η' := ⟨_, rfl⟩
  let L' : ℕ := max L (max ⌈Cb⌉₊ ((Finset.range n₁).sup fun n => (N n).dim))
  refine ⟨L', ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hsmall : n < n₁ ∨ ((N n).dim : ℝ) < Cb
  · refine ⟨1, fun _ => ⊤, iSupIndep_single _, fun _ => ?_, ?_⟩
    · show finrank K ↥(⊤ : Submodule R (N n).carrier) ≤ L'
      rw [finrank_top_restrictScalars]
      rcases hsmall with h | h
      · exact (Finset.le_sup (f := fun n => (N n).dim) (Finset.mem_range.mpr h)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · have h' : (N n).dim ≤ ⌈Cb⌉₊ := by
          have := Nat.le_ceil Cb
          exact_mod_cast (le_of_lt (lt_of_lt_of_le h this))
        exact h'.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hsup : (⨆ _ : Fin 1, (⊤ : Submodule R (N n).carrier)) = ⊤ := iSup_const
      show (1 - η) * ((N n).dim : ℝ) ≤ finrank K ↥(⨆ _ : Fin 1, (⊤ : Submodule R (N n).carrier))
      rw [hsup, finrank_top_restrictScalars]
      have : (0 : ℝ) ≤ (N n).dim := by positivity
      unfold FinMod.dim at this ⊢
      nlinarith
  · push Not at hsmall
    obtain ⟨hn, hCb⟩ := hsmall
    obtain ⟨s, τ, j, hj, hjr⟩ := hlist (M n) ⟨n, rfl⟩
    have hMd : (0 : ℝ) < (M n).dim := by exact_mod_cast hM n
    have hNd : (0 : ℝ) < (N n).dim := by exact_mod_cast hN n
    obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = (N n).dim / (M n).dim := ⟨_, rfl⟩
    have hlam : 0 ≤ lam := by rw [hlamdef]; positivity
    have hlamM : lam * (M n).dim = (N n).dim := by rw [hlamdef]; exact div_mul_cancel₀ _ hMd.ne'
    let ms : Fin t → ℕ := fun c => ⌊lam * mult τ c⌋₊
    let τs : (Σ c, Fin (ms c)) → Fin t := Sigma.fst
    let β : ℕ := ⌈2 * γ * (N n).dim⌉₊
    have hβ : (β : ℝ) < 2 * γ * (N n).dim + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) hγ.le) hNd.le)
    have hker : finrank K (LinearMap.ker j) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hj]
      exact finrank_bot _ _
    have hsig : ∀ U : ∀ c, Submodule K (A c).carrier,
        sigmaU A τs U ≤ finrank K (jointImage A U (N n)) + β := by
      intro U
      obtain ⟨hjoint, hhom⟩ := hn₁ n hn U
      have h1 := sigmaU_le_finrank_ker_add A τ (M n) j U
      rw [hker, zero_add, sigmaU_eq_mult] at h1
      have hEM := finrank_jointImage_real A U (M n) (hM n)
      have hEN := finrank_jointImage_real A U (N n) (hN n)
      have h1' : (∑ c, (mult τ c : ℝ) * finrank K (U c)) ≤ finrank K (jointImage A U (M n)) := by
        exact_mod_cast h1
      have h2 : (sigmaU A τs U : ℝ) ≤ lam * ∑ c, (mult τ c : ℝ) * finrank K (U c) := by
        rw [sigmaU_sigma]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      have h3 : lam * (finrank K (jointImage A U (M n)) : ℝ) ≤
          finrank K (jointImage A U (N n)) + 2 * γ * (N n).dim := by
        rw [hEM, hEN, ← mul_assoc, hlamM]
        rw [abs_lt] at hjoint hhom
        nlinarith [hjoint.1, hjoint.2, hhom.1, hhom.2]
      have h4 : (sigmaU A τs U : ℝ) ≤ finrank K (jointImage A U (N n)) + β := by
        have := Nat.le_ceil (2 * γ * (N n).dim)
        nlinarith [mul_le_mul_of_nonneg_left h1' hlam]
      exact_mod_cast h4
    obtain ⟨S, F, hScard, hFinj⟩ := exists_map_supported_injective A τs (N n) β c₀ hc₀ hsig
    let e : Fin S.card ≃ ↥S := S.equivFin.symm
    refine ⟨S.card, fun k => (supported A τs {(e k).1}).map F,
      iSupIndep_map_supported_single A τs (N n) F S hFinj e, fun k => ?_, ?_⟩
    · calc finrank K ↥((supported A τs {(e k).1}).map F)
          ≤ finrank K ↥(supported A τs {(e k).1}) :=
            Submodule.finrank_map_le (F.restrictScalars K)
              ((supported A τs {(e k).1}).restrictScalars K)
        _ ≤ (A (τs (e k).1)).dim := finrank_supported_single_le A τs (e k).1
        _ ≤ L := hA _
        _ ≤ L' := le_max_left _ _
    · have hFi : Function.Injective (F.domRestrict (supported A τs S)) := by
        intro x y hxy
        have h := hFinj (x.1 - y.1) (Submodule.sub_mem _ x.2 y.2)
          (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
        exact Subtype.ext (sub_eq_zero.mp h)
      have hmapdim : finrank K ((supported A τs S).map F) = finrank K (supported A τs S) := by
        have eQ : supported A τs S ≃ₗ[R] (supported A τs S).map F :=
          (LinearEquiv.ofInjective _ hFi).trans
            (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
        exact (eQ.restrictScalars K).finrank_eq.symm
      have hsupdim := finrank_mono_restrictScalars (K := K) (map_supported_le_iSup A τs (N n) F S e)
      have hjB : finrank K (LinearMap.range j) = finrank K (Bs A τ) := by
        have := LinearMap.finrank_range_of_inj (f := j.restrictScalars K) hj
        rw [LinearMap.range_restrictScalars] at this
        exact this
      have hB1 : (1 - η') * (M n).dim ≤ ∑ c, (mult τ c : ℝ) * (A c).dim := by
        have := hjB ▸ hjr
        rw [finrank_Bs_eq] at this
        exact_mod_cast this
      have hB2 : (finrank K (Bs A τs) : ℝ) = ∑ c, (ms c : ℝ) * (A c).dim := by
        rw [finrank_Bs_sigma]
        push_cast
        rfl
      have hB3 : ∑ c, (ms c : ℝ) * (A c).dim ≥
          lam * ∑ c, (mult τ c : ℝ) * (A c).dim - t * a := by
        have hsum : ∑ c, ((ms c : ℝ) * (A c).dim) ≥
            ∑ c, (lam * (mult τ c : ℝ) * (A c).dim - a) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hfl : lam * mult τ c - 1 ≤ (ms c : ℝ) := (Nat.sub_one_lt_floor _).le
          have hd : ((A c).dim : ℝ) ≤ a := by exact_mod_cast hAa c
          have hd0 : (0 : ℝ) ≤ (A c).dim := by positivity
          nlinarith
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum
        rw [Finset.mul_sum]
        simp only [mul_assoc] at hsum ⊢
        linarith
      have hBs_le := finrank_Bs_le A τs S a hAa
      have hcard : ((Fintype.card (Σ c, Fin (ms c)) - S.card : ℕ) : ℝ) ≤ β + c₀ := by
        exact_mod_cast hScard
      have hBs_real : (finrank K (Bs A τs) : ℝ) ≤
          finrank K (supported A τs S) +
            ((Fintype.card (Σ c, Fin (ms c)) - S.card : ℕ) : ℝ) * a := by
        exact_mod_cast hBs_le
      have hCb_le : (a : ℝ) * (t + 1 + c₀) ≤ η' * (N n).dim := by
        have := hCb
        rw [hCbdef, div_le_iff₀ hη'] at this
        linarith
      have hfinal : (1 - η) * ((N n).dim : ℝ) ≤ finrank K (supported A τs S) := by
        have hl := mul_le_mul_of_nonneg_left hB1 hlam
        rw [← mul_assoc, mul_comm lam (1 - η'), mul_assoc, hlamM] at hl
        have h1 : ((Fintype.card (Σ c, Fin (ms c)) - S.card : ℕ) : ℝ) * a ≤ (β + c₀) * a :=
          mul_le_mul_of_nonneg_right hcard ha0.le
        have h2 : (β : ℝ) * a ≤ (2 * γ * (N n).dim + 1) * a :=
          mul_le_mul_of_nonneg_right hβ.le ha0.le
        have hγn : 2 * γ * (N n).dim * a = η' * (N n).dim := by rw [← hγa]; ring
        rw [hηη]
        nlinarith
      calc (1 - η) * ((N n).dim : ℝ) ≤ finrank K (supported A τs S) := hfinal
        _ = finrank K ((supported A τs S).map F) := by rw [hmapdim]
        _ ≤ _ := by exact_mod_cast hsupdim

end

end B0037
