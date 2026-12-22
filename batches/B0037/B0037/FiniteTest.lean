module

public import B0037.IsoList

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

section Close

theorem finrank_top_restrictScalars {M : Type*} [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower K R M] : finrank K ↥(⊤ : Submodule R M) = finrank K M :=
  (Submodule.topEquiv.restrictScalars K).finrank_eq

theorem epsClose_of_iso {ε : ℝ} (hε : 0 ≤ ε) (M N : FinMod.{u, v, w} K R)
    (e : M.carrier ≃ₗ[R] N.carrier) : EpsClose ε M N := by
  refine ⟨⊤, ⊤, ⟨Submodule.topEquiv.trans (e.trans Submodule.topEquiv.symm)⟩, ?_, ?_⟩
  · rw [finrank_top_restrictScalars]
    have : (0 : ℝ) ≤ M.dim := by positivity
    unfold FinMod.dim at this ⊢
    nlinarith
  · rw [finrank_top_restrictScalars]
    have : (0 : ℝ) ≤ N.dim := by positivity
    unfold FinMod.dim at this ⊢
    nlinarith

theorem epsClose_of_one_le {ε : ℝ} (hε : 1 ≤ ε) (M N : FinMod.{u, v, w} K R) :
    EpsClose ε M N := by
  refine ⟨⊥, ⊥, ⟨LinearEquiv.ofSubsingleton _ _⟩, ?_, ?_⟩
  · have : (0 : ℝ) ≤ M.dim := by positivity
    have h0 : (0 : ℝ) ≤ finrank K ↥(⊥ : Submodule R M.carrier) := by positivity
    nlinarith
  · have : (0 : ℝ) ≤ N.dim := by positivity
    have h0 : (0 : ℝ) ≤ finrank K ↥(⊥ : Submodule R N.carrier) := by positivity
    nlinarith

end Close

section Count

variable {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) {ι : Type*} [Fintype ι] (τ : ι → Fin t)

theorem finrank_Bs_le (S : Finset ι) (a : ℕ) (ha : ∀ c, (A c).dim ≤ a) :
    finrank K (Bs A τ) ≤ finrank K (supported A τ S) + (Fintype.card ι - S.card) * a := by
  classical
  let ρ : Bs A τ →ₗ[K] (∀ i : ↥(Sᶜ : Finset ι), (A (τ i.1)).carrier) :=
    LinearMap.pi fun i => LinearMap.proj (R := K) (φ := fun j => (A (τ j)).carrier) i.1
  have hker : LinearMap.ker ρ = (supported A τ S).restrictScalars K := by
    ext x
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_supported]
    constructor
    · intro h i hi
      have := congrFun h ⟨i, Finset.mem_compl.mpr hi⟩
      simpa [ρ] using this
    · intro h
      funext i
      simp [ρ, h i.1 (Finset.mem_compl.mp i.2)]
  have h1 := LinearMap.finrank_range_add_finrank_ker ρ
  have h2 : finrank K (LinearMap.range ρ) ≤ (Fintype.card ι - S.card) * a := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype]
    calc ∑ i : ↥(Sᶜ : Finset ι), finrank K (A (τ i.1)).carrier
        ≤ ∑ _i : ↥(Sᶜ : Finset ι), a := Finset.sum_le_sum fun i _ => ha _
      _ = (Fintype.card ι - S.card) * a := by simp [Finset.card_compl]
  rw [hker] at h1
  have h3 : finrank K ↥((supported A τ S).restrictScalars K) = finrank K ↥(supported A τ S) := rfl
  omega

end Count

section Tests

variable [Finite K] [FiniteDimensional K R] {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R)

theorem jointImage_close (U : ∀ c, Submodule K (A c).carrier) (M N : FinMod.{u, v, w} K R)
    (hM : 0 < M.dim) (hN : 0 < N.dim) {δ : ℝ}
    (hjoint : |normRank M (toMat (jointRankMat A U)) - normRank N (toMat (jointRankMat A U))| < δ)
    (hhom : |normRank M (toMat (homRankMat A U)) - normRank N (toMat (homRankMat A U))| < δ)
    (hmn : (M.dim : ℝ) - N.dim ≤ δ * N.dim) :
    (finrank K (jointImage A U M) : ℝ) ≤ finrank K (jointImage A U N) + 3 * δ * N.dim := by
  have hMd : (0 : ℝ) < M.dim := by exact_mod_cast hM
  have hNd : (0 : ℝ) < N.dim := by exact_mod_cast hN
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hjoint
  have hle : (finrank K (jointImage A U M) : ℝ) ≤ M.dim := by
    exact_mod_cast Submodule.finrank_le (jointImage A U M)
  have hEM := finrank_jointImage_real A U M hM
  have hEN := finrank_jointImage_real A U N hN
  rw [hEM] at hle ⊢
  rw [hEN]
  generalize normRank M (toMat (jointRankMat A U)) = pM at *
  generalize normRank M (toMat (homRankMat A U)) = qM at *
  generalize normRank N (toMat (jointRankMat A U)) = pN at *
  generalize normRank N (toMat (homRankMat A U)) = qN at *
  generalize (M.dim : ℝ) = m at *
  generalize (N.dim : ℝ) = n at *
  have he0 : 0 ≤ pM - qM := by
    have h0 : (0 : ℝ) ≤ (finrank K (jointImage A U M) : ℝ) := by positivity
    rw [hEM] at h0
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h0) hMd
  have he1 : pM - qM ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one]; exact hle) hMd
  rw [abs_lt] at hjoint hhom
  have hdiff : (pM - qM) - (pN - qN) ≤ 2 * δ := by linarith [hjoint.1, hjoint.2, hhom.1, hhom.2]
  have h3 : (m - n) * (pM - qM) ≤ δ * n := by
    rcases le_or_gt (m - n) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg he0).trans (mul_nonneg hδ.le hNd.le)
    · exact (mul_le_of_le_one_right hpos.le he1).trans hmn
  have h4 : n * ((pM - qM) - (pN - qN)) ≤ n * (2 * δ) := mul_le_mul_of_nonneg_left hdiff hNd.le
  linarith

theorem epsClose_of_dim_lt {n₀ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδn₀ : δ ≤ 1 / (2 * n₀)) (hn₀ : 0 < n₀)
    {ε : ℝ} (hε : 0 ≤ ε) (M N : FinMod.{u, v, w} K R) (hN : 0 < N.dim) (hsmall : N.dim < n₀)
    (hm1 : (1 - δ) * N.dim ≤ M.dim) (hm2 : (M.dim : ℝ) ≤ (1 + δ) * N.dim)
    (htest : ∀ d < n₀, ∀ C : Fin (finrank K R) → Matrix (Fin d) (Fin d) K,
      |normRank M (toMat (homMat (Module.finBasis K R) C)) -
        normRank N (toMat (homMat (Module.finBasis K R) C))| < δ) :
    EpsClose ε M N := by
  have hNd : (0 : ℝ) < N.dim := by exact_mod_cast hN
  have hn₀0 : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hNn : (N.dim : ℝ) < n₀ := by exact_mod_cast hsmall
  have hδn : δ * N.dim < 1 / 2 := by
    have h1 : δ * N.dim < δ * n₀ := mul_lt_mul_of_pos_left hNn hδ0
    have h2 : δ * (2 * n₀) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hδn₀ (mul_pos two_pos hn₀0).le
      rwa [div_mul_cancel₀ _ (mul_pos two_pos hn₀0).ne'] at this
    linarith
  have hdim : M.dim = N.dim := by
    have h1 : (M.dim : ℝ) < N.dim + 1 := by nlinarith
    have h2 : (N.dim : ℝ) < M.dim + 1 := by nlinarith
    have h1' : M.dim < N.dim + 1 := by exact_mod_cast h1
    have h2' : N.dim < M.dim + 1 := by exact_mod_cast h2
    omega
  obtain ⟨φ⟩ := iso_of_rank_eq (K := K) (Module.finBasis K R) (X := M.carrier) (Y := N.carrier)
    hdim (fun d hd C => by
      have hd' : d < n₀ := lt_of_le_of_lt (hdim ▸ hd) hsmall
      have h := htest d hd' C
      rw [normRank_toMat, normRank_toMat, hdim, ← sub_div, abs_div, Nat.abs_cast,
        div_lt_iff₀ hNd] at h
      have h' : |(rankOn K M.carrier (homMat (Module.finBasis K R) C) : ℝ) -
          (rankOn K N.carrier (homMat (Module.finBasis K R) C) : ℝ)| < 1 := by linarith
      rw [abs_lt] at h'
      obtain ⟨h1, h2⟩ := h'
      have h1' : rankOn K N.carrier (homMat (Module.finBasis K R) C) <
          rankOn K M.carrier (homMat (Module.finBasis K R) C) + 1 := by
        exact_mod_cast (by linarith : (rankOn K N.carrier (homMat (Module.finBasis K R) C) : ℝ) <
          rankOn K M.carrier (homMat (Module.finBasis K R) C) + 1)
      have h2' : rankOn K M.carrier (homMat (Module.finBasis K R) C) <
          rankOn K N.carrier (homMat (Module.finBasis K R) C) + 1 := by
        exact_mod_cast (by linarith : (rankOn K M.carrier (homMat (Module.finBasis K R) C) : ℝ) <
          rankOn K N.carrier (homMat (Module.finBasis K R) C) + 1)
      omega)
  exact epsClose_of_iso hε M N φ

theorem supported_dim_bounds {ε δ a c₀ m n dB dSupp β cc : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (ha0 : 0 < a) (hδ0 : 0 < δ) (hn : 0 < n) (hδ1 : δ ≤ 1 / 2) (haδ : a * δ ≤ ε / 24)
    (hδ24 : δ ≤ ε / 24) (hm1 : (1 - δ) * n ≤ m) (hc₀ : 8 * a * (c₀ + 1) ≤ ε * n)
    (hjr : (1 - ε / 4) * m ≤ dB) (hB : dB ≤ dSupp + cc * a) (hcc : cc ≤ β + c₀)
    (hβ : β < 3 * δ * n + 1) :
    (1 - ε) * m ≤ dSupp ∧ (1 - ε) * n ≤ dSupp := by
  have hnm : n ≤ 2 * m := by nlinarith
  have hεnm : ε * n ≤ ε * (2 * m) := mul_le_mul_of_nonneg_left hnm hε.le
  have h1 : cc * a ≤ (β + c₀) * a := mul_le_mul_of_nonneg_right hcc ha0.le
  have h2 : β * a ≤ (3 * δ * n + 1) * a := mul_le_mul_of_nonneg_right hβ.le ha0.le
  have h3 : a * δ * n ≤ ε / 24 * n := mul_le_mul_of_nonneg_right haδ hn.le
  have hP : (1 - 3 * ε / 4) * m ≤ dSupp := by linarith
  constructor
  · nlinarith
  · have hpos : 0 ≤ 1 - 3 * ε / 4 := by linarith
    have h4 := mul_le_mul_of_nonneg_left hm1 hpos
    have h5 : δ * n ≤ ε / 24 * n := mul_le_mul_of_nonneg_right hδ24 hn.le
    have h6 : 0 ≤ ε * δ * n := mul_nonneg (mul_nonneg hε.le hδ0.le) hn.le
    nlinarith

end Tests

theorem epsClose_of_normRank_close [Fintype K] [FiniteDimensional K R]
    {H : Set (FinMod.{u, v, w} K R)} (hH : Hyperfinite H) (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : ℕ) (T : Fin t → Mat R) (δ : ℝ), 0 < δ ∧ ∀ M ∈ H, ∀ N : FinMod.{u, v, w} K R,
      0 < N.dim → 1 - δ ≤ (M.dim : ℝ) / N.dim → (M.dim : ℝ) / N.dim ≤ 1 + δ →
      (∀ i, |normRank M (T i) - normRank N (T i)| < δ) → EpsClose ε M N := by
  classical
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact ⟨0, Fin.elim0, 1, one_pos, fun M _ N _ _ _ _ => epsClose_of_one_le hε1 M N⟩
  obtain ⟨t, L, A, hA, hlist⟩ := Hyperfinite.exists_list (K := K) hH (η := ε / 4) (by positivity)
  obtain ⟨a, ha1, haL⟩ : ∃ a : ℕ, 1 ≤ a ∧ L ≤ a := ⟨max 1 L, le_max_left _ _, le_max_right _ _⟩
  have hAa : ∀ c, (A c).dim ≤ a := fun c => (hA c).trans haL
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℕ, c₀ = Nat.card (∀ c, Submodule K (A c).carrier) := ⟨_, rfl⟩
  have hc₀ : Nat.card (∀ c, Submodule K (A c).carrier) ≤ Nat.card K ^ c₀ := by
    rw [hc₀def]
    exact (Nat.lt_pow_self Finite.one_lt_card).le
  obtain ⟨n₀, hn₀def⟩ : ∃ n₀ : ℕ, n₀ = ⌈8 * (a : ℝ) * ((c₀ : ℝ) + 1) / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hn₀pos : 0 < n₀ := by rw [hn₀def]; exact Nat.succ_pos _
  have hn₀ : 8 * (a : ℝ) * ((c₀ : ℝ) + 1) / ε ≤ n₀ := by
    have h1 := Nat.le_ceil (8 * (a : ℝ) * ((c₀ : ℝ) + 1) / ε)
    have h2 : ((⌈8 * (a : ℝ) * ((c₀ : ℝ) + 1) / ε⌉₊ : ℕ) : ℝ) ≤ (n₀ : ℝ) := by
      rw [hn₀def]
      exact_mod_cast Nat.le_succ _
    linarith
  have hn₀0 : (0 : ℝ) < n₀ := by exact_mod_cast hn₀pos
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / 2) (min (ε / (24 * a)) (1 / (2 * n₀))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min (by norm_num) (lt_min (div_pos hε (mul_pos (by norm_num) ha0))
      (div_pos one_pos (mul_pos two_pos hn₀0)))
  have hδ1 : δ ≤ 1 / 2 := by rw [hδdef]; exact min_le_left _ _
  have hδ2 : δ ≤ ε / (24 * a) := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ 1 / (2 * n₀) := by
    rw [hδdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hδ24 : δ ≤ ε / 24 := hδ2.trans (div_le_div_of_nonneg_left hε.le (by norm_num)
    (by linarith))
  have haδ : (a : ℝ) * δ ≤ ε / 24 := by
    calc (a : ℝ) * δ ≤ a * (ε / (24 * a)) := mul_le_mul_of_nonneg_left hδ2 ha0.le
      _ = ε / 24 := by
        rw [mul_div_assoc', mul_comm (24 : ℝ) a, mul_div_mul_left _ _ ha0.ne']
  let TestIdx := ((∀ c, Submodule K (A c).carrier) × Bool) ⊕
    (Σ d : Fin n₀, (Fin (finrank K R) → Matrix (Fin d) (Fin d) K))
  let _ : Fintype TestIdx := Fintype.ofFinite _
  let test : TestIdx → Mat R := Sum.elim
    (fun p => if p.2 then toMat (jointRankMat A p.1) else toMat (homRankMat A p.1))
    (fun dc => toMat (homMat (Module.finBasis K R) dc.2))
  let e := Fintype.equivFin TestIdx
  refine ⟨Fintype.card TestIdx, fun i => test (e.symm i), δ, hδ0, ?_⟩
  intro M hM N hN hr1 hr2 hT
  have htest : ∀ x, |normRank M (test x) - normRank N (test x)| < δ := fun x => by
    simpa using hT (e x)
  have hNd : (0 : ℝ) < N.dim := by exact_mod_cast hN
  have hm1 : (1 - δ) * N.dim ≤ M.dim := by rwa [le_div_iff₀ hNd] at hr1
  have hm2 : (M.dim : ℝ) ≤ (1 + δ) * N.dim := by rwa [div_le_iff₀ hNd] at hr2
  have hMd : (0 : ℝ) < M.dim := by nlinarith
  rcases lt_or_ge N.dim n₀ with hsmall | hlarge
  · exact epsClose_of_dim_lt hδ0 hδ3 hn₀pos hε.le M N hN hsmall hm1 hm2 fun d hd C =>
      htest (Sum.inr ⟨⟨d, hd⟩, C⟩)
  · obtain ⟨s, τ, j, hj, hjr⟩ := hlist M hM
    have hNl : (n₀ : ℝ) ≤ N.dim := by exact_mod_cast hlarge
    have hker : finrank K (LinearMap.ker j) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hj]
      exact finrank_bot _ _
    obtain ⟨β, hβdef⟩ : ∃ β : ℕ, β = ⌈3 * δ * N.dim⌉₊ := ⟨_, rfl⟩
    have hβ : (β : ℝ) < 3 * δ * N.dim + 1 := by
      rw [hβdef]
      exact Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) hδ0.le) hNd.le)
    have hβ' : 3 * δ * (N.dim : ℝ) ≤ β := by rw [hβdef]; exact Nat.le_ceil _
    have hsig : ∀ U : ∀ c, Submodule K (A c).carrier,
        sigmaU A τ U ≤ finrank K (jointImage A U N) + β := by
      intro U
      have h1 := sigmaU_le_finrank_ker_add A τ M j U
      rw [hker, zero_add] at h1
      have h2 := jointImage_close A U M N (by exact_mod_cast hMd) hN
        (by simpa [test] using htest (Sum.inl (U, true)))
        (by simpa [test] using htest (Sum.inl (U, false))) (by linarith)
      have h1' : (sigmaU A τ U : ℝ) ≤ finrank K (jointImage A U M) := by exact_mod_cast h1
      have h3 : (sigmaU A τ U : ℝ) ≤ finrank K (jointImage A U N) + β := by linarith
      exact_mod_cast h3
    obtain ⟨S, F, hScard, hFinj⟩ := exists_map_supported_injective A τ N β c₀ hc₀ hsig
    have hFi : Function.Injective (F.domRestrict (supported A τ S)) := by
      intro x y hxy
      have h := hFinj (x.1 - y.1) (Submodule.sub_mem _ x.2 y.2)
        (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
      exact Subtype.ext (sub_eq_zero.mp h)
    have eP : supported A τ S ≃ₗ[R] (supported A τ S).map j :=
      Submodule.equivMapOfInjective j hj (supported A τ S)
    have eQ : supported A τ S ≃ₗ[R] (supported A τ S).map F :=
      (LinearEquiv.ofInjective _ hFi).trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
    have hPdim : finrank K ((supported A τ S).map j) = finrank K (supported A τ S) :=
      (eP.restrictScalars K).finrank_eq.symm
    have hQdim : finrank K ((supported A τ S).map F) = finrank K (supported A τ S) :=
      (eQ.restrictScalars K).finrank_eq.symm
    have hjB : finrank K (LinearMap.range j) = finrank K (Bs A τ) := by
      have := LinearMap.finrank_range_of_inj (f := j.restrictScalars K) hj
      rw [LinearMap.range_restrictScalars] at this
      exact this
    have hcard : ((Fintype.card (Fin s) - S.card : ℕ) : ℝ) ≤ β + c₀ := by exact_mod_cast hScard
    have hB : (finrank K (Bs A τ) : ℝ) ≤
        finrank K (supported A τ S) + ((Fintype.card (Fin s) - S.card : ℕ) : ℝ) * a := by
      exact_mod_cast finrank_Bs_le A τ S a hAa
    have hjr' : (1 - ε / 4) * M.dim ≤ (finrank K (Bs A τ) : ℝ) := hjB ▸ hjr
    have hc₀' : 8 * (a : ℝ) * (c₀ + 1) ≤ ε * N.dim := by
      have h := (div_le_iff₀ hε).mp hn₀
      nlinarith
    obtain ⟨hPM, hPN⟩ :=
      supported_dim_bounds hε hε1 ha0 hδ0 hNd hδ1 haδ hδ24 hm1 hc₀' hjr' hB hcard hβ
    refine ⟨(supported A τ S).map j, (supported A τ S).map F, ⟨eP.symm.trans eQ⟩, ?_, ?_⟩
    · rw [hPdim]
      exact hPM
    · rw [hQdim]
      exact hPN

end

end B0037
