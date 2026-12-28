module

public import B0174.Lattice.Tiling

@[expose] public section

namespace B0174

open Finset Module B0041

noncomputable section

theorem natAbs_floor_le {c s : ℝ} {B : ℕ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hs : |s| ≤ B) :
    (⌊c + s⌋).natAbs ≤ B := by
  rw [abs_le] at hs
  have h1 : (-(B : ℤ)) ≤ ⌊c + s⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have h2 : ⌊c + s⌋ ≤ (B : ℤ) := by
    have : ⌊c + s⌋ < (B : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  omega

theorem near_int_of_floor_ne_zero {c s θ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hs : |s| ≤ θ)
    (h : ⌊c + s⌋ ≠ 0) : ∃ n : ℤ, |c - n| ≤ θ := by
  rw [abs_le] at hs
  rcases lt_or_ge (c + s) 0 with hneg | hpos
  · exact ⟨0, by rw [Int.cast_zero, sub_zero, abs_le]; constructor <;> linarith⟩
  · have : 1 ≤ c + s := by
      by_contra hlt
      rw [not_le] at hlt
      exact h (Int.floor_eq_zero_iff.mpr ⟨hpos, hlt⟩)
    exact ⟨1, by rw [Int.cast_one, abs_le]; constructor <;> linarith⟩

theorem tilingData_of_basis {r q a p : ℕ} (Λ : AddSubgroup (Fin r → ℤ)) (θ η' : ℝ)
    (Bg : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ)) (g : Fin q ⊕ Fin a → Fin r → ℤ)
    (hg : ∀ x, Bg x = toReal (g x)) (M : ℕ) (hgM : ∀ x, nrm (g x) ≤ M) (B1 ℓ : ℕ) (hℓ : 0 < ℓ)
    (hB1 : 1 ≤ B1) (j : Fin a → Fin r)
    (hj : ∀ m x, Bg.repr (toReal (Pi.single (j m) 1)) x = if x = Sum.inr m then 1 / (ℓ : ℝ) else 0)
    (hcrH : ∀ i k, |Bg.repr (Pi.single i 1) (Sum.inl k)| ≤ B1)
    (hcrC : ∀ i m, |Bg.repr (Pi.single i 1) (Sum.inr m)| ≤ (B1 : ℝ) / ℓ)
    (hθD : (B1 : ℝ) / ℓ ≤ 1 / 8) (hη' : 24 * (a : ℝ) * ((B1 : ℝ) / ℓ) ≤ η')
    (hgH : ∀ k, g (Sum.inl k) ∈ Λ) (β : ℕ) (hgHβ : ∀ k, nrm (g (Sum.inl k)) ≤ β) (ρ : ℕ)
    (hρ : Fintype.card (Fin q ⊕ Fin a) * M + 1 + q * (B1 + 1) * β ≤ ρ)
    (φ : Fin p → (Fin r → ℤ) →+ ℝ) (hp : p ≤ r) (hφint : ∀ l ∈ Λ, ∀ k, ∃ n : ℤ, φ k l = n)
    (hφsurj : ∀ n : Fin p → ℤ, ∃ l ∈ Λ, ∀ k, φ k l = n k)
    (hφker : ∀ l ∈ Λ, (∀ k, φ k l = 0) → ∃ n : Fin q → ℤ, l = ∑ k, n k • g (Sum.inl k))
    (hφb : ∀ k j, φ j (g (Sum.inl k)) = 0)
    (hφsmall : ∀ k z, nrm z ≤ 2 * (Fintype.card (Fin q ⊕ Fin a) * M) + 1 → |φ k z| ≤ θ) :
    ∃ T : TilingData r Λ θ η', T.δ = Fintype.card (Fin q ⊕ Fin a) * M ∧ T.ρ = ρ := by
  classical
  set D := fundamentalDomain Bg (Fintype.card (Fin q ⊕ Fin a) * M) with hD
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hB1r : (1 : ℝ) ≤ B1 := by exact_mod_cast hB1
  have hinner : ∀ i, (((D.filter fun d => ¬ ((fun m => latticeFloor Bg (d + Pi.single i 1)
      (Sum.inr m)) = 0 ∧ ∀ k, (latticeFloor Bg (d + Pi.single i 1) (Sum.inl k)).natAbs ≤
        B1 + 1)).card : ℝ) ≤ η' * D.card) := by
    intro i
    set θD : ℝ := (B1 : ℝ) / (ℓ : ℝ) with hθDdef
    have hθD1 : 1 / (ℓ : ℝ) ≤ θD := div_le_div_of_nonneg_right hB1r hℓpos.le
    have hcoef : ∀ d x, latticeFloor Bg (d + Pi.single i 1) x =
        ⌊Bg.repr (toReal d) x + Bg.repr (Pi.single i 1) x⌋ := by
      intro d x
      rw [latticeFloor, toReal_add, toReal_single, map_add, Finsupp.add_apply]
    have hsub : (D.filter fun d => ¬ ((fun m => latticeFloor Bg (d + Pi.single i 1)
        (Sum.inr m)) = 0 ∧ ∀ k, (latticeFloor Bg (d + Pi.single i 1) (Sum.inl k)).natAbs ≤
          B1 + 1)) ⊆ univ.biUnion fun m : Fin a => D.filter fun d =>
            ∃ n : ℤ, |Bg.repr (toReal d) (Sum.inr m) - n| ≤ θD := by
      intro d hd
      obtain ⟨hdD, hnot⟩ := mem_filter.mp hd
      have hrep := (mem_filter.mp hdD).2
      by_cases hC : (fun m => latticeFloor Bg (d + Pi.single i 1) (Sum.inr m)) = 0
      · exfalso
        refine hnot ⟨hC, fun k => ?_⟩
        rw [hcoef]
        exact (natAbs_floor_le (hrep _).1 (hrep _).2 (hcrH i k)).trans (Nat.le_succ _)
      · obtain ⟨m, hm⟩ : ∃ m, latticeFloor Bg (d + Pi.single i 1) (Sum.inr m) ≠ 0 := by
          by_contra hall
          exact hC (funext fun m => by
            by_contra h0
            exact hall ⟨m, h0⟩)
        rw [hcoef] at hm
        exact mem_biUnion.mpr ⟨m, mem_univ _, mem_filter.mpr ⟨hdD,
          near_int_of_floor_ne_zero (hrep _).1 (hrep _).2 (hcrC i m) hm⟩⟩
    have hnear : ∀ m : Fin a, (((D.filter fun d =>
        ∃ n : ℤ, |Bg.repr (toReal d) (Sum.inr m) - n| ≤ θD).card : ℝ) ≤ 24 * θD * D.card) :=
      fun m => card_near_int_coord_le Bg g hg M hgM (Sum.inr m) (Pi.single (j m) 1) ℓ hℓ
        (hj m) θD hθD1 hθD
    calc (((D.filter fun d => ¬ ((fun m => latticeFloor Bg (d + Pi.single i 1)
          (Sum.inr m)) = 0 ∧ ∀ k, (latticeFloor Bg (d + Pi.single i 1) (Sum.inl k)).natAbs ≤
            B1 + 1)).card : ℝ))
        ≤ ((univ.biUnion fun m : Fin a => D.filter fun d =>
            ∃ n : ℤ, |Bg.repr (toReal d) (Sum.inr m) - n| ≤ θD).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ m : Fin a, ((D.filter fun d =>
            ∃ n : ℤ, |Bg.repr (toReal d) (Sum.inr m) - n| ≤ θD).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _m : Fin a, 24 * θD * D.card := sum_le_sum fun m _ => hnear m
      _ = 24 * a * θD * D.card := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ η' * D.card := mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg _)
  refine ⟨{
    q := q
    a := a
    p := p
    gH := fun k => g (Sum.inl k)
    gC := fun m => g (Sum.inr m)
    D := D
    red := latticeReduce Bg g
    coefH := fun z k => latticeFloor Bg z (Sum.inl k)
    coefC := fun z m => latticeFloor Bg z (Sum.inr m)
    φ := φ
    δ := Fintype.card (Fin q ⊕ Fin a) * M
    ρ := ρ
    B := B1 + 1
    β := β
    p_le := hp
    decomp := fun z => by
      conv_lhs => rw [latticeReduce_add Bg g z]
      rw [Fintype.sum_sum_type, add_assoc]
    red_mem := fun z => latticeReduce_mem Bg g hg M hgM z
    unique := fun d hd d' hd' n n' c c' h => by
      have h' : d + ∑ x, Sum.elim n c x • g x = d' + ∑ x, Sum.elim n' c' x • g x := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simpa [add_assoc] using h
      obtain ⟨hdd, hnc⟩ := eq_of_add_eq_add Bg g hg _ hd hd' _ _ h'
      exact ⟨hdd, funext fun k => congrFun hnc (Sum.inl k),
        funext fun m => congrFun hnc (Sum.inr m)⟩
    gH_mem := hgH
    gH_nrm := hgHβ
    D_nrm := fun d hd => mem_box.mp (mem_filter.mp hd).1
    inner := hinner
    radius := hρ
    φ_int := hφint
    φ_surj := hφsurj
    φ_ker := hφker
    φ_gH := hφb
    φ_small := hφsmall }, rfl, rfl⟩

theorem exists_tilingData (r N : ℕ) (hr : 1 ≤ r) (hN : 1 ≤ N) (Λ : AddSubgroup (Fin r → ℤ))
    (hΛ : ∀ i, ∃ m : ℕ, 0 < m ∧ (m : ℤ) • (Pi.single i 1 : Fin r → ℤ) ∈ Λ) :
    ∃ T : TilingData r Λ (1 / (72 * r * N)) (1 / (3 * N)),
      T.δ + T.ρ ≤ tileDiameter r N (scale r N (r + 1)) + tileRadius r N (scale r N (r + 1)) := by
  classical
  obtain ⟨t, htr, hstab⟩ := exists_stable_scale Λ (scale r N) (scale_mono r N hr)
  obtain ⟨R, hRdef⟩ : ∃ R, R = scale r N t := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hRdef]; exact one_le_scale r N t hr
  have hR' : scale r N (t + 1) = scaleStep r N R := by
    rw [hRdef]
    simp only [scale]
    rw [Function.iterate_succ_apply']
  have hRle : R ≤ scale r N (r + 1) := by rw [hRdef]; exact scale_mono r N hr (by omega)
  obtain ⟨q, v, hv, hvli, hvspan⟩ := exists_family_of_shortSpan Λ R
  obtain ⟨a, j, hqa, hli, htop⟩ := exists_completion (fun k => toReal (v k)) hvli
  obtain ⟨Bv, hBv, hBvj⟩ : ∃ Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ),
      (∀ k, Bv (Sum.inl k) = toReal (v k)) ∧ ∀ m, Bv (Sum.inr m) = Pi.single (j m) 1 :=
    ⟨Basis.mk hli htop.ge, fun k => by rw [Basis.mk_apply]; rfl,
      fun m => by rw [Basis.mk_apply]; rfl⟩
  obtain ⟨b, hbΛ, hbinr, hbnrm, hbtri, hbpos, hbgen⟩ := exists_triangular_basis Bv v hBv Λ R hv
  have hli2 := linearIndependent_triangular Bv j hBvj b hbinr hbtri hbpos
  have hqr : q ≤ r := by omega
  have har : a ≤ r := by omega
  have hcardι : Fintype.card (Fin q ⊕ Fin a) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hqa]
  have hcard : Fintype.card (Fin q ⊕ Fin a) = finrank ℝ (Fin r → ℝ) := by
    rw [hcardι, Module.finrank_fin_fun]
  obtain ⟨Bb, hBb⟩ : ∃ Bb : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ), ∀ x, Bb x =
      Sum.elim (fun k => toReal (b k)) (fun m => (Pi.single (j m) (1 : ℝ) : Fin r → ℝ)) x :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli2 hcard, fun x => by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank']⟩
  have hVspan : shortSpan Λ R = Submodule.span ℝ (Set.range fun k => Bv (Sum.inl k)) := by
    rw [← hvspan]
    congr 1
    ext y
    simp [hBv]
  have hbV : ∀ k, toReal (b k) ∈ shortSpan Λ R := by
    intro k
    rw [eq_sum_of_repr_inr_eq_zero Bv _ (hbinr k), hVspan]
    exact Submodule.sum_mem _ fun k' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k', rfl⟩)
  have hspanbV : Submodule.span ℝ (Set.range fun k => toReal (b k)) = shortSpan Λ R := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact hbV k
    · rw [← hvspan, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show toReal (v k) ∈ Submodule.span ℝ (Set.range fun k => toReal (b k))
      have hinr : ∀ m, Bv.repr (toReal (v k)) (Sum.inr m) = 0 := fun m => by
        rw [← hBv, Basis.repr_self, Finsupp.single_apply, ite_eq_right (by simp)]
      obtain ⟨n, hn⟩ := hbgen (v k) (hv k).1 hinr
      rw [hn, toReal_sum]
      exact Submodule.sum_mem _ fun k' _ => by
        rw [toReal_zsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k', rfl⟩)
  have hrR : 1 ≤ r * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcr : ∀ i x, |Bb.repr (Pi.single i 1) x| ≤ coordBound r R := by
    intro i x
    let e : Fin q ⊕ Fin a ≃ Fin r := finSumFinEquiv.trans (finCongr hqa)
    let u : Fin q ⊕ Fin a → Fin r → ℤ := Sum.elim b fun m => Pi.single (j m) 1
    have hu : ∀ x i, Bb x i = u x i := by
      intro x i
      rcases x with k | m
      · rw [hBb]
        rfl
      · rw [hBb]
        simp only [Sum.elim_inr, u]
        rw [← toReal_single]
        rfl
    have hubd : ∀ x i, |u x i| ≤ ((r * R : ℕ) : ℤ) := by
      intro x i
      rcases x with k | m
      · have h1 := (nrm_le_iff.mp (hbnrm k)) i
        simp only [Sum.elim_inl, u]
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1.trans (Nat.mul_le_mul_right R hqr)
      · simp only [Sum.elim_inr, u, Pi.single_apply]
        split_ifs <;> simp <;> omega
    have h := abs_repr_single_le e Bb u hu (r * R) hrR (fun x i => by exact_mod_cast hubd x i) i x
    unfold coordBound
    push_cast at h ⊢
    exact h
  have hB1 : 1 ≤ coordBound r R := one_le_coordBound r R hr hR1
  have hℓ : 1 ≤ tileLength r N R := by
    rw [tileLength]
    have : 1 ≤ 72 * r * N := Nat.succ_le_of_lt (by positivity)
    nlinarith
  have hℓpos : (0 : ℝ) < tileLength r N R := by exact_mod_cast hℓ
  have hℓ0 : (tileLength r N R : ℝ) ≠ 0 := hℓpos.ne'
  let w : Fin q ⊕ Fin a → ℝˣ := Sum.elim (fun _ => 1) fun _ => Units.mk0 _ hℓ0
  let g : Fin q ⊕ Fin a → Fin r → ℤ :=
    Sum.elim b fun m => Pi.single (j m) (tileLength r N R : ℤ)
  have hg : ∀ x, Bb.unitsSMul w x = toReal (g x) := by
    intro x
    rw [Basis.unitsSMul_apply, hBb]
    rcases x with k | m
    · simp [w, g]
    · ext i
      simp only [w, g, Sum.elim_inr, Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul,
        toReal_apply, Pi.single_apply]
      split_ifs <;> simp
  have hBg_inl : ∀ y k, (Bb.unitsSMul w).repr y (Sum.inl k) = Bb.repr y (Sum.inl k) := by
    intro y k
    rw [Basis.repr_unitsSMul]
    simp [w]
  have hBg_inr : ∀ y m, (Bb.unitsSMul w).repr y (Sum.inr m) =
      ((tileLength r N R : ℕ) : ℝ)⁻¹ * Bb.repr y (Sum.inr m) := by
    intro y m
    rw [Basis.repr_unitsSMul]
    simp [w, Units.smul_def]
  have hgM : ∀ x, nrm (g x) ≤ r * R + tileLength r N R := by
    intro x
    rcases x with k | m
    · exact (hbnrm k).trans ((Nat.mul_le_mul_right R hqr).trans (Nat.le_add_right _ _))
    · refine (nrm_single_le _ _).trans ?_
      simp
  have hℓB : (tileLength r N R : ℝ) = 72 * r * N * coordBound r R := by
    rw [tileLength]
    push_cast
    ring
  have hrN : (72 : ℝ) ≤ 72 * r * N := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hB1r : (1 : ℝ) ≤ coordBound r R := by exact_mod_cast hB1
  set G : ℝ := (scale r N (t + 1) : ℝ) - r * r * R with hG
  have hGval : G = 72 * r * N * (2 ^ r * r.factorial * r) * (2 * tileDiameter r N R + 1) + 1 := by
    rw [hG, hR', scaleStep]
    push_cast
    ring
  have hGpos : 0 < G := by rw [hGval]; positivity
  have hscale : ∀ l ∈ Λ, nrm l ≤ scale r N (t + 1) → toReal l ∈ shortSpan Λ R := by
    intro l hl hn
    have := toReal_mem_shortSpan Λ hl hn
    rwa [hstab, ← hRdef] at this
  have hGR : G + q * (r * R : ℕ) ≤ scale r N (t + 1) := by
    rw [hG]
    have : (q : ℝ) * (r * R : ℕ) ≤ r * r * R := by
      push_cast
      have : (q : ℝ) ≤ r := by exact_mod_cast hqr
      have h0 : (0 : ℝ) ≤ r * R := by positivity
      nlinarith
    linarith
  have hbnrm' : ∀ k, nrm (b k) ≤ r * R := fun k =>
    (hbnrm k).trans (Nat.mul_le_mul_right R hqr)
  obtain ⟨p, φ, hp, hφint, hφsurj, hφker, hφb, hφbd⟩ :=
    exists_functionals Λ hΛ q b (shortSpan Λ R) hspanbV (r * R) (scale r N (t + 1)) hbΛ hbnrm'
      hscale G hGpos hGR
  have hdiam : Fintype.card (Fin q ⊕ Fin a) * (r * R + tileLength r N R) = tileDiameter r N R := by
    rw [hcardι, tileDiameter]
  obtain ⟨T, hTδ, hTρ⟩ := tilingData_of_basis Λ (1 / (72 * r * N)) (1 / (3 * N)) (Bb.unitsSMul w) g
    hg (r * R + tileLength r N R) hgM (coordBound r R) (tileLength r N R) hℓ hB1 j
    (by
      intro m x
      have hbs : toReal (Pi.single (j m) (1 : ℤ)) = Bb (Sum.inr m) := by
        rw [toReal_single, hBb]
        rfl
      rcases x with k | m'
      · rw [hBg_inl, hbs, Basis.repr_self, Finsupp.single_apply, ite_eq_right (by simp),
          ite_eq_right (by simp)]
      · rw [hBg_inr, hbs, Basis.repr_self, Finsupp.single_apply]
        by_cases hmm : m' = m
        · subst hmm
          simp
        · rw [ite_eq_right (by simp [Ne.symm hmm]), ite_eq_right (by simp [hmm]), mul_zero])
    (fun i k => by rw [hBg_inl]; exact hcr i _)
    (fun i m => by
      rw [hBg_inr, abs_mul, abs_inv, abs_of_pos hℓpos, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hcr i _) (inv_nonneg.mpr hℓpos.le))
    (by
      rw [div_le_div_iff₀ hℓpos (by norm_num), hℓB]
      nlinarith [mul_le_mul_of_nonneg_right hrN (by linarith : (0 : ℝ) ≤ coordBound r R)])
    (by
      have har' : (a : ℝ) ≤ r := by exact_mod_cast har
      rw [hℓB]
      have hpos : (0 : ℝ) < 72 * r * N * coordBound r R := by positivity
      rw [show 24 * (a : ℝ) * ((coordBound r R : ℝ) / (72 * r * N * coordBound r R)) =
        a / (3 * r * N) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) < N := by exact_mod_cast hN
      nlinarith)
    hbΛ (r * R) hbnrm' (tileRadius r N R)
    (by
      rw [hdiam, tileRadius]
      have := Nat.mul_le_mul_right ((coordBound r R + 1) * (r * R)) hqr
      nlinarith)
    φ hp hφint hφsurj
    (fun l hl hk => hbgen l hl fun m => repr_mem_span_inl Bv _ (hVspan ▸ hφker l hl hk) m)
    hφb
    (by
      intro k z hz
      rw [hdiam] at hz
      refine (hφbd k z).trans ?_
      rw [div_le_div_iff₀ hGpos (by positivity), hGval]
      have hz' : (nrm z : ℝ) ≤ 2 * tileDiameter r N R + 1 := by exact_mod_cast hz
      have hC : (0 : ℝ) ≤ 2 ^ r * r.factorial * r := by positivity
      have h1 : (2 : ℝ) ^ r * r.factorial * r * nrm z ≤
          2 ^ r * r.factorial * r * (2 * tileDiameter r N R + 1) :=
        mul_le_mul_of_nonneg_left hz' hC
      have h2 : (0 : ℝ) ≤ 72 * r * N := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2])
  refine ⟨T, ?_⟩
  rw [hTδ, hTρ, hdiam]
  exact add_le_add (tileDiameter_mono r N hRle) (tileRadius_mono r N hRle)

end

end B0174
