module

public import B0120.GaussCirculant.BlockMap
public import B0120.GaussCirculant.TwistIntersection
public import B0120.NoncommutativeRank
public import Mathlib.NumberTheory.GaussSum

@[expose] public section

namespace B0120

open Module Matrix

section Quotient

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem map_mkQ_inf_map_mkQ {Z U : Submodule K V} (h : Z ≤ U) (W : Submodule K V) :
    W.map Z.mkQ ⊓ U.map Z.mkQ = (W ⊓ U).map Z.mkQ := by
  refine le_antisymm ?_ (Submodule.map_inf_le _)
  rintro _ ⟨⟨w, hw, rfl⟩, ⟨u, hu, hwu⟩⟩
  refine ⟨w, ⟨hw, ?_⟩, rfl⟩
  have huw : u - w ∈ Z := (Submodule.Quotient.eq Z).1 hwu
  have := Submodule.sub_mem U hu (h huw)
  rwa [sub_sub_cancel] at this

theorem finrank_map_mkQ_inf {Z U : Submodule K V} (h : Z ≤ U) (W : Submodule K V) :
    finrank K ↥(W.map Z.mkQ ⊓ U.map Z.mkQ) + finrank K ↥(W ⊓ Z) = finrank K ↥(W ⊓ U) := by
  rw [map_mkQ_inf_map_mkQ h, ← finrank_map_add_finrank_inf_ker Z.mkQ (W ⊓ U), Submodule.ker_mkQ,
    inf_assoc, inf_eq_right.2 h]

theorem finrank_map_mkQ_add {Z U : Submodule K V} (h : Z ≤ U) :
    finrank K ↥(U.map Z.mkQ) + finrank K Z = finrank K U := by
  rw [← finrank_map_add_finrank_inf_ker Z.mkQ U, Submodule.ker_mkQ, inf_eq_right.2 h]

theorem familyDegree_map_mkQ {ι : Type*} [Fintype ι] (W : ι → Submodule K V)
    {Z U : Submodule K V} (h : Z ≤ U) :
    familyDegree (fun i => (W i).map Z.mkQ) (U.map Z.mkQ) =
      familyDegree W U - familyDegree W Z := by
  unfold familyDegree
  rw [div_sub_div_same, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := finrank_map_mkQ_inf h (W i)
  rw [eq_sub_iff_add_eq]
  exact_mod_cast this

theorem familyDegree_add_le {ι : Type*} [Fintype ι] (W : ι → Submodule K V)
    (A B : Submodule K V) :
    familyDegree W A + familyDegree W B ≤ familyDegree W (A ⊔ B) + familyDegree W (A ⊓ B) := by
  unfold familyDegree
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  exact_mod_cast finrank_inf_add_finrank_inf_le (W i) A B

omit [FiniteDimensional K V] in
theorem familyDegree_top {ι : Type*} [Fintype ι] (W : ι → Submodule K V) :
    familyDegree W ⊤ = (∑ i, (finrank K ↥(W i) : ℝ)) / Fintype.card ι := by
  unfold familyDegree
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inf_top_eq]

end Quotient

section Units

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_units_eq {M : Type*} [AddCommMonoid M] (f : F → M) (h0 : f 0 = 0) :
    ∑ x : Fˣ, f x = ∑ a, f a := by
  rw [← Finset.sum_erase Finset.univ h0]
  refine Finset.sum_bij (fun x _ => (x : F))
    (fun x _ => Finset.mem_erase.2 ⟨x.ne_zero, Finset.mem_univ _⟩)
    (fun x _ y _ h => Units.ext h)
    (fun a ha => ⟨Units.mk0 a (Finset.ne_of_mem_erase ha), Finset.mem_univ _, rfl⟩)
    (fun x _ => rfl)

variable (K : Type*) [Field K]

def characterMatrix : Matrix Fˣ (MulChar F K) K := Matrix.of fun x γ => γ (x : F)

variable [Fintype (MulChar F K)]

theorem characterMatrix_mulVec_injective :
    Function.Injective (characterMatrix (F := F) K).mulVec := by
  classical
  have hinj : Function.Injective fun γ : MulChar F K => γ.toUnitHom := fun γ γ' h =>
    MulChar.ext fun u => by
      simpa only [MulChar.coe_toUnitHom] using congrArg (fun f : Fˣ →* Kˣ => (f u : K)) h
  intro c d hcd
  funext γ₀
  obtain ⟨a, ha⟩ := exists_dual_coefficients (fun γ : MulChar F K => γ.toUnitHom) hinj γ₀
  simp only [MulChar.coe_toUnitHom] at ha
  have key : ∀ v : MulChar F K → K, v γ₀ = ∑ x, a x * (characterMatrix K *ᵥ v) x := fun v => by
    calc v γ₀ = ∑ γ, (if γ = γ₀ then 1 else 0) * v γ := by simp
      _ = ∑ γ, (∑ x, a x * γ (x : F)) * v γ := by simp only [ha]
      _ = ∑ x, a x * ∑ γ, γ (x : F) * v γ := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = _ := rfl
  rw [key c, key d, hcd]

end Units

section Scaling

variable {F K X Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [AddCommGroup X]
  [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [Fintype (MulChar F K)]

omit [Fintype F] [DecidableEq F] [FiniteDimensional K Y] [Fintype (MulChar F K)] in
theorem twistMap_comp_eq_id (ψ : AddChar F K) {a b : F} (h : a + b = 0) :
    twistMap (V := Y) ψ a ∘ₗ twistMap ψ b = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun x => ?_
  simp only [LinearMap.comp_apply, twistMap_apply, LinearMap.id_apply, smul_smul,
    ← AddChar.map_add_eq_mul, ← add_mul, h, zero_mul, AddChar.map_zero_eq_one, one_smul]

omit [Fintype F] [DecidableEq F] [FiniteDimensional K Y] [Fintype (MulChar F K)] in
theorem twistMap_injective (ψ : AddChar F K) (a : F) :
    Function.Injective (twistMap (V := Y) ψ a) := fun v w h => by
  have hr : twistMap (V := Y) ψ (-a) ∘ₗ twistMap ψ a = LinearMap.id :=
    twistMap_comp_eq_id ψ (neg_add_cancel a)
  have := congrArg (twistMap (V := Y) ψ (-a)) h
  rwa [← LinearMap.comp_apply, hr, ← LinearMap.comp_apply, hr] at this

omit [Fintype F] [DecidableEq F] [FiniteDimensional K Y] [Fintype (MulChar F K)] in
theorem finrank_twist_swap (ψ : AddChar F K) (A B : Submodule K (Fˣ → Y)) :
    finrank K ↥(B.map (twistMap ψ (-1)) ⊓ A) = finrank K ↥(A.map (twistMap ψ 1) ⊓ B) := by
  have hl : twistMap (V := Y) ψ 1 ∘ₗ twistMap ψ (-1) = LinearMap.id :=
    twistMap_comp_eq_id ψ (add_neg_cancel 1)
  have hinj := twistMap_injective (Y := Y) ψ 1
  have e : (B.map (twistMap ψ (-1)) ⊓ A).map (twistMap ψ 1) = A.map (twistMap ψ 1) ⊓ B := by
    rw [Submodule.map_inf _ hinj, ← Submodule.map_comp, hl, Submodule.map_id, inf_comm]
  rw [← e, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]

omit [Fintype F] [DecidableEq F] [FiniteDimensional K Y] in
theorem scaling_blockMap_mem (c : Fˣ) (W : MulChar F K → Submodule K Y) :
    ((Submodule.pi Set.univ W).map (blockMap (characterMatrix K))).map
      (scaling (K := K) (V := Y) c : (Fˣ → Y) →ₗ[K] Fˣ → Y) ≤ (Submodule.pi Set.univ W).map
        (blockMap (characterMatrix K)) := by
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  refine ⟨fun γ => γ (c : F) • φ γ, ?_, ?_⟩
  · refine Submodule.mem_pi.2 fun γ _ => ?_
    exact Submodule.smul_mem _ _ ((Submodule.mem_pi.1 hφ) γ (Set.mem_univ γ))
  · funext x
    simp only [LinearEquiv.coe_coe, scaling_apply, blockMap_apply, characterMatrix, of_apply,
      smul_smul, Units.val_mul, map_mul]
    exact Finset.sum_congr rfl fun γ _ => by rw [mul_comm]

omit [FiniteDimensional K Y] [Fintype (MulChar F K)] in
theorem scaling_comap_mem (c : Fˣ) (R : MulChar F K → Submodule K Y) :
    ((Submodule.pi Set.univ R).comap (blockMap (characterMatrix K)ᵀ)).map
      (scaling (K := K) (V := Y) c : (Fˣ → Y) →ₗ[K] Fˣ → Y) ≤
        (Submodule.pi Set.univ R).comap (blockMap (characterMatrix K)ᵀ) := by
  rintro _ ⟨v, hv, rfl⟩
  have hv' : ∀ t, blockMap (characterMatrix K)ᵀ v t ∈ R t := fun t =>
    (Submodule.mem_pi.1 (Submodule.mem_comap.1 hv)) t (Set.mem_univ t)
  rw [Submodule.mem_comap, Submodule.mem_pi]
  intro t _
  have e : blockMap (characterMatrix K)ᵀ
      ((scaling (K := K) (V := Y) c : (Fˣ → Y) →ₗ[K] Fˣ → Y) v) t =
      t ((c⁻¹ : Fˣ) : F) • blockMap (characterMatrix K)ᵀ v t := by
    simp only [LinearEquiv.coe_coe, scaling_apply, blockMap_apply, transpose_apply,
      characterMatrix, of_apply, Finset.smul_sum, smul_smul]
    rw [← Equiv.sum_comp (Equiv.mulLeft c) (fun y : Fˣ => (t ((c⁻¹ : Fˣ) : F) * t (y : F)) • v y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_mulLeft, ← map_mul, ← Units.val_mul, inv_mul_cancel_left]
  rw [e]
  exact Submodule.smul_mem _ _ (hv' t)

end Scaling

section GaussBound

variable {F K X Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [AddCommGroup X]
  [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [Fintype (MulChar F K)]

theorem gaussCirculant_le_weighted {ψ : AddChar F K} (hψ : ψ ≠ 1)
    (hcard : Fintype.card (MulChar F K) = Fintype.card F - 1) (M : MulChar F K → X →ₗ[K] Y)
    {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hl2 : (Fintype.card F : ℝ) * l ^ 2 = 4 * a * b) :
    l * ncRank M ≤ (a * ∑ γ, (finrank K ↥(LinearMap.range (M γ)) : ℝ) +
      b * ∑ t, (finrank K ↥(LinearMap.range (∑ γ, gaussSum (t * γ) ψ • M γ)) : ℝ)) /
        ((Fintype.card F : ℝ) - 1) := by
  classical
  obtain ⟨W, hWd⟩ : ∃ W : MulChar F K → Submodule K Y, W = fun γ => LinearMap.range (M γ) :=
    ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : MulChar F K → X →ₗ[K] Y, N = fun t => ∑ γ, gaussSum (t * γ) ψ • M γ :=
    ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : MulChar F K → Submodule K Y, R = fun t => LinearMap.range (N t) :=
    ⟨_, rfl⟩
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hunits : Fintype.card Fˣ = Fintype.card (MulChar F K) := by
    rw [Fintype.card_units, hcard]
  have hn : (Fintype.card (MulChar F K) : ℝ) = Fintype.card F - 1 := by
    rw [hcard, Nat.cast_sub hq1, Nat.cast_one]
  have hnpos : (0 : ℝ) < Fintype.card F - 1 := by
    have : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq2
    linarith
  have hqpos : (0 : ℝ) < Fintype.card F := by linarith
  obtain ⟨f, hfd⟩ : ∃ f : Submodule K Y → ℝ, f = fun L => a * familyDegree W L +
      b * familyDegree R L - l * finrank K L := ⟨_, rfl⟩
  have hfin : (f '' {L | True}).Finite := by
    refine (((familyDegree_range_finite W).prod ((familyDegree_range_finite R).prod
      (Set.finite_le_nat (finrank K Y)))).image
        (fun p : ℝ × ℝ × ℕ => a * p.1 + b * p.2.1 - l * p.2.2)).subset ?_
    rintro _ ⟨L, -, rfl⟩
    exact ⟨(familyDegree W L, familyDegree R L, finrank K L),
      ⟨⟨L, rfl⟩, ⟨L, rfl⟩, Submodule.finrank_le L⟩, by rw [hfd]⟩
  have hsm : ∀ A B : Submodule K Y, True → True → f A + f B ≤ f (A ⊔ B) + f (A ⊓ B) := by
    intro A B _ _
    have h1 := mul_le_mul_of_nonneg_left (familyDegree_add_le W A B) ha.le
    have h2 := mul_le_mul_of_nonneg_left (familyDegree_add_le R A B) hb.le
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq A B
    have h3' : (finrank K ↥(A ⊔ B) : ℝ) + finrank K ↥(A ⊓ B) = finrank K A + finrank K B := by
      exact_mod_cast h3
    have h4 : l * finrank K ↥(A ⊔ B) + l * finrank K ↥(A ⊓ B) =
        l * finrank K A + l * finrank K B := by rw [← mul_add, ← mul_add, h3']
    rw [hfd]
    linarith
  obtain ⟨Z, -, hmax, -⟩ := exists_largest_maximiser (fun _ => True) f ⟨⊥, trivial⟩
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hfin hsm
  have hcomap : ∀ U' : Submodule K (Y ⧸ Z),
      Z ≤ U'.comap Z.mkQ ∧ (U'.comap Z.mkQ).map Z.mkQ = U' := fun U' =>
    ⟨fun z hz => by
      show Z.mkQ z ∈ U'
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Z).2 hz]
      exact U'.zero_mem,
     Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective Z) U'⟩
  obtain ⟨W', hW'd⟩ : ∃ W' : MulChar F K → Submodule K (Y ⧸ Z), W' = fun γ => (W γ).map Z.mkQ :=
    ⟨_, rfl⟩
  obtain ⟨R', hR'd⟩ : ∃ R' : MulChar F K → Submodule K (Y ⧸ Z), R' = fun t => (R t).map Z.mkQ :=
    ⟨_, rfl⟩
  have hdeg : ∀ (V₀ : MulChar F K → Submodule K Y) (U : Submodule K Y), Z ≤ U →
      familyDegree (fun γ => (V₀ γ).map Z.mkQ) (U.map Z.mkQ) =
        familyDegree V₀ U - familyDegree V₀ Z := fun V₀ U h => familyDegree_map_mkQ V₀ h
  have hst : ∀ U' : Submodule K (Y ⧸ Z),
      a * familyDegree W' U' + b * familyDegree R' U' ≤ l * finrank K U' := by
    intro U'
    obtain ⟨hZU, hU⟩ := hcomap U'
    have h1 := hdeg W _ hZU
    have h2 := hdeg R _ hZU
    have h3 := finrank_map_mkQ_add hZU
    rw [hU] at h1 h2 h3
    have h4 := hmax (U'.comap Z.mkQ) trivial
    rw [hfd] at h4
    have h3' : (finrank K U' : ℝ) + finrank K Z = finrank K ↥(U'.comap Z.mkQ) := by
      exact_mod_cast h3
    have h5 : l * (finrank K U' : ℝ) = l * finrank K ↥(U'.comap Z.mkQ) - l * finrank K Z := by
      rw [← mul_sub]; congr 1; linarith
    rw [hW'd, hR'd, h1, h2, h5]
    simp only at h4
    linarith
  have h0 : 0 ≤ a * familyDegree W Z + b * familyDegree R Z - l * finrank K Z := by
    have := hmax ⊥ trivial
    rw [hfd] at this
    simp only [familyDegree_bot, finrank_bot, Nat.cast_zero, mul_zero, sub_zero, add_zero]
      at this
    exact this
  have htop : (⊤ : Submodule K Y).map Z.mkQ = ⊤ := by
    rw [Submodule.map_top, Submodule.range_mkQ]
  have hw : familyDegree W' ⊤ = (∑ γ, (finrank K ↥(LinearMap.range (M γ)) : ℝ)) /
      ((Fintype.card F : ℝ) - 1) - familyDegree W Z := by
    have := hdeg W ⊤ le_top
    rw [htop, familyDegree_top W, hn] at this
    rw [hW'd, this, hWd]
  have hr : familyDegree R' ⊤ = (∑ t, (finrank K ↥(LinearMap.range
      (∑ γ, gaussSum (t * γ) ψ • M γ)) : ℝ)) / ((Fintype.card F : ℝ) - 1) -
        familyDegree R Z := by
    have := hdeg R ⊤ le_top
    rw [htop, familyDegree_top R, hn] at this
    rw [hR'd, this, hRd, hNd]
  obtain ⟨P, s, hP⟩ := exists_harderNarasimhanFiltration (familyDegree W')
    (familyDegree_range_finite W') (fun _ _ h => familyDegree_mono W' h)
  obtain ⟨Q, u, hQ⟩ := exists_harderNarasimhanFiltration (familyDegree R')
    (familyDegree_range_finite R') (fun _ _ h => familyDegree_mono R' h)
  have hE := characterMatrix_mulVec_injective (F := F) K
  have hET := transpose_mulVec_injective _ hE hunits
  obtain ⟨Yb, hYbd⟩ : ∃ Yb : Submodule K (Fˣ → Y ⧸ Z),
      Yb = (Submodule.pi Set.univ W').map (blockMap (characterMatrix K)) := ⟨_, rfl⟩
  obtain ⟨Hb, hHbd⟩ : ∃ Hb : Submodule K (Fˣ → Y ⧸ Z),
      Hb = (Submodule.pi Set.univ R').comap (blockMap (characterMatrix K)ᵀ) := ⟨_, rfl⟩
  have hYc : ∀ c : Fˣ,
      Yb.map (scaling (K := K) (V := Y ⧸ Z) c : (Fˣ → Y ⧸ Z) →ₗ[K] Fˣ → Y ⧸ Z) ≤ Yb :=
    fun c => by
    rw [hYbd]; exact scaling_blockMap_mem c W'
  have hHc : ∀ c : Fˣ,
      Hb.map (scaling (K := K) (V := Y ⧸ Z) c : (Fˣ → Y ⧸ Z) →ₗ[K] Fˣ → Y ⧸ Z) ≤ Hb :=
    fun c => by
    rw [hHbd]; exact scaling_comap_mem c R'
  have hY : ∀ U : Submodule K (Y ⧸ Z), finrank K ↥(Yb ⊓ Submodule.pi Set.univ (fun _ => U)) =
      ∑ γ, finrank K ↥(W' γ ⊓ U) := fun U => by
    rw [hYbd]; exact finrank_map_blockMap_inf _ hE hunits W' U
  have hH : ∀ U : Submodule K (Y ⧸ Z), finrank K ↥(Hb ⊓ Submodule.pi Set.univ (fun _ => U)) =
      ∑ t, finrank K ↥(R' t ⊓ U) := fun U => by
    rw [hHbd]; exact finrank_comap_blockMap_inf _ hET hunits.symm R' U
  have T1 := finrank_twist_inf_le_chainPairing hψ hunits.symm W' R' Yb Hb hYc hHc hY hH hP
    one_ne_zero
  have T2 := finrank_twist_inf_le_chainPairing hψ hunits.symm R' W' Hb Yb hHc hYc hH hY hQ
    (neg_ne_zero.2 one_ne_zero)
  rw [finrank_twist_swap ψ Yb Hb] at T2
  obtain ⟨I, hId⟩ : ∃ I : ℝ, I = finrank K ↥(Yb.map (twistMap ψ 1) ⊓ Hb) := ⟨_, rfl⟩
  rw [← hId] at T1 T2
  have hJ₁ : I / Fintype.card F ≤
      (∑ t, chainPairing P s (R' t)) / Fintype.card (MulChar F K) := by
    rw [hn, div_le_div_iff₀ hqpos hnpos]
    linarith
  have hJ₂ : I / Fintype.card F ≤
      (∑ γ, chainPairing Q u (W' γ)) / Fintype.card (MulChar F K) := by
    rw [hn, div_le_div_iff₀ hqpos hnpos]
    linarith
  have key := four_mul_le_of_semistable hP hQ ha.le hb.le hst hJ₁ hJ₂
  rw [hw, hr] at key
  have hν : (ncRank M : ℝ) ≤ finrank K Z + I := by
    obtain ⟨c', hc'd⟩ : ∃ c' : X →ₗ[K] (MulChar F K → Y ⧸ Z),
        c' = LinearMap.pi fun γ => Z.mkQ ∘ₗ M γ := ⟨_, rfl⟩
    have hgi : Function.Injective
        (twistMap (V := Y ⧸ Z) ψ 1 ∘ₗ blockMap (characterMatrix K)) := by
      rw [LinearMap.coe_comp]
      exact (twistMap_injective ψ 1).comp (blockMap_injective _ hE)
    have hrange : LinearMap.range ((twistMap ψ 1 ∘ₗ blockMap (characterMatrix K)) ∘ₗ c') ≤
        Yb.map (twistMap ψ 1) ⊓ Hb := by
      rintro _ ⟨x, rfl⟩
      have hmem : c' x ∈ Submodule.pi Set.univ W' := by
        rw [Submodule.mem_pi]
        intro γ _
        rw [hc'd, hW'd]
        show Z.mkQ (M γ x) ∈ (W γ).map Z.mkQ
        exact Submodule.mem_map_of_mem (by rw [hWd]; exact LinearMap.mem_range_self (M γ) x)
      refine ⟨?_, ?_⟩
      · rw [hYbd]
        exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hmem)
      · rw [hHbd]
        refine Submodule.mem_comap.2 (Submodule.mem_pi.2 fun t _ => ?_)
        have hgs : ∀ γ : MulChar F K, gaussSum (t * γ) ψ =
            ∑ y : Fˣ, t (y : F) * (ψ (1 * y) * γ (y : F)) := fun γ => by
          rw [gaussSum, ← sum_units_eq (fun a => (t * γ) a * ψ a) (by
            simp only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.map_nonunit t not_isUnit_zero,
              zero_mul])]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [MulChar.coeToFun_mul, Pi.mul_apply, one_mul]
          ring
        have hval : blockMap (characterMatrix K)ᵀ
            (((twistMap ψ 1 ∘ₗ blockMap (characterMatrix K)) ∘ₗ c') x) t = Z.mkQ (N t x) := by
          rw [hNd, hc'd]
          simp only [LinearMap.comp_apply, blockMap_apply, twistMap_apply, transpose_apply,
            characterMatrix, of_apply, LinearMap.pi_apply, LinearMap.sum_apply,
            LinearMap.smul_apply, map_sum, map_smul, hgs, Finset.sum_smul,
            Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
        rw [hval, hR'd, hRd]
        show Z.mkQ (N t x) ∈ (LinearMap.range (N t)).map Z.mkQ
        exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)
    have h1 : finrank K ↥(LinearMap.range c') ≤ finrank K ↥(Yb.map (twistMap ψ 1) ⊓ Hb) := by
      rw [(Submodule.equivMapOfInjective _ hgi _).finrank_eq, ← LinearMap.range_comp]
      exact Submodule.finrank_mono hrange
    have h2 := ncRank_le M (LinearMap.ker c')
    have h3 : (⨆ γ, (LinearMap.ker c').map (M γ)) ≤ Z := iSup_le fun γ => by
      rintro _ ⟨y, hy, rfl⟩
      have : c' y γ = 0 := by rw [LinearMap.mem_ker.1 hy, Pi.zero_apply]
      rw [hc'd] at this
      have h' : Z.mkQ (M γ y) = 0 := this
      exact (Submodule.Quotient.mk_eq_zero Z).1 (by rwa [Submodule.mkQ_apply] at h')
    have h4 := LinearMap.finrank_range_add_finrank_ker c'
    have h5 := Submodule.finrank_mono h3
    have : ncRank M ≤ finrank K Z + finrank K ↥(Yb.map (twistMap ψ 1) ⊓ Hb) := by omega
    rw [hId]
    exact_mod_cast this
  have e1 : 4 * a * b * (I / Fintype.card F) = l ^ 2 * I := by
    rw [← hl2]; field_simp
  have k1 : l * I ≤ a * ((∑ γ, (finrank K ↥(LinearMap.range (M γ)) : ℝ)) /
      ((Fintype.card F : ℝ) - 1) - familyDegree W Z) + b * ((∑ t, (finrank K ↥(LinearMap.range
        (∑ γ, gaussSum (t * γ) ψ • M γ)) : ℝ)) / ((Fintype.card F : ℝ) - 1) -
          familyDegree R Z) := by
    have : l * (l * I) ≤ l * (a * ((∑ γ, (finrank K ↥(LinearMap.range (M γ)) : ℝ)) /
      ((Fintype.card F : ℝ) - 1) - familyDegree W Z) + b * ((∑ t, (finrank K ↥(LinearMap.range
        (∑ γ, gaussSum (t * γ) ψ • M γ)) : ℝ)) / ((Fintype.card F : ℝ) - 1) -
          familyDegree R Z)) := by
      linarith [key, e1]
    exact le_of_mul_le_mul_left this hl
  have k2 := mul_le_mul_of_nonneg_left hν hl.le
  rw [add_div, mul_div_assoc, mul_div_assoc]
  linarith [k1, k2, h0]

end GaussBound

end B0120
