module

public import B0146.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

namespace B0146

open B0080 (HasPropertyT IsResidualChain)

noncomputable section

def mulLinearIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun z := u * z
  invFun z := u⁻¹ * z
  map_add' := mul_add u
  map_smul' c z := by
    simp only [smul_eq_mul, RingHom.id_apply]
    ring
  left_inv z := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) z
  right_inv z := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) z
  norm_map' z := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, hu, one_mul]

theorem mulLinearIsometry_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    mulLinearIsometry u hu z = u * z :=
  rfl

def characterRepresentation {G : Type*} [Group G] (χ : G →* ℂ) (hχ : ∀ g, ‖χ g‖ = 1) :
    G →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun g := mulLinearIsometry (χ g) (hχ g)
  map_one' := by
    ext z
    simp only [mulLinearIsometry_apply, map_one, one_mul, LinearIsometryEquiv.coe_one, id_eq]
  map_mul' g h := by
    ext z
    simp only [mulLinearIsometry_apply, map_mul, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, mul_assoc]

theorem hom_int_eq_one {G : Type} [Group G] (hT : HasPropertyT G)
    (ψ : G →* Multiplicative ℤ) : ψ = 1 := by
  obtain ⟨Q₀, κ, hκ, hprop⟩ := hT
  by_contra hne
  obtain ⟨g₀, hg₀⟩ : ∃ g, ψ g ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (MonoidHom.ext h)
  set d : ℤ := Multiplicative.toAdd (ψ g₀) with hd_def
  have hd : d ≠ 0 := by
    intro h
    apply hg₀
    rw [← ofAdd_toAdd (ψ g₀), ← hd_def, h, ofAdd_zero]
  set m : ℝ := ∑ q ∈ Q₀, |((Multiplicative.toAdd (ψ q) : ℤ) : ℝ)| + 1 with hm_def
  have hm : 0 < m := by
    have := Finset.sum_nonneg fun q (_ : q ∈ Q₀) => abs_nonneg
      ((Multiplicative.toAdd (ψ q) : ℤ) : ℝ)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max |(d : ℝ)| (2 * Real.pi * m / κ))
  have hdn : |(d : ℝ)| < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hκn : 2 * Real.pi * m / κ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (abs_nonneg _) hdn
  set θ : G → ℝ := fun g => 2 * Real.pi * ((Multiplicative.toAdd (ψ g) : ℤ) : ℝ) / n with hθ
  have hθmul : ∀ g h, θ (g * h) = θ g + θ h := by
    intro g h
    simp only [hθ, map_mul, toAdd_mul, Int.cast_add]
    ring
  let χ : G →* ℂ :=
    { toFun := fun g => Complex.exp (Complex.I * (θ g : ℂ))
      map_one' := by
        simp only [hθ, map_one, toAdd_one, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
          Complex.exp_zero]
      map_mul' := fun g h => by
        simp only [hθmul, Complex.ofReal_add, mul_add, Complex.exp_add] }
  have hχ : ∀ g, ‖χ g‖ = 1 := fun g => by
    show ‖Complex.exp (Complex.I * (θ g : ℂ))‖ = 1
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨η, hη, hinv⟩ := hprop ℂ (characterRepresentation χ hχ) 1 norm_one (by
    intro q hq
    show ‖χ q * 1 - 1‖ < κ
    rw [mul_one]
    calc ‖Complex.exp (Complex.I * (θ q : ℂ)) - 1‖ ≤ ‖θ q‖ :=
          Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = 2 * Real.pi * |((Multiplicative.toAdd (ψ q) : ℤ) : ℝ)| / n := by
          simp only [Real.norm_eq_abs, hθ]
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
            abs_of_pos hnpos]
      _ ≤ 2 * Real.pi * m / n := by
          have hle : |((Multiplicative.toAdd (ψ q) : ℤ) : ℝ)| ≤ m := by
            rw [hm_def]
            have := Finset.single_le_sum (f := fun q => |((Multiplicative.toAdd (ψ q) : ℤ) : ℝ)|)
              (fun q _ => abs_nonneg _) hq
            linarith
          gcongr
      _ < κ := by
          rw [div_lt_iff₀ hnpos]
          rw [div_lt_iff₀ hκ] at hκn
          linarith)
  have hg := hinv g₀
  have h1 : χ g₀ = 1 := by
    have e : χ g₀ * η = η := hg
    have e' : (χ g₀ - 1) * η = 0 := by rw [sub_mul, e, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_right hη)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hk' : θ g₀ = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hdk : (d : ℝ) = k * n := by
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    simp only [hθ] at hk'
    rw [div_eq_iff hnpos.ne', ← hd_def] at hk'
    apply mul_left_cancel₀ hpi.ne'
    linear_combination hk'
  have hdk' : d = k * n := by exact_mod_cast hdk
  rcases eq_or_ne k 0 with hk0 | hk0
  · exact hd (by rw [hdk', hk0, zero_mul])
  · have habs : (n : ℝ) ≤ |(d : ℝ)| := by
      rw [hdk, abs_mul, abs_of_pos hnpos]
      have : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk0
      exact le_mul_of_one_le_left hnpos.le this
    linarith

theorem exists_hom_int_ne_one {G : Type*} [Group G] [Group.FG G]
    (h : Infinite (Group.Abelianization G)) : ∃ ψ : G →* Multiplicative ℤ, ψ ≠ 1 := by
  have : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (Group.Abelianization.surjective_of G)
  obtain ⟨n, ι, _, p, hp, e, ⟨φ⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (G := Additive (Group.Abelianization G))
  rcases n with _ | n
  · exfalso
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have hfin : Finite ((Fin 0 →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) := by
      have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
        Finite.of_equiv _ (DFinsupp.equivFunOnFintype).symm
      infer_instance
    have : Finite (Group.Abelianization G) :=
      Finite.of_equiv _ (φ.symm.toEquiv.trans Additive.toMul)
    exact not_finite (Group.Abelianization G)
  · let ψ₀ : Additive (Group.Abelianization G) →+ ℤ :=
      (Finsupp.applyAddHom (0 : Fin (n + 1))).comp
        ((AddMonoidHom.fst _ _).comp φ.toAddMonoidHom)
    obtain ⟨x, hx⟩ := Group.Abelianization.surjective_of G
      (Additive.toMul (φ.symm (Finsupp.single 0 1, 0)))
    refine ⟨{ toFun := fun g =>
                Multiplicative.ofAdd (ψ₀ (Additive.ofMul (Group.Abelianization.of g)))
              map_one' := by simp
              map_mul' := fun g h => by simp [ofAdd_add] }, fun hψ => ?_⟩
    have h1 : ψ₀ (Additive.ofMul (Group.Abelianization.of x)) = 0 := by
      have := DFunLike.congr_fun hψ x
      simpa using this
    rw [hx, ofMul_toMul] at h1
    simp [ψ₀] at h1

theorem commutator_ne_top_of_isPGroup {R : Type*} [Group R] [Finite R] [Nontrivial R] {p : ℕ}
    [Fact p.Prime] (h : IsPGroup p R) : commutator R ≠ ⊤ := by
  intro hc
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp h.isNilpotent
  have hall : ∀ m, (⊤ : Subgroup R).lowerCentralSeries m = ⊤ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ, ih]
      exact hc
  rw [hall n] at hn
  obtain ⟨x, hx⟩ := exists_ne (1 : R)
  have hmem : x ∈ (⊥ : Subgroup R) := hn ▸ Subgroup.mem_top x
  exact hx (Subgroup.mem_bot.mp hmem)

theorem prime_le_card_abelianization {G : Type*} [Group G] [Finite (Group.Abelianization G)]
    {p : ℕ} (hp : p.Prime) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊤) {e : ℕ}
    (he : N.index = p ^ e) : p ≤ Nat.card (Group.Abelianization G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : N.FiniteIndex := ⟨by rw [he]; exact pow_ne_zero _ hp.ne_zero⟩
  have hcard : Nat.card (G ⧸ N) = p ^ e := he
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hN (Subgroup.index_eq_one.mp (by rw [he, pow_zero]))
  have : Nontrivial (G ⧸ N) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact Nat.one_lt_pow he0 hp.one_lt
  have hP : IsPGroup p (G ⧸ N) := IsPGroup.of_card hcard
  have hne := commutator_ne_top_of_isPGroup hP
  have hidx : (commutator (G ⧸ N)).index ∣ p ^ e := hcard ▸ (commutator (G ⧸ N)).index_dvd_card
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hidx
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hne (Subgroup.index_eq_one.mp (by rw [hf, pow_zero]))
  have hpidx : p ≤ (commutator (G ⧸ N)).index := by
    rw [hf]
    exact Nat.le_self_pow hf0 p
  have hsurj : Function.Surjective (Group.Abelianization.map (QuotientGroup.mk' N)) := by
    intro y
    obtain ⟨r, rfl⟩ := Group.Abelianization.surjective_of (G ⧸ N) y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N r
    exact ⟨Group.Abelianization.of g, Group.Abelianization.map_of _ g⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  exact hpidx.trans hle

theorem kazhdan_finite_abelianization (G : Type) [Group G] [Group.FG G] (hT : HasPropertyT G) :
    Finite (Group.Abelianization G) := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  obtain ⟨ψ, hψ⟩ := exists_hom_int_ne_one hfin
  exact hψ (hom_int_eq_one hT ψ)

theorem no_prime_uniform_kazhdan_extension : Statements.NoPrimeUniformKazhdanExtension := by
  rintro F _ hF hinf ⟨G, _, hfg, hT, hext⟩
  have hfin : Finite (Group.Abelianization G) := kazhdan_finite_abelianization G hT
  apply hinf
  refine (Set.finite_le_nat (Nat.card (Group.Abelianization G))).subset ?_
  rintro p ⟨hp, c, hc, hci⟩
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ ⊤ := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := exists_ne (1 : F)
    have hmem : x ∈ ⨅ j, c j := Subgroup.mem_iInf.mpr fun j => (h j).symm ▸ Subgroup.mem_top x
    rw [hc.2.2.2, Subgroup.mem_bot] at hmem
    exact hx hmem
  obtain ⟨ι, c', hc'N, hc'i, hc'c⟩ := hext p hp c hc hci
  have hne : c' j ≠ ⊤ := fun h => hj (by rw [← hc'c j, h, Subgroup.comap_top])
  have := hc'N j
  obtain ⟨e, he⟩ := hc'i j
  exact prime_le_card_abelianization hp (c' j) hne he

theorem isResidualChain_zmultiples {p : ℕ} (hp : p.Prime) :
    IsResidualChain (fun j => (AddSubgroup.zmultiples ((p : ℤ) ^ j)).toSubgroup) ∧
      ∀ j, ∃ e, (AddSubgroup.zmultiples ((p : ℤ) ^ j)).toSubgroup.index = p ^ e := by
  have hidx : ∀ j, (AddSubgroup.zmultiples ((p : ℤ) ^ j)).toSubgroup.index = p ^ j := by
    intro j
    rw [AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_pow, Int.natAbs_natCast]
  refine ⟨⟨fun j => ⟨fun n _ g => by rwa [mul_comm g n, mul_inv_cancel_right]⟩,
    fun j => ⟨by rw [hidx]; exact pow_ne_zero _ hp.ne_zero⟩, fun i j hij x hx => ?_, ?_⟩,
    fun j => ⟨j, hidx j⟩⟩
  · rw [Multiplicative.mem_toSubgroup, Int.mem_zmultiples_iff] at hx ⊢
    exact (pow_dvd_pow _ hij).trans hx
  · refine eq_bot_iff.mpr fun x hx => ?_
    rw [Subgroup.mem_bot]
    have hdvd : ∀ j, (p : ℤ) ^ j ∣ Multiplicative.toAdd x := fun j => by
      have := Subgroup.mem_iInf.mp hx j
      rwa [Multiplicative.mem_toSubgroup, Int.mem_zmultiples_iff] at this
    have h0 : Multiplicative.toAdd x = 0 := by
      refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd (Multiplicative.toAdd x).natAbs) ?_
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.lt_pow_self hp.one_lt
    rw [← ofAdd_toAdd x, h0, ofAdd_zero]

theorem no_prime_uniform_kazhdan_extension_int :
    ¬ ∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧
      ∀ p : ℕ, p.Prime → ∀ c : ℕ → Subgroup (Multiplicative ℤ), IsResidualChain c →
        (∀ j, ∃ e, (c j).index = p ^ e) →
          ∃ (ι : Multiplicative ℤ →* G) (c' : ℕ → Subgroup G), (∀ j, (c' j).Normal) ∧
            (∀ j, ∃ e, (c' j).index = p ^ e) ∧ ∀ j, (c' j).comap ι = c j := by
  refine no_prime_uniform_kazhdan_extension (Multiplicative ℤ) inferInstance ?_
  refine Nat.infinite_setOfPred_prime.mono fun p hp => ?_
  obtain ⟨hc, hi⟩ := isResidualChain_zmultiples hp
  exact ⟨hp, _, hc, hi⟩

end

end B0146
