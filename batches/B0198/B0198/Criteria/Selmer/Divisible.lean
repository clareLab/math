module

public import B0198.Criteria.Selmer.Bounded
public import B0198.Criteria.Selmer.Lattices
public import B0198.Cohomology.Maps

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Arithmetic B0198.Twists NumberField Topology Filter

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) (a : SquareClass F)

abbrev localCharacter (v : Place F) : decomposition L v →* ℤˣ :=
  (quadraticCharacter L a).comp (decomposition L v).subtype

open scoped Classical in
abbrev localKummerCondition (v : Place F) :
    Submodule ℚ_[2] (H1 (localTwist L A.rep v (localCharacter a v))) :=
  if IsOld A.badPrimes v then A.localKummer v (localCharacter a v) else ⊥

theorem coboundary_identity (g h : Gal(L/F)) (x : Space (2 * A.dimension)) :
    twist A.rep (quadraticCharacter L a) (g * h) x - x =
      (twist A.rep (quadraticCharacter L a) g x - x) +
        twist A.rep (quadraticCharacter L a) g (twist A.rep (quadraticCharacter L a) h x - x) := by
  rw [twist_mul, map_sub]
  abel

def localCoboundary
    (hc : Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2)
    (v : Place F) (x : Space (2 * A.dimension)) :
    cocycles (localTwist L A.rep v (localCharacter a v)) :=
  ⟨fun d => twist A.rep (quadraticCharacter L a) d x - x,
    ((continuous_twist A.rep hc a x).sub continuous_const).comp continuous_subtype_val,
    fun g h => coboundary_identity A a g h x⟩

theorem mk_localCoboundary
    (hc : Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2)
    (v : Place F) (x : Space (2 * A.dimension)) :
    (Submodule.Quotient.mk (localCoboundary A a hc v x) : H1 _) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨x, fun g => rfl⟩

theorem coboundary_mem_primary
    (hc : Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2)
    (hT : IsStableLattice A.rep (A.lattice : Set (Space (2 * A.dimension))))
    (x : Space (2 * A.dimension)) :
    (fun g => twist A.rep (quadraticCharacter L a) g x - x) ∈ primarySelmerCocycles A a := by
  refine ⟨⟨isLocallyConstant_mk (isOpen_of_lattice hT.1)
    ((continuous_twist A.rep hc a x).sub continuous_const), fun g h => ?_⟩,
    fun v => ⟨0, ?_, x, fun d => ?_⟩⟩
  · beta_reduce
    rw [coboundary_identity]
    simp
  · rw [Submodule.Quotient.mk_zero]
    exact zero_mem _
  · simp

set_option maxHeartbeats 1000000 in
theorem mem_localKummerCondition
    (hT : IsStableLattice A.rep (A.lattice : Set (Space (2 * A.dimension))))
    (hfin : ∀ v, FiniteDimensional ℚ_[2] (A.localKummer v (localCharacter a v))) (v : Place F)
    (U : cocycles (localTwist L A.rep v (localCharacter a v)))
    (hU : ∀ k : ℕ, ∃ w : cocycles (localTwist L A.rep v (localCharacter a v)),
      Submodule.Quotient.mk w ∈ localKummerCondition A a v ∧ ∀ d,
        ((2 : ℚ_[2]) ^ k)⁻¹ • (U.1 d - (2 : ℚ_[2]) ^ k • w.1 d) ∈ A.lattice) :
    Submodule.Quotient.mk U ∈ localKummerCondition A a v := by
  classical
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have : FiniteDimensional ℚ_[2] (localKummerCondition A a v) := by
    unfold localKummerCondition
    by_cases hv : IsOld A.badPrimes v
    · rw [ite_eq_left hv]
      exact hfin v
    · rw [ite_eq_right hv]
      infer_instance
  set C := localKummerCondition A a v
  set r : H1 (localTwist L A.rep v (localCharacter a v)) := Submodule.Quotient.mk U
  by_contra hr
  let W := C ⊔ Submodule.span ℚ_[2] {r}
  have hrW : r ∈ W := Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hCW : ∀ y ∈ C, y ∈ W := fun y hy => Submodule.mem_sup_left hy
  have hnot : (⟨r, hrW⟩ : W) ∉ C.comap W.subtype := hr
  obtain ⟨ℓ, hℓr, hℓC⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hℓ0 : ∀ y (hy : y ∈ C), ℓ ⟨y, hCW y hy⟩ = 0 := by
    intro y hy
    have : ℓ ⟨y, hCW y hy⟩ ∈ (C.comap W.subtype).map ℓ := Submodule.mem_map_of_mem hy
    rwa [hℓC, Submodule.mem_bot] at this
  obtain ⟨c, hc⟩ := bounded_of_lattice hT.1
  obtain ⟨N, hN⟩ := exists_bound_of_integral _ _ c hc W ℓ
  have hpos : 0 < ‖ℓ ⟨r, hrW⟩‖ := norm_pos_iff.mpr hℓr
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (N / ‖ℓ ⟨r, hrW⟩‖) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨w, hw, hwT⟩ := hU k
  set q : ℚ_[2] := ((2 : ℚ_[2]) ^ k)⁻¹
  let c' : cocycles (localTwist L A.rep v (localCharacter a v)) :=
    q • (U - (2 : ℚ_[2]) ^ k • w)
  have hc' : (Submodule.Quotient.mk c' : H1 _) = q • r - Submodule.Quotient.mk w := by
    rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero k h2), one_smul]
  have hmem : (Submodule.Quotient.mk c' : H1 _) ∈ W := by
    rw [hc']
    exact W.sub_mem (W.smul_mem q hrW) (hCW _ hw)
  have hval := hN ⟨_, hmem⟩ c' rfl (fun d => by
    simp only [c', Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply]
    exact hwT d)
  have hsplit : (⟨_, hmem⟩ : W) = q • ⟨r, hrW⟩ - ⟨_, hCW _ hw⟩ := Subtype.ext hc'
  rw [hsplit, map_sub, map_smul, hℓ0 _ hw, sub_zero, norm_smul, norm_inv, norm_two_pow,
    inv_pow, inv_inv] at hval
  have := (div_lt_iff₀ hpos).1 hk
  linarith

set_option maxHeartbeats 1000000 in
theorem exists_rational_of_chain
    (hc : Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2)
    (hT : IsStableLattice A.rep (A.lattice : Set (Space (2 * A.dimension))))
    (hfin : ∀ v, FiniteDimensional ℚ_[2] (A.localKummer v (localCharacter a v)))
    (z : ℕ → primarySelmer A a) (hz : ∀ k, 2 • z (k + 1) = z k) :
    ∃ u : cocycles (twist A.rep (quadraticCharacter L a)),
      Submodule.Quotient.mk u ∈ selmer L A.rep A.badPrimes A.localKummer a ∧
      ∃ hu : u.1 ∈ primarySelmerCocycles A a,
        (QuotientAddGroup.mk ⟨u.1, hu⟩ : primarySelmer A a) = z 0 := by
  classical
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  set σ := twist A.rep (quadraticCharacter L a)
  obtain ⟨c0, hc0⟩ := bounded_of_lattice hT.1
  set c := max c0 1
  have hcpos : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcT : ∀ t ∈ A.lattice, ‖t‖ ≤ c := fun t ht => (hc0 t ht).trans (le_max_left _ _)
  have hclosed := isClosed_of_lattice hT.1
  have hopen := isOpen_of_lattice hT.1
  have hnorm : ∀ (k : ℕ) (x : Space (2 * A.dimension)),
      ((2 : ℚ_[2]) ^ k)⁻¹ • x ∈ A.lattice → ‖x‖ ≤ (2 : ℝ)⁻¹ ^ k * c := by
    intro k x hx
    have h1 := hcT _ hx
    rw [norm_smul, norm_inv, norm_two_pow, inv_pow, inv_inv] at h1
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith [mul_comm ((2 : ℝ) ^ k) ‖x‖]
  have hsmul : ∀ (j : ℕ) {x : Space (2 * A.dimension)}, x ∈ A.lattice →
      (2 : ℚ_[2]) ^ j • x ∈ A.lattice := fun j x hx =>
    smul_mem_of_lattice hT.1 (by
      rw [norm_two_pow]
      exact pow_le_one₀ (by norm_num) (by norm_num)) hx
  choose r hr using fun k => QuotientAddGroup.mk_surjective (z k)
  have hx : ∀ k, ∃ x, ∀ g, (2 • (r (k + 1)).1 - (r k).1) g - (σ g x - x) ∈ A.lattice := by
    intro k
    have h0 : (QuotientAddGroup.mk (2 • r (k + 1) - r k) : primarySelmer A a) = 0 := by
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, hr, hr, hz, sub_self]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact h0
  choose x hx using hx
  let s : ℕ → Space (2 * A.dimension) := fun k =>
    Nat.rec 0 (fun k sk => (2 : ℚ_[2])⁻¹ • (x k + sk)) k
  have hs0 : s 0 = 0 := rfl
  have hs : ∀ k, x k = (2 : ℚ_[2]) • s (k + 1) - s k := by
    intro k
    show x k = (2 : ℚ_[2]) • ((2 : ℚ_[2])⁻¹ • (x k + s k)) - s k
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul, add_sub_cancel_right]
  let y : ℕ → Gal(L/F) → Space (2 * A.dimension) := fun k g => (r k).1 g - (σ g (s k) - s k)
  have hyP : ∀ k, y k ∈ primarySelmerCocycles A a := fun k =>
    sub_mem (r k).2 (coboundary_mem_primary A a hc hT (s k))
  have hy2 : ∀ k g, (2 : ℚ_[2]) • y (k + 1) g - y k g ∈ A.lattice := by
    intro k g
    have h1 := hx k g
    rw [hs k, map_sub, map_smul] at h1
    convert h1 using 1
    simp only [y, Pi.sub_apply, Pi.add_apply, two_nsmul]
    module
  let U : ℕ → Gal(L/F) → Space (2 * A.dimension) := fun k g => (2 : ℚ_[2]) ^ k • y k g
  have hUstep : ∀ k g, ((2 : ℚ_[2]) ^ k)⁻¹ • (U (k + 1) g - U k g) ∈ A.lattice := by
    intro k g
    rw [show U (k + 1) g - U k g = (2 : ℚ_[2]) ^ k • ((2 : ℚ_[2]) • y (k + 1) g - y k g) by
      simp only [U, pow_succ, mul_smul, smul_sub], smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h2),
      one_smul]
    exact hy2 k g
  have htel : ∀ k j g, ((2 : ℚ_[2]) ^ k)⁻¹ • (U (k + j) g - U k g) ∈ A.lattice := by
    intro k j g
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hsmul j (hUstep (k + j) g)
      have e1 : (2 : ℚ_[2]) ^ j * ((2 : ℚ_[2]) ^ (k + j))⁻¹ = ((2 : ℚ_[2]) ^ k)⁻¹ := by
        rw [pow_add]
        field_simp
      rw [smul_smul, e1] at h1
      have e2 : ((2 : ℚ_[2]) ^ k)⁻¹ • (U (k + (j + 1)) g - U k g) =
          ((2 : ℚ_[2]) ^ k)⁻¹ • (U (k + j) g - U k g) +
            ((2 : ℚ_[2]) ^ k)⁻¹ • (U (k + j + 1) g - U (k + j) g) := by
        rw [← smul_add]
        congr 1
        abel_nf
      rw [e2]
      exact A.lattice.add_mem ih h1
  have hstep : ∀ g k, dist (U k g) (U (k + 1) g) ≤ c * (2 : ℝ)⁻¹ ^ k := by
    intro g k
    rw [dist_comm, dist_eq_norm, mul_comm c]
    exact hnorm k _ (hUstep k g)
  choose u hu using fun g =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ c (by norm_num) (hstep g))
  have htail : ∀ k g, ((2 : ℚ_[2]) ^ k)⁻¹ • (u g - U k g) ∈ A.lattice := by
    intro k g
    have hk' : Tendsto (fun j => k + j) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_add_left j k) tendsto_id
    have ht : Tendsto (fun j => ((2 : ℚ_[2]) ^ k)⁻¹ • (U (k + j) g - U k g)) atTop
        (𝓝 (((2 : ℚ_[2]) ^ k)⁻¹ • (u g - U k g))) :=
      (((hu g).comp hk').sub tendsto_const_nhds).const_smul _
    exact hclosed.mem_of_tendsto ht (Eventually.of_forall fun j => htel k j g)
  have hcontu : Continuous u := by
    refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (3 * c) by positivity)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    have hk2 := (lt_div_iff₀ (by positivity)).1 hk
    have hloc := (IsLocallyConstant.iff_eventually_eq _).1 (hyP k).1.1 g
    filter_upwards [hloc] with g' hg'
    have h1 : y k g' - y k g ∈ A.lattice := by
      have e : (y k g' : Space (2 * A.dimension) ⧸ A.lattice) = y k g := hg'
      have := (QuotientAddGroup.eq).1 e.symm
      convert this using 1
      abel
    have e : u g' - u g =
        (u g' - U k g') + (2 : ℚ_[2]) ^ k • (y k g' - y k g) - (u g - U k g) := by
      simp only [U, smul_sub]
      abel
    have b1 := hnorm k _ (htail k g')
    have b2 := hnorm k ((2 : ℚ_[2]) ^ k • (y k g' - y k g)) (by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h2), one_smul]
      exact h1)
    have b3 := hnorm k _ (htail k g)
    rw [dist_eq_norm, e]
    calc _ ≤ ‖(u g' - U k g') + (2 : ℚ_[2]) ^ k • (y k g' - y k g)‖ + ‖u g - U k g‖ :=
          norm_sub_le _ _
      _ ≤ ‖u g' - U k g'‖ + ‖(2 : ℚ_[2]) ^ k • (y k g' - y k g)‖ + ‖u g - U k g‖ := by
          gcongr
          exact norm_add_le _ _
      _ < ε := by nlinarith
  have hcoc : ∀ g h, u (g * h) = u g + σ g (u h) := by
    intro g h
    have hlim : Tendsto (fun k => U k (g * h) - U k g - σ g (U k h)) atTop
        (𝓝 (u (g * h) - u g - σ g (u h))) :=
      ((hu _).sub (hu _)).sub (((continuous_space (σ g)).tendsto _).comp (hu h))
    have hzero : Tendsto (fun k => U k (g * h) - U k g - σ g (U k h)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => hnorm k _ ?_) ?_
      · have e : ((2 : ℚ_[2]) ^ k)⁻¹ • (U k (g * h) - U k g - σ g (U k h)) =
            y k (g * h) - y k g - σ g (y k h) := by
          simp only [U, map_smul, ← smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h2),
            one_smul]
        rw [e]
        exact (hyP k).1.2 g h
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)).mul_const c
    have := tendsto_nhds_unique hlim hzero
    rw [sub_sub, sub_eq_zero] at this
    exact this
  let uc : cocycles σ := ⟨u, hcontu, hcoc⟩
  have hsel : Submodule.Quotient.mk uc ∈ selmer L A.rep A.badPrimes A.localKummer a := by
    refine (Submodule.mem_iInf _).2 fun v => Submodule.mem_comap.2 ?_
    refine mem_localKummerCondition A a hT hfin v
      (restriction (decomposition L v) σ _ (fun _ => rfl) uc) fun k => ?_
    obtain ⟨w, hw, x', hx'⟩ := (hyP k).2 v
    refine ⟨w + localCoboundary A a hc v x', ?_, fun d => ?_⟩
    · rw [Submodule.Quotient.mk_add, mk_localCoboundary, add_zero]
      exact hw
    · have e : ((2 : ℚ_[2]) ^ k)⁻¹ • (u d - (2 : ℚ_[2]) ^ k • (w.1 d + (σ d x' - x'))) =
          ((2 : ℚ_[2]) ^ k)⁻¹ • (u d - U k d) + (y k d - w.1 d - (σ d x' - x')) := by
        simp only [U, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero k h2),
          one_smul]
        abel
      exact e ▸ A.lattice.add_mem (htail k d) (hx' d)
  have huP : u ∈ primarySelmerCocycles A a := by
    refine ⟨⟨isLocallyConstant_mk hopen hcontu, fun g h => ?_⟩, fun v => ?_⟩
    · rw [hcoc]
      simp [σ]
    · refine ⟨restriction (decomposition L v) σ _ (fun _ => rfl) uc,
        Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hsel v), 0, fun d => ?_⟩
      show u d - u d - (σ d 0 - 0) ∈ A.lattice
      simp
  refine ⟨uc, hsel, huP, ?_⟩
  rw [← hr 0, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine ⟨0, fun g => ?_⟩
  have h0 := htail 0 g
  simp only [pow_zero, inv_one, one_smul, U, y, hs0, map_zero, sub_zero] at h0
  have := A.lattice.neg_mem h0
  convert this using 1
  simp
  abel

end B0198.Criteria
