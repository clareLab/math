module

public import B0198.Moment.Means.BoxAssembly
public import B0198.Arithmetic.LocalClasses
public import B0198.Arithmetic.DiscriminantSupport

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Finset Filter Topology
open NumberField

variable {D : Datum}

def cellSize (D : Datum) (X : ℕ) (c : ℤ) : ℤ :=
  ⌈2 * (Module.finrank ℚ D.F : ℝ) * Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (c + 1)⌉

theorem cellSize_pos (X : ℕ) (c : ℤ) : 0 < cellSize D X c := by
  have hn : (0 : ℝ) < Module.finrank ℚ D.F := by exact_mod_cast Module.finrank_pos
  have hρ : (0 : ℝ) < (1 + Real.exp (-bOf X)) ^ (c + 1) := zpow_pos (by positivity) _
  exact Int.ceil_pos.mpr (by positivity)

theorem paddedLength_cast (X : ℕ) (c : ℤ) :
    ((paddedLength D X c : ℕ) : ℝ) = (cellSize D X c : ℝ) := by
  have h := cellSize_pos (D := D) X c
  have e : paddedLength D X c = (cellSize D X c).toNat := by
    show max 1 (cellSize D X c).toNat = _
    exact max_eq_right (Nat.succ_le_of_lt (Int.lt_toNat.mpr (by exact_mod_cast h)))
  rw [e, ← Int.cast_natCast, Int.toNat_of_nonneg h.le]

theorem card_paddedAxis (X : ℕ) (c : ℤ) :
    Fintype.card (paddedAxis D X c).carrier = paddedLength D X c :=
  Fintype.card_fin _

theorem card_points_axisList (n : ℕ) (ax : Fin n → B0198.Sums.Axis) :
    Fintype.card (B0198.Sums.Points (axisList n ax)) = ∏ i, Fintype.card (ax i).carrier := by
  rw [← Fintype.card_pi]
  refine Fintype.card_of_bijective (f := pointValue n ax) ⟨fun x y h =>
    pointValue_injective n ax fun i => congrFun h i, fun f => ?_⟩
  obtain ⟨x, hx⟩ := pointValue_surjective n ax f
  exact ⟨x, funext hx⟩

def recordOf {k : ℕ} (x : FrameData D k) : Fin k ⊕ Bool → GridRecord D k
  | .inl i => x.1 i
  | .inr false => x.2.1
  | .inr true => x.2.2.1

theorem boxCount_cast (d : LowDatum D) (k X : ℕ) (x : FrameData D k) :
    (boxCount (mkFrame d k X x) : ℝ) = ∏ q, (cellSize D X (recordOf x q).1 : ℝ) := by
  have h : boxCount (mkFrame d k X x) = (∏ i, paddedLength D X (x.1 i).1) *
      paddedLength D X x.2.1.1 * paddedLength D X x.2.2.1.1 := by
    unfold boxCount
    rw [show (mkFrame d k X x).prefixAxes = axisList k (fun i => paddedAxis D X (x.1 i).1) from rfl,
      card_points_axisList,
      show Fintype.card (mkFrame d k X x).axisA.carrier = paddedLength D X x.2.1.1 from
        card_paddedAxis X _,
      show Fintype.card (mkFrame d k X x).axisB.carrier = paddedLength D X x.2.2.1.1 from
        card_paddedAxis X _]
    simp only [card_paddedAxis]
  rw [h, Fintype.prod_sum_type, Fintype.prod_bool]
  push_cast
  simp only [paddedLength_cast, recordOf]
  ring

theorem positionCell_inr {d : LowDatum D} {k X : ℕ} (x : FrameData D k) (q : Fin k ⊕ Bool) :
    (mkFrame d k X x).positionCell (.inr q) = (recordOf x q).1 := by
  rcases q with i | _ | _ <;> rfl

def cellSet (D : Datum) (X : ℕ) (c : ℤ) : Set (PrimeIdeal D.F) :=
  {p | p ∉ enlargedSet D ∧ Real.exp (bOf X ^ 8) < primeNorm p ∧ cellOf X p = c}

theorem cellSet_finite_le (X : ℕ) (c : ℤ) :
    (cellSet D X c).Finite ∧ ((cellSet D X c).ncard : ℝ) ≤ cellSize D X c := by
  set Y := Real.exp (Real.log (Real.log X) ^ 8) *
    (1 + Real.exp (-Real.log (Real.log X))) ^ (c + 1) with hYdef
  have hY : 0 ≤ Y := (mul_pos (Real.exp_pos _) (zpow_pos (by positivity) _)).le
  have hsub : cellSet D X c ⊆ {p : PrimeIdeal D.F | primeNorm p ≤ Y} := by
    intro p hp
    obtain ⟨-, hZ, hc⟩ := hp
    exact (norm_lt_of_cell (Real.exp_pos _)
      (by linarith [Real.exp_pos (-Real.log (Real.log X))]) hZ hc).le
  have hfin : {p : PrimeIdeal D.F | primeNorm p ≤ Y}.Finite := by
    rw [show {p : PrimeIdeal D.F | primeNorm p ≤ Y} = ↑(primesUpTo D.F Y) from
      Set.ext fun p => (mem_primesUpTo hY p).symm]
    exact Finset.finite_toSet _
  refine ⟨hfin.subset hsub, ?_⟩
  have h1 := Set.ncard_le_ncard hsub hfin
  have h2 := card_primes_le D.F Y hY
  have h3 : ((cellSet D X c).ncard : ℝ) ≤ 2 * Module.finrank ℚ D.F * Y :=
    (Nat.cast_le.mpr h1).trans h2
  refine h3.trans ((le_of_eq ?_).trans (Int.le_ceil _))
  rw [hYdef]
  unfold bOf
  ring

def baseSet (J : Finset (PrimeIdeal D.F)) : Set (SquareClass D.F) :=
  {β | oddSupport (enlargedSet D) β = ↑J}

theorem baseSet_localize_finite (hbig : Arith.IsEnlargedAll) (J : Finset (PrimeIdeal D.F))
    (ξ : LocalClasses (enlargedSet D)) :
    {β | β ∈ baseSet J ∧ localize (enlargedSet D) β = ξ}.Finite := by
  have hS : ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∈ p.asIdeal → p ∈ enlargedSet D :=
    fun p hp => (hbig D).1 (D.dyadic p hp)
  have hw : 0 < localWeight (enlargedSet D) ξ := by
    unfold localWeight
    exact inv_pos.mpr (Finset.prod_pos fun p _ => pow_pos (primeNorm_pos _) _)
  refine (finiteDiscriminantSublevels D.F
    ⌈(∏ p ∈ J, primeNorm p) / localWeight (enlargedSet D) ξ⌉₊).subset ?_
  rintro β ⟨hβ, hloc⟩
  obtain ⟨-, s, hs, he⟩ := discriminantSupport D.F (enlargedSet D) hS (Quotient.out β)
  have hβ' : (QuotientGroup.mk (Quotient.out β) : SquareClass D.F) = β := QuotientGroup.out_eq' β
  rw [hβ'] at he
  have hsJ : s = J := by
    ext p
    rw [hs p]
    have := congrArg (p ∈ ·) hβ
    simp only [eq_iff_iff] at this
    exact this
  rw [hsJ, hloc] at he
  show discriminantNorm β ≤ _
  have h' : (discriminantNorm β : ℝ) = (∏ p ∈ J, primeNorm p) / localWeight (enlargedSet D) ξ := by
    rw [← he, mul_div_assoc, div_self hw.ne', mul_one]
  exact_mod_cast h'.le.trans (Nat.le_ceil _)

theorem baseSet_finite (hbig : Arith.IsEnlargedAll) (J : Finset (PrimeIdeal D.F)) :
    (baseSet J).Finite := by
  have : Finite (LocalClasses (enlargedSet D)) := finiteLocalClasses D.F _
  refine (Set.finite_iUnion fun ξ : LocalClasses (enlargedSet D) =>
    baseSet_localize_finite hbig J ξ).subset fun β hβ => ?_
  exact Set.mem_iUnion.mpr ⟨localize (enlargedSet D) β, hβ, rfl⟩

theorem card_baseSet_le (hbig : Arith.IsEnlargedAll) {C' : ℝ}
    (hC' : ∀ (J : Finset (PrimeIdeal D.F)) (ξ : LocalClasses (enlargedSet D)),
      (({β | oddSupport (enlargedSet D) β = ↑J ∧ localize (enlargedSet D) β = ξ} :
        Set (SquareClass D.F)).ncard : ℝ) ≤ C')
    (J : Finset (PrimeIdeal D.F)) :
    ((baseSet_finite hbig J).toFinset.card : ℝ) ≤
      Nat.card (LocalClasses (enlargedSet D)) * C' := by
  classical
  have : Finite (LocalClasses (enlargedSet D)) := finiteLocalClasses D.F _
  have : Fintype (LocalClasses (enlargedSet D)) := Fintype.ofFinite _
  rw [card_eq_sum_card_fiberwise (f := localize (enlargedSet D)) (t := univ)
    (fun _ _ => mem_univ _), Nat.card_eq_fintype_card, ← card_univ]
  push_cast
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun ξ _ => ?_
  have e : ((((baseSet_finite hbig J).toFinset.filter fun β => localize (enlargedSet D) β = ξ) :
      Finset (SquareClass D.F)) : Set (SquareClass D.F)) =
        {β | oddSupport (enlargedSet D) β = ↑J ∧ localize (enlargedSet D) β = ξ} := by
    ext β
    simp [baseSet]
  rw [← Set.ncard_coe_finset, e]
  exact hC' J ξ

theorem card_frames_le (hbig : Arith.IsEnlargedAll) {k X : ℕ} {C' : ℝ}
    (hC' : ∀ (J : Finset (PrimeIdeal D.F)) (ξ : LocalClasses (enlargedSet D)),
      (({β | oddSupport (enlargedSet D) β = ↑J ∧ localize (enlargedSet D) β = ξ} :
        Set (SquareClass D.F)).ncard : ℝ) ≤ C')
    (small : Finset (PrimeIdeal D.F)) (cs : Finset ℤ) (r : Fin k ⊕ Bool → GridRecord D k)
    (A : Finset (FrameData D k)) (hr : ∀ x ∈ A, recordOf x = r)
    (h1 : ∀ x ∈ A, ∀ p ∈ x.2.2.2.1, primeNorm p ≤ Real.exp (bOf X ^ 8) → p ∈ small)
    (h2 : ∀ x ∈ A, ∀ p ∈ small, p ∈ x.2.2.2.1)
    (h3 : ∀ x ∈ A, ∀ p ∈ x.2.2.2.1, Real.exp (bOf X ^ 8) < primeNorm p → cellOf X p ∈ cs)
    (h4 : ∀ x ∈ A, ∀ c ∈ cs, ∃ p ∈ x.2.2.2.1, Real.exp (bOf X ^ 8) < primeNorm p ∧
      cellOf X p = c)
    (h5 : ∀ x ∈ A, ∀ p ∈ x.2.2.2.1, ∀ q ∈ x.2.2.2.1, Real.exp (bOf X ^ 8) < primeNorm p →
      Real.exp (bOf X ^ 8) < primeNorm q → cellOf X p = cellOf X q → p = q)
    (h6 : ∀ x ∈ A, oddSupport (enlargedSet D) x.2.2.2.2 = ↑x.2.2.2.1) :
    (A.card : ℝ) ≤ (∏ c ∈ cs, (cellSize D X c : ℝ)) *
      (Nat.card (LocalClasses (enlargedSet D)) * C') := by
  classical
  set Z := Real.exp (bOf X ^ 8)
  let g : FrameData D k → (c : {c // c ∈ cs}) → Option (PrimeIdeal D.F) := fun x c =>
    if h : ∃ p ∈ x.2.2.2.1, Z < primeNorm p ∧ cellOf X p = c.1 then some (Classical.choose h)
    else none
  have hg : ∀ x (c : {c // c ∈ cs}) (h : ∃ p ∈ x.2.2.2.1, Z < primeNorm p ∧ cellOf X p = c.1),
      g x c = some (Classical.choose h) := fun x c h => dite_eq_left h
  let J : ((c : {c // c ∈ cs}) → Option (PrimeIdeal D.F)) → Finset (PrimeIdeal D.F) :=
    fun f => small ∪ univ.biUnion fun c => (f c).toFinset
  have hJ : ∀ x ∈ A, J (g x) = x.2.2.2.1 := by
    intro x hx
    ext p
    simp only [J, mem_union, mem_biUnion, mem_univ, true_and, Option.mem_toFinset]
    constructor
    · rintro (hp | ⟨c, hc⟩)
      · exact h2 x hx p hp
      · have h : ∃ p ∈ x.2.2.2.1, Z < primeNorm p ∧ cellOf X p = c.1 := by
          by_contra hn
          have : g x c = none := dite_eq_right hn
          rw [this] at hc
          exact Option.not_mem_none _ hc
        rw [hg x c h, Option.mem_def, Option.some_inj] at hc
        rw [← hc]
        exact (Classical.choose_spec h).1
    · intro hp
      by_cases hn : primeNorm p ≤ Z
      · exact Or.inl (h1 x hx p hp hn)
      · have hZ : Z < primeNorm p := not_le.mp hn
        let c : {c // c ∈ cs} := ⟨cellOf X p, h3 x hx p hp hZ⟩
        have h : ∃ q ∈ x.2.2.2.1, Z < primeNorm q ∧ cellOf X q = c.1 := ⟨p, hp, hZ, rfl⟩
        refine Or.inr ⟨c, ?_⟩
        rw [hg x c h, Option.mem_def, Option.some_inj]
        obtain ⟨hq, hqZ, hqc⟩ := Classical.choose_spec h
        exact h5 x hx _ hq p hp hqZ hZ hqc
  have hfinC := fun c : {c // c ∈ cs} => (cellSet_finite_le (D := D) X c.1).1
  let T := (Fintype.piFinset fun c : {c // c ∈ cs} => (hfinC c).toFinset.image some).sigma
    fun f => (baseSet_finite hbig (J f)).toFinset
  have hmaps : Set.MapsTo (fun x : FrameData D k =>
      (⟨g x, x.2.2.2.2⟩ : Σ _ : ((c : {c // c ∈ cs}) → Option (PrimeIdeal D.F)),
        SquareClass D.F)) ↑A ↑T := by
    intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Fintype.mem_piFinset, mem_image,
      Set.Finite.mem_toFinset, T]
    refine ⟨fun c => ?_, ?_⟩
    · obtain ⟨p, hp, hpZ, hpc⟩ := h4 x hx c.1 c.2
      have h : ∃ p ∈ x.2.2.2.1, Z < primeNorm p ∧ cellOf X p = c.1 := ⟨p, hp, hpZ, hpc⟩
      refine ⟨Classical.choose h, ?_, (hg x c h).symm⟩
      obtain ⟨hq, hqZ, hqc⟩ := Classical.choose_spec h
      have hodd : Classical.choose h ∈ oddSupport (enlargedSet D) x.2.2.2.2 := by
        rw [h6 x hx]
        exact hq
      exact ⟨hodd.1, hqZ, hqc⟩
    · show oddSupport (enlargedSet D) x.2.2.2.2 = ↑(J (g x))
      rw [hJ x hx, h6 x hx]
  have hinj : Set.InjOn (fun x : FrameData D k =>
      (⟨g x, x.2.2.2.2⟩ : Σ _ : ((c : {c // c ∈ cs}) → Option (PrimeIdeal D.F)),
        SquareClass D.F)) ↑A := by
    intro x hx y hy e
    obtain ⟨e1, e2⟩ := Sigma.mk.inj e
    have e2' : x.2.2.2.2 = y.2.2.2.2 := eq_of_heq e2
    have e3 : x.2.2.2.1 = y.2.2.2.1 := by rw [← hJ x hx, ← hJ y hy, e1]
    have er : recordOf x = recordOf y := (hr x hx).trans (hr y hy).symm
    have ea : x.1 = y.1 := funext fun i => congrFun er (.inl i)
    have eb : x.2.1 = y.2.1 := congrFun er (.inr false)
    have ec : x.2.2.1 = y.2.2.1 := congrFun er (.inr true)
    exact Prod.ext ea (Prod.ext eb (Prod.ext ec (Prod.ext e3 e2')))
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [card_sigma] at hcard
  have hNC : 0 ≤ (Nat.card (LocalClasses (enlargedSet D)) : ℝ) * C' := by
    have := card_baseSet_le hbig hC' ∅
    exact le_trans (Nat.cast_nonneg _) this
  have hsum : (∑ f ∈ Fintype.piFinset fun c : {c // c ∈ cs} => (hfinC c).toFinset.image some,
      ((baseSet_finite hbig (J f)).toFinset.card : ℝ)) ≤
        ((Fintype.piFinset fun c : {c // c ∈ cs} => (hfinC c).toFinset.image some).card : ℝ) *
          (Nat.card (LocalClasses (enlargedSet D)) * C') := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun f _ => card_baseSet_le hbig hC' (J f)
  have hpi : ((Fintype.piFinset fun c : {c // c ∈ cs} => (hfinC c).toFinset.image some).card : ℝ)
      ≤ ∏ c ∈ cs, (cellSize D X c : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod, ← prod_coe_sort cs]
    refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun c _ => ?_
    rw [card_image_of_injective _ (Option.some_injective _),
      ← Set.ncard_eq_toFinset_card _ (hfinC c)]
    exact (cellSet_finite_le X c.1).2
  calc (A.card : ℝ) ≤ ∑ f ∈ Fintype.piFinset fun c : {c // c ∈ cs} =>
        (hfinC c).toFinset.image some, ((baseSet_finite hbig (J f)).toFinset.card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ _ := hsum
    _ ≤ _ := mul_le_mul_of_nonneg_right hpi hNC

end B0198.Moment.Means
