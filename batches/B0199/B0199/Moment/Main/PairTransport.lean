module

public import B0199.Moment.Main.PairRecords
public import B0199.Moment.Main.FibreRectangle

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

theorem sep_image_eq {α : Type} {f : α → α} {s : Set α} {P : α → Prop}
    (hP : ∀ x ∈ s, P (f x) ↔ P x) : {y ∈ f '' s | P y} = f '' {x ∈ s | P x} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (hP x hx).1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hPx⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (hP x hx).2 hPx⟩

theorem ncard_sep_image {α : Type} {f : α → α} {s : Set α} (hf : Set.InjOn f s) {P : α → Prop}
    (hP : ∀ x ∈ s, P (f x) ↔ P x) : {y ∈ f '' s | P y}.ncard = {x ∈ s | P x}.ncard := by
  rw [sep_image_eq hP, (hf.mono (Set.sep_subset s P)).ncard_image]

theorem isFirstPair_map {ι : Type} {key : ι → ℝ} {Bad Bad' : ι → ι → Prop} {f : ι → ι}
    (hBad : ∀ x y, Bad x y → Bad' (f x) (f y) ∧ key (f x) = key x ∧ key (f y) = key y)
    (hBad' : ∀ x' y', Bad' x' y' → ∃ x y, f x = x' ∧ f y = y' ∧ Bad x y)
    {i j : ι} (h : B0198.Moment.IsFirstPair key Bad i j) :
    B0198.Moment.IsFirstPair key Bad' (f i) (f j) := by
  obtain ⟨hlt, hbad, hmin⟩ := h
  obtain ⟨hb', hki, hkj⟩ := hBad i j hbad
  refine ⟨by rw [hki, hkj]; exact hlt, hb', fun i' j' hlt' hb'' => ?_⟩
  obtain ⟨x, y, rfl, rfl, hxy⟩ := hBad' i' j' hb''
  obtain ⟨-, hkx, hky⟩ := hBad x y hxy
  rw [hki, hkj, hkx, hky]
  rw [hkx, hky] at hlt'
  exact hmin x y hlt' hxy

section Regular

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem regularSet_iff {Ks : List (IntermediateField F L)} {Is : List (ℝ → ℝ × ℝ)}
    {C₀ w H : ℝ} {s : Set (PrimeIdeal F)} : RegularSet Ks Is C₀ w H s ↔
    (s.ncard : ℝ) ≤ C₀ * Real.log (Real.log H) ∧
    ({q ∈ s | primeNorm q ≤ Real.exp (Real.log (Real.log H) ^ 8)}.ncard : ℝ) ≤
      Real.log (Real.log H) ^ (1 / 10 : ℝ) ∧
    (∀ t : ℝ, ({q ∈ s | t ≤ logLevel H q ∧ logLevel H q ≤ t + w}.ncard : ℝ) ≤
      Real.log (Real.log H) ^ (1 / 5 : ℝ)) ∧
    (∀ q ∈ {q ∈ s | Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q},
      ∀ q' ∈ {q ∈ s | Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q}, q ≠ q' →
        cellIndex H q ≠ cellIndex H q') ∧
    (∏ᶠ q ∈ {q ∈ s | Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q},
        Real.exp (Real.log (Real.log H) ^ 8) *
          (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (cellIndex H q + 1)) *
      (∏ᶠ q ∈ {q ∈ s | primeNorm q ≤ Real.exp (Real.log (Real.log H) ^ 8)}, primeNorm q) ≤ H ∧
    ∀ K ∈ Ks, ∀ I ∈ Is,
      (({q ∈ {q ∈ s | Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q} |
        (I (Real.log (Real.log H))).1 ≤ logLevel H q ∧
          logLevel H q < (I (Real.log (Real.log H))).2 ∧ IsSplitIn K q}.ncard : ℕ) : ℝ) ≥
        ((I (Real.log (Real.log H))).2 - (I (Real.log (Real.log H))).1) /
          (8 * Module.finrank F K) :=
  Iff.rfl

theorem logLevel_of_large {H : ℝ} {q : PrimeIdeal F}
    (h : Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q) :
    logLevel H q = Real.log (Real.log (Real.exp (Real.log (Real.log H) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ cellIndex H q)) := by
  unfold logLevel
  exact ite_eq_right_iff.2 fun h' => absurd h' (not_le.2 h)

theorem regularSet_image {Ks : List (IntermediateField F L)} {Is : List (ℝ → ℝ × ℝ)}
    {C₀ w H : ℝ} {s : Set (PrimeIdeal F)} {f : PrimeIdeal F → PrimeIdeal F} (hf : Set.InjOn f s)
    (hsmall : ∀ x ∈ s, primeNorm x ≤ Real.exp (Real.log (Real.log H) ^ 8) → f x = x)
    (hlarge : ∀ x ∈ s, Real.exp (Real.log (Real.log H) ^ 8) < primeNorm x →
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm (f x) ∧ cellIndex H (f x) = cellIndex H x)
    (hsplit : ∀ x ∈ s, ∀ K ∈ Ks, IsSplitIn K (f x) ↔ IsSplitIn K x)
    (h : RegularSet Ks Is C₀ w H s) : RegularSet Ks Is C₀ w H (f '' s) := by
  rw [regularSet_iff] at h ⊢
  set Z := Real.exp (Real.log (Real.log H) ^ 8) with hZ
  have hsm : ∀ x ∈ s, primeNorm (f x) ≤ Z ↔ primeNorm x ≤ Z := fun x hx => by
    by_cases hx' : primeNorm x ≤ Z
    · rw [hsmall x hx hx']
    · have := (hlarge x hx (not_le.1 hx')).1
      exact ⟨fun h' => absurd h' (not_le.2 this), fun h' => absurd h' hx'⟩
  have hla : ∀ x ∈ s, Z < primeNorm (f x) ↔ Z < primeNorm x := fun x hx => by
    rw [← not_le, ← not_le, hsm x hx]
  have hll : ∀ x ∈ s, logLevel H (f x) = logLevel H x := fun x hx => by
    by_cases hx' : primeNorm x ≤ Z
    · rw [hsmall x hx hx']
    · obtain ⟨h1, h2⟩ := hlarge x hx (not_le.1 hx')
      rw [logLevel_of_large h1, logLevel_of_large (not_le.1 hx'), h2]
  have hLinj : Set.InjOn f {q ∈ s | Z < primeNorm q} := hf.mono fun x hx => hx.1
  have hLimg : {y ∈ f '' s | Z < primeNorm y} = f '' {q ∈ s | Z < primeNorm q} :=
    sep_image_eq hla
  have hSimg : {y ∈ f '' s | primeNorm y ≤ Z} = {q ∈ s | primeNorm q ≤ Z} := by
    rw [sep_image_eq hsm]
    calc f '' {q ∈ s | primeNorm q ≤ Z} = id '' {q ∈ s | primeNorm q ≤ Z} :=
          Set.image_congr fun x hx => hsmall x hx.1 hx.2
      _ = _ := Set.image_id _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, fun t => ?_, ?_, ?_, fun K hK I hI => ?_⟩
  · rw [hf.ncard_image]
    exact h1
  · rw [hSimg]
    exact h2
  · rw [ncard_sep_image hf fun x hx => by rw [hll x hx]]
    exact h3 t
  · rw [hLimg]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    rw [(hlarge x hx.1 hx.2).2, (hlarge x' hx'.1 hx'.2).2]
    exact h4 x hx x' hx' fun e => hne (congrArg f e)
  · rw [hLimg, hSimg, finprod_mem_image hLinj]
    refine le_of_eq_of_le ?_ h5
    congr 1
    exact finprod_mem_congr rfl fun x hx => by rw [(hlarge x hx.1 hx.2).2]
  · rw [hLimg, ncard_sep_image hLinj fun x hx => by
      rw [hll x hx.1, hsplit x hx.1 K hK]]
    exact h6 K hK I hI

theorem setNorm_le_of_regularSet {Ks : List (IntermediateField F L)} {Is : List (ℝ → ℝ × ℝ)}
    {C₀ w H : ℝ} {P : Finset (PrimeIdeal F)} (h : RegularSet Ks Is C₀ w H ↑P) :
    Arith.setNorm P ≤ H := by
  classical
  rw [regularSet_iff] at h
  have h5 := h.2.2.2.2.1
  set Z := Real.exp (Real.log (Real.log H) ^ 8)
  simp only [Finset.mem_coe] at h5
  rw [← Finset.coe_filter (fun q => Z < primeNorm q) P,
    ← Finset.coe_filter (fun q => primeNorm q ≤ Z) P, finprod_mem_coe_finset,
    finprod_mem_coe_finset] at h5
  refine le_trans ?_ h5
  unfold Arith.setNorm
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun q => Z < primeNorm q)]
  have e : P.filter (fun q => ¬ Z < primeNorm q) = P.filter (fun q => primeNorm q ≤ Z) :=
    Finset.filter_congr fun x _ => not_lt
  rw [e]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun x _ => zero_le_one.trans (B0198.Moment.one_le_primeNorm x))
    fun x _ => le_cellEnd H x) (Finset.prod_nonneg fun x _ =>
      zero_le_one.trans (B0198.Moment.one_le_primeNorm x))

end Regular

variable {D : Datum}

theorem smallPrimes_image {H : ℝ} {s : Set (PrimeIdeal D.F)} {f : PrimeIdeal D.F → PrimeIdeal D.F}
    (hsmall : ∀ x ∈ s, primeNorm x ≤ Real.exp (Real.log (Real.log H) ^ 8) → f x = x)
    (hlarge : ∀ x ∈ s, Real.exp (Real.log (Real.log H) ^ 8) < primeNorm x →
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm (f x)) :
    smallPrimes D H (f '' s) = smallPrimes D H s := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    by_cases hx' : primeNorm x ≤ Real.exp (Real.log (Real.log H) ^ 8)
    · rw [hsmall x hx hx'] at hy ⊢
      exact ⟨hx, hy⟩
    · exact absurd hy (not_le.2 (hlarge x hx (not_le.1 hx')))
  · rintro ⟨hy, hy'⟩
    exact ⟨⟨y, hy, hsmall y hy hy'⟩, hy'⟩

theorem smallRank_image {H : ℝ} {s : Set (PrimeIdeal D.F)} {f : PrimeIdeal D.F → PrimeIdeal D.F}
    (hsmall : ∀ x ∈ s, primeNorm x ≤ Real.exp (Real.log (Real.log H) ^ 8) → f x = x)
    (hlarge : ∀ x ∈ s, Real.exp (Real.log (Real.log H) ^ 8) < primeNorm x →
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm (f x))
    (hsplit : ∀ x ∈ s, Real.exp (Real.log (Real.log H) ^ 8) < primeNorm x →
      ∀ d' : LowDatum D, IsSplitIn (K1 d') (f x) ↔ IsSplitIn (K1 d') x)
    (htable : ∀ x ∈ s, Real.exp (Real.log (Real.log H) ^ 8) < primeNorm x →
      ∀ t ∈ s, primeNorm t ≤ Real.exp (Real.log (Real.log H) ^ 8) →
      ∀ (d' : LowDatum D) (v : Residue D d'.lattice 1),
        sectionV d' (f x) v (selPhi D t) = sectionV d' x v (selPhi D t))
    (h : SmallRank D H s) : SmallRank D H (f '' s) := by
  intro d' l h1 h2 t ht
  rw [smallPrimes_image hsmall hlarge] at h1 h2 ht
  refine h d' l h1 (fun i hi hsp v => ?_) t ht
  have hi' : f i ∈ largePrimesOf D H (f '' s) := ⟨⟨i, hi.1, rfl⟩, hlarge i hi.1 hi.2⟩
  have := h2 (f i) hi' ((hsplit i hi.1 hi.2 d').2 hsp) v
  rw [← this]
  exact finsum_mem_congr rfl fun t' ht' => by rw [htable i hi.1 hi.2 t' ht'.1 ht'.2]

end B0199.Moment.Main
