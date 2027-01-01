module

public import B0199.Moment.Cube.FirstEligibleChoice

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

theorem ncard_sep_eq {α β : Type} {f : α → β} {s : Set α} {s' : Set β} (hf : Set.BijOn f s s')
    {P : α → Prop} {P' : β → Prop} (hP : ∀ q ∈ s, P q ↔ P' (f q)) :
    {q ∈ s | P q}.ncard = {q ∈ s' | P' q}.ncard := by
  have himg : f '' {q ∈ s | P q} = {q ∈ s' | P' q} := by
    ext y
    constructor
    · rintro ⟨q, ⟨hq, hPq⟩, rfl⟩
      exact ⟨hf.mapsTo hq, (hP q hq).mp hPq⟩
    · rintro ⟨hy, hPy⟩
      obtain ⟨q, hq, rfl⟩ := hf.surjOn hy
      exact ⟨q, ⟨hq, (hP q hq).mpr hPy⟩, rfl⟩
  rw [← himg]
  exact ((hf.injOn.mono fun q (hq : q ∈ {q ∈ s | P q}) => hq.1).ncard_image).symm

theorem finprod_sep_eq {α β M : Type} [CommMonoid M] {f : α → β} {s : Set α} {s' : Set β}
    (hf : Set.BijOn f s s') {P : α → Prop} {P' : β → Prop} (hP : ∀ q ∈ s, P q ↔ P' (f q))
    {g : α → M} {g' : β → M} (hg : ∀ q ∈ s, P q → g' (f q) = g q) :
    ∏ᶠ q ∈ {q ∈ s | P q}, g q = ∏ᶠ q ∈ {q ∈ s' | P' q}, g' q := by
  have hb : Set.BijOn f {q ∈ s | P q} {q ∈ s' | P' q} := by
    refine ⟨fun q hq => ⟨hf.mapsTo hq.1, (hP q hq.1).mp hq.2⟩,
      hf.injOn.mono fun q hq => hq.1, fun y hy => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hf.surjOn hy.1
    exact ⟨q, ⟨hq, (hP q hq).mpr hy.2⟩, rfl⟩
  exact (finprod_mem_eq_of_bijOn f hb fun q hq => (hg q hq.1 hq.2).symm)

variable {D : Datum}

theorem regularP_transport {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)}
    {C₀ w H : ℝ} {χ χ' : PChar D.p D.F D.L} {f : PrimeIdeal D.F → PrimeIdeal D.F}
    (hf : Set.BijOn f (supportSet D.p D.L (enlargedSet D) χ)
      (supportSet D.p D.L (enlargedSet D) χ'))
    (hlarge : ∀ q ∈ supportSet D.p D.L (enlargedSet D) χ,
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q ↔
        Real.exp (Real.log (Real.log H) ^ 8) < primeNorm (f q))
    (hsmall : ∀ q ∈ supportSet D.p D.L (enlargedSet D) χ,
      primeNorm q ≤ Real.exp (Real.log (Real.log H) ^ 8) → primeNorm (f q) = primeNorm q)
    (hcell : ∀ q ∈ supportSet D.p D.L (enlargedSet D) χ,
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q → cellOf H (f q) = cellOf H q)
    (hsplit : ∀ K ∈ Ks, ∀ I ∈ Is, ∀ q ∈ supportSet D.p D.L (enlargedSet D) χ,
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q →
      (I (Real.log (Real.log H))).1 ≤ cellLevel H (cellOf H q) →
      cellLevel H (cellOf H q) < (I (Real.log (Real.log H))).2 →
      (IsSplitIn K (f q) ↔ IsSplitIn K q))
    (hreg : Arith.RegularP D.p (enlargedSet D) Ks Is C₀ w H χ') :
    Arith.RegularP D.p (enlargedSet D) Ks Is C₀ w H χ := by
  set s := supportSet D.p D.L (enlargedSet D) χ with hs
  set s' := supportSet D.p D.L (enlargedSet D) χ' with hs'
  set Z := Real.exp (Real.log (Real.log H) ^ 8) with hZ
  set θ := 1 + Real.exp (-Real.log (Real.log H) ^ 2) with hθ
  set b := Real.log (Real.log H) with hb
  obtain ⟨LL, hLL⟩ : ∃ LL : PrimeIdeal D.F → ℝ, ∀ q, LL q = if primeNorm q ≤ Z then
      Real.log (Real.log (primeNorm q)) else Real.log (Real.log (Z * θ ^ cellOf H q)) :=
    ⟨_, fun _ => rfl⟩
  have hsm : ∀ q ∈ s, (primeNorm q ≤ Z ↔ primeNorm (f q) ≤ Z) := fun q hq =>
    ⟨fun h => by rw [hsmall q hq h]; exact h,
      fun h => not_lt.mp fun hlt => not_lt.mpr h ((hlarge q hq).mp hlt)⟩
  have hll : ∀ q ∈ s, LL (f q) = LL q := by
    intro q hq
    rw [hLL, hLL]
    by_cases h : primeNorm q ≤ Z
    · simp only [h, ↓reduceIte, hsmall q hq h]
    · have h' : ¬ primeNorm (f q) ≤ Z := fun h' => h ((hsm q hq).mpr h')
      simp only [h, h', ↓reduceIte, hcell q hq (not_le.mp h)]
  have hbL : Set.BijOn f {q ∈ s | Z < primeNorm q} {q ∈ s' | Z < primeNorm q} :=
    ⟨fun q hq => ⟨hf.mapsTo hq.1, (hlarge q hq.1).mp hq.2⟩, hf.injOn.mono fun q hq => hq.1,
      fun y hy => by
        obtain ⟨q, hq, rfl⟩ := hf.surjOn hy.1
        exact ⟨q, ⟨hq, (hlarge q hq).mpr hy.2⟩, rfl⟩⟩
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hreg
  have c1 : (s.ncard : ℝ) ≤ C₀ * b := by
    have e := ncard_sep_eq hf (P := fun _ => True) (P' := fun _ => True) fun _ _ => Iff.rfl
    simp only [Set.sep_true] at e
    rw [e]
    exact r1
  have c2 : ({q ∈ s | primeNorm q ≤ Z}.ncard : ℝ) ≤ b ^ (1 / 10 : ℝ) := by
    rw [ncard_sep_eq hf (P' := fun q => primeNorm q ≤ Z) hsm]
    exact r2
  have c3 : ∀ t : ℝ, ({q ∈ s | t ≤ LL q ∧ LL q ≤ t + w}.ncard : ℝ) ≤ b ^ (1 / 5 : ℝ) := by
    intro t
    rw [ncard_sep_eq hf (P' := fun q => t ≤ LL q ∧ LL q ≤ t + w)
      fun q hq => by rw [hll q hq]]
    simp only [hLL]
    exact r3 t
  have c4 : ∀ q ∈ {q ∈ s | Z < primeNorm q}, ∀ q' ∈ {q ∈ s | Z < primeNorm q}, q ≠ q' →
      cellOf H q ≠ cellOf H q' := by
    intro q hq q' hq' hne hc
    refine r4 (f q) (hbL.mapsTo hq) (f q') (hbL.mapsTo hq')
      (fun e => hne (hf.injOn hq.1 hq'.1 e)) ?_
    change cellOf H (f q) = cellOf H (f q')
    rw [hcell q hq.1 hq.2, hcell q' hq'.1 hq'.2]
    exact hc
  have c5 : (∏ᶠ q ∈ {q ∈ s | Z < primeNorm q}, Z * θ ^ (cellOf H q + 1)) *
      (∏ᶠ q ∈ {q ∈ s | primeNorm q ≤ Z}, primeNorm q) ≤ H := by
    rw [finprod_sep_eq hf (P' := fun q => Z < primeNorm q)
        (g' := fun q => Z * θ ^ (cellOf H q + 1)) (fun q hq => hlarge q hq)
        fun q hq h => by simp only [hcell q hq h],
      finprod_sep_eq hf (P' := fun q => primeNorm q ≤ Z) (g' := primeNorm) hsm
        fun q hq h => hsmall q hq h]
    exact r5
  have c6 : ∀ K ∈ Ks, ∀ I ∈ Is, (({q ∈ {q ∈ s | Z < primeNorm q} | (I b).1 ≤ LL q ∧
      LL q < (I b).2 ∧ IsSplitIn K q}.ncard : ℕ) : ℝ) ≥ ((I b).2 - (I b).1) /
        (8 * Module.finrank D.F K) := by
    intro K hK I hI
    rw [ncard_sep_eq hbL (P' := fun q => (I b).1 ≤ LL q ∧ LL q < (I b).2 ∧ IsSplitIn K q)
      fun q hq => by
        rw [hll q hq.1]
        have hlev : LL q = cellLevel H (cellOf H q) := by
          rw [hLL]
          simp only [show ¬ primeNorm q ≤ Z from not_le.mpr hq.2, ↓reduceIte]
          rfl
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, (hsplit K hK I hI q hq.1 hq.2 (by rwa [← hlev])
            (by rwa [← hlev])).mpr h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, (hsplit K hK I hI q hq.1 hq.2 (by rwa [← hlev])
            (by rwa [← hlev])).mp h3⟩]
    simp only [hLL]
    exact r6 K hK I hI
  refine ⟨c1, c2, fun t => ?_, c4, c5, fun K hK I hI => ?_⟩
  · have h := c3 t
    simp only [hLL] at h
    exact h
  · have h := c6 K hK I hI
    simp only [hLL] at h
    exact h

end B0199.Moment.Cube
