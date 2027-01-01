module

public import B0199.Moment.Means.CubeFacts

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def endpointCutoff (fr : Shape D d m) (x y : Points fr.prefixAxes) (a : fr.axisA.carrier)
    (b : fr.axisB.carrier) : Prop :=
  ∃ P₀ P₁ e e', prefixPrimes fr x = some P₀ ∧ prefixPrimes fr y = some P₁ ∧
    padding D m fr.H fr.recordA a = some e ∧ padding D m fr.H fr.recordB b = some e' ∧
    IsControlConfiguration fr P₀ P₁ ∧ IsEndpointPrime fr P₀ P₁ e ∧ IsEndpointPrime fr P₀ P₁ e'

def ClassBound (fr : Shape D d m) (J : ℕ) : Prop :=
  ∀ P₀ P₁, IsControlConfiguration fr P₀ P₁ → ∀ [NumberField (controlField fr P₀ P₁)],
    Nat.card (ClassGroup (𝓞 (controlField fr P₀ P₁)) ⧸
      (powMonoidHom D.p : ClassGroup (𝓞 (controlField fr P₀ P₁)) →* _).range) ≤ J

theorem endpoint_side (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hbig : Arith.EnlargedSetSpec) (hlat : Main.LowLatticesSpec) (hfs : Main.FormScaleSpec)
    (hls : Main.LevelSignSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hunif : Main.UniformiserSpec) (fr : Shape D d m) (spec : fr.Specification)
    (hsep : IsSeparatingSet d ↑fr.inactive ↑fr.separators) {J : ℕ} (hJ : ClassBound fr J)
    {t₀ t₁ : ActiveTuple m D.F} (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E))
    (hne : ∀ u, t₀ u ≠ t₁ u) (j : Fin 2) {rec : GridRecord D m}
    {a : Fin (paddedLength D fr.H rec.1)} (ha : padding D m fr.H rec a = some (t₀ (.inr j)))
    (hc : IsControlConfiguration fr (fun i => t₀ (.inl i)) (fun i => t₁ (.inl i)))
    (he : IsEndpointPrime fr (fun i => t₀ (.inl i)) (fun i => t₁ (.inl i)) (t₀ (.inr j)))
    (he' : IsEndpointPrime fr (fun i => t₀ (.inl i)) (fun i => t₁ (.inl i)) (t₁ (.inr j)))
    (hcol : colourOf fr (endpointVector fr spec (.inr j)) rec J (fun i => t₀ (.inl i))
      (fun i => t₁ (.inl i)) (t₀ (.inr j)) hc =
      colourOf fr (endpointVector fr spec (.inr j)) rec J (fun i => t₀ (.inl i))
      (fun i => t₁ (.inl i)) (t₁ (.inr j)) hc) :
    let Δ := controlDifference fr (endpointVector fr spec (.inr j)) rec (fun i => t₀ (.inl i))
      (fun i => t₁ (.inl i)) (t₀ (.inr j)) (t₁ (.inr j))
    IsCocycle (prefixXiAct fr (fun i => t₀ (.inl i)) (fun i => t₁ (.inl i))) Δ ∧
      IsLocallyConstant Δ ∧ (∀ g, (Δ g).2.2 = -fr.difference t₀ t₁ (.inr j) g) ∧
      (∀ g ∈ fr.separators, Δ g = 0) ∧
      (∀ v : Place D.F, (IsOld (enlargedSet D) v ∨ (∃ q ∈ fr.inactive, v = .inl q) ∨
        ∃ i, ∃ ν : Bool, v = .inl (if ν then t₁ (.inl i) else t₀ (.inl i))) →
        ∀ g ∈ decomposition D.L v, Δ g = 0) ∧
      (∀ q, q ∉ enlargedSet D → q ≠ t₀ (.inr j) → q ≠ t₁ (.inr j) →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), Δ g = 0) ∧
      Δ (selTau D (t₁ (.inr j))) = endpointVector fr spec (.inr j) ∧
      Δ (selTau D (t₀ (.inr j))) = -endpointVector fr spec (.inr j) := by
  intro Δ
  set P₀ : Fin (m - 2) → PrimeIdeal D.F := fun i => t₀ (.inl i) with hP₀
  set P₁ : Fin (m - 2) → PrimeIdeal D.F := fun i => t₁ (.inl i) with hP₁
  have := hc.finiteDimensional
  have : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
  have := hc.finite
  let := Fintype.ofFinite (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)
  obtain ⟨f1, f2, f3, f4, f5⟩ := colourOf_facts hcol
  have ht₀ : fr.table t₀ = spec.table := by
    have h := (hall fun _ => false).2.2.1
    rwa [cubeCorner_false] at h
  have ht₁ : fr.table t₁ = spec.table := by
    have h := (hall fun _ => true).2.2.1
    rwa [cubeCorner_true] at h
  have htab : fr.table t₁ = fr.table t₀ := ht₁.trans ht₀.symm
  have hmem0 : t₀ (.inr j) ∈ candP D m fr.H (fr.record (.inr j)) := by
    simpa using candidate_mem hall (.inr j) false
  have hmem1 : t₁ (.inr j) ∈ candP D m fr.H (fr.record (.inr j)) := by
    simpa using candidate_mem hall (.inr j) true
  have hinact : ∀ q ∈ fr.inactive, q ∉ enlargedSet D ∧ q ≠ t₀ (.inr j) ∧ q ≠ t₁ (.inr j) ∧
      (∀ i, q ≠ P₀ i ∧ q ≠ P₁ i) ∧
      controlDifference fr (endpointVector fr spec (.inr j)) rec P₀ P₁ (t₀ (.inr j))
        (t₁ (.inr j)) (selPhi D q) = 0 := by
    intro q hq
    refine ⟨inactive_not_enlarged (hall fun _ => false) hq,
      by simpa using inactive_ne_candidate hall hq (.inr j) false,
      by simpa using inactive_ne_candidate hall hq (.inr j) true,
      fun i => ⟨by simpa using inactive_ne_candidate hall hq (.inl i) false,
        by simpa using inactive_ne_candidate hall hq (.inl i) true⟩, ?_⟩
    unfold controlDifference
    rw [f4 q hq, sub_self]
  have hold : ∀ v : Place D.F, IsOld (enlargedSet D) v → ∀ g ∈ decomposition D.L v,
      controlDifference fr (endpointVector fr spec (.inr j)) rec P₀ P₁ (t₀ (.inr j))
        (t₁ (.inr j)) g = 0 := by
    intro v hv g hg
    obtain ⟨w, rfl⟩ := exists_oldIndex hv
    unfold controlDifference
    rw [f3 w (fun i g' hg' => ?_) g hg, sub_self]
    unfold Shape.prefixDifference
    have h := scalar_old_eq htab (.inr (.inl i)) hv hg'
    simp only [Shape.primeAt] at h
    rw [h, sub_self, mul_zero]
  have hres := endpointDifference htame hζ hbig hlat hfs hls hsec hunif hsep hc ha he he'
    (hne (.inr j)) (classCode_injective _ (hJ P₀ P₁ hc) f1) hmem0.2.1 hmem1.2.1 (fr.γ (.inr j))
    rfl (fun g hg => by
      have h := scalar_separating_eq htab (.inr (.inr j)) hg
      simpa [Shape.primeAt] using h)
    (fun g hg => by unfold controlDifference; rw [f2 g hg, sub_self]) hold hinact
    (fun i ν => ⟨by unfold controlDifference; rw [(f5 i ν).1, sub_self],
      by unfold controlDifference; rw [(f5 i ν).2, sub_self]⟩)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hres
  exact ⟨r1, r2, r3, fun g hg => by unfold Δ controlDifference; rw [f2 g hg, sub_self], r4, r5,
    r6, r7⟩

theorem endpoint_cube_control (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hbig : Arith.EnlargedSetSpec) (hlat : Main.LowLatticesSpec) (hfs : Main.FormScaleSpec)
    (hls : Main.LevelSignSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hunif : Main.UniformiserSpec) (hpc : PrefixControlP) (hbd : Arith.PrefixFieldBoundsP)
    (hm : 3 ≤ m) (hsign : (-1 : ℤˣ) ^ m = levelSign D d.lattice) (fr : Shape D d m)
    (spec : fr.Specification) (hsep : IsSeparatingSet d ↑fr.inactive ↑fr.separators)
    {J : ℕ} (hJ : ClassBound fr J) {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier}
    {b s : fr.axisB.carrier} {t₀ t₁ : ActiveTuple m D.F} (hxy : apart fr.prefixAxes x y)
    (har : a ≠ r) (hbs : b ≠ s)
    (hca : endpointColour fr (endpointVector fr spec (posA m)) fr.recordA J x y a =
      endpointColour fr (endpointVector fr spec (posA m)) fr.recordA J x y r)
    (hcb : endpointColour fr (endpointVector fr spec (posB m)) fr.recordB J x y b =
      endpointColour fr (endpointVector fr spec (posB m)) fr.recordB J x y s)
    (ht₀ : fr.tupleAt x a b = some t₀) (ht₁ : fr.tupleAt y r s = some t₁)
    (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) :
    (endpointCutoff fr x y a b ∧ endpointCutoff fr x y a s ∧ endpointCutoff fr x y r b ∧
      endpointCutoff fr x y r s) ∧
    ∃ Kc : ControlData D d m, fr.IsCubeControl spec t₀ t₁ Kc ∧
      ∀ g, Kc.ZA g = endpointControl fr (endpointVector fr spec (posA m)) fr.recordA x y r g -
        endpointControl fr (endpointVector fr spec (posA m)) fr.recordA x y a g := by
  classical
  have hne := tuples_ne fr hxy har hbs ht₀ ht₁
  rw [tupleAt_eq_some_iff] at ht₀ ht₁
  obtain ⟨hx0, ha0, hb0⟩ := ht₀
  obtain ⟨hy1, hr1, hs1⟩ := ht₁
  set P₀ : Fin (m - 2) → PrimeIdeal D.F := fun i => t₀ (.inl i) with hP₀
  set P₁ : Fin (m - 2) → PrimeIdeal D.F := fun i => t₁ (.inl i) with hP₁
  have hx : prefixPrimes fr x = some P₀ := prefixPrimes_eq_some hx0
  have hy : prefixPrimes fr y = some P₁ := prefixPrimes_eq_some hy1
  have hcS : ∀ u (ν : Bool), (if ν then t₁ u else t₀ u) ∉ enlargedSet D :=
    fun u ν => (candidate_mem hall u ν).1
  have hcN : ∀ u (ν : Bool), Ideal.absNorm (if ν then t₁ u else t₀ u).asIdeal ≡ 1 [MOD D.p] :=
    fun u ν => (candidate_mem hall u ν).2.1
  have hpt : ∀ β : Bool, ∀ ε, fr.SatisfiesFixed spec (prefixTuple P₀ P₁
      (if β then t₁ (posA m) else t₀ (posA m)) (if β then t₁ (posB m) else t₀ (posB m)) ε) :=
    fun β ε => by rw [prefixTuple_eq_cubeCorner]; exact hall _
  have hpc0 := hpc D d m fr spec P₀ P₁ (t₀ (posA m)) (t₀ (posB m)) hm (fun i => hne (.inl i))
    (by simpa using hpt false)
  have hpc1 := hpc D d m fr spec P₀ P₁ (t₁ (posA m)) (t₁ (posB m)) hm (fun i => hne (.inl i))
    (by simpa using hpt true)
  obtain ⟨f, hf, -⟩ := hpc0.1
  have hc : IsControlConfiguration fr P₀ P₁ :=
    isControlConfiguration_of hsec hbd hlat hζ hfs hls (by omega) hsign
      (fun i => ⟨by simpa using hcS (.inl i) false, by simpa using hcS (.inl i) true,
        by simpa using hcN (.inl i) false, by simpa using hcN (.inl i) true⟩) ⟨f, hf⟩
  have hsplit0 := hpc0.2 _ hc.solution
  have hsplit1 := hpc1.2 _ hc.solution
  have hnp : ∀ (u : Fin 2) (ν : Bool) i, (if ν then t₁ (.inr u) else t₀ (.inr u)) ≠ P₀ i ∧
      (if ν then t₁ (.inr u) else t₀ (.inr u)) ≠ P₁ i := by
    intro u ν i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (if ν then t₁ (.inr u) else t₀ (.inr u)) =
          (if false then t₁ (.inl i) else t₀ (.inl i)) := by simpa using h
      exact Sum.inr_ne_inl (candidates_distinct hall hne _ _ ν false h').1
    · have h' : (if ν then t₁ (.inr u) else t₀ (.inr u)) =
          (if true then t₁ (.inl i) else t₀ (.inl i)) := by simpa using h
      exact Sum.inr_ne_inl (candidates_distinct hall hne _ _ ν true h').1
  have hEA0 : IsEndpointPrime fr P₀ P₁ (t₀ (posA m)) :=
    ⟨by simpa using hcS (posA m) false, fun i => by simpa [posA] using hnp 0 false i,
      hsplit0.1⟩
  have hEB0 : IsEndpointPrime fr P₀ P₁ (t₀ (posB m)) :=
    ⟨by simpa using hcS (posB m) false, fun i => by simpa [posB] using hnp 1 false i,
      hsplit0.2⟩
  have hEA1 : IsEndpointPrime fr P₀ P₁ (t₁ (posA m)) :=
    ⟨by simpa using hcS (posA m) true, fun i => by simpa [posA] using hnp 0 true i, hsplit1.1⟩
  have hEB1 : IsEndpointPrime fr P₀ P₁ (t₁ (posB m)) :=
    ⟨by simpa using hcS (posB m) true, fun i => by simpa [posB] using hnp 1 true i, hsplit1.2⟩
  refine ⟨⟨⟨P₀, P₁, _, _, hx, hy, ha0, hb0, hc, hEA0, hEB0⟩,
    ⟨P₀, P₁, _, _, hx, hy, ha0, hs1, hc, hEA0, hEB1⟩,
    ⟨P₀, P₁, _, _, hx, hy, hr1, hb0, hc, hEA1, hEB0⟩,
    ⟨P₀, P₁, _, _, hx, hy, hr1, hs1, hc, hEA1, hEB1⟩⟩, ?_⟩
  rw [endpointColour_eq hx hy ha0 hc, endpointColour_eq hx hy hr1 hc] at hca
  rw [endpointColour_eq hx hy hb0 hc, endpointColour_eq hx hy hs1 hc] at hcb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := endpoint_side htame hζ hbig hlat hfs hls hsec hunif
    fr spec hsep hJ hall hne 0 ha0 hc hEA0 hEA1 hca
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := endpoint_side htame hζ hbig hlat hfs hls hsec hunif
    fr spec hsep hJ hall hne 1 hb0 hc hEB0 hEB1 hcb
  set ΔA := controlDifference fr (endpointVector fr spec (posA m)) fr.recordA P₀ P₁
    (t₀ (posA m)) (t₁ (posA m)) with hΔA
  set ΔB := controlDifference fr (endpointVector fr spec (posB m)) fr.recordB P₀ P₁
    (t₀ (posB m)) (t₁ (posB m)) with hΔB
  set F := prefixSolution fr P₀ P₁ with hF
  let Kc : ControlData D d m :=
    { F := F
      Y := fun g => (ΔA g).2.1 + (fr.difference t₀ t₁ (posA m) g).val • F g
      Z := fun g => (ΔB g).2.1 + (fr.difference t₀ t₁ (posB m) g).val • F g
      mixed := 0
      α := fun g => (ΔA g).1
      α' := fun g => (ΔB g).1
      u := fr.difference t₀ t₁ (posA m)
      v' := fr.difference t₀ t₁ (posB m) }
  have hZA : ∀ g, Kc.ZA g = ΔA g := fun g => by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact add_sub_cancel_right _ _
    · exact (a3 g).symm
  have hZB : ∀ g, Kc.ZB g = ΔB g := fun g => by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact add_sub_cancel_right _ _
    · exact (b3 g).symm
  refine ⟨Kc, ?_, fun g => ?_⟩
  swap
  · rw [hZA, endpointControl_eq hx hy hr1, endpointControl_eq hx hy ha0]
    rfl
  intro Q hQi hQc hQγ hQη hQl
  have e1 : Q.prefixPairs = prefixPairs P₀ P₁ := by
    funext i
    simp [CubeData.prefixPairs, hQc, prefixPairs, P₀, P₁]
  have e2 : Q.prefixDifferences = fr.prefixDifference P₀ P₁ := by
    funext i g
    simp only [CubeData.prefixDifferences, hQη, Shape.difference, Shape.prefixDifference, P₀, P₁]
  have hηA : ∀ g, Q.η (posA m) g = fr.difference t₀ t₁ (posA m) g := fun g => by rw [hQη]
  have hηB : ∀ g, Q.η (posB m) g = fr.difference t₀ t₁ (posB m) g := fun g => by rw [hQη]
  have hlcη : ∀ u : Fin 2, IsLocallyConstant (fr.difference t₀ t₁ (.inr u)) := fun u => by
    have h1 := scalarSection_family (d := d) hsec (hcS (.inr u) true) (hcN (.inr u) true)
    have h0 := scalarSection_family (d := d) hsec (hcS (.inr u) false) (hcN (.inr u) false)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h0
    exact (IsLocallyConstant.const _).mul (h1.1.sub h0.1)
  have hcand : ∀ i (ν : Bool), Q.cand (.inl i) ν = if ν then P₁ i else P₀ i := fun i ν => by
    rw [hQc]
  have hzA : Q.zA = endpointVector fr spec (posA m) := by
    unfold CubeData.zA endpointVector
    rw [hQγ, hQl]
  have hzB : Q.zB = endpointVector fr spec (posB m) := by
    unfold CubeData.zB endpointVector
    rw [hQγ, hQl]
  have hplace : ∀ v : Place D.F, (IsOld (enlargedSet D) v ∨ (∃ q ∈ Q.inactive, v = .inl q) ∨
      ∃ i ν, v = .inl (Q.cand (.inl i) ν)) →
      (IsOld (enlargedSet D) v ∨ (∃ q ∈ fr.inactive, v = .inl q) ∨
        ∃ i, ∃ ν : Bool, v = .inl (if ν then t₁ (.inl i) else t₀ (.inl i))) := by
    rintro v (h | ⟨q, hq, rfl⟩ | ⟨i, ν, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨q, hQi ▸ hq, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, ν, by rw [hcand]⟩)
  refine ⟨?_, ?_, fun g => ⟨(hηA g).symm, (hηB g).symm⟩, a2.comp Prod.fst, b2.comp Prod.fst,
    ?_, ?_, fun g hg => ⟨by rw [hZA]; exact a4 g hg, by rw [hZB]; exact b4 g hg⟩,
    fun v hv g hg => ⟨by rw [hZA]; exact a5 v (hplace v hv) g hg,
      by rw [hZB]; exact b5 v (hplace v hv) g hg⟩,
    fun q hq hqA k hk => ?_, fun q hq hqB k hk => ?_, fun ν => ?_, fun ν => ?_⟩
  · rw [e1, e2]
    exact hc.solution
  · refine controlLaws_of_cocycle Q Kc (fun g h => ?_) ?_ ?_
    · show F (g * h) = F g + prefixActionP D d.lattice Q.prefixDifferences g (F h)
      rw [e2]
      exact hc.solution.2.1 g h
    · rw [e2, show Kc.ZA = ΔA from funext hZA]
      exact a1
    · rw [e2, show Kc.ZB = ΔB from funext hZB]
      exact b1
  · exact (a2.comp fun X => X.2.1).add
      ((hlcη 0).comp₂ hc.solution.1 fun u v => u.val • v)
  · exact (b2.comp fun X => X.2.1).add
      ((hlcη 1).comp₂ hc.solution.1 fun u v => u.val • v)
  · rw [hZA]
    exact a6 q hq (by simpa [hQc, posA] using hqA false) (by simpa [hQc, posA] using hqA true)
      k hk
  · rw [hZB]
    exact b6 q hq (by simpa [hQc, posB] using hqB false) (by simpa [hQc, posB] using hqB true)
      k hk
  · rw [hzA, hZA]
    cases ν
    · simp only [hQc, Bool.false_eq_true, ↓reduceIte]
      exact a8
    · simp only [hQc, ↓reduceIte]
      exact a7
  · rw [hzB, hZB]
    cases ν
    · simp only [hQc, Bool.false_eq_true, ↓reduceIte]
      exact b8
    · simp only [hQc, ↓reduceIte]
      exact b7

end B0199.Moment.Means
