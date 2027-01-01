module

public import B0199.Moment.Cube.MissingCornerLifts
public import B0199.Moment.Cube.MissingCornerRegular

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

section Vertices

def mixPoint : (n : ℕ) → (ax : Fin n → B0198.Sums.Axis) → (Fin n → Bool) →
    B0198.Sums.Points (axisList n ax) → B0198.Sums.Points (axisList n ax) →
    B0198.Sums.Points (axisList n ax)
  | 0, _, _, _, _ => ()
  | n + 1, ax, δ, x, y => B0198.Sums.join (if δ 0 then x.1 else y.1)
      (mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x.2 y.2)

theorem corners_iff : ∀ (n : ℕ) (ax : Fin n → B0198.Sums.Axis)
    (P : B0198.Sums.Points (axisList n ax) → Prop) (x y : B0198.Sums.Points (axisList n ax)),
    B0198.Sums.corners (axisList n ax) P x y ↔ ∀ δ, P (mixPoint n ax δ x y)
  | 0, _, _, _, _ => ⟨fun h _ => h, fun h => h fun i => i.elim0⟩
  | n + 1, ax, P, x, y => by
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change (B0198.Sums.corners (axisList n fun i => ax i.succ)
        (fun z => P (B0198.Sums.join a z)) x y ∧
      B0198.Sums.corners (axisList n fun i => ax i.succ)
        (fun z => P (B0198.Sums.join b z)) x y) ↔
      ∀ δ : Fin (n + 1) → Bool, P (B0198.Sums.join (if δ 0 then a else b)
        (mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x y))
    rw [corners_iff n _ _ x y, corners_iff n _ _ x y]
    constructor
    · rintro ⟨h1, h2⟩ δ
      cases h : δ 0
      · simpa [h] using h2 fun i => δ i.succ
      · simpa [h] using h1 fun i => δ i.succ
    · intro h
      refine ⟨fun δ => ?_, fun δ => ?_⟩
      · simpa using h (Fin.cons true δ)
      · simpa using h (Fin.cons false δ)

theorem faces_iff : ∀ (n : ℕ) (ax : Fin n → B0198.Sums.Axis)
    (P : B0198.Sums.Points (axisList n ax) → Prop) (x y : B0198.Sums.Points (axisList n ax)),
    B0198.Sums.faces (axisList n ax) P x y ↔
      ∀ δ, δ ≠ (fun _ => true) → P (mixPoint n ax δ x y)
  | 0, _, _, _, _ => ⟨fun _ _ hδ => (hδ (funext fun i => i.elim0)).elim, fun _ => trivial⟩
  | n + 1, ax, P, x, y => by
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change (B0198.Sums.faces (axisList n fun i => ax i.succ)
        (fun z => P (B0198.Sums.join a z)) x y ∧
      B0198.Sums.corners (axisList n fun i => ax i.succ)
        (fun z => P (B0198.Sums.join b z)) x y) ↔
      ∀ δ : Fin (n + 1) → Bool, δ ≠ (fun _ => true) → P (B0198.Sums.join
        (if δ 0 then a else b) (mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x y))
    rw [faces_iff n _ _ x y, corners_iff n _ _ x y]
    constructor
    · rintro ⟨h1, h2⟩ δ hδ
      cases h : δ 0
      · simpa [h] using h2 fun i => δ i.succ
      · have ht : (fun i : Fin n => δ i.succ) ≠ (fun _ => true) := by
          intro e
          apply hδ
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun e i
        simpa [h] using h1 _ ht
    · intro h
      refine ⟨fun δ hδ => ?_, fun δ => ?_⟩
      · have hne : (Fin.cons true δ : Fin (n + 1) → Bool) ≠ (fun _ => true) := by
          intro e
          apply hδ
          funext i
          simpa using congrFun e i.succ
        simpa using h _ hne
      · have hne : (Fin.cons false δ : Fin (n + 1) → Bool) ≠ (fun _ => true) := by
          intro e
          simpa using congrFun e 0
        simpa using h _ hne

theorem pointValue_mixPoint : ∀ (n : ℕ) (ax : Fin n → B0198.Sums.Axis) (δ : Fin n → Bool)
    (x y : B0198.Sums.Points (axisList n ax)) (i : Fin n),
    pointValue n ax (mixPoint n ax δ x y) i =
      if δ i then pointValue n ax x i else pointValue n ax y i
  | 0, _, _, _, _, i => i.elim0
  | n + 1, ax, δ, x, y, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact pointValue_mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x.2 y.2 i

end Vertices

variable {D : Datum}

namespace Shape

variable {d : LowDatum D} {m : ℕ} (fr : Shape D d m)

theorem prefixEntry_mixPoint (δ : Fin (m - 2) → Bool) (x y : B0198.Sums.Points fr.prefixAxes)
    (i : Fin (m - 2)) :
    fr.prefixEntry (mixPoint (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1) δ x y)
        i = if δ i then fr.prefixEntry x i else fr.prefixEntry y i := by
  have h := pointValue_mixPoint (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1) δ x
    y i
  unfold prefixEntry
  rw [h]
  split_ifs <;> rfl

theorem tupleAt_eq_some_iff {x : B0198.Sums.Points fr.prefixAxes} {a : fr.axisA.carrier}
    {b : fr.axisB.carrier} {t : ActiveTuple m D.F} :
    fr.tupleAt x a b = some t ↔ (∀ i, fr.prefixEntry x i = some (t (.inl i))) ∧
      padding D m fr.H fr.recordA a = some (t (posA m)) ∧
        padding D m fr.H fr.recordB b = some (t (posB m)) := by
  unfold tupleAt
  split_ifs with h
  · constructor
    · intro e
      obtain rfl := Option.some_injective _ e
      exact ⟨fun i => (Option.some_get _).symm, (Option.some_get _).symm,
        (Option.some_get _).symm⟩
    · rintro ⟨h1, h2, h3⟩
      refine congrArg some (funext fun s => ?_)
      rcases s with i | j
      · exact Option.some_injective _ ((Option.some_get _).trans (h1 i))
      · fin_cases j
        · show Option.get (padding D m fr.H fr.recordA a) _ = t (posA m)
          exact Option.some_injective _ ((Option.some_get _).trans h2)
        · show Option.get (padding D m fr.H fr.recordB b) _ = t (posB m)
          exact Option.some_injective _ ((Option.some_get _).trans h3)
  · constructor
    · intro e
      cases e
    · rintro ⟨h1, h2, h3⟩
      exact (h ⟨fun i => by simp [h1 i], by simp [h2], by simp [h3]⟩).elim

theorem tupleAt_mixPoint {x y : B0198.Sums.Points fr.prefixAxes} {a r : fr.axisA.carrier}
    {b s : fr.axisB.carrier} {t₀ t₁ : ActiveTuple m D.F}
    (h₁ : (∀ i, fr.prefixEntry x i = some (t₁ (.inl i))) ∧
      padding D m fr.H fr.recordA a = some (t₁ (posA m)) ∧
        padding D m fr.H fr.recordB b = some (t₁ (posB m)))
    (h₀ : (∀ i, fr.prefixEntry y i = some (t₀ (.inl i))) ∧
      padding D m fr.H fr.recordA r = some (t₀ (posA m)) ∧
        padding D m fr.H fr.recordB s = some (t₀ (posB m)))
    (ε : Cube (Position m)) :
    fr.tupleAt (mixPoint (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1)
      (fun i => ε (.inl i)) x y) (if ε (posA m) then a else r)
        (if ε (posB m) then b else s) = some (cubeCorner t₀ t₁ ε) := by
  refine fr.tupleAt_eq_some_iff.mpr ⟨fun i => ?_, ?_, ?_⟩
  · rw [fr.prefixEntry_mixPoint (fun i => ε (.inl i)) x y i]
    cases h : ε (.inl i) <;> simp [cubeCorner, h, h₁.1 i, h₀.1 i]
  · cases h : ε (posA m) <;> simp [cubeCorner, h, h₁.2.1, h₀.2.1]
  · cases h : ε (posB m) <;> simp [cubeCorner, h, h₁.2.2, h₀.2.2]

variable {spec : fr.Specification} {t₀ t₁ : ActiveTuple m D.F}

theorem lifts_top (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres) (hsep : SeparatingSetSpec)
    (hbox : Algebra.BoxDivisibilityCore) (hdef : Algebra.DefectDivisibility)
    (hm : 3 ≤ m) (hne : ∀ s, t₀ s ≠ t₁ s)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) :
    ∃ τ ∈ representatives D d.lattice 2 (fr.twistAt t₁), fr.strictLabel 2 t₁ τ = spec.column ∧
      (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) ∧
      IsFull d 2 fr.H (fr.twistAt t₁) τ ∧
      ∀ ℓ ∈ spec.lifts, ∃ c ∈ representatives D d.lattice (m - 1) (fr.twistAt t₁),
        fr.strictLabel (m - 1) t₁ c = ℓ ∧
        ∃ h : 2 ≤ m - 1, ∀ g, residueMap D d.lattice h (c g) = τ g := by
  have h0 : (fun _ : Position m => false) ≠ (fun _ => true) := fun e => by
    simpa using congrFun e (posA m)
  have hpick : ∀ ε : Cube (Position m), ∃ τ : Gal(D.L/D.F) → Residue D d.lattice 2,
      ε ≠ (fun _ => true) → τ ∈ representatives D d.lattice 2 (fr.twistAt (cubeCorner t₀ t₁ ε)) ∧
        fr.strictLabel 2 (cubeCorner t₀ t₁ ε) τ = spec.column ∧
        (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) ∧
        IsFull d 2 fr.H (fr.twistAt (cubeCorner t₀ t₁ ε)) τ ∧
        ∀ ℓ ∈ spec.lifts, ∃ c ∈ representatives D d.lattice (m - 1)
          (fr.twistAt (cubeCorner t₀ t₁ ε)), fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) c = ℓ ∧
          ∃ h : 2 ≤ m - 1, ∀ g, residueMap D d.lattice h (c g) = τ g := by
    intro ε
    by_cases hε : ε = fun _ => true
    · exact ⟨0, fun h => absurd hε h⟩
    · obtain ⟨τ, hτ⟩ := (hsat ε hε).2.2.2.2.2.2.2.2.2.2.2
      exact ⟨τ, fun _ => hτ⟩
  choose τ hτ using hpick
  have h2 : 2 ≤ m - 1 := by omega
  have hpickc : ∀ (ℓ : fr.StrictLabel (m - 1)) (ε : Cube (Position m)),
      ∃ c : Gal(D.L/D.F) → Residue D d.lattice (m - 1), IsLocallyConstant c ∧
        (ε ≠ (fun _ => true) → ℓ ∈ spec.lifts →
          (c ∈ representatives D d.lattice (m - 1) (fr.twistAt (cubeCorner t₀ t₁ ε)) ∧
            fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) c = ℓ) ∧
          ∀ g, residueMap D d.lattice h2 (c g) = τ ε g) := by
    intro ℓ ε
    by_cases h : ε ≠ (fun _ => true) ∧ ℓ ∈ spec.lifts
    · obtain ⟨c, hc, hcl, h', hcr⟩ := (hτ ε h.1).2.2.2.2 ℓ h.2
      exact ⟨c, hc.1, fun _ _ => ⟨⟨hc, hcl⟩, hcr⟩⟩
    · exact ⟨0, IsLocallyConstant.const 0, fun h1 h3 => absurd ⟨h1, h3⟩ h⟩
  choose c hc using hpickc
  have hlift := fun (ℓ : fr.StrictLabel (m - 1)) (hℓ : ℓ ∈ spec.lifts) =>
    fr.lift_top hT hsecs hS hL hsep hbox hdef hm hne hsat τ (fun ε hε => (hτ ε hε).2.2.1) ℓ
      (c ℓ) (fun ε => (hc ℓ ε).1) (fun ε hε => ((hc ℓ ε).2 hε hℓ).1) h2
      (fun ε hε => ((hc ℓ ε).2 hε hℓ).2)
  have hlifts : spec.lifts ≠ [] := (hsat _ h0).2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ := List.head_mem hlifts
  obtain ⟨hr₀, hl₀, hd₀, -⟩ := hlift _ hℓ₀
  let τ₁ : Gal(D.L/D.F) → Residue D d.lattice 2 :=
    fun g => τ (fun _ => true) g - mobius (fun ε => τ ε g) univ
  have hτ₁ : τ₁ = fun g => residueMap D d.lattice h2
      (c (spec.lifts.head hlifts) (fun _ => true) g -
        mobius (fun ε => c (spec.lifts.head hlifts) ε g) univ) :=
    funext fun g => (hd₀ g).symm
  have hτrep : τ₁ ∈ representatives D d.lattice 2 (fr.twistAt t₁) := by
    rw [hτ₁]
    exact representatives_map h2 _ hr₀
  have hτlab : fr.strictLabel 2 t₁ τ₁ = spec.column := by
    rw [hτ₁, fr.strictLabel_map h2, hl₀]
    have hc0 := (hc (spec.lifts.head hlifts) _).2 h0 hℓ₀
    rw [← hc0.1.2, ← fr.strictLabel_map h2]
    have e : (fun g => residueMap D d.lattice h2 (c (spec.lifts.head hlifts)
        (fun _ => false) g)) = τ (fun _ => false) := funext hc0.2
    rw [e]
    exact (hτ _ h0).2.1
  have hτcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ₁ g) = d.column g := by
    intro g
    have e := sub_mobius_eq (fun ε => residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ ε g))
      (fun _ => d.column g) fun ε hε => (hτ ε hε).2.2.1 g
    have hz : mobius (fun _ : Cube (Position m) => d.column g) univ = 0 :=
      mobius_eq_zero_of_indep _ univ (posA m) (mem_univ _) fun _ _ => rfl
    have hmm := mobius_map (residueMap D d.lattice (show 1 ≤ 2 by norm_num)).toAddMonoidHom
      (fun ε => τ ε g) univ
    simp only [LinearMap.toAddMonoidHom_coe] at hmm
    simp only [τ₁, map_sub]
    rw [hmm, e, hz, sub_zero]
  have hadm₁ := fr.admissible_top hm hsat
  have hrec : ∀ s, RecordSplits d (fr.record s) := (hsat _ h0).2.1
  have hTD := tableDecidesCounts_of_column hT hsecs hS hL hζ hcols hcf D d m fr hrec _ _
    (hsat _ h0).1 hadm₁ ((hsat _ h0).2.2.1.trans (fr.table_top hm hsat).symm)
  have hτfull : IsFull d 2 fr.H (fr.twistAt t₁) τ₁ :=
    (hTD.2.2.2.2.2 (τ _) (hτ _ h0).1 τ₁ hτrep (by rw [(hτ _ h0).2.1, hτlab])).mp
      (hτ _ h0).2.2.2.1
  exact ⟨τ₁, hτrep, hτlab, hτcol, hτfull, fun ℓ hℓ => ⟨_, (hlift ℓ hℓ).1, (hlift ℓ hℓ).2.1, h2,
    (hlift ℓ hℓ).2.2.1⟩⟩

theorem satisfiesFixed_top (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres) (hsep : SeparatingSetSpec)
    (hbox : Algebra.BoxDivisibilityCore) (hdef : Algebra.DefectDivisibility) (hm : 3 ≤ m)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) :
    fr.SatisfiesFixed spec t₁ := by
  by_cases hex : ∃ s, t₀ s = t₁ s
  · obtain ⟨s, hs⟩ := hex
    have e : cubeCorner t₀ t₁ (Function.update (fun _ => true) s false) = t₁ := by
      funext s'
      rw [cubeCorner_apply]
      by_cases h : s' = s
      · subst h
        simp [hs]
      · simp [h]
    have := hsat (Function.update (fun _ => true) s false) fun e' => by
      simpa using congrFun e' s
    rwa [e] at this
  simp only [not_exists] at hex
  have hsec := (hsecs D d).2.2.2.2.1
  have h0 : (fun _ : Position m => false) ≠ (fun _ => true) := fun e => by
    simpa using congrFun e (posA m)
  have hadm₁ := fr.admissible_top hm hsat
  have hrec : ∀ s, RecordSplits d (fr.record s) := (hsat _ h0).2.1
  have htab₁ := fr.table_top hm hsat
  have hregK := fr.regular_level_top hsec hT hS hm hsat
  have hTD := tableDecidesCounts_of_column hT hsecs hS hL hζ hcols hcf D d m fr hrec _ _
    (hsat _ h0).1 hadm₁ ((hsat _ h0).2.2.1.trans htab₁.symm)
  obtain ⟨τ, hτ, hlab, hcol, hfull, hlifts⟩ :=
    fr.lifts_top hT hsecs hS hL hζ hcols hcf hsep hbox hdef hm hex hsat
  refine ⟨hadm₁, hrec, htab₁, fr.charSample_of_regular hsec hT hS hadm₁ hregK,
    fr.regular_low_top hsec hT hS hm hsat, hregK, (hsat _ h0).2.2.2.2.2.2.1, ?_, ?_, ?_,
    (hsat _ h0).2.2.2.2.2.2.2.2.2.2.1, τ, hτ, hlab, hcol, hfull, hlifts⟩
  · rw [← hTD.1]
    exact (hsat _ h0).2.2.2.2.2.2.2.1
  · rw [← hTD.1]
    exact (hsat _ h0).2.2.2.2.2.2.2.2.1
  · rw [← hTD.2.1]
    exact (hsat _ h0).2.2.2.2.2.2.2.2.2.1

end Shape

theorem missingCornerClosureP_of (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres) (hsep : SeparatingSetSpec)
    (hbox : Algebra.BoxDivisibilityCore) (hdef : Algebra.DefectDivisibility) :
    MissingCornerClosureP := by
  intro D d m fr spec hm x y a r b s _ _ _ hbd
  have hF := (faces_iff (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1) _ x y).mp
    hbd.1
  have hC := (corners_iff (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1) _ x
    y).mp hbd.2
  obtain ⟨tA, htA, -⟩ := (hC fun _ => true).1
  obtain ⟨tB, htB, -⟩ := (hC fun _ => true).2.1
  obtain ⟨tC, htC, -⟩ := (hC fun _ => false).2.2
  replace htA := fr.tupleAt_eq_some_iff.mp htA
  replace htB := fr.tupleAt_eq_some_iff.mp htB
  replace htC := fr.tupleAt_eq_some_iff.mp htC
  let t₁ : ActiveTuple m D.F := fun s' => match s' with
    | .inl i => tA (.inl i)
    | .inr j => if j = 0 then tB (posA m) else tA (posB m)
  have h₁ : (∀ i, fr.prefixEntry x i = some (t₁ (.inl i))) ∧
      padding D m fr.H fr.recordA a = some (t₁ (posA m)) ∧
        padding D m fr.H fr.recordB b = some (t₁ (posB m)) := by
    refine ⟨fun i => ?_, htB.2.1, htA.2.2⟩
    have e := htA.1 i
    rwa [fr.prefixEntry_mixPoint (fun _ => true) x y i, ite_eq_left rfl] at e
  have h₀ : (∀ i, fr.prefixEntry y i = some (tC (.inl i))) ∧
      padding D m fr.H fr.recordA r = some (tC (posA m)) ∧
        padding D m fr.H fr.recordB s = some (tC (posB m)) := by
    refine ⟨fun i => ?_, htC.2.1, htC.2.2⟩
    have e := htC.1 i
    rwa [fr.prefixEntry_mixPoint (fun _ => false) x y i, ite_eq_right Bool.false_ne_true] at e
  have hcorner : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner tC t₁ ε) := by
    intro ε hε
    have hv := fr.tupleAt_mixPoint h₁ h₀ ε
    have hspec : fr.specifiedFixed spec
        (mixPoint (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1)
          (fun i => ε (.inl i)) x y) (if ε (posA m) then a else r)
          (if ε (posB m) then b else s) := by
      cases hA : ε (posA m) <;> cases hB : ε (posB m)
      · exact (hC _).2.2
      · exact (hC _).1
      · exact (hC _).2.1
      · refine hF _ fun e => hε (funext fun z => ?_)
        rcases z with i | j
        · exact congrFun e i
        · fin_cases j
          · exact hA
          · exact hB
    obtain ⟨t, ht, hsat⟩ := hspec
    rw [hv] at ht
    obtain rfl := Option.some_injective _ ht
    exact hsat
  exact ⟨t₁, fr.tupleAt_eq_some_iff.mpr h₁,
    fr.satisfiesFixed_top hT hsecs hS hL hζ hcols hcf hsep hbox hdef hm hcorner⟩

end B0199.Moment.Cube
