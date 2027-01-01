module

public import B0199.Moment.Means.OldColours

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def controlDifference (fr : Shape D d m) (z : Xi D d.lattice (m - 2)) (rec : GridRecord D m)
    (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F) (e e' : PrimeIdeal D.F) (g : Gal(D.L/D.F)) :
    Xi D d.lattice (m - 2) :=
  controlAt fr z rec P₀ P₁ e' g - controlAt fr z rec P₀ P₁ e g

theorem additive_inertia_zero (htame : Local.TameGeneratorP) {q : PrimeIdeal D.F}
    (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal) {δ : Gal(D.L/D.F) → ZMod D.p} (hδl : IsLocallyConstant δ)
    (hδ : ∀ g h, δ (g * h) = δ g + δ h) (hτ : δ (selTau D q) = 0) :
    ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), δ g = 0 := by
  let inst : DistribMulAction Gal(D.L/D.F) (ZMod D.p) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  refine ((htame D q hpq).2.2.2 (ZMod D.p) (fun x => ⟨1, ?_⟩) (fun x => ?_)
    (fun g _ => ⟨0, fun x => rfl⟩) δ hδl hδ hτ).1
  · rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · exact Subgroup.isOpen_mono (H₁ := ⊤) (fun g _ => rfl) isOpen_univ

variable {fr : Shape D d m} {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} {z : Xi D d.lattice (m - 2)}
  {rec : GridRecord D m}

open scoped Classical in
theorem endpointDifference (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hbig : Arith.EnlargedSetSpec) (hlat : Main.LowLatticesSpec) (hfs : Main.FormScaleSpec)
    (hls : Main.LevelSignSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hunif : Main.UniformiserSpec) (hsep : IsSeparatingSet d ↑fr.inactive ↑fr.separators)
    (hc : IsControlConfiguration fr P₀ P₁) [NumberField (controlField fr P₀ P₁)]
    [Fintype (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)]
    {e e' : PrimeIdeal D.F} {a : Fin (paddedLength D fr.H rec.1)}
    (ha : padding D m fr.H rec a = some e) (he : IsEndpointPrime fr P₀ P₁ e)
    (he' : IsEndpointPrime fr P₀ P₁ e') (hee : e ≠ e')
    (hcl : endpointClass (controlField fr P₀ P₁) e = endpointClass (controlField fr P₀ P₁) e')
    (hne : Ideal.absNorm e.asIdeal ≡ 1 [MOD D.p]) (hne' : Ideal.absNorm e'.asIdeal ≡ 1 [MOD D.p])
    (γ : ZMod D.p) (hz : z.2.2 = -γ)
    (hηsep : ∀ g ∈ fr.separators, sectionScalar d e' 1 g = sectionScalar d e 1 g)
    (hsepv : ∀ g ∈ fr.separators, controlDifference fr z rec P₀ P₁ e e' g = 0)
    (hold : ∀ v : Place D.F, IsOld (enlargedSet D) v →
      ∀ g ∈ decomposition D.L v, controlDifference fr z rec P₀ P₁ e e' g = 0)
    (hinact : ∀ q ∈ fr.inactive, q ∉ enlargedSet D ∧ q ≠ e ∧ q ≠ e' ∧
      (∀ i, q ≠ P₀ i ∧ q ≠ P₁ i) ∧ controlDifference fr z rec P₀ P₁ e e' (selPhi D q) = 0)
    (hpre : ∀ i (ν : Bool), controlDifference fr z rec P₀ P₁ e e'
        (selTau D (if ν then P₁ i else P₀ i)) = 0 ∧
      controlDifference fr z rec P₀ P₁ e e' (selPhi D (if ν then P₁ i else P₀ i)) = 0) :
    IsCocycle (prefixXiAct fr P₀ P₁) (controlDifference fr z rec P₀ P₁ e e') ∧
      IsLocallyConstant (controlDifference fr z rec P₀ P₁ e e') ∧
      (∀ g, (controlDifference fr z rec P₀ P₁ e e' g).2.2 =
        -(γ * (sectionScalar d e' 1 g - sectionScalar d e 1 g))) ∧
      (∀ v : Place D.F, (IsOld (enlargedSet D) v ∨ (∃ q ∈ fr.inactive, v = .inl q) ∨
        ∃ i, ∃ ν : Bool, v = .inl (if ν then P₁ i else P₀ i)) →
        ∀ g ∈ decomposition D.L v, controlDifference fr z rec P₀ P₁ e e' g = 0) ∧
      (∀ q, q ∉ enlargedSet D → q ≠ e → q ≠ e' →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
          controlDifference fr z rec P₀ P₁ e e' g = 0) ∧
      controlDifference fr z rec P₀ P₁ e e' (selTau D e') = z ∧
      controlDifference fr z rec P₀ P₁ e e' (selTau D e) = -z := by
  set K := controlField fr P₀ P₁
  set Δ := controlDifference fr z rec P₀ P₁ e e' with hΔdef
  have hζ' : IsPrimitiveRoot (zetaL D : D.L) D.p := (IsPrimitiveRoot.coe_units_iff).mpr (hζ D)
  have hp : ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → (D.p : 𝓞 D.F) ∉ q.asIdeal :=
    fun q hq h => hq ((hbig D).2.1 q h)
  obtain ⟨e₀, he₀⟩ := basePrime_isSome ha he
  have he₀' : basePrime fr P₀ P₁ rec e' = some e₀ := (basePrime_congr hcl.symm).trans he₀
  set y := endpointUnit fr P₀ P₁ rec e' * (endpointUnit fr P₀ P₁ rec e)⁻¹ with hydef
  have hΔ : ∀ g, Δ g = kummerTransfer K (fun c => Quotient.out c) (prefixXiAct fr P₀ P₁)
      (algebraMap K D.L y.val) z g := fun g => controlAt_sub hc hζ' he he' g
  have hy := ord_endpointQuotient (rec := rec) he₀ he₀'
  have hyinv : ∀ w, ((ord w y⁻¹ : ℤ) : ZMod D.p) =
      (if w = primeOver K e then 1 else 0) - (if w = primeOver K e' then 1 else 0) := by
    intro w
    rw [ord_inv_unit, Int.cast_neg, hy w]
    ring
  have hcoc : IsCocycle (prefixXiAct fr P₀ P₁) Δ :=
    isCocycle_sub hc.distrib (controlAt_cocycle hc hζ' e') (controlAt_cocycle hc hζ' e)
  have hlc : IsLocallyConstant Δ :=
    (controlAt_isLocallyConstant hc e').sub (controlAt_isLocallyConstant hc e)
  have hunr : ∀ q, q ∉ enlargedSet D → q ≠ e → q ≠ e' → (∀ i, q ≠ P₀ i ∧ q ≠ P₁ i) →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), Δ g = 0 := by
    intro q hq hqe hqe' hqP g hg
    rw [hΔ]
    exact transfer_inertia_zero hc hζ' y hy hq (hp q hq) hqP hqe hqe' hg
  have hpe : (D.p : 𝓞 D.F) ∉ e.asIdeal := hp e he.1
  have hpe' : (D.p : 𝓞 D.F) ∉ e'.asIdeal := hp e' he'.1
  have hτ' : Δ (selTau D e') = z := by
    rw [hΔ]
    exact transfer_tame hc hζ' y hy hee he' hpe' (htame D e' hpe').1 _ (hunif D e')
  have hτ : Δ (selTau D e) = -z := by
    rw [hΔ]
    have h1 := kummerTransfer_inv K hζ' hc.roots hc.distrib xi_torsion (isTransversal_out _) y⁻¹ z
      (selTau D e)
    rw [inv_inv] at h1
    rw [h1, transfer_tame hc hζ' y⁻¹ hyinv (Ne.symm hee) he hpe (htame D e hpe).1 _ (hunif D e)]
  have hpreD : ∀ i (ν : Bool), ∀ g ∈ decomposition D.L (.inl (if ν then P₁ i else P₀ i)),
      Δ g = 0 := by
    intro i ν
    have hq : (if ν then P₁ i else P₀ i) ∉ enlargedSet D := by
      cases ν
      · simpa using (hc.outside i).1
      · simpa using (hc.outside i).2
    refine cocycle_decomposition_zero hc hlc hcoc _ ?_ (hpre i ν).2
    exact cocycle_inertia_zero htame hζ hbig hlat hfs hls hc hlc hcoc hq (hp _ hq) (hpre i ν).1
  have hprefix : ∀ q : PrimeIdeal D.F, (∃ i, ∃ ν : Bool, q = if ν then P₁ i else P₀ i) ∨
      ∀ i, q ≠ P₀ i ∧ q ≠ P₁ i := by
    intro q
    by_cases h : ∃ i, ∃ ν : Bool, q = if ν then P₁ i else P₀ i
    · exact Or.inl h
    · refine Or.inr fun i => ⟨fun h0 => h ⟨i, false, by simpa using h0⟩,
        fun h1 => h ⟨i, true, by simpa using h1⟩⟩
  have hinert : ∀ q, q ∉ enlargedSet D → q ≠ e → q ≠ e' →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), Δ g = 0 := by
    intro q hq hqe hqe' g hg
    rcases hprefix q with ⟨i, ν, rfl⟩ | hqP
    · exact hpreD i ν g (Ideal.inertia_le_stabilizer _ hg)
    · exact hunr q hq hqe hqe' hqP g hg
  have hloc : ∀ v : Place D.F, (IsOld (enlargedSet D) v ∨ (∃ q ∈ fr.inactive, v = .inl q) ∨
      ∃ i, ∃ ν : Bool, v = .inl (if ν then P₁ i else P₀ i)) →
      ∀ g ∈ decomposition D.L v, Δ g = 0 := by
    rintro v (hv | ⟨q, hq, rfl⟩ | ⟨i, ν, rfl⟩)
    · exact hold v hv
    · obtain ⟨hqS, hqe, hqe', hqP, hφ⟩ := hinact q hq
      exact cocycle_decomposition_zero hc hlc hcoc q (hunr q hqS hqe hqe' hqP) hφ
    · exact hpreD i ν
  have famE := scalarSection_family (d := d) hsec he.1 hne
  have famE' := scalarSection_family (d := d) hsec he'.1 hne'
  set η : Gal(D.L/D.F) → ZMod D.p :=
    fun g => γ * (sectionScalar d e' 1 g - sectionScalar d e 1 g) with hηdef
  set δ : Gal(D.L/D.F) → ZMod D.p := fun g => (Δ g).2.2 + η g with hδdef
  have hδl : IsLocallyConstant δ :=
    (hlc.comp fun X => X.2.2).add ((IsLocallyConstant.const γ).mul (famE'.1.sub famE.1))
  have hδadd : ∀ g h, δ (g * h) = δ g + δ h := by
    intro g h
    simp only [hδdef, hηdef, cocycle_last_additive hcoc g h, famE.2.1 g h, famE'.2.1 g h]
    ring
  have hτe' : selTau D e' ∈ (primeAbove D.L e').inertia Gal(D.L/D.F) := (htame D e' hpe').1.1
  have hτe : selTau D e ∈ (primeAbove D.L e).inertia Gal(D.L/D.F) := (htame D e hpe).1.1
  have hδ0 : δ = 0 := by
    refine hsep.2 δ hδl hδadd (fun q hq hqi g hg => ?_) (fun g hg => ?_)
    · by_cases hqe' : q = e'
      · subst hqe'
        refine additive_inertia_zero htame hpe' hδl hδadd ?_ g hg
        simp only [hδdef, hηdef, hτ', hz, famE'.2.2.1, famE.2.2.2 q he'.1 (Ne.symm hee) _ hτe']
        ring
      by_cases hqe : q = e
      · subst hqe
        refine additive_inertia_zero htame hpe hδl hδadd ?_ g hg
        simp only [hδdef, hηdef, hτ, Prod.snd_neg, hz, famE.2.2.1,
          famE'.2.2.2 q he.1 hee _ hτe]
        ring
      simp only [hδdef, hηdef, hinert q hq hqe hqe' g hg, Prod.snd_zero,
        famE'.2.2.2 q hq hqe' g hg, famE.2.2.2 q hq hqe g hg, sub_zero, mul_zero, add_zero]
    · simp only [hδdef, hηdef, hsepv g hg, hηsep g hg, Prod.snd_zero, sub_self, mul_zero,
        add_zero]
  have hlast : ∀ g, (Δ g).2.2 = -η g := fun g => by
    have h := congrFun hδ0 g
    simp only [hδdef, Pi.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  exact ⟨hcoc, hlc, hlast, hloc, hinert, hτ', hτ⟩

end B0199.Moment.Means
