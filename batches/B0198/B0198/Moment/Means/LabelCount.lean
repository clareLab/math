module

public import B0198.Moment.Means.LabelColours

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField Filter Topology

variable {D : Datum}

abbrev LabelColour (fr : CubeFrame D) (m : ℕ) : Type :=
  (↥(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) → Residue D fr.d.lattice m) ×
  (Fin fr.k → Residue D fr.d.lattice m) × Residue D fr.d.lattice m × Residue D fr.d.lattice m ×
  ((v : {v : Place D.F // IsOld (enlargedSet D) v}) → Option (twistedRestrictionSet fr.d m v.1)) ×
  (↥fr.inactive → Residue D fr.d.lattice (m + 1) × ZMod 2)

open scoped Classical in
def labelColour (fr : CubeFrame D) (m : ℕ) (t : ActiveTuple fr.k D.F)
    (θ : Gal(D.L/D.F) → Residue D fr.d.lattice m) : LabelColour fr m :=
  (fun g => θ g.1, fun i => θ (selTau D.L (t.1 i)), θ (selTau D.L t.2.1), θ (selTau D.L t.2.2),
    fun v => if h : (fun g : decomposition D.L v.1 => θ g.1) ∈ twistedRestrictionSet fr.d m v.1
      then some ⟨_, h⟩ else none,
    fun q => inactiveColour fr.d m (fr.twistAt t) θ q.1)

theorem quadraticCharacter_selTau_of_inactive (hbig : Arith.IsEnlargedAll)
    (hsec : Local.SectionFamilies) {fr : CubeFrame D} {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {q : PrimeIdeal D.F} (hq : q ∈ fr.inactive)
    (hodd : (2 : 𝓞 D.F) ∉ q.asIdeal) :
    quadraticBit D.L (fr.twistAt t) (selTau D.L q) = 1 ∧
      quadraticCharacter D.L (fr.twistAt t) (selTau D.L q) = -1 := by
  have hmem := (fr.mem_oddSupport_twistAt (hbig D) (Classical.epsilon_spec (hsec D fr.d)) ht
    q).mpr ⟨.inl ⟨q, hq⟩, rfl⟩
  have hb := (quadraticBit_selTau_eq_one_iff (L := D.L) _ q hodd).mpr hmem.2
  refine ⟨hb, ?_⟩
  have hne : quadraticCharacter D.L (fr.twistAt t) (selTau D.L q) ≠ 1 := by
    intro h
    rw [← quadraticBit_eq_zero_iff, hb] at h
    exact one_ne_zero h
  rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt t) (selTau D.L q)) with e | e
  · exact absurd e hne
  · exact e

theorem strictLabel_eq_of_colour (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (htame : Local.TameGeneratorVanishing) {fr : CubeFrame D} {m : ℕ}
    {t t' : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    {θ θ' : Gal(D.L/D.F) → Residue D fr.d.lattice m}
    (hθ : θ ∈ representatives fr.d m (fr.twistAt t))
    (hθ' : θ' ∈ representatives fr.d m (fr.twistAt t'))
    (e : labelColour fr m t θ = labelColour fr m t' θ') :
    fr.strictLabel m t θ = fr.strictLabel m t' θ' := by
  simp only [labelColour, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  unfold CubeFrame.strictLabel
  refine Prod.ext e1 (Prod.ext ?_ (Prod.ext e2 (Prod.ext e3 e4)))
  funext v g
  dsimp only
  refine ite_zero_eq Iff.rfl fun hc => ?_
  rcases hc with hv | ⟨q, hq, rfl⟩
  · have h1 : (fun g : decomposition D.L v => θ g.1) ∈ twistedRestrictionSet fr.d m v :=
      ⟨_, θ, hθ.1, hθ.2.1, rfl⟩
    have h2 : (fun g : decomposition D.L v => θ' g.1) ∈ twistedRestrictionSet fr.d m v :=
      ⟨_, θ', hθ'.1, hθ'.2.1, rfl⟩
    have h := congrFun e5 ⟨v, hv⟩
    dsimp only at h
    rw [dite_eq_left h1, dite_eq_left h2] at h
    exact congrFun (congrArg Subtype.val (Option.some_injective _ h)) g
  · have hqS' : q ∉ enlargedSet D := not_mem_enlargedSet_of_inactive ht hq
    have hqS : q ∉ D.S := fun h => hqS' ((hbig D).1 h)
    have hodd : (2 : 𝓞 D.F) ∉ q.asIdeal := fun h => hqS' ((hbig D).1 (D.dyadic q h))
    obtain ⟨hb, hτ⟩ := quadraticCharacter_selTau_of_inactive hbig hsec ht hq hodd
    obtain ⟨hb', hτ'⟩ := quadraticCharacter_selTau_of_inactive hbig hsec ht' hq hodd
    have h := congrFun e6 ⟨q, hq⟩
    dsimp only at h
    have hψ := bit_eq_on_decomposition htame hodd (congrArg Prod.snd h) (hb.trans hb'.symm)
    exact inactive_eq hθ hθ' hqS hodd hτ hτ' hψ (congrArg Prod.fst h) g.1 g.2

theorem finite_image_of_colour {α β γ : Type} [Finite γ] (s : Set α) (f : α → β) (φ : α → γ)
    (h : ∀ a ∈ s, ∀ a' ∈ s, φ a = φ a' → f a = f a') : (f '' s).Finite := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  let G : γ → β := fun c => if hc : ∃ a ∈ s, φ a = c then f hc.choose else f a₀
  refine (Set.finite_range G).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  have hc : ∃ a' ∈ s, φ a' = φ a := ⟨a, ha, rfl⟩
  refine ⟨φ a, ?_⟩
  dsimp only [G]
  rw [dite_eq_left hc]
  exact h _ hc.choose_spec.1 _ ha hc.choose_spec.2

theorem card_labelColour (fr : CubeFrame D) (m : ℕ) [Finite (Residue D fr.d.lattice m)]
    [Finite (Residue D fr.d.lattice (m + 1))] :
    Nat.card (LabelColour fr m) =
      Nat.card (Residue D fr.d.lattice m) ^
          (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))).card *
        (Nat.card (Residue D fr.d.lattice m) ^ fr.k *
          (Nat.card (Residue D fr.d.lattice m) * (Nat.card (Residue D fr.d.lattice m) *
            (Nat.card ((v : {v : Place D.F // IsOld (enlargedSet D) v}) →
              Option (twistedRestrictionSet fr.d m v.1)) *
              (Nat.card (Residue D fr.d.lattice (m + 1)) * 2) ^ fr.inactive.card)))) := by
  have h1 : Nat.card (↥(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) →
      Residue D fr.d.lattice m) = Nat.card (Residue D fr.d.lattice m) ^
        (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))).card := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥(separatingSet _ _)), Fintype.card_coe]
  have h2 : Nat.card (Fin fr.k → Residue D fr.d.lattice m) =
      Nat.card (Residue D fr.d.lattice m) ^ fr.k := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin fr.k), Fintype.card_fin]
  have h3 : Nat.card (↥fr.inactive → Residue D fr.d.lattice (m + 1) × ZMod 2) =
      (Nat.card (Residue D fr.d.lattice (m + 1)) * 2) ^ fr.inactive.card := by
    rw [Nat.card_fun, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := ↥fr.inactive),
      Fintype.card_coe]
  simp only [LabelColour, Nat.card_prod, h1, h2, h3]

theorem label_arith {L V W N σ z k H V₁ : ℕ} {c₀ b : ℝ} (hb : 0 ≤ b) (hc₀ : 0 ≤ c₀)
    (hL : L ≤ V ^ σ * (V ^ k * (V * (V * (N * (W * 2) ^ z)))))
    (hσ : σ ≤ (V₁ + 1) * z + H) (hz : (z : ℝ) ≤ c₀ * (1 + b)) :
    (L : ℝ) ≤ Real.exp (Real.log (((V + 1) * (2 * W + 1) * (N + 1) : ℕ) : ℝ) *
      (((V₁ : ℝ) + 2) * c₀ + H + k + 3) * (1 + b) ^ 2) := by
  set E : ℕ := (V + 1) * (2 * W + 1) * (N + 1) with hE
  have hV : V ≤ E := by
    have : V + 1 ≤ E := by
      rw [hE, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hW : W * 2 ≤ E := by
    have : 2 * W + 1 ≤ E := by
      rw [hE, mul_comm (V + 1), mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hN : N ≤ E := by
    have : N + 1 ≤ E := by
      rw [hE]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hE1 : 1 ≤ E := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnat : L ≤ E ^ (σ + k + 3 + z) := by
    calc L ≤ _ := hL
      _ ≤ E ^ σ * (E ^ k * (E * (E * (E * E ^ z)))) := by
          gcongr
      _ = E ^ (σ + k + 3 + z) := by ring
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr (by omega)
  have hlogE : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast hE1)
  have hu : 1 ≤ 1 + b := by linarith
  have hn : ((σ + k + 3 + z : ℕ) : ℝ) ≤ (((V₁ : ℝ) + 2) * c₀ + H + k + 3) * (1 + b) ^ 2 := by
    have hσR : (σ : ℝ) ≤ ((V₁ : ℝ) + 1) * z + H := by exact_mod_cast hσ
    have e1 : ((V₁ : ℝ) + 2) * z ≤ ((V₁ : ℝ) + 2) * (c₀ * (1 + b)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have hA : 0 ≤ ((V₁ : ℝ) + 2) * c₀ + H + k + 3 := by positivity
    have e2 : ((V₁ : ℝ) + 2) * c₀ + H + k + 3 ≤ (((V₁ : ℝ) + 2) * c₀ + H + k + 3) * (1 + b) :=
      le_mul_of_one_le_right hA hu
    have e3 : (((V₁ : ℝ) + 2) * c₀ + H + k + 3) * (1 + b) ≤
        (((V₁ : ℝ) + 2) * c₀ + H + k + 3) * (1 + b) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hA (by linarith)) hu
    have e4 : (H : ℝ) + k + 3 ≤ ((H : ℝ) + k + 3) * (1 + b) :=
      le_mul_of_one_le_right (by positivity) hu
    push_cast
    nlinarith
  calc (L : ℝ) ≤ ((E ^ (σ + k + 3 + z) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = Real.exp (((σ + k + 3 + z : ℕ) : ℝ) * Real.log E) := by
        rw [Real.exp_nat_mul, Real.exp_log hEpos, Nat.cast_pow]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hn hlogE
        calc ((σ + k + 3 + z : ℕ) : ℝ) * Real.log E =
            Real.log E * ((σ + k + 3 + z : ℕ) : ℝ) := by ring
          _ ≤ _ := this
          _ = _ := by ring

theorem labelBound_of (hbig : Arith.IsEnlargedAll)
    (hsec : Local.SectionFamilies) (htame : Local.TameGeneratorVanishing)
    (hsup : Arith.SupportMoments) (d : LowDatum D) (k m : ℕ) (hm : 1 ≤ m) (hk : 7 ≤ k) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X, LabelBound d k m C X x := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hC₀, -⟩ := regConstK'_pos (D := D) hsup hbig (k := k) (by omega)
  have : Finite (Residue D d.lattice (m + 1)) := residue_finite_succ (lowLattice_isStable d) m
  have : Finite (Residue D d.lattice (m + 1 + 1)) :=
    residue_finite_succ (lowLattice_isStable d) (m + 1)
  have := finite_oldPlaces (D := D)
  have hR : ∀ v, Finite (twistedRestrictionSet d (m + 1) v) := fun v =>
    (twistedRestrictionSet_finite d m v).to_subtype
  refine ⟨Real.log (((Nat.card (Residue D d.lattice (m + 1)) + 1) *
      (2 * Nat.card (Residue D d.lattice (m + 1 + 1)) + 1) *
      (Nat.card ((v : {v : Place D.F // IsOld (enlargedSet D) v}) →
        Option (twistedRestrictionSet d (m + 1) v.1)) + 1) : ℕ) : ℝ) *
    (((Nat.card (Residue D d.lattice 1) : ℝ) + 2) * (regConstK' D k).1 +
      (Nat.card (tameCocycles d ∅) *
        Nat.card (B0198.RamifiedCharacters.powerClasses D.F 2 (enlargedSet D)) : ℕ) + k + 3),
    ?_⟩
  filter_upwards [tendsto_loglog_atTop.eventually_ge_atTop 0] with X hb0 x hx
  have hb : 0 ≤ bOf X := hb0
  have hina : ((mkFrame d k X x).inactive.card : ℝ) ≤ (regConstK' D k).1 * (1 + bOf X) := by
    obtain ⟨a, ha, hsub⟩ := inactive_card_le hbig hsec hx
    have h1 : ((oddSupport (enlargedSet D) a).ncard : ℝ) ≤ (regConstK' D k).1 * bOf X :=
      ha.2.1.1
    have h2 : ((mkFrame d k X x).inactive.card : ℝ) ≤ (oddSupport (enlargedSet D) a).ncard := by
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard hsub (B0198.Moment.Cube.oddSupport_finite _ a)
    nlinarith
  have hfinite : Finite (LabelColour (mkFrame d k X x) (m + 1)) := by
    have : Finite (Residue D d.lattice (m + 1) →+ ZMod 2) :=
      Finite.of_injective _ DFunLike.coe_injective
    infer_instance
  set s : Set (ActiveTuple k D.F × (Gal(D.L/D.F) → Residue D d.lattice (m + 1))) :=
    {p | LabelTuple d k X x p.1 ∧
      p.2 ∈ representatives d (m + 1) ((mkFrame d k X x).twistAt p.1)} with hs
  have hcol : ∀ p ∈ s, ∀ p' ∈ s,
      labelColour (mkFrame d k X x) (m + 1) p.1 p.2 =
        labelColour (mkFrame d k X x) (m + 1) p'.1 p'.2 →
      (mkFrame d k X x).strictLabel (m + 1) p.1 p.2 =
        (mkFrame d k X x).strictLabel (m + 1) p'.1 p'.2 :=
    fun p hp p' hp' e => strictLabel_eq_of_colour hbig hsec htame hp.1.1 hp'.1.1 hp.2 hp'.2 e
  have hfin := finite_image_of_colour s _ _ hcol
  have hcard := ncard_image_le_of_colour s _ _ hcol
  refine ⟨hfin.toFinset, fun t ht θ hθ => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨(t, θ), ⟨ht, hθ⟩, rfl⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    rw [card_labelColour] at hcard
    exact label_arith hb (le_of_lt hC₀) hcard (card_separatingSet_le hbig htame d _) hina

end B0198.Moment.Means
