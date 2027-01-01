module

public import B0200.Discriminant.QuadraticExtension
public import B0200.Signs.Proportion
public import B0200.Densities.Covering
public import B0200.Densities.Removal
public import B0198.Main
public import B0198.Arithmetic.DiscriminantBound

public section

namespace B0200

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem relativeDiscriminant_exponent_le (F : Type) [Field F] [NumberField F] (x : Fˣ)
    (p : PrimeIdeal F) : ∃ e : ℕ,
      p.maxPowDividing (relativeDiscriminant F (quadraticExtension
        (QuotientGroup.mk x : SquareClass F))) = p.asIdeal ^ e ∧
      e ≤ 2 * (ord p (Units.mk0 2 (by simp))).toNat + 1 ∧
      ((2 : 𝓞 F) ∉ p.asIdeal → e = (ord p x % 2).toNat) := by
  obtain ⟨-, hd⟩ := (discriminantExponents F).2 x
  exact ⟨_, (relativeDiscriminant_quadraticExtension _).2.1 p, (hd p).1, (hd p).2⟩

theorem quadratic_discriminant_order : Statements.QuadraticDiscriminantOrder := by
  intro F _ _
  refine ⟨fun K _ _ h2 => exists_nonsquare K h2, ?_,
    fun K h2 => exists_unique_quadraticExtension K h2, fun a => ?_⟩
  · intro K _ _ _ h2 x hxF hxK
    exact quadratic_discriminant (F := F) (K := K) h2 x hxF hxK
  · obtain ⟨h1, h2, h3, h4⟩ := relativeDiscriminant_quadraticExtension a
    exact ⟨h1, h2, h3, h4, fun S => ⟨fun p => discriminantExponent p
      (localClass (p.adicCompletion F) a), h2, rfl⟩⟩

theorem relativeDiscriminantNorm_fun (F : Type) [Field F] [NumberField F] :
    (fun a : SquareClass F => relativeDiscriminantNorm a) = discriminantNorm :=
  funext fun a => (relativeDiscriminant_quadraticExtension a).2.2.1

theorem rank_densities (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (hS : Covers E S) (hΩ : Ω.Nonempty) :
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let U := localFamily S Ω
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy N U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N U r h) atTop (𝓝 ρ) ∧
      Tendsto (momentBy N U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 ρ)) ∧
    Tendsto (massBy N U fun a => r a = 0) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (massBy N U fun a => r a = 1) atTop (𝓝 ρ) ∧
    Tendsto (massBy N U fun a => 2 ≤ r a) atTop (𝓝 0) := by
  intro N U ρ r
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := B0198.goldfeld_conjecture 𝒜 w hE F E S Ω hS hΩ
  rw [show N = discriminantNorm from relativeDiscriminantNorm_fun F]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem rank_densities_real (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (hR : RealPlaceTheorems w) (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (v : InfinitePlace F)
    (hS : Covers E S) (hΩ : Ω.Nonempty) (hv : v.IsReal) (hfree : FreeAt Ω v) :
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let U := localFamily S Ω
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy N U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 (1 / 2)) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N U r h) atTop (𝓝 (1 / 2)) ∧
      Tendsto (momentBy N U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 (1 / 2))) ∧
    Tendsto (massBy N U fun a => r a = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N U fun a => r a = 1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N U fun a => 2 ≤ r a) atTop (𝓝 0) := by
  intro N U r
  have hρ := half_signs w hR E Ω v hv hΩ hfree
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rank_densities 𝒜 w hE F E S Ω hS hΩ
  rw [hρ] at h2 h3 h4 h5
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h4
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem rank_densities_univ (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (hR : RealPlaceTheorems w) (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (hv : ∃ v : InfinitePlace F, v.IsReal) :
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy N Set.univ fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N Set.univ fun a => w.global F (quadraticTwist E a) = -1) atTop
      (𝓝 (1 / 2)) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N Set.univ r h) atTop (𝓝 (1 / 2)) ∧
      Tendsto (momentBy N Set.univ (fun a => (analyticRank (quadraticTwist E a)).toNat) h)
        atTop (𝓝 (1 / 2))) ∧
    Tendsto (massBy N Set.univ fun a => r a = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N Set.univ fun a => r a = 1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N Set.univ fun a => 2 ≤ r a) atTop (𝓝 0) := by
  intro N r
  obtain ⟨v, hv⟩ := hv
  obtain ⟨S, hS⟩ := exists_covers E
  have hfree : FreeAt (Set.univ : Set (LocalClasses S)) v := fun _ _ _ _ _ => Set.mem_univ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    rank_densities_real 𝒜 w hE hR F E S Set.univ v hS ⟨1, Set.mem_univ _⟩ hv hfree
  have hU : localFamily S (Set.univ : Set (LocalClasses S)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Set.mem_univ _
  rw [hU] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem rank_densities_rat (𝒜 : RealizationClass) (w : RootNumbers) (hE : ExternalTheorems 𝒜 w)
    (hR : RealPlaceTheorems w) (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    let N := fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs
    let U := {a : SquareClass ℚ | a ≠ 1}
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy N U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global ℚ (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N U fun a => w.global ℚ (quadraticTwist E a) = -1) atTop (𝓝 (1 / 2)) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N U r h) atTop (𝓝 (1 / 2)) ∧
      Tendsto (momentBy N U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 (1 / 2))) ∧
    Tendsto (massBy N U fun a => r a = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N U fun a => r a = 1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N U fun a => 2 ≤ r a) atTop (𝓝 0) := by
  intro N U r
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    rank_densities_univ 𝒜 w hE hR ℚ E ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  have hN : N = fun a => relativeDiscriminantNorm a := funext fun a => by
    obtain ⟨-, -, h, h'⟩ := relativeDiscriminant_quadraticExtension a
    change (discr (quadraticExtension a)).natAbs = relativeDiscriminantNorm a
    rw [h', h, NumberField.discr_rat]
    simp
  have hU : U = Set.univ \ {1} := by
    ext a
    simp [U]
  rw [hN, hU]
  have hrel (a : SquareClass ℚ) : relativeDiscriminantNorm a = discriminantNorm a :=
    congrFun (relativeDiscriminantNorm_fun ℚ) a
  have hsub : ∀ X, sampleBy (fun a : SquareClass ℚ => relativeDiscriminantNorm a) Set.univ X =
      {a | relativeDiscriminantNorm a ≤ X} := fun X => Set.ext fun a => by simp [sampleBy]
  have hfin' : ∀ X, {a : SquareClass ℚ | relativeDiscriminantNorm a ≤ X}.Finite := fun X =>
    (finiteDiscriminantSublevels ℚ X).subset fun a ha => by
      simpa [Set.mem_ofPred_eq, hrel] using ha
  have hfin : ∀ X, (sampleBy (fun a : SquareClass ℚ => relativeDiscriminantNorm a)
      Set.univ X).Finite := fun X => by
    rw [hsub]
    exact hfin' X
  have hcard : Tendsto (fun X => (Nat.card (sampleBy (fun a : SquareClass ℚ =>
      relativeDiscriminantNorm a) Set.univ X) : ℝ)) atTop atTop := by
    refine (tendsto_card_sublevel (fun a : SquareClass ℚ => relativeDiscriminantNorm a)
      hfin').congr fun X => ?_
    rw [hsub]
  have R := fun (f : SquareClass ℚ → ℝ) (L : ℝ) h =>
    tendsto_averageBy_diff_singleton (Set.mem_univ 1) hfin hcard (f := f) (L := L) h
  exact ⟨R _ _ h1, R _ _ h2, fun h hh => ⟨R _ _ (h3 h hh).1, R _ _ (h3 h hh).2⟩, R _ _ h4,
    R _ _ h5, R _ _ h6⟩


theorem quadratic_twist_ranks : Statements.QuadraticTwistRanks := by
  intro 𝒜 w hE
  refine ⟨fun F _ _ E _ S Ω hS hΩ => ?_, fun hR E _ => rank_densities_rat 𝒜 w hE hR E⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rank_densities 𝒜 w hE F E S Ω hS hΩ
  exact ⟨h1, h2, h3, h4, h5, h6, fun hR ⟨v, hv, hfree⟩ => half_signs w hR E Ω v hv hΩ hfree⟩

end B0200
