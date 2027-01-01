module

public import B0198.Moment.Cube.LiftLabels
public import B0198.Moment.Cube.SeparatingSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem half_le_one_add_bOf (X : ℕ) : (1 / 2 : ℝ) ≤ 1 + bOf X := by
  unfold bOf
  rcases Nat.lt_or_ge X 2 with h | h
  · interval_cases X <;> norm_num
  · have h2 : (2 : ℝ) ≤ X := by exact_mod_cast h
    have hl : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) h2
    have hl2 := Real.log_two_gt_d9
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have he : Real.exp (-(1 / 2 : ℝ)) ≤ Real.log X := by
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) h1
      norm_num at this ⊢
      linarith
    have := (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < Real.log X)).mpr he
    linarith

theorem residue_subsingleton_zero (T : Set (Space D.n)) : Subsingleton (Residue D T 0) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  exact AddSubgroup.mem_map.mpr ⟨_, (-x + y).2, by simp⟩

theorem residue_finite_all {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    ∀ m : ℕ, Finite (Residue D T m)
  | 0 => by
    have := residue_subsingleton_zero (D := D) T
    exact Finite.of_subsingleton
  | m + 1 => residue_finite_succ hT m

open scoped Classical in
theorem separatingSet_spec (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)) :
    IsSeparating d ↑Z ↑(separatingSet d ↑Z) ∧ ∀ E' : Finset Gal(D.L/D.F),
      IsSeparating d ↑Z ↑E' → (separatingSet d ↑Z).card ≤ E'.card := by
  have hex : ∃ n, ∃ E : Finset Gal(D.L/D.F), IsSeparating d ↑Z ↑E ∧ E.card = n := by
    obtain ⟨E, hE⟩ := exists_isSeparating hTame hS d Z
    exact ⟨_, E, hE, rfl⟩
  obtain ⟨E₀, hE₀, hc⟩ := Nat.find_spec hex
  exact Classical.epsilon_spec (p := fun E : Finset Gal(D.L/D.F) => IsSeparating d ↑Z ↑E ∧
    ∀ E' : Finset Gal(D.L/D.F), IsSeparating d ↑Z ↑E' → E.card ≤ E'.card)
    ⟨E₀, hE₀, fun E' hE' => by rw [hc]; exact Nat.find_min' hex ⟨E', hE', rfl⟩⟩

theorem separatingSet_card_le (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)) :
    (separatingSet d (Z : Set (PrimeIdeal D.F))).card ≤
      (separatingSet d ((∅ : Finset (PrimeIdeal D.F)) : Set (PrimeIdeal D.F))).card + Z.card := by
  classical
  set E₀ := separatingSet d ((∅ : Finset (PrimeIdeal D.F)) : Set (PrimeIdeal D.F))
  have h0 := (separatingSet_spec hTame hS d ∅).1
  have key : ∀ {W : Type} [Zero W] (z : Gal(D.L/D.F) → W),
      (∀ g ∈ tameGenerators D ↑Z, z g = 0) →
      (∀ g ∈ (↑(E₀ ∪ Z.image (selTau D.L)) : Set Gal(D.L/D.F)), z g = 0) →
      (∀ g ∈ tameGenerators D ↑(∅ : Finset (PrimeIdeal D.F)), z g = 0) ∧
        ∀ g ∈ (↑E₀ : Set Gal(D.L/D.F)), z g = 0 := by
    intro W _ z ht hE
    refine ⟨?_, fun g hg => hE g (Finset.mem_coe.mpr (Finset.mem_union_left _ hg))⟩
    rintro g ⟨q, hqS, -, hq2, rfl⟩
    by_cases hqZ : q ∈ Z
    · exact hE _ (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqZ)))
    · exact ht _ ⟨q, hqS, fun h => hqZ (Finset.mem_coe.mp h), hq2, rfl⟩
  have hsep : IsSeparating d (Z : Set (PrimeIdeal D.F)) ↑(E₀ ∪ Z.image (selTau D.L)) := by
    refine ⟨fun z hz hc ht hE => ?_, fun z hz hc ht hE => ?_⟩
    · obtain ⟨h1, h2⟩ := key z ht hE
      exact h0.1 z hz hc h1 h2
    · obtain ⟨h1, h2⟩ := key z ht hE
      exact h0.2 z hz hc h1 h2
  calc _ ≤ _ := (separatingSet_spec hTame hS d Z).2 _ hsep
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _

theorem card_image_le_pow {G R : Type} [Finite R] {k : ℕ} (E : Finset G)
    (τ : Fin k → G) (σ₁ σ₂ : G) (reps : Set (G → R))
    (hdet : ∀ θ ∈ reps, ∀ θ' ∈ reps, (∀ g ∈ E, θ g = θ' g) → (∀ i, θ (τ i) = θ' (τ i)) →
      θ σ₁ = θ' σ₁ → θ σ₂ = θ' σ₂ → θ = θ') :
    reps.Finite ∧ reps.ncard ≤ Nat.card R ^ (E.card + k + 2) := by
  let ι : (G → R) → (↥E → R) × (Fin k → R) × R × R := fun θ =>
    (fun g => θ g.1, fun i => θ (τ i), θ σ₁, θ σ₂)
  have hι : Set.InjOn ι reps := fun θ hθ θ' hθ' h =>
    hdet θ hθ θ' hθ' (fun g hg => congrFun (congrArg Prod.fst h) ⟨g, hg⟩)
      (fun i => congrFun (congrArg (fun p => p.2.1) h) i) (congrArg (fun p => p.2.2.1) h)
      (congrArg (fun p => p.2.2.2) h)
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hι, ?_⟩
  calc reps.ncard = (ι '' reps).ncard := hι.ncard_image.symm
    _ ≤ Nat.card ((↥E → R) × (Fin k → R) × R × R) := Set.ncard_le_card _
    _ = Nat.card R ^ (E.card + k + 2) := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
        Nat.card_eq_fintype_card (α := ↥E), Fintype.card_coe,
        Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]
      ring

theorem ncard_bound {N c k e i : ℕ} {C₀ b : ℝ} (hb : 1 / 2 ≤ 1 + b) (he : e ≤ c + i)
    (hi : (i : ℝ) ≤ C₀ * (1 + b)) (n : ℕ) (hn : n ≤ N ^ (e + k + 2)) :
    (n : ℝ) ≤ 2 ^ ((N : ℝ) * (2 * (c + k + 2) + C₀) * (1 + b)) := by
  have hnat : n ≤ 2 ^ (N * (e + k + 2)) :=
    calc n ≤ N ^ (e + k + 2) := hn
      _ ≤ (2 ^ N) ^ (e + k + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * (e + k + 2)) := (pow_mul _ _ _).symm
  have he' : (e : ℝ) ≤ c + i := by exact_mod_cast he
  have hE : ((e + k + 2 : ℕ) : ℝ) ≤ (2 * (c + k + 2) + C₀) * (1 + b) := by
    push_cast
    have h1 : ((c : ℝ) + k + 2) * (1 / 2) ≤ ((c : ℝ) + k + 2) * (1 + b) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    nlinarith
  have hexp : ((N * (e + k + 2) : ℕ) : ℝ) ≤ (N : ℝ) * (2 * (c + k + 2) + C₀) * (1 + b) := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
  calc (n : ℝ) ≤ ((2 ^ (N * (e + k + 2)) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((N * (e + k + 2) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

theorem strictLabelCount_of (hdet : RepresentativesDetermined)
    (hcard : ∀ (D : Datum) (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)),
      (separatingSet d (Z : Set (PrimeIdeal D.F))).card ≤
        (separatingSet d ((∅ : Finset (PrimeIdeal D.F)) : Set (PrimeIdeal D.F))).card +
          Z.card) :
    StrictLabelCount := by
  intro D d m k C₀ _
  refine ⟨(Nat.card (Residue D d.lattice m) : ℝ) * (2 * ((separatingSet d
    ((∅ : Finset (PrimeIdeal D.F)) : Set (PrimeIdeal D.F))).card + k + 2) + C₀), ?_⟩
  intro fr t hd hk hZ ht n
  subst hd
  subst hk
  have hfin := residue_finite_all (lowLattice_isStable fr.d) m
  have hn : n = fr.strictLabel m t '' representatives fr.d m (fr.twistAt t) :=
    Set.ext fun _ => Iff.rfl
  obtain ⟨hrep, hcount⟩ := card_image_le_pow (R := Residue D fr.d.lattice m)
    (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) (fun i => selTau D.L (t.1 i))
    (selTau D.L t.2.1) (selTau D.L t.2.2) (representatives fr.d m (fr.twistAt t))
    (fun θ hθ θ' hθ' h1 h2 h3 h4 => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have := residue_subsingleton_zero (D := D) fr.d.lattice
        funext g
        exact Subsingleton.elim _ _
      · exact hdet D fr t m hm ht θ hθ θ' hθ' h1 h2 h3 h4)
  refine ⟨by rw [hn]; exact hrep.image _, ?_⟩
  exact ncard_bound (half_le_one_add_bOf fr.X) (hcard D fr.d fr.inactive) hZ n.ncard
    (by rw [hn]; exact (Set.ncard_image_le hrep).trans hcount)

end B0198.Moment.Cube
