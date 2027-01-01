module

public import B0198.RamifiedCharacters.Core.LowGoodSupport

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

variable {D : Datum}

theorem residue_neg {T : Set (Space D.n)} (x : Residue D T 1) : -x = x := by
  rw [← neg_one_smul (ZMod 2) x, show (-1 : ZMod 2) = 1 by decide, one_smul]

theorem twistedAction_level_one (T : Set (Space D.n)) (a : SquareClass D.F) (g : Gal(D.L/D.F))
    (x : Residue D T 1) : twistedAction D T 1 a g x = residueAction D T 1 g x := by
  unfold twistedAction
  rcases Int.units_eq_one_or (quadraticCharacter D.L a g) with h | h <;> rw [h]
  · rw [Units.val_one, one_zsmul]
  · rw [Units.val_neg, Units.val_one, neg_one_zsmul, residue_neg]

theorem selmer_old {a : SquareClass D.F}
    {u : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a))}
    (sel : Submodule.Quotient.mk u ∈ selmer D.L D.ρ D.S D.C a) {v : Place D.F}
    (hv : IsOld D.S v) :
    Submodule.Quotient.mk (B0198.Twists.restriction (decomposition D.L v)
      (B0198.Twists.twist D.ρ (quadraticCharacter D.L a))
      (localTwist D.L D.ρ v ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype))
      (fun _ => rfl) u) ∈
        D.C v ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype) := by
  unfold selmer at sel
  rw [Submodule.mem_iInf] at sel
  have h := sel v
  rw [Submodule.mem_comap] at h
  unfold restrictionH1 at h
  rw [Submodule.mapQ_apply, ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
  exact h

theorem selmer_new {a : SquareClass D.F}
    {u : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a))}
    (sel : Submodule.Quotient.mk u ∈ selmer D.L D.ρ D.S D.C a) {v : Place D.F}
    (hv : ¬ IsOld D.S v) :
    ∃ x, ∀ g ∈ decomposition D.L v,
      u.1 g = B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g x - x := by
  unfold selmer at sel
  rw [Submodule.mem_iInf] at sel
  have h := sel v
  rw [Submodule.mem_comap] at h
  unfold restrictionH1 at h
  rw [Submodule.mapQ_apply, ite_eq_right_of_eq_false _ _ (eq_false hv), Submodule.mem_bot,
    Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun g hg => hx ⟨g, hg⟩⟩

theorem reduction_isLocallyConstant {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (k : ℕ) {a : SquareClass D.F}
    (u : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)))
    (hu : ∀ g, u.1 g ∈ Lat D T) :
    IsLocallyConstant fun g => toResidue D T k ⟨u.1 g, hu g⟩ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have lim : Tendsto (fun h => u.1 h - u.1 g) (𝓝 g) (𝓝 0) := by
    simpa using (u.2.1.tendsto g).sub_const (u.1 g)
  filter_upwards [lim.eventually_mem ((isOpen_scaled hT k).mem_nhds
    (scaled D T k).zero_mem)] with h hh
  rw [toResidue_eq_iff, ← neg_sub]
  exact neg_mem hh

theorem reduction_crossed {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (k : ℕ) {a : SquareClass D.F}
    (u : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)))
    (hu : ∀ g, u.1 g ∈ Lat D T) (g h : Gal(D.L/D.F)) :
    toResidue D T k ⟨u.1 (g * h), hu (g * h)⟩ =
      toResidue D T k ⟨u.1 g, hu g⟩ + twistedAction D T k a g (toResidue D T k ⟨u.1 h, hu h⟩) := by
  rw [twistedAction_toResidue hT, ← toResidue_add]
  congr 1
  exact Subtype.ext (u.2.2 g h)

theorem reduction_mem_representatives (d : LowDatum D) (k : ℕ) {a : SquareClass D.F}
    {u : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a))}
    (sel : Submodule.Quotient.mk u ∈ selmer D.L D.ρ D.S D.C a)
    (hu : ∀ g, u.1 g ∈ Lat D d.lattice) :
    (fun g => toResidue D d.lattice k ⟨u.1 g, hu g⟩) ∈ representatives d k a := by
  have hT := lattice_stable d
  refine ⟨reduction_isLocallyConstant hT k u hu, reduction_crossed hT k u hu, fun v => ?_⟩
  · unfold localAllowed
    refine ⟨B0198.Twists.restriction (decomposition D.L v)
      (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)) _ (fun _ => rfl) u,
      fun hv => selmer_old sel hv, fun hv => ?_, fun g => hu g.1, fun g => rfl⟩
    obtain ⟨x, hx⟩ := selmer_new sel hv
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, fun g => hx g.1 g.2⟩

theorem ord_mul (p : PrimeIdeal D.F) (x y : D.Fˣ) : ord p (x * y) = ord p x + ord p y := by
  unfold ord
  rw [map_mul, toAdd_mul, neg_add]

theorem selTau_spec (a : SquareClass D.F) {p : PrimeIdeal D.F} (hpS : p ∉ D.S)
    (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hodd : ¬ Even (ord p (Quotient.out a))) :
    selTau D.L p ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) ∧
      ∃ b : D.F, ∃ y : D.L, y ^ 2 = algebraMap D.F D.L b ∧ selTau D.L p y ≠ y := by
  have over := primeAbove_spec (L := D.L) p
  obtain ⟨τ, hτ, hneg⟩ := (ramified_local_condition D.F D.L D.n D.ρ D.S a p D.unram hpS odd
    (fun h => hodd (even_iff_two_dvd.2 h))).1
  have hmove : τ (squareRoot D.L a) ≠ squareRoot D.L a := by
    intro hfix
    have i₀ : Fin D.n := ⟨0, space_dimension_pos D⟩
    have h1 := hneg (Pi.single i₀ 1)
    rw [quadraticCharacter_smul, ite_eq_left_of_eq_true _ _ (eq_true hfix), one_smul,
      D.unram p hpS _ over.1 over.2 τ hτ] at h1
    have h2 : (Pi.single i₀ (1 : ℚ_[2]) : Space D.n) = -Pi.single i₀ 1 := h1
    have h3 := congrFun h2 i₀
    rw [Pi.neg_apply, Pi.single_eq_same] at h3
    norm_num at h3
  exact Classical.epsilon_spec (p := fun τ : Gal(D.L/D.F) =>
    τ ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) ∧
      ∃ a : D.F, ∃ y : D.L, y ^ 2 = algebraMap D.F D.L a ∧ τ y ≠ y)
    ⟨τ, hτ, (Quotient.out a).val, squareRoot D.L a, squareRoot_sq D.L a, hmove⟩

theorem selTau_moves (a : SquareClass D.F) {p : PrimeIdeal D.F} (hpS : p ∉ D.S)
    (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hodd : ¬ Even (ord p (Quotient.out a))) :
    selTau D.L p (squareRoot D.L a) ≠ squareRoot D.L a := by
  have over := primeAbove_spec (L := D.L) p
  obtain ⟨hτ, b, z, hz, hmove⟩ := selTau_spec a hpS odd hodd
  set τ := selTau D.L p
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hmove (map_zero τ)
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero, pow_eq_zero_iff two_ne_zero] at hz
    exact hz0 hz
  let bu : D.Fˣ := Units.mk0 b hb
  have hoddb : ¬ Even (ord p bu) := by
    intro he
    exact hmove (unramified_square_root D.F D.L p (primeAbove D.L p) odd over.1 over.2 bu
      (even_iff_two_dvd.mp he) z hz τ hτ)
  have heven : (2 : ℤ) ∣ ord p (Quotient.out a * bu) := by
    rw [ord_mul, ← even_iff_two_dvd]
    exact Int.not_even_iff_odd.1 hodd |>.add_odd (Int.not_even_iff_odd.1 hoddb)
  have hsq : (squareRoot D.L a * z) ^ 2 = algebraMap D.F D.L (Quotient.out a * bu).val := by
    rw [mul_pow, squareRoot_sq, hz, Units.val_mul, map_mul]
    rfl
  have hfix := unramified_square_root D.F D.L p (primeAbove D.L p) odd over.1 over.2 _ heven
    _ hsq τ hτ
  have hτz : τ z = -z := by
    have h2 : (τ z) ^ 2 = z ^ 2 := by rw [← map_pow, hz, AlgEquiv.commutes]
    have h3 : (τ z - z) * (τ z + z) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h) hmove
    · exact eq_neg_of_add_eq_zero_left h
  intro hsa
  rw [map_mul, hsa, hτz] at hfix
  have h4 : 2 * (squareRoot D.L a * z) = 0 := by linear_combination -hfix
  have h5 : squareRoot D.L a * z = 0 := by
    have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
    exact (mul_eq_zero.1 h4).resolve_left two_ne_zero
  rcases mul_eq_zero.1 h5 with h | h
  · have hne := squareRoot_ne_neg D.L a
    rw [h, neg_zero] at hne
    exact hne rfl
  · exact hz0 h

theorem twist_selTau (a : SquareClass D.F) {p : PrimeIdeal D.F} (hpS : p ∉ D.S)
    (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hodd : ¬ Even (ord p (Quotient.out a))) (y : Space D.n) :
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (selTau D.L p) y = -y := by
  have over := primeAbove_spec (L := D.L) p
  rw [quadraticCharacter_smul,
    ite_eq_right_of_eq_false _ _ (eq_false (selTau_moves a hpS odd hodd)),
    D.unram p hpS _ over.1 over.2 _ (selTau_spec a hpS odd hodd).1]
  simp

end B0198.Moment
