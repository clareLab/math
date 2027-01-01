module

public import B0198.RamifiedCharacters.Core.Residues
public import B0198.Moment.Conditions
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCoboundary
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.RamifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.LatticeRepresentatives
public import B0198.RamifiedCharacters.Algebra.TwistedGeneratingSpan

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Topology Filter

theorem selPhi_spec {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : PrimeIdeal F) :
    IsFrobenius L p (primeAbove L p) (selPhi L p) ∧ selPhi L p ∈ decomposition L (.inl p) := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius F L p (primeAbove L p)
    over.1 over.2
  exact Classical.epsilon_spec (p := fun φ : Gal(L/F) => IsFrobenius L p (primeAbove L p) φ ∧
    φ ∈ decomposition L (.inl p))
    ⟨φ, hφ, B0198.RamifiedCharacters.frobenius_mem_stabilizer p _ over.1 over.2 φ hφ⟩

theorem lowLattices_spec (D : Datum) : (∀ T ∈ lowLattices D, IsStableLattice D.ρ T) ∧
    ∀ T, IsStableLattice D.ρ T → ∃ T₀ ∈ lowLattices D, ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n,
      (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ T = e '' T₀ := by
  obtain ⟨s, fin, mem, rep⟩ :=
    B0198.RamifiedCharacters.stable_lattice_finiteness 2 D.n D.ρ D.semisimple
  refine Classical.epsilon_spec (p := fun s : Finset (Set (Space D.n)) =>
    (∀ T ∈ s, IsStableLattice D.ρ T) ∧ ∀ T, IsStableLattice D.ρ T → ∃ T₀ ∈ s,
      ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n, (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ T = e '' T₀)
    ⟨fin.toFinset, fun T hT => mem T (fin.mem_toFinset.mp hT), fun T hT => ?_⟩
  obtain ⟨⟨M, rfl⟩, st⟩ := hT
  obtain ⟨T₀, h₀, e, he, eq⟩ := rep M st
  exact ⟨T₀, fin.mem_toFinset.mpr h₀, e, he, eq⟩

variable {D : Datum}

theorem lattice_stable (d : LowDatum D) : IsStableLattice D.ρ d.lattice :=
  (lowLattices_spec D).1 _ d.1.2

theorem twist_one (a : SquareClass D.F) (y : Space D.n) :
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) 1 y = y :=
  (B0198.RamifiedCharacters.twisted_action_mul (K := ℚ_[2]) D.ρ
    (quadraticCharacter D.L a)).1 y

theorem twist_mul (a : SquareClass D.F) (g h : Gal(D.L/D.F)) (y : Space D.n) :
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (g * h) y =
      B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g
        (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) h y) :=
  (B0198.RamifiedCharacters.twisted_action_mul (K := ℚ_[2]) D.ρ
    (quadraticCharacter D.L a)).2 g h y

theorem twist_inertia (a : SquareClass D.F) (p : PrimeIdeal D.F) (odd : (2 : 𝓞 D.F) ∉ p.asIdeal)
    (hpS : p ∉ D.S) (even : Even (ord p (Quotient.out a))) :
    ∀ g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F), ∀ y,
      B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y = y := by
  intro g hg y
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have fixed := B0198.RamifiedCharacters.unramified_square_root D.F D.L p (primeAbove D.L p)
    odd over.1 over.2 (Quotient.out a) (even_iff_two_dvd.mp even) (squareRoot D.L a)
    (squareRoot_sq D.L a) g hg
  rw [B0198.RamifiedCharacters.quadraticCharacter_smul,
    ite_eq_left_of_eq_true _ _ (eq_true fixed), one_smul,
    D.unram p hpS _ over.1 over.2 g hg]
  rfl

theorem twist_frobenius_fixed (a : SquareClass D.F) (p : PrimeIdeal D.F) (hpS : p ∉ D.S)
    (φ : Gal(D.L/D.F)) (hφ : IsFrobenius D.L p (primeAbove D.L p) φ) (y : Space D.n)
    (hy : B0198.Twists.twist D.ρ (quadraticCharacter D.L a) φ y = y) : y = 0 := by
  classical
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  rw [B0198.RamifiedCharacters.quadraticCharacter_smul] at hy
  apply D.noFrob p hpS _ over.1 over.2 φ hφ y
  split_ifs at hy with h
  · left
    simpa using hy
  · right
    have e : -(D.ρ φ y) = y := by simpa using hy
    exact neg_eq_iff_eq_neg.mp e

noncomputable def coboundaryCocycle (a : SquareClass D.F) (v : Place D.F) (x : Space D.n) :
    B0198.Twists.cocycles (localTwist D.L D.ρ v
      ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype)) :=
  ⟨fun g => B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 x - x,
    ((B0198.RamifiedCharacters.continuous_twist_apply D.ρ D.cont a x).comp
      continuous_subtype_val).sub continuous_const,
    fun g h => by
      change B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (g.1 * h.1) x - x =
        (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 x - x) +
          B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1
            (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) h.1 x - x)
      rw [twist_mul, map_sub]
      abel⟩

theorem mk_eq_zero_iff {v : Place D.F} {ψ : decomposition D.L v →* ℤˣ}
    (u : B0198.Twists.cocycles (localTwist D.L D.ρ v ψ)) :
    (Submodule.Quotient.mk u : B0198.Twists.H1 _) = 0 ↔
      ∃ y, ∀ g, u.1 g = localTwist D.L D.ρ v ψ g y - y := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

theorem mem_localAllowed_of_coboundary (d : LowDatum D) (k : ℕ) (a : SquareClass D.F)
    (v : Place D.F) (hv : ¬ IsOld D.S v) (x : decomposition D.L v → Residue D d.lattice k)
    (y : Space D.n)
    (hL : ∀ g : decomposition D.L v,
      B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y ∈ Lat D d.lattice)
    (hx : ∀ g, x g = toResidue D d.lattice k ⟨_, hL g⟩) : x ∈ localAllowed d k a v := by
  unfold localAllowed
  exact ⟨coboundaryCocycle a v y, fun h => absurd h hv,
    fun _ => (mk_eq_zero_iff _).2 ⟨y, fun _ => rfl⟩, hL, hx⟩

theorem coboundary_of_mem_localAllowed {d : LowDatum D} {k : ℕ} {a : SquareClass D.F}
    {v : Place D.F} (hv : ¬ IsOld D.S v) {x : decomposition D.L v → Residue D d.lattice k}
    (hx : x ∈ localAllowed d k a v) :
    ∃ y : Space D.n, ∃ hL : ∀ g : decomposition D.L v,
      B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y ∈ Lat D d.lattice,
      ∀ g, x g = toResidue D d.lattice k ⟨_, hL g⟩ := by
  obtain ⟨u, -, hnew, hu, hxu⟩ := hx
  obtain ⟨y, hy⟩ := (mk_eq_zero_iff u).1 (hnew hv)
  have hy' : ∀ g : decomposition D.L v,
      u.1 g = B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y := hy
  refine ⟨y, fun g => by rw [← hy' g]; exact hu g, fun g => ?_⟩
  rw [hxu g]
  congr 1
  exact Subtype.ext (hy' g)

theorem allowed_reduction (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (v : Place D.F) :
    (∀ x ∈ localAllowed d (k + 1) a v,
      (fun g => residueMap D d.lattice (k + 1) k (x g)) ∈ localAllowed d k a v) ∧
    ∀ x ∈ localAllowed d k a v, ∃ y ∈ localAllowed d (k + 1) a v,
      ∀ g, residueMap D d.lattice (k + 1) k (y g) = x g := by
  constructor
  · rintro x ⟨u, hold, hnew, hu, hx⟩
    unfold localAllowed
    refine ⟨u, hold, hnew, hu, fun g => ?_⟩
    change residueMap D d.lattice (k + 1) k (x g) = _
    rw [hx g, residueMap_toResidue (Nat.le_succ k)]
  · rintro x ⟨u, hold, hnew, hu, hx⟩
    refine ⟨fun g => toResidue D d.lattice (k + 1) ⟨u.1 g, hu g⟩, ?_, fun g => ?_⟩
    · unfold localAllowed
      exact ⟨u, hold, hnew, hu, fun g => rfl⟩
    · rw [residueMap_toResidue (Nat.le_succ k), hx g]

theorem allowed_scale (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (v : Place D.F) (m : ℕ)
    (x : decomposition D.L v → Residue D d.lattice k) :
    x ∈ localAllowed d k a v ↔
      (fun g => scaleResidue D d.lattice k m (x g)) ∈ localAllowed d (k + m) a v := by
  constructor
  · rintro ⟨u, hold, hnew, hu, hx⟩
    unfold localAllowed
    refine ⟨(2 : ℚ_[2]) ^ m • u, fun h => ?_, fun h => ?_, fun g => lat_two_pow_smul m (hu g),
      fun g => ?_⟩
    · rw [Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (hold h)
    · rw [Submodule.Quotient.mk_smul, hnew h, smul_zero]
    · change scaleResidue D d.lattice k m (x g) = _
      rw [hx g, scaleResidue_toResidue]
      congr 1
      exact Subtype.ext (coe_two_pow_nsmul m _)
  · rintro ⟨u, hold, hnew, hu, hx⟩
    have key : ∀ g, ∃ z : Lat D d.lattice, x g = toResidue D d.lattice k z ∧
        u.1 g = (2 : ℚ_[2]) ^ m • (z : Space D.n) := by
      intro g
      obtain ⟨y, hy⟩ := exists_toResidue k (x g)
      have e := hx g
      change scaleResidue D d.lattice k m (x g) = _ at e
      rw [hy, scaleResidue_toResidue, toResidue_eq_iff, coe_two_pow_nsmul] at e
      obtain ⟨t, ht, et⟩ := (mem_scaled_iff _ _).1 e
      refine ⟨y + ⟨(2 : ℚ_[2]) ^ k • t, lat_two_pow_smul k ht⟩, ?_, ?_⟩
      · rw [hy, toResidue_eq_iff]
        exact (mem_scaled_iff _ _).2 ⟨t, ht, by rw [AddSubgroup.coe_add, add_sub_cancel_left]⟩
      · rw [AddSubgroup.coe_add, smul_add]
        change u.1 g = (2 : ℚ_[2]) ^ m • (y : Space D.n) +
          (2 : ℚ_[2]) ^ m • ((2 : ℚ_[2]) ^ k • t)
        rw [smul_smul, ← pow_add, Nat.add_comm m k, ← et]
        abel
    choose z hz using key
    have h2 : ((2 : ℚ_[2]) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
    have val : ∀ g, (((2 : ℚ_[2]) ^ m)⁻¹ • u).1 g = (z g : Space D.n) := by
      intro g
      change ((2 : ℚ_[2]) ^ m)⁻¹ • u.1 g = _
      rw [(hz g).2, inv_smul_smul₀ h2]
    unfold localAllowed
    refine ⟨((2 : ℚ_[2]) ^ m)⁻¹ • u, fun h => ?_, fun h => ?_,
      fun g => by rw [val]; exact (z g).2, fun g => ?_⟩
    · rw [Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (hold h)
    · rw [Submodule.Quotient.mk_smul, hnew h, smul_zero]
    · rw [(hz g).1]
      congr 1
      exact Subtype.ext (val g).symm

theorem allowed_unramified (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (p : PrimeIdeal D.F)
    (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hpS : p ∉ D.S) (even : Even (ord p (Quotient.out a)))
    (x : decomposition D.L (.inl p) → Residue D d.lattice k) :
    x ∈ localAllowed d k a (.inl p) ↔ IsLocallyConstant x ∧
      (∀ g h, x (g * h) = x g + twistedAction D d.lattice k a g.1 (x h)) ∧
      ∀ g : decomposition D.L (.inl p),
        g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → x g = 0 := by
  have hT := lattice_stable d
  have hv : ¬ IsOld D.S (.inl p) := fun h => hpS h
  constructor
  · intro hx
    obtain ⟨y, hL, hxy⟩ := coboundary_of_mem_localAllowed hv hx
    refine ⟨?_, fun g h => ?_, fun g hg => ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have hc : Continuous fun g : decomposition D.L (.inl p) =>
          B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y :=
        ((B0198.RamifiedCharacters.continuous_twist_apply D.ρ D.cont a y).comp
          continuous_subtype_val).sub continuous_const
      have lim : Tendsto (fun h : decomposition D.L (.inl p) =>
          (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) h.1 y - y) -
            (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y)) (𝓝 g) (𝓝 0) := by
        simpa using (hc.tendsto g).sub_const
          (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y)
      filter_upwards [lim.eventually_mem ((isOpen_scaled hT k).mem_nhds
        (scaled D d.lattice k).zero_mem)] with h hh
      rw [hxy h, hxy g, toResidue_eq_iff]
      rw [← neg_sub]
      exact neg_mem hh
    · rw [hxy, hxy, hxy, twistedAction_toResidue hT, ← toResidue_add]
      congr 1
      apply Subtype.ext
      change B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (g.1 * h.1) y - y =
        (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y) +
          B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1
            (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) h.1 y - y)
      rw [twist_mul, map_sub]
      abel
    · rw [hxy g, toResidue_eq_zero_iff]
      change B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y ∈ scaled D d.lattice k
      rw [twist_inertia a p odd hpS even g.1 hg y, sub_self]
      exact zero_mem _
  · rintro ⟨hloc, hcross, hin⟩
    choose w hw using fun g => exists_toResidue k (x g)
    have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
    have hφ := (selPhi_spec (L := D.L) p).1
    have crossed : ∀ g h : decomposition D.L (.inl p),
        (w (g * h) : Space D.n) - w g -
          B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 (w h) ∈
            scaled D d.lattice k := by
      intro g h
      have e := hcross g h
      rw [hw, hw, hw, twistedAction_toResidue hT, ← toResidue_add, toResidue_eq_iff] at e
      have e2 : (w g : Space D.n) + B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 (w h) -
          w (g * h) ∈ scaled D d.lattice k := e
      have e3 := neg_mem e2
      rw [neg_sub] at e3
      rw [sub_sub]
      exact e3
    have loc : ∀ g : decomposition D.L (.inl p), ∀ᶠ h in 𝓝 g,
        (w h : Space D.n) - w g ∈ scaled D d.lattice k := by
      intro g
      filter_upwards [(IsLocallyConstant.iff_eventually_eq x).mp hloc g] with h hh
      rw [hw, hw, toResidue_eq_iff] at hh
      rw [← neg_sub]
      exact neg_mem hh
    have inert : ∀ g : decomposition D.L (.inl p),
        g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → (w g : Space D.n) ∈ scaled D d.lattice k :=
      fun g hg => (toResidue_eq_zero_iff k (w g)).1 (by rw [← hw]; exact hin g hg)
    obtain ⟨y, hyT, hyN⟩ := B0198.RamifiedCharacters.unramified_lifting D.F D.L p
      (primeAbove D.L p) over.1 over.2 (selPhi D.L p) hφ
      (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)) (twist_one a) (twist_mul a)
      (B0198.RamifiedCharacters.continuous_twist_apply D.ρ D.cont a)
      (twist_inertia a p odd hpS even) (twist_frobenius_fixed a p hpS _ hφ)
      (Lat D d.lattice) (scaled D d.lattice k) (scaled_le_lat k) (isOpen_scaled hT k)
      (fun g _ hy => twist_mem_lat hT a g.1 hy) (fun g _ hy => twist_scaled hT k a g.1 hy)
      (fun g => (w g : Space D.n)) (fun g => (w g).2) crossed loc inert
    refine mem_localAllowed_of_coboundary d k a (.inl p) hv x y hyT fun g => ?_
    rw [hw g, toResidue_eq_iff]
    have e := neg_mem (hyN g)
    rwa [neg_sub] at e

theorem allowed_lift (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (p : PrimeIdeal D.F)
    (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hpS : p ∉ D.S) (even : Even (ord p (Quotient.out a)))
    (x : decomposition D.L (.inl p) → Residue D d.lattice k)
    (hx : x ∈ localAllowed d k a (.inl p)) :
    ∃ u : decomposition D.L (.inl p) → Space D.n, Continuous u ∧
      (∀ g h, u (g * h) =
        u g + B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 (u h)) ∧
      (∀ g : decomposition D.L (.inl p),
        g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → u g = 0) ∧
      ∃ hu : ∀ g, u g ∈ Lat D d.lattice, ∀ g, x g = toResidue D d.lattice k ⟨u g, hu g⟩ := by
  have hv : ¬ IsOld D.S (.inl p) := fun h => hpS h
  obtain ⟨y, hL, hxy⟩ := coboundary_of_mem_localAllowed hv hx
  refine ⟨fun g => B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y,
    ((B0198.RamifiedCharacters.continuous_twist_apply D.ρ D.cont a y).comp
      continuous_subtype_val).sub continuous_const, fun g h => ?_, fun g hg => ?_, hL, hxy⟩
  · change B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (g.1 * h.1) y - y =
      (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y) +
        B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1
          (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) h.1 y - y)
    rw [twist_mul, map_sub]
    abel
  · change B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y = 0
    rw [twist_inertia a p odd hpS even g.1 hg y, sub_self]

theorem allowed_frobenius_determines (d : LowDatum D) (k : ℕ) (a : SquareClass D.F)
    (p : PrimeIdeal D.F) (u w : decomposition D.L (.inl p) → Space D.n)
    (hu : Continuous u) (hw : Continuous w)
    (cu : ∀ g h, u (g * h) = u g + B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 (u h))
    (cw : ∀ g h, w (g * h) = w g + B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 (w h))
    (hin : ∀ g : decomposition D.L (.inl p),
      g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → u g = 0 ∧ w g = 0)
    (h : selPhi D.L p ∈ decomposition D.L (.inl p))
    (hsel : u ⟨selPhi D.L p, h⟩ - w ⟨selPhi D.L p, h⟩ ∈ scaled D d.lattice k)
    (g : decomposition D.L (.inl p)) : u g - w g ∈ scaled D d.lattice k := by
  have hT := lattice_stable d
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have hfrob := (selPhi_spec (L := D.L) p).1
  let σ : decomposition D.L (.inl p) → Space D.n →ₗ[ℚ_[2]] Space D.n :=
    fun g => B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1
  let δ : decomposition D.L (.inl p) → Space D.n := fun g => u g - w g
  have hδ : ∀ g h, δ (g * h) - δ g - σ g (δ h) ∈ scaled D d.lattice k := by
    intro g h
    have e : δ (g * h) - δ g - σ g (δ h) = 0 := by
      simp only [δ, σ, cu, cw, map_sub]
      abel
    rw [e]
    exact zero_mem _
  let H := B0198.RamifiedCharacters.cocycleKernel σ (fun y => twist_one a y)
    (fun g h y => twist_mul a g.1 h.1 y) (scaled D d.lattice k)
    (fun g _ hy => twist_scaled hT k a g.1 hy) δ hδ
  have memH : ∀ g, g ∈ H ↔ δ g ∈ scaled D d.lattice k := fun g =>
    B0198.RamifiedCharacters.mem_cocycleKernel σ _ _ _ _ δ hδ g
  have hset : (H : Set (decomposition D.L (.inl p))) =
      (fun g => u g - w g) ⁻¹' (scaled D d.lattice k : Set (Space D.n)) := by
    ext g
    exact memH g
  have hHo : IsOpen (H : Set (decomposition D.L (.inl p))) := by
    rw [hset]
    exact (isOpen_scaled hT k).preimage (hu.sub hw)
  have hH : IsClosed (H : Set (decomposition D.L (.inl p))) := Subgroup.isClosed_of_isOpen _ hHo
  exact (memH g).1 (B0198.RamifiedCharacters.decomposition_mem_of_closed p (primeAbove D.L p)
    over.1 over.2 (selPhi D.L p) hfrob H hH ((memH _).2 hsel) (fun g hg => (memH g).2 (by
      change u g - w g ∈ scaled D d.lattice k
      rw [(hin g hg).1, (hin g hg).2, sub_self]
      exact zero_mem _)) g)

theorem allowed_ramified (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (p : PrimeIdeal D.F)
    (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hpS : p ∉ D.S) (hodd : ¬ Even (ord p (Quotient.out a)))
    (x : decomposition D.L (.inl p) → Residue D d.lattice k) :
    x ∈ localAllowed d k a (.inl p) ↔ ∃ w : Space D.n, (2 : ℚ_[2]) • w ∈ Lat D d.lattice ∧
      ∃ hw : ∀ g : decomposition D.L (.inl p),
        B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 w - w ∈ Lat D d.lattice,
      ∀ g, x g = toResidue D d.lattice k ⟨_, hw g⟩ := by
  have hv : ¬ IsOld D.S (.inl p) := fun h => hpS h
  constructor
  · intro hx
    obtain ⟨y, hL, hxy⟩ := coboundary_of_mem_localAllowed hv hx
    obtain ⟨τ, hτ, hσ⟩ := (B0198.RamifiedCharacters.ramified_local_condition D.F D.L D.n D.ρ
      D.S a p D.unram hpS odd (fun h => hodd (even_iff_two_dvd.mpr h))).1
    refine ⟨y, ?_, hL, hxy⟩
    have h : -(B0198.Twists.twist D.ρ (quadraticCharacter D.L a) τ y - y) ∈ Lat D d.lattice :=
      neg_mem (hL ⟨τ, Ideal.inertia_le_stabilizer _ hτ⟩)
    have e : -(B0198.Twists.twist D.ρ (quadraticCharacter D.L a) τ y - y) =
        (2 : ℚ_[2]) • y := by
      rw [hσ y, two_smul]
      abel
    rwa [e] at h
  · rintro ⟨w, -, hw, hx⟩
    exact mem_localAllowed_of_coboundary d k a (.inl p) hv x w hw hx

theorem local_column_laws : B0198.Moment.Main.LocalColumnLaws := by
  intro D d k _ a
  exact ⟨fun p odd hpS even x => allowed_unramified d k a p odd hpS even x,
    fun v => allowed_reduction d k a v,
    fun v m x => allowed_scale d k a v m x,
    fun p odd hpS even => ⟨fun x hx => allowed_lift d k a p odd hpS even x hx,
      fun u w hu hw cu cw _ _ hin h hsel g =>
        allowed_frobenius_determines d k a p u w hu hw cu cw hin h hsel g⟩,
    fun p odd hpS hodd x => allowed_ramified d k a p odd hpS hodd x⟩

end B0198.Moment
