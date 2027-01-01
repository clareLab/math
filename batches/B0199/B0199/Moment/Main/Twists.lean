module

public import B0199.Moment.Main.Residues
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCoboundary
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable (D : Datum)

instance datum_neZero : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩

instance datum_one_lt : Fact (1 < D.p) := ⟨(Fact.out : D.p.Prime).one_lt⟩

def extRep : Gal(D.L/D.F) × Multiplicative (ZMod D.p) →* Module.End ℚ_[D.p] (SpaceP D.p D.n) where
  toFun x := D.Z ^ (Multiplicative.toAdd x.2).val * D.ρ x.1
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ZMod.val_add, Z_pow_mod, map_mul, pow_add]
    have hc := (Z_pow_commute D (Multiplicative.toAdd y.2).val x.1).eq
    simp only [mul_assoc]
    rw [← mul_assoc (D.ρ x.1), ← hc, mul_assoc]

theorem twistP_eq_extRep (χ : Gal(D.L/D.F) → Multiplicative (ZMod D.p)) (g : Gal(D.L/D.F)) :
    twistP D.p D.ρ D.Z χ g = extRep D (g, χ g) := rfl

theorem twist_one (χ : PChar D.p D.F D.L) (y : SpaceP D.p D.n) :
    twistP D.p D.ρ D.Z χ.1 1 y = y := by
  rw [twistP_eq_extRep, map_one, Prod.mk_one_one, map_one]
  rfl

theorem twist_mul (χ : PChar D.p D.F D.L) (g h : Gal(D.L/D.F)) (y : SpaceP D.p D.n) :
    twistP D.p D.ρ D.Z χ.1 (g * h) y =
      twistP D.p D.ρ D.Z χ.1 g (twistP D.p D.ρ D.Z χ.1 h y) := by
  rw [twistP_eq_extRep, twistP_eq_extRep, twistP_eq_extRep, map_mul,
    ← Prod.mk_mul_mk, map_mul, mul_apply_eq_comp]

theorem continuous_twist_apply (χ : PChar D.p D.F D.L) (y : SpaceP D.p D.n) :
    Continuous fun g => twistP D.p D.ρ D.Z χ.1 g y := by
  have hρ : Continuous fun g : Gal(D.L/D.F) => D.ρ g y :=
    D.cont.comp (continuous_id.prodMk continuous_const)
  rw [continuous_iff_continuousAt]
  intro g
  have hc : Continuous fun h : Gal(D.L/D.F) =>
      (D.Z ^ (Multiplicative.toAdd (χ.1 g)).val) (D.ρ h y) :=
    (LinearMap.continuous_of_finiteDimensional _).comp hρ
  refine hc.continuousAt.congr ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp χ.2 g] with h hh
  rw [twistP, mul_apply_eq_comp, hh]

theorem Z_pow_mem_of_stable (U : Submodule ℚ_[D.p] (SpaceP D.p D.n))
    (hU : ∀ x ∈ U, D.Z x ∈ U) (i : ℕ) : ∀ x ∈ U, (D.Z ^ i) x ∈ U := by
  induction i with
  | zero => intro x hx; simpa using hx
  | succ i ih =>
    intro x hx
    rw [pow_succ', mul_apply_eq_comp]
    exact hU _ (ih x hx)

theorem extRep_one_left (a : Multiplicative (ZMod D.p)) (hx : a = Multiplicative.ofAdd 1)
    (x : SpaceP D.p D.n) : extRep D (1, a) x = D.Z x := by
  subst hx
  simp [extRep, ZMod.val_one]

theorem extRep_one_right (g : Gal(D.L/D.F)) (x : SpaceP D.p D.n) :
    extRep D (g, 1) x = D.ρ g x := by
  simp [extRep]

theorem lowLattices_spec : (∀ T ∈ lowLattices D, IsStableLatticeP D.p D.ρ D.Z T) ∧
    ∀ T, IsStableLatticeP D.p D.ρ D.Z T → ∃ T₀ ∈ lowLattices D,
      ∃ e : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ (∀ x, e (D.Z x) = D.Z (e x)) ∧ T = e '' T₀ := by
  have semi : ∀ W : Submodule ℚ_[D.p] (SpaceP D.p D.n), (∀ g, ∀ x ∈ W, extRep D g x ∈ W) →
      ∃ U : Submodule ℚ_[D.p] (SpaceP D.p D.n), IsCompl W U ∧
        ∀ g, ∀ x ∈ U, extRep D g x ∈ U := by
    intro W hW
    obtain ⟨U, hc, hρ, hZ⟩ := D.semisimple W
      (fun g x hx => by simpa [extRep_one_right] using hW (g, 1) x hx)
      (fun x hx => by
        simpa [extRep_one_left D _ rfl] using hW (1, Multiplicative.ofAdd 1) x hx)
    exact ⟨U, hc, fun g x hx => Z_pow_mem_of_stable D U hZ _ _ (hρ g.1 x hx)⟩
  obtain ⟨s, fin, mem, rep⟩ :=
    B0198.RamifiedCharacters.stable_lattice_finiteness D.p D.n (extRep D) semi
  have conv : ∀ T : Set (SpaceP D.p D.n), (∀ g, ∀ x ∈ T, extRep D g x ∈ T) →
      (∀ g, ∀ x ∈ T, D.ρ g x ∈ T) ∧ ∀ x ∈ T, D.Z x ∈ T := fun T hT =>
    ⟨fun g x hx => by simpa [extRep_one_right] using hT (g, 1) x hx,
      fun x hx => by simpa [extRep_one_left D _ rfl] using hT (1, Multiplicative.ofAdd 1) x hx⟩
  unfold lowLattices
  refine Classical.epsilon_spec (p := fun s : Finset (Set (SpaceP D.p D.n)) =>
    (∀ T ∈ s, IsStableLatticeP D.p D.ρ D.Z T) ∧
    ∀ T, IsStableLatticeP D.p D.ρ D.Z T → ∃ T₀ ∈ s,
      ∃ e : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ (∀ x, e (D.Z x) = D.Z (e x)) ∧ T = e '' T₀)
    ⟨fin.toFinset, fun T hT => ?_, fun T hT => ?_⟩
  · obtain ⟨hM, hst⟩ := mem T (fin.mem_toFinset.mp hT)
    exact ⟨hM, conv T hst⟩
  · obtain ⟨⟨M, rfl⟩, hρ, hZ⟩ := hT
    obtain ⟨T₀, h₀, e, he, eq⟩ := rep M (fun g x hx => by
      change (D.Z ^ _ * D.ρ g.1) x ∈ _
      rw [mul_apply_eq_comp]
      exact Z_pow_mem_of_stable' hZ _ _ (hρ g.1 x hx))
    refine ⟨T₀, fin.mem_toFinset.mpr h₀, e, fun g x => ?_, fun x => ?_, eq⟩
    · simpa [extRep_one_right] using he (g, 1) x
    · simpa [extRep_one_left D _ rfl] using he (1, Multiplicative.ofAdd 1) x
where
  Z_pow_mem_of_stable' {T : Set (SpaceP D.p D.n)} (hZ : ∀ x ∈ T, D.Z x ∈ T) (i : ℕ) :
      ∀ x ∈ T, (D.Z ^ i) x ∈ T := by
    induction i with
    | zero => intro x hx; simpa using hx
    | succ i ih =>
      intro x hx
      rw [pow_succ', mul_apply_eq_comp]
      exact hZ _ (ih x hx)

variable {D}

theorem lattice_stable (d : LowDatum D) : IsStableLatticeP D.p D.ρ D.Z d.lattice :=
  (lowLattices_spec D).1 _ d.1.1.2

variable (D)

theorem selPhi_spec (q : PrimeIdeal D.F) :
    IsFrobenius D.L q (primeAbove D.L q) (selPhi D q) ∧
      selPhi D q ∈ decomposition D.L (.inl q) := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius D.F D.L q (primeAbove D.L q)
    over.1 over.2
  exact Classical.epsilon_spec (p := fun φ : Gal(D.L/D.F) =>
    IsFrobenius D.L q (primeAbove D.L q) φ ∧ φ ∈ decomposition D.L (.inl q))
    ⟨φ, hφ, B0198.RamifiedCharacters.frobenius_mem_stabilizer q _ over.1 over.2 φ hφ⟩

end B0199.Moment
