module

public import B0199.Moment.Main.CupProducts.CyclicCoboundary
public import B0199.Moment.Main.CupProducts.RootLevels
public import B0199.Moment.Main.CupProducts.ActionLaws
public import B0199.Moment.Means.Conditions
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCoboundary
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius
public import B0198.RamifiedCharacters.Algebra.ProcyclicLifting
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section

namespace B0199.Moment.CupProducts

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology
open scoped Pointwise

section Roots

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem eq_of_sub_mem_prime_pow (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) [P.LiesOver q.asIdeal] (e : ℕ) {a b : 𝓞 L}
    (ha : a ^ (p ^ e) = 1) (hb : b ^ (p ^ e) = 1) (hab : a - b ∈ P) : a = b := by
  induction e generalizing a b with
  | zero => rw [pow_zero, pow_one] at ha hb; rw [ha, hb]
  | succ e ih =>
    have hap : (a ^ p) ^ (p ^ e) = 1 := by rw [← pow_mul, ← pow_succ']; exact ha
    have hbp : (b ^ p) ^ (p ^ e) = 1 := by rw [← pow_mul, ← pow_succ']; exact hb
    have hsub : a ^ p - b ^ p ∈ P := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow a b p
      rw [hc]
      exact P.mul_mem_right _ hab
    have e1 := ih hap hbp hsub
    have hN : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    have hbb : b * b ^ (p ^ (e + 1) - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hN, hb]
    set c := a * b ^ (p ^ (e + 1) - 1) with hc
    have hexp : p + (p ^ (e + 1) - 1) * p = p ^ (e + 1) * p := by
      have h1 : p ≤ p ^ (e + 1) * p := Nat.le_mul_of_pos_left p (pow_pos hp.pos _)
      rw [Nat.sub_mul, one_mul]
      omega
    have hcp : c ^ p = 1 := by
      rw [hc, mul_pow, e1, ← pow_mul, ← pow_add, hexp, pow_mul, hb, one_pow]
    have hc1 : c - 1 ∈ P := by
      have e' : c - 1 = (a - b) * b ^ (p ^ (e + 1) - 1) := by rw [hc, sub_mul, hbb]
      rw [e']
      exact P.mul_mem_right _ hab
    have hcone := eq_of_sub_mem_prime q P hp hq hcp (one_pow p) hc1
    calc a = a * (b * b ^ (p ^ (e + 1) - 1)) := by rw [hbb, mul_one]
      _ = c * b := by rw [hc]; ring
      _ = b := by rw [hcone, one_mul]

theorem inertia_fixes_root_pow (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) [P.LiesOver q.asIdeal] (e : ℕ) (g : Gal(L/K))
    (hg : g ∈ P.inertia Gal(L/K)) (ξ : L) (hξ : ξ ^ (p ^ e) = 1) : g ξ = ξ := by
  let a : 𝓞 L := ⟨ξ, isIntegral_of_pow_eq_one (pow_pos hp.pos e) hξ⟩
  have ha : a ^ (p ^ e) = 1 := RingOfIntegers.ext hξ
  have hga : (g • a) ^ (p ^ e) = 1 := by rw [← smul_pow', ha, smul_one]
  exact congrArg (fun t : 𝓞 L => (t : L))
    (eq_of_sub_mem_prime_pow q P hp hq e hga ha (Ideal.mem_inertia.mp hg a))

theorem frobenius_root_pow (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) [P.LiesOver q.asIdeal] (e : ℕ) (φ : Gal(L/K))
    (hφ : ∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 K ⧸ q.asIdeal) ∈ P) (ξ : L)
    (hξ : ξ ^ (p ^ e) = 1) : φ ξ = ξ ^ Nat.card (𝓞 K ⧸ q.asIdeal) := by
  let a : 𝓞 L := ⟨ξ, isIntegral_of_pow_eq_one (pow_pos hp.pos e) hξ⟩
  have ha : a ^ (p ^ e) = 1 := RingOfIntegers.ext hξ
  have hga : (φ • a) ^ (p ^ e) = 1 := by rw [← smul_pow', ha, smul_one]
  have hb : (a ^ Nat.card (𝓞 K ⧸ q.asIdeal)) ^ (p ^ e) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]
  exact congrArg (fun t : 𝓞 L => (t : L)) (eq_of_sub_mem_prime_pow q P hp hq e hga hb (hφ a))

end Roots

theorem cyclotomicModP_eq_one_of_root (D : Datum) (ξ : D.L) (hξ : IsPrimitiveRoot ξ D.p)
    (g : Gal(D.L/D.F)) (hg : g ξ = ξ) : cyclotomicModP D g = 1 := by
  have hp : D.p.Prime := Fact.out
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hs := cyclotomicCharacter.spec (L := D.L) D.p (n := 1) g.toRingEquiv ξ
    (by rw [pow_one]; exact hξ.pow_eq_one)
  set c := (cyclotomicCharacter D.L D.p g.toRingEquiv).val.toZModPow 1 with hc
  change g ξ = _ at hs
  rw [hg] at hs
  have hlt : c.val < D.p := by
    have := ZMod.val_lt c
    simpa using this
  have hval : c.val = 1 := by
    have e : ξ ^ 1 = ξ ^ c.val := by rw [pow_one]; exact hs
    exact (hξ.pow_inj hp.one_lt hlt e).symm
  have hc1 : c = 1 := by
    have : Fact (1 < D.p ^ 1) := ⟨by rw [pow_one]; exact hp.one_lt⟩
    apply ZMod.val_injective
    rw [hval, ZMod.val_one]
  set x : ℤ_[D.p] := (cyclotomicCharacter D.L D.p g.toRingEquiv : ℤ_[D.p]) with hx
  have h1 : x - 1 ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[D.p] →+* ZMod (D.p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    change c - 1 = 0
    rw [hc1, sub_self]
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
  exact h1

section Kernel

variable {D : Datum} {U : Type} [AddCommGroup U] [DistribMulAction Gal(D.L/D.F) U]
  {u : Gal(D.L/D.F) → U} {w : Gal(D.L/D.F) → (U →+ ZMod D.p)}

theorem cup_cocycle (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x))
    (g h k : Gal(D.L/D.F)) :
    w g (g • u (h * k)) =
      w g (g • u h) + w (g * h) ((g * h) • u k) - cyclotomicModP D g * w h (h • u k) := by
  rw [hu, smul_add, map_add, hw, mul_smul, inv_smul_smul]
  ring

def cupKernel (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x)) (ζ : D.L) :
    Subgroup Gal(D.L/D.F) where
  carrier := {g | (∀ x : U, g • x = x) ∧ u g = 0 ∧ w g = 0 ∧ g ζ = ζ}
  one_mem' := by
    have hact : IsDistribAction (fun (g : Gal(D.L/D.F)) (x : U) => g • x) :=
      ⟨one_smul _, mul_smul, smul_add⟩
    exact ⟨one_smul _, cocycle_one hact hu,
      dual_cocycle_one (cyclotomicModP_character D) hact hw, rfl⟩
  mul_mem' := fun {a b} ha hb => by
    refine ⟨fun x => by rw [mul_smul, hb.1, ha.1], by rw [hu, hb.2.1, ha.2.1, smul_zero, add_zero],
      ?_, by rw [AlgEquiv.mul_apply, hb.2.2.2, ha.2.2.2]⟩
    ext x
    rw [hw, ha.2.2.1, hb.2.2.1]
    simp
  inv_mem' := fun {a} ha => by
    have hκ := cyclotomicModP_character D
    have hact : IsDistribAction (fun (g : Gal(D.L/D.F)) (x : U) => g • x) :=
      ⟨one_smul _, mul_smul, smul_add⟩
    have hainv : ∀ x : U, a⁻¹ • x = x := fun x => by
      conv_lhs => rw [← ha.1 x]
      rw [inv_smul_smul]
    refine ⟨hainv, ?_, ?_, ?_⟩
    · have h := hu a a⁻¹
      rw [mul_inv_cancel, cocycle_one hact hu, ha.2.1, zero_add, ha.1] at h
      exact h.symm
    · ext x
      have h := hw a a⁻¹ x
      rw [mul_inv_cancel, dual_cocycle_one hκ hact hw, ha.2.2.1, hainv] at h
      have h2 := hκ.2 a⁻¹ a
      rw [inv_mul_cancel, hκ.1] at h2
      simp only [AddMonoidHom.zero_apply, zero_add] at h
      rw [AddMonoidHom.zero_apply]
      calc w a⁻¹ x = (cyclotomicModP D a⁻¹ * cyclotomicModP D a) * w a⁻¹ x := by
            rw [← h2, one_mul]
        _ = cyclotomicModP D a⁻¹ * (cyclotomicModP D a * w a⁻¹ x) := by ring
        _ = 0 := by rw [← h, mul_zero]
    · calc a⁻¹ ζ = a⁻¹ (a ζ) := by rw [ha.2.2.2]
        _ = ζ := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem cupKernel_cyclotomic (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x)) {ζ : D.L} {e : ℕ}
    (hζ : IsPrimitiveRoot ζ (D.p ^ (e + 1))) {g : Gal(D.L/D.F)} (hg : g ∈ cupKernel hu hw ζ) :
    cyclotomicModP D g = 1 := by
  have hp : D.p.Prime := Fact.out
  have h := hζ.pow_of_dvd (pow_ne_zero e hp.ne_zero) (pow_dvd_pow D.p (Nat.le_succ e))
  rw [Nat.pow_div (Nat.le_succ e) hp.pos, show e.succ - e = 1 by omega, pow_one] at h
  exact cyclotomicModP_eq_one_of_root D _ h g (by rw [map_pow, hg.2.2.2])

theorem cupKernel_normal (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x)) {ζ : D.L} {e : ℕ}
    (hζ : IsPrimitiveRoot ζ (D.p ^ (e + 1))) : (cupKernel hu hw ζ).Normal := by
  have hp : D.p.Prime := Fact.out
  have hκ := cyclotomicModP_character D
  have hact : IsDistribAction (fun (g : Gal(D.L/D.F)) (x : U) => g • x) :=
    ⟨one_smul _, mul_smul, smul_add⟩
  refine ⟨fun k hk g => ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · rw [mul_smul, mul_smul, hk.1, smul_inv_smul]
  · rw [hu, hu, hk.2.1, smul_zero, add_zero, mul_smul, hk.1, ← hu, mul_inv_cancel,
      cocycle_one hact hu]
  · have hki := ((cupKernel hu hw ζ).inv_mem hk).1
    ext x
    rw [hw, hw, hk.2.2.1, AddMonoidHom.zero_apply, mul_zero, add_zero, hκ.2,
      cupKernel_cyclotomic hu hw hζ hk, mul_one, mul_inv_rev, mul_smul, hki, ← hw, mul_inv_cancel,
      dual_cocycle_one hκ hact hw]
  · have : NeZero (D.p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hroot : (g⁻¹ ζ) ^ (D.p ^ (e + 1)) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨c, -, hc⟩ := hζ.eq_pow_of_pow_eq_one hroot
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hc, map_pow, hk.2.2.2, hc,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem cupKernel_const (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x)) (ζ : D.L)
    {g h k₁ k₂ : Gal(D.L/D.F)} (hk₁ : k₁ ∈ cupKernel hu hw ζ) (hk₂ : k₂ ∈ cupKernel hu hw ζ) :
    w (g * k₁) ((g * k₁) • u (h * k₂)) = w g (g • u h) := by
  rw [hu h k₂, hk₂.2.1, smul_zero, add_zero, mul_smul, hk₁.1, hw, hk₁.2.2.1,
    AddMonoidHom.zero_apply, mul_zero, add_zero]

theorem cupKernel_isOpen [Finite U]
    (hopen : ∀ x : U, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)))
    (hul : IsLocallyConstant u) (hwl : IsLocallyConstant w)
    (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x)) (ζ : D.L)
    (hint : IsIntegral D.F ζ) : IsOpen (cupKernel hu hw ζ : Set Gal(D.L/D.F)) := by
  have : FiniteDimensional D.F (IntermediateField.adjoin D.F {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hact : IsDistribAction (fun (g : Gal(D.L/D.F)) (x : U) => g • x) :=
    ⟨one_smul _, mul_smul, smul_add⟩
  let S : Set Gal(D.L/D.F) := (⋂ x : U, (MulAction.stabilizer Gal(D.L/D.F) x : Set _)) ∩
    {g | u g = 0} ∩ {g | w g = 0} ∩ ((IntermediateField.adjoin D.F {ζ}).fixingSubgroup : Set _)
  have hS : IsOpen S := (((isOpen_iInter_of_finite hopen).inter (hul.isOpen_fiber 0)).inter
    (hwl.isOpen_fiber 0)).inter (IntermediateField.fixingSubgroup_isOpen _)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hS.mem_nhds ?_) ?_)
  · refine ⟨⟨⟨Set.mem_iInter.mpr fun x => (MulAction.stabilizer Gal(D.L/D.F) x).one_mem,
      cocycle_one hact hu⟩, dual_cocycle_one (cyclotomicModP_character D) hact hw⟩,
      Subgroup.one_mem _⟩
  · rintro g ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun x => MulAction.mem_stabilizer_iff.mp (Set.mem_iInter.mp h1 x), h2, h3, ?_⟩
    have h4' : g ∈ (IntermediateField.adjoin D.F {ζ}).fixingSubgroup := h4
    rw [IntermediateField.mem_fixingSubgroup_iff] at h4'
    exact h4' _ (IntermediateField.mem_adjoin_simple_self D.F ζ)

end Kernel

open scoped Pointwise in
theorem conj_mem_inertia {K L : Type} [Field K] [Field L] [Algebra K L] (P : Ideal (𝓞 L))
    (φ τ : Gal(L/K)) (hφ : φ ∈ MulAction.stabilizer Gal(L/K) P)
    (hτ : τ ∈ P.inertia Gal(L/K)) : φ * τ * φ⁻¹ ∈ P.inertia Gal(L/K) := by
  rw [Ideal.mem_inertia] at hτ ⊢
  intro x
  have h := Ideal.smul_mem_pointwise_smul φ _ P (hτ (φ⁻¹ • x))
  rw [MulAction.mem_stabilizer_iff.mp hφ] at h
  simpa only [smul_sub, smul_inv_smul, mul_smul] using h

theorem unramifiedCupCoboundary : Means.UnramifiedCupCoboundary := by
  intro D U _ _ _ _ hopen u w hu hw hcoc hdual q hq hinert hvan
  classical
  have hp : D.p.Prime := Fact.out
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hact : IsDistribAction (fun (g : Gal(D.L/D.F)) (x : U) => g • x) :=
    ⟨one_smul _, mul_smul, smul_add⟩
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius D.F D.L q _ hP hl
  have hφD : φ ∈ MulAction.stabilizer Gal(D.L/D.F) (primeAbove D.L q) :=
    B0198.RamifiedCharacters.frobenius_mem_stabilizer q _ hP hl φ hφ
  have root : ∀ e : ℕ, ∃ ζ : D.L, IsPrimitiveRoot ζ (D.p ^ (e + 1)) := fun e => by
    have : NeZero ((D.p ^ (e + 1) : ℕ) : D.L) :=
      ⟨by exact_mod_cast pow_ne_zero (e + 1) hp.ne_zero⟩
    exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot D.L (D.p ^ (e + 1))
  have hint : ∀ ζ : D.L, IsIntegral D.F ζ := fun ζ => Algebra.IsIntegral.isIntegral ζ
  obtain ⟨ζ₁, hζ₁⟩ := root 0
  have : Finite (𝓞 D.F ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  have : Nontrivial (𝓞 D.F ⧸ q.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr q.isPrime.ne_top
  have hNq1 : 1 < Nat.card (𝓞 D.F ⧸ q.asIdeal) := Finite.one_lt_card
  have hcop : Nat.Coprime (Nat.card (𝓞 D.F ⧸ q.asIdeal)) D.p := by
    have h1 := frobenius_root_pow q _ hp hq (0 + 1) φ hφ ζ₁ hζ₁.pow_eq_one
    have h2 : IsPrimitiveRoot (φ ζ₁) (D.p ^ (0 + 1)) := hζ₁.map_of_injective φ.injective
    rw [h1] at h2
    have h3 := (hζ₁.pow_iff_coprime (pow_pos hp.pos _) _).mp h2
    simpa using h3
  have hK₁n := cupKernel_normal hcoc hdual hζ₁
  have hK₁o := cupKernel_isOpen hopen hu hw hcoc hdual ζ₁ (hint ζ₁)
  have : Finite (Gal(D.L/D.F) ⧸ cupKernel hcoc hdual ζ₁) :=
    Subgroup.quotient_finite_of_isOpen _ hK₁o
  obtain ⟨n, hn⟩ : ∃ n, n = orderOf (QuotientGroup.mk φ : Gal(D.L/D.F) ⧸ cupKernel hcoc hdual ζ₁) :=
    ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; exact orderOf_pos _
  have hK₁pow : ∀ k, φ ^ k ∈ cupKernel hcoc hdual ζ₁ ↔ n ∣ k := fun k => by
    rw [hn, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  obtain ⟨E, hE⟩ := prime_power_period hp hNq1 hcop (n.factorization D.p + 1)
  obtain ⟨ζ, hζ⟩ := root E
  have hK₂n := cupKernel_normal hcoc hdual hζ
  have hK₂o := cupKernel_isOpen hopen hu hw hcoc hdual ζ (hint ζ)
  have hK₂₁ : cupKernel hcoc hdual ζ ≤ cupKernel hcoc hdual ζ₁ := by
    intro g hg
    refine ⟨hg.1, hg.2.1, hg.2.2.1, ?_⟩
    have h := hζ.pow_of_dvd (pow_ne_zero E hp.ne_zero) (pow_dvd_pow D.p (Nat.le_succ E))
    rw [Nat.pow_div (Nat.le_succ E) hp.pos, show E.succ - E = 1 by omega, pow_one] at h
    have : NeZero D.p := ⟨hp.ne_zero⟩
    obtain ⟨c, -, hc⟩ := h.eq_pow_of_pow_eq_one (by simpa using hζ₁.pow_eq_one)
    rw [← hc, map_pow, map_pow, hg.2.2.2]
  have hφpow : ∀ k (ξ : D.L), ξ ^ (D.p ^ (E + 1)) = 1 →
      (φ ^ k) ξ = ξ ^ (Nat.card (𝓞 D.F ⧸ q.asIdeal) ^ k) := by
    intro k ξ hξ
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow,
        frobenius_root_pow q _ hp hq (E + 1) φ hφ ξ hξ,
        ← pow_mul, ← pow_succ']
  have hK₂pow : ∀ k, φ ^ k ∈ cupKernel hcoc hdual ζ → n * D.p ∣ k := by
    intro k hk
    have h1 : n ∣ k := (hK₁pow k).mp (hK₂₁ hk)
    have eq : ζ ^ (Nat.card (𝓞 D.F ⧸ q.asIdeal) ^ k) = ζ ^ 1 := by
      rw [← hφpow k ζ hζ.pow_eq_one, hk.2.2.2, pow_one]
    have e := (hζ.isOfFinOrder (pow_ne_zero _ hp.ne_zero)).pow_eq_pow_iff_modEq.mp eq
    rw [← hζ.eq_orderOf] at e
    exact dvd_of_ordCompl hp hn0.ne' h1 (hE k (e.of_dvd (pow_dvd_pow D.p (Nat.le_succ E))))
  have hinK₂ : ∀ s ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), s ∈ cupKernel hcoc hdual ζ :=
    fun s hs => ⟨hinert s hs, (hvan s hs).1, (hvan s hs).2,
      inertia_fixes_root_pow q _ hp hq (E + 1) s hs ζ hζ.pow_eq_one⟩
  have hidx : ∀ g ∈ decomposition D.L (.inl q),
      ∃ i : ℕ, (φ ^ i)⁻¹ * g ∈ cupKernel hcoc hdual ζ := by
    intro g hg
    obtain ⟨s, hs, t, ht, rfl⟩ :=
      (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q _ hP hl φ hφ g).mp hg
    rw [← SetLike.mem_coe, B0198.RamifiedCharacters.procyclic_closure] at ht
    have hopenT : IsOpen ((fun x => t⁻¹ * x) ⁻¹' (cupKernel hcoc hdual ζ : Set Gal(D.L/D.F))) :=
      hK₂o.preimage (continuous_const.mul continuous_id)
    have htT : t ∈ (fun x => t⁻¹ * x) ⁻¹' (cupKernel hcoc hdual ζ : Set Gal(D.L/D.F)) := by
      show t⁻¹ * t ∈ cupKernel hcoc hdual ζ
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    obtain ⟨_, hk, i, rfl⟩ := mem_closure_iff.mp ht _ hopenT htT
    refine ⟨i, ?_⟩
    have h1 : (φ ^ i)⁻¹ * t ∈ cupKernel hcoc hdual ζ := by
      have h := (cupKernel hcoc hdual ζ).inv_mem hk
      have e : (t⁻¹ * φ ^ i)⁻¹ = (φ ^ i)⁻¹ * t := by group
      rw [e] at h
      exact h
    have h2 : (φ ^ i)⁻¹ * s * φ ^ i ∈ cupKernel hcoc hdual ζ := by
      apply hinK₂
      have h := conj_mem_inertia (primeAbove D.L q) (φ ^ i)⁻¹ s
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ hφD i)) hs
      rwa [inv_inv] at h
    have e : (φ ^ i)⁻¹ * (s * t) = ((φ ^ i)⁻¹ * s * φ ^ i) * ((φ ^ i)⁻¹ * t) := by group
    rw [e]
    exact Subgroup.mul_mem _ h2 h1
  let Ef : ℕ → ℕ → ZMod D.p := fun i j => w (φ ^ i) (φ ^ i • u (φ ^ j))
  let Kf : ℕ → ZMod D.p := fun i => cyclotomicModP D (φ ^ i)
  let B : ℕ → ZMod D.p := partialSum (fun t => Ef t 1)
  have hper : ∀ t, Ef (t + n) 1 = Ef t 1 := by
    intro t
    have hφn : φ ^ n ∈ cupKernel hcoc hdual ζ₁ := (hK₁pow n).mpr dvd_rfl
    have h := cupKernel_const hcoc hdual ζ₁ (g := φ ^ t) (h := φ ^ 1) hφn
      (Subgroup.one_mem _)
    rw [mul_one, ← pow_add] at h
    exact h
  have hB : ∀ i j, (φ ^ i)⁻¹ * φ ^ j ∈ cupKernel hcoc hdual ζ → B i = B j := by
    have key : ∀ i c, φ ^ c ∈ cupKernel hcoc hdual ζ → B i = B (i + c) := by
      intro i c hc
      obtain ⟨m, hm⟩ := hK₂pow c hc
      rw [hm, mul_comm]
      exact (partialSum_periodic _ n hper i m).symm
    intro i j h
    rcases le_total i j with hij | hij
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
      apply key
      have e : (φ ^ i)⁻¹ * φ ^ (i + c) = φ ^ c := by rw [pow_add]; group
      rwa [e] at h
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
      refine (key j c ?_).symm
      have h' := (cupKernel hcoc hdual ζ).inv_mem h
      have e : ((φ ^ (j + c))⁻¹ * φ ^ j)⁻¹ = φ ^ c := by rw [pow_add]; group
      rwa [e] at h'
  choose idx hidx' using hidx
  let b : decomposition D.L (.inl q) → ZMod D.p := fun g => B (idx g.1 g.2)
  have hbwd : ∀ (g : decomposition D.L (.inl q)) (i : ℕ),
      (φ ^ i)⁻¹ * g.1 ∈ cupKernel hcoc hdual ζ → b g = B i := by
    intro g i hi
    apply hB
    have h := Subgroup.mul_mem _ (hidx' g.1 g.2) (Subgroup.inv_mem _ hi)
    have e : (φ ^ idx g.1 g.2)⁻¹ * g.1 * ((φ ^ i)⁻¹ * g.1)⁻¹ = (φ ^ idx g.1 g.2)⁻¹ * φ ^ i := by
      group
    rwa [e] at h
  refine ⟨b, ?_, fun g h => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g₀
    have hV : IsOpen {g : decomposition D.L (.inl q) | (g₀.1)⁻¹ * g.1 ∈ cupKernel hcoc hdual ζ} :=
      hK₂o.preimage (continuous_const.mul continuous_subtype_val)
    have hg₀ : g₀ ∈ {g : decomposition D.L (.inl q) | (g₀.1)⁻¹ * g.1 ∈ cupKernel hcoc hdual ζ} := by
      show (g₀.1)⁻¹ * g₀.1 ∈ cupKernel hcoc hdual ζ
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    filter_upwards [hV.mem_nhds hg₀] with g hg
    apply hbwd g (idx g₀.1 g₀.2)
    have e : (φ ^ idx g₀.1 g₀.2)⁻¹ * g.1 =
        ((φ ^ idx g₀.1 g₀.2)⁻¹ * g₀.1) * ((g₀.1)⁻¹ * g.1) := by group
    rw [e]
    exact Subgroup.mul_mem _ (hidx' g₀.1 g₀.2) hg
  · have hg := hidx' g.1 g.2
    have hh := hidx' h.1 h.2
    have hgk : g.1 = φ ^ idx g.1 g.2 * ((φ ^ idx g.1 g.2)⁻¹ * g.1) := by group
    have hhk : h.1 = φ ^ idx h.1 h.2 * ((φ ^ idx h.1 h.2)⁻¹ * h.1) := by group
    have he : w g.1 (g.1 • u h.1) = Ef (idx g.1 g.2) (idx h.1 h.2) := by
      have := cupKernel_const hcoc hdual ζ (g := φ ^ idx g.1 g.2) (h := φ ^ idx h.1 h.2) hg hh
      rw [← hgk, ← hhk] at this
      exact this
    have hκg : cyclotomicModP D g.1 = Kf (idx g.1 g.2) := by
      conv_lhs => rw [hgk]
      rw [(cyclotomicModP_character D).2, cupKernel_cyclotomic hcoc hdual hζ hg, mul_one]
    have hgh : b (g * h) = B (idx g.1 g.2 + idx h.1 h.2) := by
      apply hbwd
      have e : (φ ^ (idx g.1 g.2 + idx h.1 h.2))⁻¹ * (g.1 * h.1) =
          ((φ ^ idx h.1 h.2)⁻¹ * ((φ ^ idx g.1 g.2)⁻¹ * g.1) * ((φ ^ idx h.1 h.2)⁻¹)⁻¹) *
            ((φ ^ idx h.1 h.2)⁻¹ * h.1) := by
        rw [pow_add]
        group
      show (φ ^ (idx g.1 g.2 + idx h.1 h.2))⁻¹ * (g.1 * h.1) ∈ cupKernel hcoc hdual ζ
      rw [e]
      exact Subgroup.mul_mem _ (hK₂n.conj_mem _ hg _) hh
    have h0 : ∀ i, Ef i 0 = 0 := by
      intro i
      show w (φ ^ i) (φ ^ i • u (φ ^ 0)) = 0
      rw [pow_zero, cocycle_one hact hcoc, smul_zero, map_zero]
    have hcocE : ∀ i j, Ef i (j + 1) = Ef i j + Ef (i + j) 1 - Kf i * Ef j 1 := by
      intro i j
      show w (φ ^ i) (φ ^ i • u (φ ^ (j + 1))) = w (φ ^ i) (φ ^ i • u (φ ^ j)) +
        w (φ ^ (i + j)) (φ ^ (i + j) • u (φ ^ 1)) -
          cyclotomicModP D (φ ^ i) * w (φ ^ j) (φ ^ j • u (φ ^ 1))
      rw [pow_succ, pow_add, pow_one]
      exact cup_cocycle hcoc hdual _ _ _
    show w g.1 (g.1 • u h.1) = b g + cyclotomicModP D g.1 * b h - b (g * h)
    rw [he, hκg, hgh, hbwd g _ hg, hbwd h _ hh]
    exact cyclic_coboundary Ef Kf h0 hcocE _ _

end B0199.Moment.CupProducts
