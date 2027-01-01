module

public import B0199.Moment.Local.FrobeniusSums
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset
open scoped Pointwise

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem toResidue_cong {k : ℕ} {x y : SpaceP D.p D.n} (hx : x ∈ Lat D d.lattice)
    (hy : y ∈ Lat D d.lattice) (h : x - y ∈ latPow D d.lattice k) :
    Cube.toResidue D d.lattice k x = Cube.toResidue D d.lattice k y := by
  rw [toResidue_of_mem hx, toResidue_of_mem hy, mk_eq_mk_iff]
  exact h

theorem chars_trivial_inertia {q : PrimeIdeal D.F}
    (htab : ∀ k ∈ Cube.inertiaAt D q, Q.base.1 k = 1 ∧ ∀ s, Q.η s k = 0)
    (ε : Algebra.Cube (Cube.Position m)) : ∀ k ∈ Cube.inertiaAt D q, (Q.χ ε).1 k = 1 := by
  intro k hk
  obtain ⟨h1, h2⟩ := htab k hk
  apply Multiplicative.toAdd.injective
  rw [Q.char_eq ε k, sum_eq_zero fun s _ => h2 s]
  have h1' : (Q.χ fun _ => false).1 k = 1 := h1
  rw [h1', toAdd_one, add_zero]

theorem open_subgroup_iInf {G ι : Type} [Group G] [TopologicalSpace G] [Finite ι]
    (H : ι → Subgroup G) (hH : ∀ i, IsOpen (H i : Set G)) : IsOpen ((⨅ i, H i : Subgroup G) :
      Set G) := by
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hH

theorem delta_data (hAC : Main.LevelColumnsP) (hBC : Algebra.BooleanCoefficients)
    (hGL : Cube.IsGlobalLift Q K C) {q : PrimeIdeal D.F} (hqE : q ∉ enlargedSet D)
    (hqS : q ∉ D.S) (hqp : (D.p : 𝓞 D.F) ∉ q.asIdeal) (hqi : q ∉ Q.inactive)
    (hqc : ∀ s ν, q ≠ Q.cand s ν)
    (htab : ∀ k ∈ Cube.inertiaAt D q, Q.base.1 k = 1 ∧ ∀ s, Q.η s k = 0) :
    ∃ (U : Subgroup Gal(D.L/D.F)) (e : Gal(D.L/D.F) → ℕ) (N : ℕ),
      (∀ u ∈ U, ∀ g, C (g * u) = C g ∧ K.ZA (g * u) = K.ZA g ∧ K.ZB (g * u) = K.ZB g) ∧
      (∀ u ∈ U, ∀ ε, (Q.χ ε).1 u = 1) ∧ (∀ u ∈ U, u (zetaL D : D.L) = zetaL D) ∧
      (∀ u ∈ U, ∀ ε, ∀ x ∈ Lat D d.lattice,
        twistP D.p D.ρ D.Z (Q.χ ε).1 u x - x ∈ latPow D d.lattice (m + 1)) ∧
      IsLocallyConstant e ∧ 2 ≤ N ∧ (∀ g, e g < D.p * N) ∧
      (∀ b, e (selPhi D q ^ b) = b % (D.p * N)) ∧
      (∀ g ∈ decomposition D.L (.inl q), ∀ h ∈ decomposition D.L (.inl q),
        e (g * h) = (e g + e h) % (D.p * N)) ∧
      (∀ g ∈ decomposition D.L (.inl q), ∃ u ∈ U, g = selPhi D q ^ e g * u) ∧
      selPhi D q ^ N ∈ U ∧
      (∀ n, CubeCong d (m + 1) (frobSum Q (C (selPhi D q)) (selPhi D q) (n + N))
        (frobSum Q (C (selPhi D q)) (selPhi D q) n)) ∧
      ∃ Cl : decomposition D.L (.inl q) → Cube.BoolVal D m,
        Cube.IsNormalisedLocalInterpolant Q (.inl q) Cl ∧
        ∀ g, Cl g = frobSum Q (C (selPhi D q)) (selPhi D q) (e g) := by
  have hm := Q.three_le
  obtain ⟨-, -, hCr, -, -, M, hMfin, -, hMinv, hMtw, hMin⟩ := id hGL
  have := hMfin
  have hI : Cube.inertiaAt D q ≤ M.fixingSubgroup := hMin q hqE hqi hqc
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  set φ := selPhi D q with hφdef
  obtain ⟨hφF, hφD⟩ := selPhi_spec D q
  have hζI : ∀ k ∈ Cube.inertiaAt D q, k (zetaL D : D.L) = zetaL D := fun k hk =>
    inertia_fixes_roots_of_unity q _ over.1 over.2 hqp _ (zeta_primitive D).pow_eq_one k hk
  set U1 : Subgroup Gal(D.L/D.F) := M.fixingSubgroup ⊓ ((⨅ ε, (Q.χ ε).1.ker) ⊓
    MulAction.stabilizer Gal(D.L/D.F) (zetaL D : D.L)) with hU1def
  have hU1o : IsOpen (U1 : Set Gal(D.L/D.F)) := by
    refine M.fixingSubgroup_isOpen.inter (IsOpen.inter ?_ (stabilizer_isOpen_of_isIntegral _))
    refine open_subgroup_iInf _ fun ε => ?_
    rw [MonoidHom.coe_ker]
    exact (Q.χ ε).2.isOpen_fiber 1
  have hU1I : Cube.inertiaAt D q ≤ U1 := fun k hk =>
    ⟨hI hk, Subgroup.mem_iInf.mpr fun ε => chars_trivial_inertia htab ε k hk,
      MulAction.mem_stabilizer_iff.mpr (hζI k hk)⟩
  have : Finite (Gal(D.L/D.F) ⧸ U1) := Subgroup.quotient_finite_of_isOpen U1 hU1o
  obtain ⟨f, hf0, -, hf⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := U1)) φ
  have hp3 : 3 ≤ D.p := by
    have := (Fact.out : D.p.Prime).two_le
    have := D.odd
    omega
  obtain ⟨N, hNdef⟩ : ∃ N, N = f * D.p ^ (m + 1) := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by
    rw [hNdef]
    have : D.p ≤ D.p ^ (m + 1) := Nat.le_self_pow (by omega) _
    nlinarith
  have hφN : φ ^ N ∈ U1 := by
    rw [hNdef, pow_mul]
    exact pow_mem hf _
  obtain ⟨ξ, e, he_lc, he_lt, he_pow, he_add, he_inv, hSo, hSI, hφS⟩ :=
    frobenius_exponent φ hφD hφF (D.p * N) (by nlinarith)
  have hpN : 2 ≤ D.p * N := by nlinarith
  set U := U1 ⊓ MulAction.stabilizer Gal(D.L/D.F) ξ with hUdef
  have hUo : IsOpen (U : Set Gal(D.L/D.F)) := hU1o.inter hSo
  have hUI : Cube.inertiaAt D q ≤ U := fun k hk => ⟨hU1I hk, hSI hk⟩
  have hφpN : φ ^ (D.p * N) ∈ U1 := by
    rw [mul_comm, pow_mul]
    exact pow_mem hφN _
  have hdec : ∀ g ∈ decomposition D.L (.inl q), ∃ u ∈ U1, g = φ ^ e g * u := by
    intro g hg
    obtain ⟨b, u, hu, rfl⟩ := frobenius_decomposition φ hφD hφF U hUo hUI hg
    refine ⟨φ ^ (D.p * N * (b / (D.p * N))) * u, mul_mem ?_ hu.1, ?_⟩
    · rw [pow_mul]
      exact pow_mem hφpN _
    · rw [he_inv _ _ hu.2, he_pow, ← mul_assoc, ← pow_add, Nat.mod_add_div]
  set X1 := C φ with hX1def
  have hX1 : ∀ ε, X1 ε ∈ Lat D d.lattice := global_mem hGL φ
  have hX1n := global_normalised hGL φ
  set S := frobSum Q X1 φ with hSdef
  have hSadd : ∀ a b, S (a + b) = fun ε => S a ε + Q.cubeAction (φ ^ a) (S b) ε :=
    frobSum_add Q X1 φ
  have hS0 : S 0 = 0 := rfl
  have hS1 : S 1 = X1 := frobSum_one Q X1 φ
  have hSmem : ∀ n ε, S n ε ∈ Lat D d.lattice := frobSum_mem Q X1 φ hX1
  have hfM : φ ^ f ∈ M.fixingSubgroup := hf.1
  have hshift : ∀ n j, CubeCong d (m + 1) (S (n + N * j)) (S n) := fun n j =>
    hNdef ▸ frobSum_shift Q X1 φ hMtw hX1 hfM n j
  have hperiod : ∀ n, CubeCong d (m + 1) (S (n + N)) (S n) := fun n => by
    have h := hshift n 1
    rwa [mul_one] at h
  have hcoc : ∀ g h : decomposition D.L (.inl q), ∀ ε, S (e (g * h).1) ε - S (e g.1) ε -
      twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 (S (e h.1) ε) ∈ latPow D d.lattice (m + 1) := by
    intro g h ε
    obtain ⟨u, hu, hgu⟩ := hdec g.1 g.2
    have hadd : e (g * h).1 = (e g.1 + e h.1) % (D.p * N) := he_add g.1 g.2 h.1 h.2
    set a := e g.1 with ha
    set b := e h.1 with hb
    have hsplit : (a + b) % (D.p * N) + N * (D.p * ((a + b) / (D.p * N))) = a + b := by
      rw [← mul_assoc, mul_comm N D.p, Nat.mod_add_div]
    have c1 := hshift ((a + b) % (D.p * N)) (D.p * ((a + b) / (D.p * N)))
    rw [hsplit] at c1
    have c3 : CubeCong d (m + 1) (Q.cubeAction g.1 (S b)) (Q.cubeAction (φ ^ a) (S b)) := by
      rw [hgu]
      exact fix_action_mul Q hMtw (φ ^ a) hu.1 (hSmem b)
    have t2 : S (a + b) ε - S a ε - Q.cubeAction (φ ^ a) (S b) ε = 0 := by
      rw [hSadd a b]
      beta_reduce
      abel
    have key : S (e (g * h).1) ε - S a ε - twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 (S b ε) =
        (S ((a + b) % (D.p * N)) ε - S (a + b) ε) +
          (S (a + b) ε - S a ε - Q.cubeAction (φ ^ a) (S b) ε) +
          (Q.cubeAction (φ ^ a) (S b) ε - Q.cubeAction g.1 (S b) ε) := by
      rw [hadd]
      unfold Cube.CubeData.cubeAction
      abel
    rw [key, t2, add_zero]
    exact add_mem (c1.symm ε) (c3.symm ε)
  have he0 : ∀ g : decomposition D.L (.inl q), g.1 ∈ Cube.inertiaAt D q → e g.1 = 0 := by
    intro g hg
    have h1 := he_inv 1 g.1 (hSI hg)
    rw [one_mul] at h1
    rw [h1, show (1 : Gal(D.L/D.F)) = φ ^ 0 from (pow_zero φ).symm, he_pow, Nat.zero_mod]
  have hnr : ∀ ε, ¬ ramifiedAt D.p D.L (Q.χ ε) q := fun ε ⟨k, hk, hne⟩ =>
    hne (chars_trivial_inertia htab ε k hk)
  have hallow : ∀ ε, (fun g : decomposition D.L (.inl q) =>
      Cube.toResidue D d.lattice (m + 1) (S (e g.1) ε)) ∈
      localAllowed D d.lattice (m + 1) (Q.χ ε) (.inl q) := by
    intro ε
    refine ((hAC D d (m + 1) (by omega) (Q.χ ε)).1 q hqS (hnr ε) _).mpr ⟨?_, ?_, ?_⟩
    · exact ((he_lc.comp_continuous continuous_subtype_val).comp S).comp
        (fun X => Cube.toResidue D d.lattice (m + 1) (X ε))
    · intro g h
      have hc := hcoc g h ε
      rw [← toResidue_twist _ _ (hSmem _ ε), ← toResidue_add' (hSmem _ ε)
        (lat_twist D d.lattice _ g.1 _ (hSmem _ ε))]
      refine toResidue_cong (hSmem _ ε) (add_mem (hSmem _ ε)
        (lat_twist D d.lattice _ g.1 _ (hSmem _ ε))) ?_
      rw [sub_add_eq_sub_sub]
      exact hc
    · intro g hg
      rw [he0 g hg, hS0, Pi.zero_apply, toResidue_of_mem (zero_mem _)]
      rfl
  have hred : ∀ ε, (fun g : decomposition D.L (.inl q) =>
      Cube.toResidue D d.lattice (m - 1) (S (e g.1) ε)) ∈
      localAllowed D d.lattice (m - 1) (Q.χ ε) (.inl q) := by
    intro ε
    have hA := hallow ε
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have h1 := ((hAC D d (k + 2) (by omega) (Q.χ ε)).2.1 (.inl q)).1 _ hA
    have h2 := ((hAC D d (k + 1) (by omega) (Q.χ ε)).2.1 (.inl q)).1 _ h1
    show (fun g : decomposition D.L (.inl q) =>
      Cube.toResidue D d.lattice (k + 1) (S (e g.1) ε)) ∈
      localAllowed D d.lattice (k + 1) (Q.χ ε) (.inl q)
    convert h2 using 1
    funext g
    rw [toResidue_of_mem (hSmem _ ε), toResidue_of_mem (hSmem _ ε)]
    rfl
  refine ⟨U1, e, N, fun u hu g => ⟨(hMinv g u hu.1).1, (hMinv g u hu.1).2.1,
    (hMinv g u hu.1).2.2.1⟩, fun u hu ε => (Subgroup.mem_iInf.mp hu.2.1 ε),
    fun u hu => MulAction.mem_stabilizer_iff.mp hu.2.2,
    fun u hu ε x hx => inLamPow_iff.mp (hMtw ε u hu.1 x hx), he_lc, hN2, he_lt, he_pow, he_add,
    hdec, hφN, hperiod, fun g => S (e g.1), ⟨?_, ?_, ?_, ?_, ?_⟩, fun g => rfl⟩
  · exact (he_lc.comp_continuous continuous_subtype_val).comp S
  · exact fun g => frobSum_normalised Q X1 φ hBC hX1 hX1n (e g.1)
  · intro g h ε
    rw [inLamPow_iff]
    exact hcoc g h ε
  · exact hallow
  · intro g ε
    have hφL : φ ∈ frobLifts D q := ⟨0, by rw [pow_zero, mul_one]⟩
    have hy : (fun g : decomposition D.L (.inl q) => Q.c ε g.1) ∈
        localAllowed D d.lattice (m - 1) (Q.χ ε) (.inl q) := (Q.c_mem ε).2.2 (.inl q)
    have heq := (hAC D d (m - 1) (by omega) (Q.χ ε)).2.2.2.1 q hqS (hnr ε) _ (hred ε) _ hy φ hφL
      hφD (by
        change Cube.toResidue D d.lattice (m - 1) (S (e φ) ε) = Q.c ε φ
        rw [show φ = φ ^ 1 from (pow_one φ).symm, he_pow, Nat.mod_eq_of_lt (by omega),
          hS1, pow_one]
        exact hCr φ ε)
    exact congrFun heq g

end B0199.Moment.Local
