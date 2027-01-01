module

public import B0199.Moment.Local.Radicals
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.OpenSubgroup

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0199.Moment WithZero
open IsDedekindDomain.HeightOneSpectrum

section Kernel

variable (p : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] (q : PrimeIdeal K)

@[expose] def FixesRadicals (n : ℕ) (g : Gal(L/K)) : Prop :=
  ∀ (x : Kˣ) (y : L), ord q x = 1 → y ^ (p ^ n) = algebraMap K L x → g y = y

omit [IsAlgClosure K L] in
theorem mem_tameKernel (g : Gal(L/K)) : g ∈ tameKernel p K L q ↔
    g ∈ (primeAbove L q).inertia Gal(L/K) ∧ ∀ n, FixesRadicals p K L q n g := by
  let H : Subgroup Gal(L/K) :=
    { carrier := {g | g ∈ (primeAbove L q).inertia Gal(L/K) ∧
        ∀ (x : Kˣ) (k : ℕ) (y : L), ord q x = 1 → y ^ (p ^ k) = algebraMap K L x → g y = y}
      one_mem' := ⟨one_mem _, fun _ _ _ _ _ => rfl⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun x k y hx hy => by
        rw [AlgEquiv.mul_apply, hb.2 x k y hx hy, ha.2 x k y hx hy]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun x k y hx hy => by
        change a.symm y = y
        exact a.symm_apply_eq.mpr (ha.2 x k y hx hy).symm⟩ }
  have e : tameKernel p K L q = H := Subgroup.closure_eq H
  rw [e]
  exact ⟨fun h => ⟨h.1, fun n x y hx hy => h.2 x n y hx hy⟩,
    fun h => ⟨h.1, fun x n y hx hy => h.2 n x y hx hy⟩⟩

variable {p K L q}

theorem fixesRadicals_succ [Fact p.Prime] {n : ℕ} {g : Gal(L/K)}
    (h : FixesRadicals p K L q (n + 1) g) : FixesRadicals p K L q n g := by
  intro x y hx hy
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  have hz' : z ^ (p ^ (n + 1)) = algebraMap K L x := by rw [pow_succ', pow_mul, hz, hy]
  rw [← hz, map_pow, h x z hx hz']

theorem fixesRadicals_mono [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) {g : Gal(L/K)}
    (h : FixesRadicals p K L q n g) : FixesRadicals p K L q m g := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (fixesRadicals_succ h)

theorem fixesRadicals_isClosed (n : ℕ) (s : Gal(L/K)) :
    IsClosed {t : Gal(L/K) | FixesRadicals p K L q n (t⁻¹ * s)} := by
  have eq : {t : Gal(L/K) | FixesRadicals p K L q n (t⁻¹ * s)} =
      ⋂ x : Kˣ, ⋂ y : L, ⋂ (_ : ord q x = 1), ⋂ (_ : y ^ (p ^ n) = algebraMap K L x),
        (fun t : Gal(L/K) => t⁻¹ * s) ⁻¹' (MulAction.stabilizer Gal(L/K) y : Set Gal(L/K)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    rfl
  rw [eq]
  exact isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (Subgroup.isClosed_of_isOpen _
      (stabilizer_isOpen_of_isIntegral y)).preimage (continuous_inv.mul continuous_const)

omit [NumberField K] in
theorem inertia_isClosed (P : Ideal (𝓞 L)) : IsClosed (P.inertia Gal(L/K) : Set Gal(L/K)) := by
  have eq : (P.inertia Gal(L/K) : Set Gal(L/K)) =
      ⋂ x : 𝓞 L, {g : Gal(L/K) | g • x ∈ {y | y - x ∈ P}} := by
    ext g
    rw [Set.mem_iInter]
    exact Ideal.mem_inertia
  rw [eq]
  exact isClosed_iInter fun x => B0198.RamifiedCharacters.integral_orbit_closed x _

theorem tameKernel_isClosed : IsClosed (tameKernel p K L q : Set Gal(L/K)) := by
  have eq : (tameKernel p K L q : Set Gal(L/K)) =
      ((primeAbove L q).inertia Gal(L/K) : Set Gal(L/K)) ∩
        ⋂ n : ℕ, {t : Gal(L/K) | FixesRadicals p K L q n (t⁻¹ * 1)} := by
    ext g
    simp only [SetLike.mem_coe, mem_tameKernel, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, mul_one]
    refine ⟨fun h => ⟨h.1, fun n x y hx hy => ?_⟩, fun h => ⟨h.1, fun n x y hx hy => ?_⟩⟩
    · change g.symm y = y
      exact g.symm_apply_eq.mpr (h.2 n x y hx hy).symm
    · have e := h.2 n x y hx hy
      change g.symm y = y at e
      exact (g.symm_apply_eq.mp e).symm
  rw [eq]
  exact (inertia_isClosed _).inter (isClosed_iInter fun n => fixesRadicals_isClosed n 1)

omit [IsAlgClosure K L] in
theorem tameKernel_conj {d g : Gal(L/K)} (hd : d ∈ decomposition L (.inl q))
    (hg : g ∈ tameKernel p K L q) : d * g * d⁻¹ ∈ tameKernel p K L q := by
  rw [mem_tameKernel] at hg ⊢
  refine ⟨conj_mem_inertia _ d g hd hg.1, fun n x y hx hy => ?_⟩
  change d (g (d⁻¹ y)) = y
  have h2 : (d⁻¹ y) ^ (p ^ n) = algebraMap K L x := by
    rw [← map_pow, hy]
    exact (d⁻¹).commutes _
  rw [hg.2 n x _ hx h2]
  exact d.apply_symm_apply y

omit [IsAlgClosure K L] in
theorem tameKernel_le_inertia : tameKernel p K L q ≤ (primeAbove L q).inertia Gal(L/K) :=
  fun _ h => ((mem_tameKernel p K L q _).mp h).1

omit [IsAlgClosure K L] in
theorem tameKernel_le_decomposition : tameKernel p K L q ≤ decomposition L (.inl q) :=
  fun _ h => Ideal.inertia_le_stabilizer _ (tameKernel_le_inertia h)

end Kernel

section Normalised

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] {q : PrimeIdeal K}

omit [Fact p.Prime] in
theorem inertia_pow_apply (hq : (p : 𝓞 K) ∉ q.asIdeal) {g : Gal(L/K)}
    (hg : g ∈ (primeAbove L q).inertia Gal(L/K)) {n : ℕ} {x : K} (y : L)
    (hy : y ^ (p ^ n) = algebraMap K L x) (hy0 : y ≠ 0) (k : ℕ) :
    (g ^ k) y = (g y / y) ^ k * y := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have hη : (g y / y) ^ (p ^ n) = 1 := by
    rw [div_pow, ← map_pow, hy, g.commutes, div_self]
    rw [← hy]
    exact pow_ne_zero _ hy0
  have fix : g (g y / y) = g y / y :=
    inertia_fixes_roots_of_unity q _ over.1 over.2 (prime_pow_not_mem q hq n) _ hη g hg
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, fix, pow_succ]
    field_simp

theorem inertia_pow_fixesRadicals (hq : (p : 𝓞 K) ∉ q.asIdeal) {g : Gal(L/K)}
    (hg : g ∈ (primeAbove L q).inertia Gal(L/K)) (n : ℕ) :
    FixesRadicals p K L q n (g ^ (p ^ n)) := by
  intro x y hx hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)] at hy
    exact ((map_ne_zero (algebraMap K L)).mpr x.ne_zero) hy.symm
  have hη : (g y / y) ^ (p ^ n) = 1 := by
    rw [div_pow, ← map_pow, hy, g.commutes, div_self ((map_ne_zero _).mpr x.ne_zero)]
  rw [inertia_pow_apply hq hg y hy hy0, hη, one_mul]

omit [IsAlgClosure K L] in
theorem normalised_root_primitive {ζ : Lˣ}
    (hζ : IsPrimitiveRoot ζ p) {τ : Gal(L/K)} (hτ : IsNormalisedTame p K L ζ q τ) {π : Kˣ}
    (hπ : ord q π = 1) (n : ℕ) (y : L) (hy : y ^ (p ^ (n + 1)) = algebraMap K L π) :
    IsPrimitiveRoot (τ y / y) (p ^ (n + 1)) := by
  have hp : p.Prime := Fact.out
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.ne_zero)] at hy
    exact ((map_ne_zero (algebraMap K L)).mpr π.ne_zero) hy.symm
  have hfin : (τ y / y) ^ (p ^ (n + 1)) = 1 := by
    rw [div_pow, ← map_pow, hy, τ.commutes, div_self ((map_ne_zero _).mpr π.ne_zero)]
  have hroot : (y ^ (p ^ n)) ^ p = algebraMap K L π := by rw [← pow_mul, ← pow_succ, hy]
  have hpow : (τ y / y) ^ (p ^ n) = (ζ : L) := by
    have e := hτ.2 π (y ^ (p ^ n)) hπ hroot
    rw [div_pow, ← map_pow, e, mul_div_assoc, div_self (pow_ne_zero _ hy0), mul_one]
  have hζL : IsPrimitiveRoot (ζ : L) p := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have hnot : ¬ (τ y / y) ^ (p ^ n) = 1 := by
    rw [hpow]
    exact hζL.ne_one hp.one_lt
  rw [IsPrimitiveRoot.iff_orderOf]
  exact orderOf_eq_prime_pow hnot hfin

theorem inertia_mem_closure_mul (hq : (p : 𝓞 K) ∉ q.asIdeal) {ζ : Lˣ}
    (hζ : IsPrimitiveRoot ζ p) {τ : Gal(L/K)} (hτ : IsNormalisedTame p K L ζ q τ)
    {s : Gal(L/K)} (hs : s ∈ (primeAbove L q).inertia Gal(L/K)) :
    ∃ t ∈ (Subgroup.zpowers τ).topologicalClosure, t⁻¹ * s ∈ tameKernel p K L q := by
  have hp : p.Prime := Fact.out
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set I := (primeAbove L q).inertia Gal(L/K)
  set Y := (Subgroup.zpowers τ).topologicalClosure
  have YI : Y ≤ I := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hτ.1) (inertia_isClosed _)
  obtain ⟨π, -, hπ, -⟩ := exists_uniformiser_root (L := L) q hp.pos
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  let B : ℕ → Set Gal(L/K) := fun n =>
    (Y : Set Gal(L/K)) ∩ {t | FixesRadicals p K L q n (t⁻¹ * s)}
  have anti : Antitone B := fun m n h t ht => ⟨ht.1, fixesRadicals_mono h ht.2⟩
  have cl : ∀ n, IsClosed (B n) := fun n =>
    (Subgroup.isClosed_topologicalClosure _).inter (fixesRadicals_isClosed n s)
  have ne1 : ∀ n, (B (n + 1)).Nonempty := by
    intro n
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L π.val)
      (pow_pos hp.pos (n + 1))
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ hp.ne_zero)] at hy
      exact ((map_ne_zero (algebraMap K L)).mpr π.ne_zero) hy.symm
    have prim := normalised_root_primitive hζ hτ hπ n y hy
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hs1 : (s y / y) ^ (p ^ (n + 1)) = 1 := by
      rw [div_pow, ← map_pow, hy, s.commutes, div_self ((map_ne_zero _).mpr π.ne_zero)]
    obtain ⟨a, -, ha⟩ := prim.eq_pow_of_pow_eq_one hs1
    have hτa : (τ ^ a) y = s y := by
      rw [inertia_pow_apply hq hτ.1 y hy hy0, ha, div_mul_cancel₀ _ hy0]
    refine ⟨τ ^ a, Subgroup.le_topologicalClosure _ (Subgroup.npow_mem_zpowers τ a), ?_⟩
    intro x z hx hz
    have hw : (z / y) ^ (p ^ (n + 1)) = algebraMap K L (x * π⁻¹).val := by
      rw [div_pow, hz, hy, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
        div_eq_mul_inv]
    have hord : ord q (x * π⁻¹) = 0 := by
      have e : ord q (x * π⁻¹) = ord q x - ord q π := by
        simp only [ord, map_mul, map_inv, toAdd_mul, toAdd_inv]
        ring
      rw [e, hx, hπ, sub_self]
    have fixw : ∀ g ∈ I, g (z / y) = z / y := fun g hg =>
      unramified_radical q _ over.1 over.2 (prime_pow_not_mem q hq (n + 1)) (x * π⁻¹)
        (by rw [hord]; exact dvd_zero _) _ hw g hg
    have ez : z = z / y * y := by rw [div_mul_cancel₀ _ hy0]
    have hsz : s z = (τ ^ a) z := by
      rw [ez, map_mul, map_mul, fixw s hs, fixw (τ ^ a) (I.pow_mem hτ.1 a), hτa]
    change (τ ^ a)⁻¹ (s z) = z
    rw [hsz]
    exact (τ ^ a).symm_apply_apply z
  have ne : ∀ n, (B n).Nonempty := fun n =>
    (ne1 n).mono (anti (Nat.le_succ n))
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B
    (fun m n => ⟨max m n, anti (le_max_left _ _), anti (le_max_right _ _)⟩) ne
    (fun n => (cl n).isCompact) cl
  rw [Set.mem_iInter] at ht
  refine ⟨t, (ht 0).1, (mem_tameKernel p K L q _).mpr ⟨?_, fun n => (ht n).2⟩⟩
  exact I.mul_mem (I.inv_mem (YI (ht 0).1)) hs

end Normalised

end B0199.Moment.Local
