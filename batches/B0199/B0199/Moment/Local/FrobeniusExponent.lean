module

public import B0199.Moment.Local.TameCoordinates
public import B0199.Moment.Local.TameCup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0199.Moment Topology
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
  {q : PrimeIdeal K}

theorem frobenius_decomposition (φ : Gal(L/K)) (hφD : φ ∈ decomposition L (.inl q))
    (hφ : IsFrobenius L q (primeAbove L q) φ) (U : Subgroup Gal(L/K))
    (hU : IsOpen (U : Set Gal(L/K))) (hI : (primeAbove L q).inertia Gal(L/K) ≤ U)
    {d : Gal(L/K)} (hd : d ∈ decomposition L (.inl q)) :
    ∃ b : ℕ, ∃ u ∈ U, d = φ ^ b * u := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨s, hs, t, ht, e⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius K L q
    (primeAbove L q) over.1 over.2 φ hφ d).mp (MulAction.mem_stabilizer_iff.mp hd)
  have htc : t ∈ closure (Subgroup.zpowers φ : Set Gal(L/K)) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact ht
  have hO : IsOpen ((fun x => t⁻¹ * x) ⁻¹' (U : Set Gal(L/K))) :=
    hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨_, hx1, z, rfl⟩ := mem_closure_iff.mp htc _ hO (by simp [one_mem])
  have hz : t⁻¹ * φ ^ z ∈ U := hx1
  have : Finite (Gal(L/K) ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  obtain ⟨f, hf0, -, hf⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := U)) φ
  have hne : (f : ℤ) ≠ 0 := by exact_mod_cast hf0.ne'
  have h0 := Int.emod_nonneg z hne
  have e1 : φ ^ z = φ ^ (z % (f : ℤ)).toNat * (φ ^ f) ^ (z / (f : ℤ)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_natCast φ f, ← zpow_mul, ← zpow_add,
      Int.emod_add_mul_ediv]
  set b := (z % (f : ℤ)).toNat
  have hφb : φ ^ b ∈ MulAction.stabilizer Gal(L/K) (primeAbove L q) := pow_mem hφD b
  have hconj : (φ ^ b)⁻¹ * s * ((φ ^ b)⁻¹)⁻¹ ∈ (primeAbove L q).inertia Gal(L/K) :=
    conj_mem_inertia (primeAbove L q) _ s (inv_mem hφb) hs
  obtain ⟨w, hw, hwt⟩ : ∃ w ∈ U, t = φ ^ z * w := ⟨(t⁻¹ * φ ^ z)⁻¹, inv_mem hz, by group⟩
  refine ⟨b, (φ ^ b)⁻¹ * s * φ ^ b * ((φ ^ f) ^ (z / (f : ℤ)) * w), ?_, ?_⟩
  · refine mul_mem ?_ (mul_mem (zpow_mem hf _) hw)
    have := hI hconj
    rwa [inv_inv] at this
  · rw [e, hwt, e1]
    group

theorem frobenius_exponent (φ : Gal(L/K)) (hφD : φ ∈ decomposition L (.inl q))
    (hφ : IsFrobenius L q (primeAbove L q) φ) (N : ℕ) (hN : 2 ≤ N) :
    ∃ (ξ : L) (e : Gal(L/K) → ℕ), IsLocallyConstant e ∧ (∀ g, e g < N) ∧
      (∀ b : ℕ, e (φ ^ b) = b % N) ∧
      (∀ g ∈ decomposition L (.inl q), ∀ h ∈ decomposition L (.inl q),
        e (g * h) = (e g + e h) % N) ∧
      (∀ g u, u ∈ MulAction.stabilizer Gal(L/K) ξ → e (g * u) = e g) ∧
      IsOpen (MulAction.stabilizer Gal(L/K) ξ : Set Gal(L/K)) ∧
      (primeAbove L q).inertia Gal(L/K) ≤ MulAction.stabilizer Gal(L/K) ξ ∧
      φ ^ N ∈ MulAction.stabilizer Gal(L/K) ξ := by
  classical
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  set Nq := Nat.card (𝓞 K ⧸ q.asIdeal) with hNqdef
  have hN2 : 2 ≤ Nq := by
    have : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
    have : q.asIdeal.IsPrime := q.isPrime
    exact Finite.one_lt_card
  set M := Nq ^ N - 1 with hMdef
  have hNpk : Nq ^ N = M + 1 := by
    rw [hMdef, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  have hlt : ∀ c < N, Nq ^ c < M := fun c hc => by
    have h := pow_add_one_lt hN2 hN hc
    rw [hNpk] at h
    exact Nat.lt_of_add_lt_add_right h
  have hM0 : M ≠ 0 := by
    have h := hlt 0 (by omega)
    omega
  have hMq : ((M : ℕ) : 𝓞 K) ∉ q.asIdeal := card_pow_sub_one_not_mem q (by omega)
  have : NeZero ((M : ℕ) : L) := ⟨by exact_mod_cast hM0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L M
  have hφpow : ∀ b : ℕ, (φ ^ b) ξ = ξ ^ (Nq ^ b) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow,
        frobenius_root_of_unity q _ over.2 hMq φ hφ ξ hξ.pow_eq_one, ← pow_mul, pow_succ']
  have hper : ξ ^ (Nq ^ N) = ξ := by rw [hNpk, pow_succ, hξ.pow_eq_one, one_mul]
  have hfix : ∀ c : ℕ, ξ ^ ((Nq ^ N) ^ c) = ξ := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, pow_mul, ih, hper]
  have hmod : ∀ b : ℕ, ξ ^ (Nq ^ b) = ξ ^ (Nq ^ (b % N)) := by
    intro b
    conv_lhs => rw [← Nat.mod_add_div b N, pow_add, mul_comm, pow_mul, pow_mul, hfix]
  have hIfix : ∀ g ∈ (primeAbove L q).inertia Gal(L/K), g ξ = ξ := fun g hg =>
    inertia_fixes_roots_of_unity q _ over.1 over.2 hMq ξ hξ.pow_eq_one g hg
  have hinj : ∀ c c', c < N → c' < N → ξ ^ (Nq ^ c) = ξ ^ (Nq ^ c') → c = c' :=
    fun c c' hc hc' h => Nat.pow_right_injective hN2 (hξ.pow_inj (hlt c hc) (hlt c' hc') h)
  have hIle : (primeAbove L q).inertia Gal(L/K) ≤ MulAction.stabilizer Gal(L/K) ξ :=
    fun g hg => MulAction.mem_stabilizer_iff.mpr (hIfix g hg)
  have hSo : IsOpen (MulAction.stabilizer Gal(L/K) ξ : Set Gal(L/K)) :=
    stabilizer_isOpen_of_isIntegral ξ
  have hT : ∀ d ∈ decomposition L (.inl q), ∃ c < N, d ξ = ξ ^ (Nq ^ c) := by
    intro d hd
    obtain ⟨b, u, hu, rfl⟩ := frobenius_decomposition φ hφD hφ _ hSo hIle hd
    refine ⟨b % N, Nat.mod_lt _ (by omega), ?_⟩
    rw [AlgEquiv.mul_apply, show u ξ = ξ from MulAction.mem_stabilizer_iff.mp hu, hφpow, hmod]
  let J : L → ℕ := fun z => Classical.epsilon (fun c => c < N ∧ z = ξ ^ (Nq ^ c))
  have hJ : ∀ d ∈ decomposition L (.inl q), J (d ξ) < N ∧ d ξ = ξ ^ (Nq ^ J (d ξ)) :=
    fun d hd => Classical.epsilon_spec (p := fun c => c < N ∧ d ξ = ξ ^ (Nq ^ c)) (hT d hd)
  have hJval : ∀ c < N, J (ξ ^ (Nq ^ c)) = c := fun c hc => by
    have h := Classical.epsilon_spec (p := fun c' => c' < N ∧ ξ ^ (Nq ^ c) = ξ ^ (Nq ^ c'))
      ⟨c, hc, rfl⟩
    exact hinj _ _ h.1 hc h.2.symm
  refine ⟨ξ, fun d => J (d ξ) % N, ((apply_locallyConstant ξ).comp J).comp (· % N),
    fun g => Nat.mod_lt _ (by omega), fun b => ?_, fun g hg h hh => ?_, fun g u hu => ?_, hSo,
    hIle, ?_⟩
  · dsimp only
    rw [hφpow, hmod, hJval _ (Nat.mod_lt _ (by omega)), Nat.mod_mod]
  · obtain ⟨hg1, hg2⟩ := hJ g hg
    obtain ⟨hh1, hh2⟩ := hJ h hh
    set cg := J (g ξ) with hcg
    set ch := J (h ξ) with hch
    have e1 : (g * h) ξ = ξ ^ (Nq ^ ((cg + ch) % N)) := by
      rw [AlgEquiv.mul_apply, hh2, map_pow, hg2, ← pow_mul, ← pow_add, hmod]
    dsimp only
    rw [e1, hJval _ (Nat.mod_lt _ (by omega)), Nat.mod_mod, Nat.mod_eq_of_lt hg1,
      Nat.mod_eq_of_lt hh1]
  · dsimp only
    rw [AlgEquiv.mul_apply, show u ξ = ξ from MulAction.mem_stabilizer_iff.mp hu]
  · rw [MulAction.mem_stabilizer_iff]
    change (φ ^ N) ξ = ξ
    rw [hφpow, hper]

end B0199.Moment.Local
