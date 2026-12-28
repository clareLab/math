module

public import B0175.Chains.FreeGroupChain
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.ClusterPt

@[expose] public section

namespace B0175

open Filter Topology

noncomputable def letterExponent (a : Fin 2) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = a then Multiplicative.ofAdd 1 else 1

theorem letterExponent_of_pow (a b : Fin 2) (n : ℕ) :
    Multiplicative.toAdd (letterExponent a (FreeGroup.of b ^ n)) =
      if b = a then (n : ℤ) else 0 := by
  rw [map_pow, letterExponent, FreeGroup.lift_apply_of]
  split_ifs <;> simp

noncomputable def powerExponent (p : ℕ) (x : ℕ∞) : ℕ := if x = ⊤ then 0 else p ^ x.toNat

theorem powerExponent_top (p : ℕ) : powerExponent p ⊤ = 0 := ite_eq_left rfl

theorem powerExponent_coe (p n : ℕ) : powerExponent p n = p ^ n := by
  rw [powerExponent, ite_eq_right (ENat.natCast_ne_top n), ENat.toNat_natCast]

noncomputable def gridPoint (p : ℕ) (q : ℕ∞ × ℕ∞) : FreeGroup (Fin 2) :=
  FreeGroup.of 0 ^ powerExponent p q.1 * FreeGroup.of 1 ^ powerExponent p q.2

theorem gridPoint_coe (p n b : ℕ) :
    gridPoint p ((n : ℕ∞), (b : ℕ∞)) = FreeGroup.of 0 ^ p ^ n * FreeGroup.of 1 ^ p ^ b := by
  rw [gridPoint, powerExponent_coe, powerExponent_coe]

theorem letterExponent_gridPoint (p : ℕ) (a : Fin 2) (q : ℕ∞ × ℕ∞) :
    Multiplicative.toAdd (letterExponent a (gridPoint p q)) =
      if a = 0 then (powerExponent p q.1 : ℤ) else (powerExponent p q.2 : ℤ) := by
  rw [gridPoint, map_mul, toAdd_mul, letterExponent_of_pow, letterExponent_of_pow]
  fin_cases a <;> simp

def gridPairs (T : ℕ → Set ℕ) : Set (ℕ∞ × ℕ∞) :=
  {q | q.1 = ⊤ ∨ q.2 = ⊤ ∨ q.1.toNat ∈ T q.2.toNat}

noncomputable def gridSet (p : ℕ) (T : ℕ → Set ℕ) : Set (FreeGroup (Fin 2)) :=
  gridPoint p '' gridPairs T

open Classical in
noncomputable def sequenceDepth (p : ℕ) (T : ℕ → Set ℕ) (s : FreeGroup (Fin 2)) : ℕ∞ :=
  if s ∈ gridSet p T then 0 else ⊤

theorem powerExponent_injective {p : ℕ} (hp : 2 ≤ p) {x y : ℕ∞}
    (h : powerExponent p x = powerExponent p y) : x = y := by
  have hpos : ∀ n, 0 < p ^ n := fun n => pow_pos (by omega) n
  induction x using ENat.recTopCoe <;> induction y using ENat.recTopCoe
  · rfl
  · rw [powerExponent_top, powerExponent_coe] at h
    exact absurd h.symm (hpos _).ne'
  · rw [powerExponent_top, powerExponent_coe] at h
    exact absurd h (hpos _).ne'
  · rw [powerExponent_coe, powerExponent_coe] at h
    rw [Nat.pow_right_injective hp h]

theorem gridPoint_injective {p : ℕ} (hp : 2 ≤ p) : Function.Injective (gridPoint p) := by
  intro q q' h
  have h0 := congrArg (fun g => Multiplicative.toAdd (letterExponent 0 g)) h
  have h1 := congrArg (fun g => Multiplicative.toAdd (letterExponent 1 g)) h
  simp only [letterExponent_gridPoint, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    ite_false, Nat.cast_inj] at h0 h1
  exact Prod.ext (powerExponent_injective hp h0) (powerExponent_injective hp h1)

theorem gridPoint_mem_gridSet_iff {p : ℕ} (hp : 2 ≤ p) (T : ℕ → Set ℕ) (n b : ℕ) :
    gridPoint p ((n : ℕ∞), (b : ℕ∞)) ∈ gridSet p T ↔ n ∈ T b := by
  constructor
  · rintro ⟨q, hq, e⟩
    rw [gridPoint_injective hp e] at hq
    rcases hq with h | h | h
    · exact absurd h (ENat.natCast_ne_top n)
    · exact absurd h (ENat.natCast_ne_top b)
    · simpa using h
  · intro h
    exact ⟨_, Or.inr (Or.inr (by simpa using h)), rfl⟩

theorem sequenceDepth_of_mem {p : ℕ} (hp : 2 ≤ p) {T : ℕ → Set ℕ} {n b : ℕ} (h : n ∈ T b) :
    sequenceDepth p T (FreeGroup.of 0 ^ p ^ n * FreeGroup.of 1 ^ p ^ b) = 0 := by
  rw [sequenceDepth, ite_eq_left (by
    rw [← gridPoint_coe]; exact (gridPoint_mem_gridSet_iff hp T n b).2 h)]

theorem sequenceDepth_of_notMem {p : ℕ} (hp : 2 ≤ p) {T : ℕ → Set ℕ} {n b : ℕ} (h : n ∉ T b) :
    sequenceDepth p T (FreeGroup.of 0 ^ p ^ n * FreeGroup.of 1 ^ p ^ b) = ⊤ := by
  rw [sequenceDepth, ite_eq_right (by
    rw [← gridPoint_coe]; exact mt (gridPoint_mem_gridSet_iff hp T n b).1 h)]

theorem isClosed_gridPairs (T : ℕ → Set ℕ) : IsClosed (gridPairs T) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro q hq
  simp only [gridPairs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hq
  refine ⟨{q}, ?_, ?_, rfl⟩
  · rintro _ rfl
    simpa [gridPairs] using hq
  · rw [← Prod.mk.eta (p := q), ← Set.singleton_prod_singleton]
    exact (ENat.isOpen_singleton hq.1).prod (ENat.isOpen_singleton hq.2.1)

theorem pow_pow_mem_of_hasPowerIndex {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {p e : ℕ}
    (he : N.index = p ^ e) (g : G) {n : ℕ} (hn : e ≤ n) : g ^ p ^ n ∈ N := by
  have h := Subgroup.pow_index_mem N g
  rw [he] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_mul]
  exact Subgroup.pow_mem N h _

section Depth

variable (S : Lueck.Setting)

theorem powerExponent_mem_nhds (k : ℕ) (a : Fin 2) (x : ℕ∞) :
    {x' : ℕ∞ | (FreeGroup.of a ^ powerExponent S.p x)⁻¹ * FreeGroup.of a ^ powerExponent S.p x' ∈
      freeChain S k} ∈ 𝓝 x := by
  obtain ⟨e, he⟩ := hasPowerIndex_freeChain S k
  induction x using ENat.recTopCoe with
  | top =>
    refine Filter.mem_of_superset (Ioi_mem_nhds (ENat.natCast_lt_top e)) fun x' hx' => ?_
    simp only [Set.mem_ofPred_eq, powerExponent_top, pow_zero, inv_one, one_mul]
    induction x' using ENat.recTopCoe with
    | top => rw [powerExponent_top, pow_zero]; exact one_mem _
    | coe n =>
      rw [powerExponent_coe]
      exact pow_pow_mem_of_hasPowerIndex he _ (by exact_mod_cast (Set.mem_Ioi.1 hx').le)
  | coe n =>
    rw [ENat.mem_nhds_natCast_iff]
    simp only [Set.mem_ofPred_eq, inv_mul_cancel, one_mem]

theorem gridPoint_mem_nhds (k : ℕ) (q : ℕ∞ × ℕ∞) :
    {q' : ℕ∞ × ℕ∞ | (gridPoint S.p q)⁻¹ * gridPoint S.p q' ∈ freeChain S k} ∈ 𝓝 q := by
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset (prod_mem_prod (powerExponent_mem_nhds S k 0 q.1)
    (powerExponent_mem_nhds S k 1 q.2)) ?_
  rintro ⟨x', y'⟩ ⟨hx, hy⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have e : (gridPoint S.p q)⁻¹ * gridPoint S.p (x', y') =
      (FreeGroup.of 1 ^ powerExponent S.p q.2)⁻¹ *
        ((FreeGroup.of 0 ^ powerExponent S.p q.1)⁻¹ * FreeGroup.of 0 ^ powerExponent S.p x') *
          (FreeGroup.of 1 ^ powerExponent S.p q.2) *
        ((FreeGroup.of 1 ^ powerExponent S.p q.2)⁻¹ * FreeGroup.of 1 ^ powerExponent S.p y') := by
    simp only [gridPoint]
    group
  rw [e]
  refine mul_mem ?_ hy
  have := (freeChain_normal S k).conj_mem _ hx (FreeGroup.of 1 ^ powerExponent S.p q.2)⁻¹
  simpa only [inv_inv] using this

theorem isDepthFunction_sequenceDepth (T : ℕ → Set ℕ) :
    IsDepthFunction (freeChain S) (sequenceDepth S.p T) := by
  classical
  intro i s hs
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨0, fun t _ => by simp⟩
  have hs' : s ∉ gridSet S.p T := by
    intro h
    rw [sequenceDepth, ite_eq_left h, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hs
    omega
  by_contra hc
  push Not at hc
  have hc' : ∀ j, ∃ t ∈ freeChain S j, s * t ∈ gridSet S.p T := by
    intro j
    obtain ⟨t, ht, hlt⟩ := hc j
    refine ⟨t, ht, ?_⟩
    by_contra hn
    rw [sequenceDepth, ite_eq_right hn] at hlt
    exact absurd hlt (not_lt.2 le_top)
  choose t ht hst using hc'
  have hst' : ∀ j, ∃ q ∈ gridPairs T, gridPoint S.p q = s * t j := hst
  choose f hf hft using hst'
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_clusterPt (f := map f atTop)
    (Filter.le_principal_iff.2 Filter.univ_mem)
  have hqon : q ∈ gridPairs T := by
    have hcl : ClusterPt q (𝓟 (gridPairs T)) :=
      hq.mono (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall hf)))
    rw [← mem_closure_iff_clusterPt, (isClosed_gridPairs T).closure_eq] at hcl
    exact hcl
  have hall : ∀ k, (gridPoint S.p q)⁻¹ * s ∈ freeChain S k := by
    intro k
    have hfr := (hq.frequently (gridPoint_mem_nhds S k q))
    rw [Filter.frequently_map] at hfr
    obtain ⟨j, hj, hjk⟩ := (hfr.and_eventually (eventually_ge_atTop k)).exists
    have hj': (gridPoint S.p q)⁻¹ * gridPoint S.p (f j) ∈ freeChain S k := hj
    rw [hft j] at hj'
    have e : (gridPoint S.p q)⁻¹ * s = (gridPoint S.p q)⁻¹ * (s * t j) * (t j)⁻¹ := by group
    rw [e]
    exact mul_mem hj' (inv_mem (freeChain_antitone S hjk (ht j)))
  have hmem : (gridPoint S.p q)⁻¹ * s ∈ ⨅ k, freeChain S k := Subgroup.mem_iInf.2 hall
  rw [iInf_freeChain, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact hs' ⟨q, hqon, hmem⟩

end Depth

end B0175
