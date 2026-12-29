module

public import B0182.Range.Criteria
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0182

open Finset

variable {Γ : Type*} [AddCommGroup Γ]

theorem primary_sub_mem {p : ℕ} {g g' : Γ} (hg : g ∈ Statements.primary Γ p)
    (hg' : g' ∈ Statements.primary Γ p) : g - g' ∈ Statements.primary Γ p := by
  obtain ⟨n, hn⟩ := hg
  obtain ⟨n', hn'⟩ := hg'
  refine ⟨n + n', ?_⟩
  have e1 : p ^ (n + n') • g = p ^ n' • (p ^ n • g) := by
    rw [← mul_smul, ← pow_add, add_comm]
  have e2 : p ^ (n + n') • g' = p ^ n • (p ^ n' • g') := by
    rw [← mul_smul, ← pow_add]
  rw [smul_sub, e1, e2, hn, hn', smul_zero, smul_zero, sub_zero]

theorem eq_zero_of_mem_primary_of_eq_nsmul {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmΓ : ∀ g : Γ, m • g = 0) {g y : Γ} (hg : g ∈ Statements.primary Γ p)
    (hy : g = p ^ m • y) : g = 0 := by
  obtain ⟨n, hn⟩ := hg
  obtain ⟨a, m', hm', hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hm'0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, mul_zero] at hmeq
      omega
    · exact h
  have ha : a ≤ m := by
    have h1 : a < p ^ a := Nat.lt_pow_self hp.one_lt
    have h2 : p ^ a ≤ m := by
      rw [hmeq]
      exact Nat.le_mul_of_pos_right _ hm'0
    omega
  have h1 : m' • g = 0 := by
    have e : m' * p ^ m = p ^ (m - a) * m :=
      calc m' * p ^ m = m' * (p ^ (m - a) * p ^ a) := by rw [← pow_add, Nat.sub_add_cancel ha]
        _ = p ^ (m - a) * (p ^ a * m') := by ring
        _ = p ^ (m - a) * m := by rw [← hmeq]
    rw [hy, ← mul_smul, e, mul_smul, hmΓ, smul_zero]
  have hcop : Nat.Coprime m' (p ^ n) :=
    Nat.Coprime.pow_right n (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hm'))
  have hd : addOrderOf g ∣ Nat.gcd m' (p ^ n) :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero hn)
  rw [hcop, Nat.dvd_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.1 hd

theorem exists_injOn_primary_of_residues {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmΓ : ∀ g : Γ, m • g = 0) {T : Set Γ}
    (hrep : ∀ g : Γ, ∃ t ∈ T, ∃ y : Γ, g = t + p • y) :
    ∃ Φ : Γ → Fin m → T, Set.InjOn Φ (Statements.primary Γ p) := by
  choose t ht y hy using hrep
  have hexp : ∀ (i : ℕ) (g : Γ),
      g = ∑ j ∈ range i, p ^ j • t (y^[j] g) + p ^ i • y^[i] g := by
    intro i
    induction i with
    | zero => intro g; simp
    | succ i ih =>
      intro g
      have h1 := hy (y^[i] g)
      rw [sum_range_succ, Function.iterate_succ_apply', pow_succ, mul_smul, add_assoc,
        ← smul_add, ← h1]
      exact ih g
  refine ⟨fun g j => ⟨t (y^[j] g), ht _⟩, fun g hg g' hg' hΦ => ?_⟩
  have hsum : ∑ j ∈ range m, p ^ j • t (y^[j] g) = ∑ j ∈ range m, p ^ j • t (y^[j] g') := by
    refine sum_congr rfl fun j hj => ?_
    have := congrArg Subtype.val (congrFun hΦ ⟨j, mem_range.1 hj⟩)
    simp only at this
    rw [this]
  have e : g - g' = p ^ m • (y^[m] g - y^[m] g') := by
    conv_lhs => rw [hexp m g, hexp m g', hsum]
    rw [smul_sub]
    abel
  exact sub_eq_zero.1 (eq_zero_of_mem_primary_of_eq_nsmul hp hm hmΓ (primary_sub_mem hg hg') e)

theorem primary_finite_of_residues {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmΓ : ∀ g : Γ, m • g = 0) {T : Set Γ} (hT : T.Finite)
    (hrep : ∀ g : Γ, ∃ t ∈ T, ∃ y : Γ, g = t + p • y) : (Statements.primary Γ p).Finite := by
  obtain ⟨Φ, hΦ⟩ := exists_injOn_primary_of_residues hp hm hmΓ hrep
  have _ : Finite T := hT.to_subtype
  exact Set.Finite.of_finite_image (Set.toFinite _) hΦ

theorem card_primary_le_of_residues {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmΓ : ∀ g : Γ, m • g = 0) {T : Set Γ} (hT : T.Finite)
    (hrep : ∀ g : Γ, ∃ t ∈ T, ∃ y : Γ, g = t + p • y) :
    Nat.card (Statements.primary Γ p) ≤ Nat.card T ^ m := by
  obtain ⟨Φ, hΦ⟩ := exists_injOn_primary_of_residues hp hm hmΓ hrep
  have _ : Finite T := hT.to_subtype
  calc Nat.card (Statements.primary Γ p) ≤ Nat.card (Fin m → T) :=
        Nat.card_le_card_of_injective (fun g => Φ g.1) fun g g' h => Subtype.ext (hΦ g.2 g'.2 h)
    _ = Nat.card T ^ m := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m),
        Fintype.card_fin]

end B0182
