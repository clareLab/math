module

public import B0126.Split.Main
public import B0126.Flow.Main
public import B0126.Code.Block
public import B0126.Separation.ScalarDegreeThree
public import B0079.Join.Main
public import Mathlib.Algebra.Field.ULift

@[expose] public section

universe u

namespace B0126

open B0073 B0073.Network
open scoped ENNReal

namespace Network

instance fact_prime_nth_prime (i : ℕ) : Fact (Nat.nth Nat.Prime i).Prime :=
  ⟨Nat.prime_nth_prime i⟩

theorem nonempty_session_of_linearCodingCapacity_eq_one {N : B0073.Network} {K : Type*} [Field K]
    (h : N.linearCodingCapacity K = 1) : Nonempty N.S := by
  by_contra hS
  rw [not_nonempty_iff] at hS
  have h2 : N.AchievesRate K 2 1 :=
    ⟨[], ⟨fun l₁ t l₂ hl => by simp at hl, fun j => isEmptyElim j.1⟩, fun e => by simp [load]⟩
  have hle : ((2 : ℕ) : ℝ≥0∞) / ((1 : ℕ) : ℝ≥0∞) ≤ N.linearCodingCapacity K := by
    unfold linearCodingCapacity
    exact le_iSup₂_of_le 2 1 (le_iSup₂_of_le one_pos h2 le_rfl)
  rw [h, Nat.cast_one, div_one] at hle
  have h12 : (1 : ℝ≥0∞) < ((2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by norm_num : (1 : ℕ) < 2)
  exact absurd hle (not_le.mpr h12)

end Network

open Network in
theorem first_primes_scalar_degree_three : Statements.FirstPrimesScalarDegreeThree.{u} := by
  intro n hn
  obtain ⟨N, hsimple, hcap, hleaf, hK⟩ := B0079.first_primes_separation.{u} n hn
  have hcode : ∀ i : Fin n, ∃ m, 0 < m ∧ N.AchievesRate (ZMod (Nat.nth Nat.Prime i)) m m := by
    intro i
    obtain ⟨-, m, hm, h⟩ := (hK (ULift.{u} (ZMod (Nat.nth Nat.Prime i)))).1
      ⟨i, i.2, inferInstance⟩
    exact ⟨m, hm, N.achievesRate_map (ULift.ringEquiv.toRingHom) h⟩
  have hS : Nonempty N.S := by
    exact nonempty_session_of_linearCodingCapacity_eq_one
      ((hK (ULift.{u} (ZMod (Nat.nth Nat.Prime 0)))).1 ⟨0, hn, inferInstance⟩).1
  obtain ⟨s⟩ := hS
  choose m hm hach using hcode
  set M := ∏ i, m i with hMdef
  have hM : 0 < M := Finset.prod_pos fun i _ => hm i
  have hachM : ∀ i : Fin n, N.AchievesRate (ZMod (Nat.nth Nat.Prime i)) M M := by
    intro i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    have h := achievesRate_mul_left c (hach i)
    rw [mul_comm c (m i), ← hc] at h
    exact h
  have hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2 := hsimple.1
  have hX := splitNetwork_isSimple (k := M) (n := M) hloop
  have hleafX := splitNetwork_hasLeafTerminals (N := N) (k := M) (n := M)
  have hQ : CharZero (ULift.{u} ℚ) := CharP.charP_to_charZero _
  refine ⟨B0083.Network.degreeReduction (splitNetwork N M M),
    B0083.Network.degreeReduction_isSimple hX, fun _ => rfl,
    B0083.Network.degreeReduction_hasLeafTerminals hleafX,
    fun v => by convert B0083.Network.degreeReduction_degree_le_three hleafX v, ?_,
    fun K _ => ⟨fun ⟨i, hi, hchar⟩ => ?_, fun hK0 => ?_⟩⟩
  · refine (le_of_natCast_mul_le hM (fractionalFlowRate_degreeReduction_splitNetwork_le hcap
      hM)).trans ?_
    exact (fractionalFlowRate_le_linearCodingCapacity N (ULift.{u} ℚ)).trans ((hK _).2 hQ)
  · have h1 := achievesRate_degreeReduction_splitNetwork_of_achievesRate hcap (hachM ⟨i, hi⟩)
    have h2 := (B0083.Network.degreeReduction (splitNetwork N M M)).achievesRate_map
      (ZMod.castHom (dvd_refl _) K) h1
    exact ⟨(B0083.Network.degreeReduction (splitNetwork N M M)).linearCodingCapacity_eq_one
      (B0083.Network.degreeReduction_hasLeafTerminals hleafX) (fun _ => rfl) (s, ⟨0, hM⟩)
      one_pos h2, h2⟩
  · exact (le_of_natCast_mul_le hM (linearCodingCapacity_degreeReduction_splitNetwork_le hcap
      hM K)).trans ((hK K).2 hK0)

end B0126
