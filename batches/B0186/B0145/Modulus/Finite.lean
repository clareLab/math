module

public import B0145.Modulus.Compression

@[expose] public section

namespace B0145.Modulus

open Module Polynomial B0038

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

omit [FiniteDimensional k V] in
theorem approxR_of_nat {α β : Prop} {A B : Module.End k V} {c : ℕ}
    (h : ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ (α → IsUnit A') ∧ (β → IsUnit B') ∧
      rk (A - A') ≤ c ∧ rk (B - B') ≤ c) : ApproxR α β A B c := by
  obtain ⟨A', B', e, uA, uB, hA, hB⟩ := h
  exact ⟨A', B', e, uA, uB, by exact_mod_cast hA, by exact_mod_cast hB⟩

theorem finite_approx (A B T : Module.End k V) (D : ℕ) (g : k[X]) (hg : g.Monic) (e : ℕ)
    (he : 1 ≤ e) (P : k[X][X]) (hP : P.Monic) (hd : 1 ≤ P.natDegree) (N : ℕ) (hPN : BoxLE N P)
    (hT : aeval T (g ^ e) = 0) (α β : Prop) (η ρ r kA kB : ℕ)
    (hη : rk (A - B ^ D - T) ≤ η) (hρ : rk (comm A B) ≤ ρ)
    (hr : rk (ev2 (A - B ^ D) B P) ≤ r)
    (hkA : α → finrank k (LinearMap.ker A) ≤ kA) (hkB : β → finrank k (LinearMap.ker B) ≤ kB) :
    ApproxR α β A B (η + ((g.natDegree * e * (P.natDegree * 2)) ^ 2 *
      (finAlgBound (g.natDegree * e) (P.natDegree * 2) 2 * (ρ + 2 * η) +
        (r + (N + 1) ^ 3 * η)) + g.natDegree * e * (P.natDegree * 2) * (kA + η + kB) : ℕ)) := by
  set Av := T + B ^ D
  have hdiff : A - Av = A - B ^ D - T := by simp only [Av]; abel
  have hAv : Av - B ^ D = T := add_sub_cancel_right T (B ^ D)
  have hT' : aeval (Av - B ^ D) (g ^ e) = 0 := by rw [hAv]; exact hT
  have hka : α → finrank k (LinearMap.ker Av) ≤ kA + η := fun ha => by
    have h1 := finrank_ker_le_add_rk_sub Av A
    rw [rk_sub_comm, hdiff] at h1
    have := hkA ha
    omega
  obtain ⟨A', B', c, uA, uB, hA, hB⟩ :=
    finAlg_level Av B D g hg e 2 he P hP (by omega) hT' α β (kA + η) kB hka hkB
  have hcomm : rk (comm Av B) ≤ ρ + 2 * η := by
    have h1 := rk_comm_sub_le A Av B
    rw [rk_sub_comm, hdiff] at h1
    omega
  have hpow : rk (ev2 (Av - B ^ D) B P ^ 2) ≤ r + (N + 1) ^ 3 * η := by
    rw [hAv, pow_two]
    refine (rk_mul_le_left _ _).trans ?_
    have h1 := rk_le_rk_add_rk_sub (ev2 T B P) (ev2 (A - B ^ D) B P)
    have h2 := rk_ev2_sub_ev2_le T (A - B ^ D) B hPN
    rw [rk_sub_comm] at hη
    have h3 : (N + 1) * ((N + 1) * (N * rk (T - (A - B ^ D)))) ≤ (N + 1) ^ 3 * η := by
      calc (N + 1) * ((N + 1) * (N * rk (T - (A - B ^ D)))) ≤
          (N + 1) * ((N + 1) * ((N + 1) * η)) := by gcongr; omega
        _ = (N + 1) ^ 3 * η := by ring
    omega
  set R := g.natDegree * e * (P.natDegree * 2)
  set F := finAlgBound (g.natDegree * e) (P.natDegree * 2) 2
  have hbound : R ^ 2 * (F * rk (comm Av B) + rk (ev2 (Av - B ^ D) B P ^ 2)) +
      R * (kA + η + kB) ≤ R ^ 2 * (F * (ρ + 2 * η) + (r + (N + 1) ^ 3 * η)) +
        R * (kA + η + kB) := by
    gcongr
  have hv : ApproxR α β Av B (R ^ 2 * (F * (ρ + 2 * η) + (r + (N + 1) ^ 3 * η)) +
      R * (kA + η + kB) : ℕ) :=
    approxR_of_nat ⟨A', B', c, uA, uB, hA.trans hbound, hB.trans hbound⟩
  have h := hv.perturb (A₀ := A) (B₀ := B) (x := η) (by rw [hdiff]; exact_mod_cast hη)
    (by rw [sub_self, rk_zero]; exact_mod_cast Nat.zero_le η)
  refine h.mono (le_of_eq ?_)
  push_cast
  ring

end

end B0145.Modulus
