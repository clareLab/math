module

public import B0198.Cohomology.FiniteSplitting
import Mathlib.GroupTheory.Sylow

public section

namespace B0198.Cohomology

theorem quadraticStep {Q : Type} [Group Q] [Finite Q] (P : Subgroup Q → Prop)
    (h : P ⊥) {n : ℕ} (H : Subgroup Q) (hc : Nat.card H = 2 ^ n) (hn : ¬ P H) :
    ∃ J H : Subgroup Q, J ≤ H ∧ J.relIndex H = 2 ∧ P J ∧ ¬ P H := by
  induction n generalizing H with
  | zero =>
    rw [pow_zero] at hc
    exact (hn ((H.eq_bot_of_card_eq hc).symm ▸ h)).elim
  | succ n ih =>
    rw [pow_succ] at hc
    obtain ⟨J, hj, hjh⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two H
      (show 2 ^ n ∣ Nat.card H from ⟨2, hc⟩)
    by_cases hp : P J
    · refine ⟨J, H, hjh, ?_, hp, hn⟩
      have e := J.relIndex_mul_card H
      rw [inf_eq_left.mpr hjh, hj, hc, mul_comm (2 ^ n)] at e
      exact Nat.eq_of_mul_eq_mul_right (by positivity) e
    · exact ih J hj hp

theorem sylowDescent : Statements.SylowDescent := by
  intro K L M _ _ _ _ _ _ c hc n hn hb
  obtain ⟨Q, hQ, hfin, π, hs, ho, hp⟩ := finiteSplitting hc
  let S : Sylow 2 Q := Classical.arbitrary _
  let P (H : Subgroup Q) := SplitsOver (H.comap π) c
  have op (H : Subgroup Q) : IsOpen (H.comap π : Set Gal(L/K)) :=
    Subgroup.isOpen_mono (show π.ker ≤ H.comap π from fun _ hx =>
      Subgroup.mem_comap.mpr ((MonoidHom.mem_ker.mp hx).symm ▸ H.one_mem)) ho
  have h : P ⊥ := by simpa [P, MonoidHom.comap_bot] using hp
  have he := S.toSubgroup.index_comap_of_surjective hs
  have : (S.toSubgroup.comap π).FiniteIndex := ⟨he.symm ▸ Subgroup.index_ne_zero⟩
  have hS : ¬ P S.toSubgroup := by
    intro ht
    apply hb
    apply coprimeDescent _ _ _ (op _) c hc ht (2 ^ n) _ hn
    rw [he]
    exact Nat.prime_two.coprime_pow_of_not_dvd S.not_dvd_index
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp S.isPGroup
  obtain ⟨J, H, hjh, hi, hj, hh⟩ := quadraticStep P h S.toSubgroup hm hS
  refine ⟨J.comap π, H.comap π, op J, op H, Subgroup.comap_mono hjh, ?_, hj, hh⟩
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hs, hi]

end B0198.Cohomology
