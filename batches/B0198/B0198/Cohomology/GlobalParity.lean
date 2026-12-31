module

public import B0198.Cohomology.Localization
public import B0198.Cohomology.HalfCount
public import B0198.Cohomology.FiniteSplitting
import Mathlib.Data.Nat.Factorization.Basic

public section

namespace B0198.Cohomology

section

variable {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A] [DistribMulAction G A]
  {c : G → G → A}

theorem IsTwoCocycle.nsmul (hc : IsTwoCocycle c) (m : ℕ) : IsTwoCocycle (m • c) := by
  refine ⟨hc.1.comp (fun x => m • x), fun g h k => ?_⟩
  simp only [Pi.smul_apply, smul_comm g m, ← smul_add, hc.2]

theorem IsBoundary.nsmul (hc : IsBoundary c) (m : ℕ) : IsBoundary (m • c) := by
  induction m with
  | zero => rw [zero_smul]; exact boundary_zero
  | succ m ih => rw [succ_nsmul]; exact ih.add hc

theorem odd_multiple {m : ℕ} (hm : Odd m) (hc : IsBoundary (c + c)) :
    IsBoundary (m • c) ↔ IsBoundary c := by
  obtain ⟨k, rfl⟩ := hm
  rw [add_smul, one_smul, mul_comm, mul_smul, two_smul]
  exact (hc.nsmul k).add_iff

end

theorem globalParity : Statements.GlobalParity := by
  intro K L _ _ _ _ X V Z r S hu
  rw [halfCountExtension V X Z r S hu]
  constructor
  · intro h c hc _ _ hf hs ht
    obtain ⟨z, hz, ez, hb⟩ := global_boundary r hc
    have e : localSupport z = ramificationSet r c := by
      ext v
      change ¬ IsBoundary (z.val.2 v) ↔ ¬ IsBoundary ((r v).pull c)
      rw [ez]
    rw [← e] at hf hs ⊢
    exact h z ⟨hz, hf, hs, fun v => by rw [ez]; exact ht v⟩ hb
  · intro h z hz hb
    obtain ⟨c, hc, e, ht⟩ := supported_boundary hz hb
    let _ : DistribMulAction Gal(L/K) X.A := X.act
    obtain ⟨t, hpos, ha⟩ := finiteAnnihilator K L X.A c hc
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
    change IsBoundary ((2 ^ k * m : ℕ) • c) at ha
    rw [mul_smul] at ha
    have em : localSupport z = ramificationSet r (m • c) := by
      rw [e]
      ext v
      apply not_congr
      rw [map_nsmul]
      exact (odd_multiple hm (ht v)).symm
    rw [em]
    apply h (m • c) (hc.nsmul m) k ha
    · rw [← em]
      exact hz.2.1
    · rw [← em]
      exact hz.2.2.1
    · intro v
      rw [map_nsmul, ← smul_add]
      exact (ht v).nsmul m

end B0198.Cohomology
