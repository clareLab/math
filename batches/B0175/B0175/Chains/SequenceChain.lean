module

public import B0175.Chains.Twist

@[expose] public section

namespace B0175

open B0080

open Filter Lueck

variable (S : Lueck.Setting)

noncomputable def phaseResidueHom (j : ℕ) :
    ExtendedGroup S →* Multiplicative (ZMod (S.p ^ (2 * j))) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (S.p ^ (2 * j))))).comp (phaseHom S)

noncomputable def phaseKernel (j : ℕ) : Subgroup (ExtendedGroup S) :=
  (phaseResidueHom S j).ker

theorem mem_phaseKernel {j : ℕ} {d : ExtendedGroup S} :
    d ∈ phaseKernel S j ↔
      ((Multiplicative.toAdd (phaseHom S d) : ℤ) : ZMod (S.p ^ (2 * j))) = 0 := by
  rw [phaseKernel, MonoidHom.mem_ker]
  rfl

theorem phaseKernel_antitone : Antitone (phaseKernel S) := by
  intro j j' h d hd
  rw [mem_phaseKernel, ZMod.intCast_zmod_eq_zero_iff_dvd] at hd ⊢
  exact dvd_trans (by exact_mod_cast pow_dvd_pow S.p (by omega : 2 * j ≤ 2 * j')) hd

theorem hasPowerIndex_phaseKernel (j : ℕ) : HasPowerIndex S.p (phaseKernel S j) := by
  have h1 : (phaseKernel S j).index = Nat.card (phaseResidueHom S j).range :=
    Subgroup.index_ker _
  have h2 : Nat.card (phaseResidueHom S j).range ∣ S.p ^ (2 * j) := by
    have := Subgroup.card_subgroup_dvd_card (phaseResidueHom S j).range
    rwa [Nat.card_eq_fintype_card (α := Multiplicative (ZMod (S.p ^ (2 * j)))),
      Fintype.card_multiplicative, ZMod.card] at this
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow (Fact.out : S.p.Prime)).mp h2
  exact ⟨e, h1.trans he⟩

theorem twist_pow_mem_phaseKernel_iff (m : ℕ) (j : ℕ) (d : ExtendedGroup S) :
    (twist S ^ m) d ∈ phaseKernel S j ↔ d ∈ phaseKernel S j := by
  rw [mem_phaseKernel, mem_phaseKernel, phaseHom_twist_pow]

noncomputable def sequenceChain (R : ℕ → Subgroup (ExtendedGroup S)) (j : ℕ) :
    Subgroup (ExtendedGroup S) :=
  R j ⊓ phaseKernel S j

theorem isResidualChain_sequenceChain {R : ℕ → Subgroup (ExtendedGroup S)}
    (hR : IsResidualChain R) : IsResidualChain (sequenceChain S R) := by
  obtain ⟨hn, hf, ha, hb⟩ := hR
  have hpk : ∀ j, (phaseKernel S j).Normal := fun j => MonoidHom.normal_ker _
  have hpkf : ∀ j, (phaseKernel S j).FiniteIndex := fun j => by
    obtain ⟨e, he⟩ := hasPowerIndex_phaseKernel S j
    exact ⟨by rw [he]; exact pow_ne_zero _ (Fact.out : S.p.Prime).ne_zero⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j j' h => inf_le_inf (ha h) (phaseKernel_antitone S h),
    eq_bot_iff.mpr ?_⟩
  · have := hn j
    have := hpk j
    exact Subgroup.normal_inf_normal _ _
  · have := hf j
    have := hpkf j
    show (R j ⊓ phaseKernel S j).FiniteIndex
    infer_instance
  · rw [← hb]
    exact iInf_mono fun j => inf_le_left

theorem hasPowerIndex_sequenceChain {R : ℕ → Subgroup (ExtendedGroup S)}
    (hRn : ∀ j, (R j).Normal) (hR : ∀ j, HasPowerIndex S.p (R j)) (j : ℕ) :
    HasPowerIndex S.p (sequenceChain S R j) := by
  have hN : ∀ b : Bool, (cond b (R j) (phaseKernel S j)).Normal := by
    intro b
    cases b
    · exact MonoidHom.normal_ker _
    · exact hRn j
  have h := hasPowerIndex_iInf (p := S.p) (fun b : Bool => cond b (R j) (phaseKernel S j))
    fun b => by
      cases b
      · exact hasPowerIndex_phaseKernel S j
      · exact hR j
  have e : (⨅ b : Bool, cond b (R j) (phaseKernel S j)) = sequenceChain S R j := by
    rw [iInf_bool_eq]
    rfl
  rwa [e] at h

end B0175
