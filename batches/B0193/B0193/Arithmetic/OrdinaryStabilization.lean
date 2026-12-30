module

public import B0193.Arithmetic.OrdinaryNormRecurrence
public import B0193.Arithmetic.ProcyclicAction
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

open scoped MvPowerSeries.WithPiTopology

namespace B0193

theorem ordinary_stabilization : Statements.OrdinaryStabilization := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ G hw hI Y L A E
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  have hH : IsClosed (π.ker : Set G) := (isClosed_singleton (x := (1 : C))).preimage cπ
  obtain ⟨h₁, h₂, h₃, _⟩ := unramified_module p K Ω π.ker hH
  let : CompactSpace Y := h₁
  let : T2Space Y := h₂
  let : TotallyDisconnectedSpace Y := h₃
  obtain ⟨μ, hμ, c, _, ⟨g, hg, act⟩, J, hJ⟩ :=
    ordinary_norm_recurrence p K Ω π cπ sπ hw hI
  let : Module (PadicInt p) Y := μ
  let : ContinuousSMul (PadicInt p) Y := hμ
  obtain ⟨ν, hν, gen⟩ := procyclic_action π cπ sπ g hg
  let : Module (Series p 1) Y := ν
  let : ContinuousSMul (Series p 1) Y := hν
  let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
  have sj : Function.Surjective j := by
    intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.toMul
    exact ⟨x, congrArg Additive.ofMul hx⟩
  have hc (z : Y) : c z = (1 + MvPowerSeries.X 0 : Series p 1) • z := by
    obtain ⟨x, rfl⟩ := sj z
    exact (act x).trans (gen x).symm
  let V := fun n : ℕ => J (p ^ n)
  choose h f _ sf hf kf using fun n : ℕ => (hJ (p ^ n) (pow_pos hp.out.pos n)).1
  have eqv (n : ℕ) : Nonempty ((Y ⧸ V n) ≃ A n) := by
    have e := (QuotientAddGroup.quotientKerEquivOfSurjective (f n) (sf n)).toEquiv
    rw [kf] at e
    exact ⟨e⟩
  have card (n : ℕ) : Nat.card (Y ⧸ V n) = Nat.card (A n) :=
    Nat.card_congr (eqv n).some
  have mem (n : ℕ) (x : π.ker) :
      j x ∈ V n ↔ Subgroup.inclusion (h n) x ∈ unramifiedKernel K Ω p (L n) := by
    change j x ∈ (J (p ^ n)).toAddSubgroup ↔ _
    rw [← kf, AddMonoidHom.mem_ker, hf]
    exact QuotientGroup.eq_one_iff _
  have step (n : ℕ) : V (n + 1) ≤ V n := by
    have hl : L (n + 1) ≤ L n := by
      rintro x ⟨a, ha⟩
      exact ⟨p * a, by rw [ha, pow_succ, Nat.cast_mul, mul_assoc]⟩
    have hi : Continuous (Subgroup.inclusion hl) := continuous_subtype_val.subtype_mk _
    have hk := (abelian_pro_p_map p (L (n + 1)) (L n)
      ((L (n + 1)).subtype ⁻¹' ordinaryRelations K Ω) ((L n).subtype ⁻¹' ordinaryRelations K Ω)
      (Subgroup.inclusion hl) hi (fun _ hx => hx)).1
    intro z hz
    obtain ⟨x, rfl⟩ := sj z
    exact (mem n x).mpr (hk ((mem (n + 1) x).mp hz))
  have stable (n : ℕ) (hn : E n) : V n = ⊥ := by
    have : Finite (A (n + 1)) := hn.2.1
    have : Finite (Y ⧸ V (n + 1)) := Finite.of_equiv _ (eqv (n + 1)).some.symm
    have he := eq_of_index_eq (step n) (by rw [card, card, hn.2.2])
    apply norm_divisibility c hc n
    have hr := (hJ (p ^ n) (pow_pos hp.out.pos n)).2 p hp.out.pos
    rw [← pow_succ] at hr
    exact he.ge.trans hr.le
  have iso (n : ℕ) (hn : E n) (m : ℕ) (hm : n ≤ m) : Function.Bijective (f m) := by
    have hz : V m = ⊥ := eq_bot_iff.mpr
      ((antitone_nat_of_succ_le step hm).trans (stable n hn).le)
    refine ⟨?_, sf m⟩
    intro a b hab
    have hd : a - b ∈ (f m).ker := by rw [AddMonoidHom.mem_ker, map_sub, hab, sub_self]
    rw [kf] at hd
    exact sub_eq_zero.mp (hz.le hd)
  refine ⟨⟨?_, ?_⟩, fun n hn m hm => ⟨h m, AddEquiv.ofBijective (f m) (iso n hn m hm), hf m⟩⟩
  · intro hy
    have fin (n : ℕ) : Finite (A n) := Finite.of_surjective _ (sf n)
    by_contra hn
    have lower (n : ℕ) : n ≤ Nat.card (A n) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have : Finite (Y ⧸ V (n + 1)) :=
          Finite.of_surjective _ (V (n + 1)).mkQ_surjective
        have le := index_le_of_le (step n)
        rw [card, card] at le
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (lt_of_le_of_ne le fun he =>
          hn ⟨n, fin n, fin (n + 1), he⟩))
    let k := Nat.card Y
    exact Nat.not_succ_le_self k ((lower (k + 1)).trans
      (Nat.card_le_card_of_surjective _ (sf (k + 1))))
  · rintro ⟨n, hn⟩
    have : Finite (A n) := hn.1
    exact Finite.of_injective _ (iso n hn n le_rfl).1

end B0193
