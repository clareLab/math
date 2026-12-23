module

public import B0062.Tiling.Extension
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0062

open Multiplicative

noncomputable section

private theorem mem_interval {L : ℕ} {x : Multiplicative ℤ} :
    x ∈ (Finset.range L).image (fun n : ℕ => ofAdd (n : ℤ)) ↔ 0 ≤ toAdd x ∧ toAdd x < L := by
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hn
    simp only [toAdd_ofAdd]
    omega
  · rintro ⟨h0, h1⟩
    refine Finset.mem_image.mpr ⟨(toAdd x).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    apply toAdd.injective
    simp only [toAdd_ofAdd]
    omega

theorem hasFolnerTilings_int : HasFolnerTilings (Multiplicative ℤ) := by
  intro E δ hδ
  obtain ⟨L, hL⟩ := exists_nat_gt ((∑ e ∈ E, ((toAdd e).natAbs : ℝ)) / δ)
  have hR : (∑ e ∈ E, ((toAdd e).natAbs : ℝ)) < δ * L := by
    rwa [div_lt_iff₀ hδ, mul_comm] at hL
  have hsum : (0 : ℝ) ≤ ∑ e ∈ E, ((toAdd e).natAbs : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hLpos : (0 : ℝ) < L := lt_of_le_of_lt (div_nonneg hsum hδ.le) hL
  have hL0 : 0 < L := by exact_mod_cast hLpos
  have hLz : (0 : ℤ) < L := by exact_mod_cast hL0
  set T : Finset (Multiplicative ℤ) := (Finset.range L).image fun n : ℕ => ofAdd (n : ℤ) with hT
  refine ⟨T, Set.range fun k : ℤ => ofAdd ((L : ℤ) * k), ?_, ⟨ofAdd 0, ?_⟩, ?_⟩
  · intro g
    refine ⟨(ofAdd (toAdd g % L), ofAdd ((L : ℤ) * (toAdd g / L))), ⟨?_, ⟨_, rfl⟩, ?_⟩, ?_⟩
    · show ofAdd (toAdd g % L) ∈ T
      rw [hT, mem_interval, toAdd_ofAdd]
      exact ⟨Int.emod_nonneg _ hLz.ne', Int.emod_lt_of_pos _ hLz⟩
    · show ofAdd (toAdd g % L) * ofAdd ((L : ℤ) * (toAdd g / L)) = g
      rw [← ofAdd_add, Int.emod_add_mul_ediv, ofAdd_toAdd]
    · rintro ⟨t, c⟩ ⟨ht, ⟨k, hk⟩, htc⟩
      change t ∈ T at ht
      change ofAdd ((L : ℤ) * k) = c at hk
      change t * c = g at htc
      rw [hT, mem_interval] at ht
      have htc' : toAdd t + (L : ℤ) * k = toAdd g := by
        rw [← htc, ← hk, toAdd_mul, toAdd_ofAdd]
      have hq := (Int.ediv_emod_unique hLz).mpr ⟨htc', ht.1, ht.2⟩
      rw [Prod.mk.injEq]
      constructor
      · apply toAdd.injective
        rw [toAdd_ofAdd, hq.2]
      · rw [← hk, hq.1]
  · rw [hT, mem_interval, toAdd_ofAdd]
    exact ⟨le_refl _, hLz⟩
  · have hsub : bdry E T ⊆ E.biUnion fun e =>
        (Finset.range (toAdd e).natAbs).image fun j : ℕ =>
          if 0 ≤ toAdd e then ofAdd ((L : ℤ) - 1 - j) else ofAdd (j : ℤ) := by
      intro x hx
      rw [mem_bdry] at hx
      obtain ⟨hxT, e, he, hex⟩ := hx
      rw [hT, mem_interval] at hxT
      rw [hT, mem_interval, toAdd_mul] at hex
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr ?_⟩
      by_cases h0 : 0 ≤ toAdd e
      · refine ⟨((L : ℤ) - 1 - toAdd x).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        rw [ite_eq_left h0]
        apply toAdd.injective
        rw [toAdd_ofAdd]
        omega
      · refine ⟨(toAdd x).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        rw [ite_eq_right h0]
        apply toAdd.injective
        rw [toAdd_ofAdd]
        omega
    have hcard : (bdry E T).card ≤ ∑ e ∈ E, (toAdd e).natAbs := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      exact Finset.sum_le_sum fun e _ => Finset.card_image_le.trans (Finset.card_range _).le
    have hTcard : T.card = L := by
      rw [hT, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
    rw [hTcard]
    have h1 : ((bdry E T).card : ℝ) ≤ ∑ e ∈ E, ((toAdd e).natAbs : ℝ) := by
      exact_mod_cast hcard
    linarith

theorem hasFolnerTilings_of_locallyFinite {G : Type*} [Group G] [DecidableEq G]
    (h : ∀ E : Finset G, ∃ H : Subgroup G, (E : Set G) ⊆ (H : Set G) ∧ Finite H) :
    HasFolnerTilings G := by
  intro E δ hδ
  obtain ⟨H, hEH, hH⟩ := h E
  have hfin : (H : Set G).Finite := Set.finite_coe_iff.mp hH
  obtain ⟨C, hC, -⟩ := Subgroup.exists_isComplement_right H 1
  refine ⟨hfin.toFinset, C, isTiling_of_isComplement ?_, ⟨1, ?_⟩, ?_⟩
  · rwa [Set.Finite.coe_toFinset]
  · rw [Set.Finite.mem_toFinset]
    exact H.one_mem
  · have h0 : bdry E hfin.toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_bdry] at hx
      obtain ⟨hxT, e, he, hex⟩ := hx
      apply hex
      rw [Set.Finite.mem_toFinset] at hxT ⊢
      exact H.mul_mem (hEH he) hxT
    rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity

theorem hasFolnerTilings_prod {A B : Type*} [Group A] [Group B] [DecidableEq A] [DecidableEq B]
    (hA : HasFolnerTilings A) (hB : HasFolnerTilings B) : HasFolnerTilings (A × B) := by
  refine hasFolnerTilings_of_extension (MonoidHom.inl A B) (MonoidHom.snd A B)
    (fun _ _ h => congrArg Prod.fst h) (fun b => ⟨(1, b), rfl⟩) (fun g => ?_) hA hB
  constructor
  · intro h
    exact ⟨g.1, Prod.ext rfl h.symm⟩
  · rintro ⟨a, rfl⟩
    rfl

end

end B0062
