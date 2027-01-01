module

public import B0199.Statements.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem ncard_filter_add {α : Type} {s : Set α} (hs : s.Finite) (P : α → Prop) :
    ({x | x ∈ s ∧ P x}.ncard : ℝ) + ({x | x ∈ s ∧ ¬ P x}.ncard : ℝ) = (s.ncard : ℝ) := by
  have h := Set.ncard_union_eq (s := {x | x ∈ s ∧ P x}) (t := {x | x ∈ s ∧ ¬ P x})
    (Set.disjoint_left.mpr fun x h1 h2 => h2.2 h1.2) (hs.subset fun x h => h.1)
    (hs.subset fun x h => h.1)
  have he : {x | x ∈ s ∧ P x} ∪ {x | x ∈ s ∧ ¬ P x} = s := by
    ext x
    by_cases hx : P x <;> simp [hx]
  rw [he] at h
  exact_mod_cast h.symm

theorem tendsto_ratio_one {f g : ℝ → ℝ} (hg : ∀ᶠ X in atTop, 0 < g X)
    (h : Tendsto (fun X => (g X - f X) / g X) atTop (𝓝 0)) :
    Tendsto (fun X => f X / g X) atTop (𝓝 1) := by
  have h1 : Tendsto (fun X => 1 - (g X - f X) / g X) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine h1.congr' ?_
  filter_upwards [hg] with X hX
  field_simp
  ring

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {L : Type} [Field L]
  [Algebra F L]

omit [NumberField F] in
theorem tendsto_massIn_one (s : ℝ → Set (PChar p F L)) (U : Set (PChar p F L))
    (P : PChar p F L → Prop) (hU : PositiveLowerDensityP p L s U)
    (hbad : Tendsto (fun X => ({χ | χ ∈ s X ∧ ¬ P χ}.ncard : ℝ) / ((s X).ncard : ℝ)) atTop
      (𝓝 0)) :
    Tendsto (massIn p L s U P) atTop (𝓝 1) := by
  obtain ⟨c, hc, hev⟩ := hU
  have hpos : ∀ᶠ X in atTop, (s X).Finite ∧ ({χ | χ ∈ s X ∧ χ ∈ U}).Finite ∧
      c * ((s X).ncard : ℝ) ≤ ({χ | χ ∈ s X ∧ χ ∈ U}.ncard : ℝ) ∧
      0 < ({χ | χ ∈ s X ∧ χ ∈ U}.ncard : ℝ) := by
    filter_upwards [hev] with X hX
    unfold massIn at hX
    have e1 : {χ | χ ∈ s X ∧ χ ∈ (Set.univ : Set (PChar p F L)) ∧ χ ∈ U} =
        {χ | χ ∈ s X ∧ χ ∈ U} := by ext; simp
    have e2 : {χ | χ ∈ s X ∧ χ ∈ (Set.univ : Set (PChar p F L))} = s X := by ext; simp
    rw [e1, e2] at hX
    have hN : 0 < ((s X).ncard : ℝ) := by
      by_contra h0
      have h0' : ((s X).ncard : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      rw [h0', div_zero] at hX
      linarith
    have hn : 0 < ({χ | χ ∈ s X ∧ χ ∈ U}.ncard : ℝ) := by
      by_contra h0
      have h0' : ({χ | χ ∈ s X ∧ χ ∈ U}.ncard : ℝ) = 0 :=
        le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      rw [h0', zero_div] at hX
      linarith
    refine ⟨Set.finite_of_ncard_pos (by exact_mod_cast hN),
      Set.finite_of_ncard_pos (by exact_mod_cast hn), ?_, hn⟩
    rwa [le_div_iff₀ hN] at hX
  refine tendsto_ratio_one (hpos.mono fun X h => h.2.2.2) ?_
  have hlim : Tendsto (fun X => c⁻¹ * (({χ | χ ∈ s X ∧ ¬ P χ}.ncard : ℝ) /
      ((s X).ncard : ℝ))) atTop (𝓝 0) := by
    simpa using hbad.const_mul c⁻¹
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hpos] with X h
    refine div_nonneg ?_ h.2.2.2.le
    have := ncard_filter_add h.2.1 P
    have e : {x | x ∈ {χ | χ ∈ s X ∧ χ ∈ U} ∧ P x} = {χ | χ ∈ s X ∧ χ ∈ U ∧ P χ} := by
      ext; simp [and_assoc]
    rw [e] at this
    linarith [Nat.cast_nonneg (α := ℝ) {x | x ∈ {χ | χ ∈ s X ∧ χ ∈ U} ∧ ¬ P x}.ncard]
  · filter_upwards [hpos] with X h
    obtain ⟨hfin, hfinU, hcN, hn⟩ := h
    have hsplit := ncard_filter_add hfinU P
    have e : {x | x ∈ {χ | χ ∈ s X ∧ χ ∈ U} ∧ P x} = {χ | χ ∈ s X ∧ χ ∈ U ∧ P χ} := by
      ext; simp [and_assoc]
    rw [e] at hsplit
    have hsub : ({x | x ∈ {χ | χ ∈ s X ∧ χ ∈ U} ∧ ¬ P x}.ncard : ℝ) ≤
        ({χ | χ ∈ s X ∧ ¬ P χ}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (s := {x | x ∈ {χ | χ ∈ s X ∧ χ ∈ U} ∧ ¬ P x})
        (t := {χ | χ ∈ s X ∧ ¬ P χ}) (fun χ hχ => ⟨hχ.1.1, hχ.2⟩)
        (hfin.subset fun χ hχ => hχ.1)
    have hN : 0 < ((s X).ncard : ℝ) := by
      by_contra h0
      have : ((s X).ncard : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      have hle : ({χ | χ ∈ s X ∧ χ ∈ U}.ncard : ℝ) ≤ ((s X).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard (s := {χ | χ ∈ s X ∧ χ ∈ U}) (t := s X)
          (fun χ hχ => hχ.1) hfin
      linarith
    rw [show (({χ | χ ∈ s X ∧ χ ∈ U}.ncard : ℝ) - ({χ | χ ∈ s X ∧ χ ∈ U ∧ P χ}.ncard : ℝ)) =
      ({x | x ∈ {χ | χ ∈ s X ∧ χ ∈ U} ∧ ¬ P x}.ncard : ℝ) by linarith]
    rw [div_le_iff₀ hn]
    calc ({x | x ∈ {χ | χ ∈ s X ∧ χ ∈ U} ∧ ¬ P x}.ncard : ℝ)
        ≤ ({χ | χ ∈ s X ∧ ¬ P χ}.ncard : ℝ) := hsub
      _ = c⁻¹ * (({χ | χ ∈ s X ∧ ¬ P χ}.ncard : ℝ) / ((s X).ncard : ℝ)) *
          (c * ((s X).ncard : ℝ)) := by field_simp
      _ ≤ c⁻¹ * (({χ | χ ∈ s X ∧ ¬ P χ}.ncard : ℝ) / ((s X).ncard : ℝ)) *
          ({χ | χ ∈ s X ∧ χ ∈ U}.ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hcN (by positivity)

omit [Fact p.Prime] in
theorem tendsto_fieldMass_one (P : IntermediateField F L → Prop)
    (hpos : ∀ᶠ X in atTop, 0 < ((cyclicFields p F L X).ncard : ℝ))
    (hbad : Tendsto (fun X => ({B | B ∈ cyclicFields p F L X ∧ ¬ P B}.ncard : ℝ) /
      ((cyclicFields p F L X).ncard : ℝ)) atTop (𝓝 0)) :
    Tendsto (fieldMass p F L P) atTop (𝓝 1) := by
  refine tendsto_ratio_one hpos (hbad.congr' ?_)
  filter_upwards [hpos] with X hX
  have hfin := Set.finite_of_ncard_pos (s := cyclicFields p F L X) (by exact_mod_cast hX)
  have := ncard_filter_add hfin P
  congr 1
  linarith

end B0199.Cyclic
