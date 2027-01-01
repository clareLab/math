module

public import B0205.Permutation.Statements
public import B0194.Rank.AbelianWindow
public import Mathlib.Data.Nat.Find

@[expose] public noncomputable section

namespace B0205

open B0194 Filter
open scoped Classical

universe u

section Equivariant

variable {H Y B : Type*} [Group H] [MulAction H Y] [Group B]

theorem exists_equivariant (p : H →* B) (Y₀ : Finset Y) (hY : ∀ h : H, ∀ y ∈ Y₀, h • y ∈ Y₀)
    (hs : ∀ y ∈ Y₀, ∀ h : H, h • y = y → p h = 1) :
    ∃ θ : Y → B, ∀ h : H, ∀ y ∈ Y₀, θ (h • y) = p h * θ y := by
  let o : Y → Y := fun y => (Quotient.mk (MulAction.orbitRel H Y) y).out
  have hr (y : Y) : ∃ h : H, h • o y = y := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel H Y) y))))
    exact ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩
  choose r hr using hr
  refine ⟨fun y => p (r y), fun h y hy => ?_⟩
  have ho : o (h • y) = o y := congrArg Quotient.out
    (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit y h)))
  have hz0 : o y ∈ Y₀ := by
    have he : o y = (r y)⁻¹ • y := eq_inv_smul_iff.mpr (hr y)
    rw [he]
    exact hY _ _ hy
  have hrh : r (h • y) • o y = h • y := by
    rw [← ho]
    exact hr (h • y)
  have hz : ((h * r y)⁻¹ * r (h • y)) • o y = o y :=
    calc ((h * r y)⁻¹ * r (h • y)) • o y = (h * r y)⁻¹ • (h • y) := by rw [mul_smul, hrh]
      _ = (h * r y)⁻¹ • ((h * r y) • o y) := by rw [mul_smul h (r y), hr y]
      _ = o y := inv_smul_smul _ _
  have h1 := hs _ hz0 _ hz
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  change p (r (h • y)) = p h * p (r y)
  rw [← h1, map_mul]

end Equivariant

theorem StabilizerGrowth.mono {G I : Type*} [Group G] {X : I → Type*} [∀ i, MulAction G (X i)]
    [∀ i, Fintype (X i)] {l l' : Filter I} (h : StabilizerGrowth G X l) (hl : l' ≤ l) :
    StabilizerGrowth G X l' :=
  fun H hn hg a => (h H hn hg a).filter_mono hl

theorem exists_selection {G I : Type*} [Group G] {X : I → Type*} [∀ i, MulAction G (X i)]
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter I} (hX : StabilizerGrowth G X l)
    {H : Subgroup G} (hn : H ≠ ⊥) (hg : H.FG) :
    ∃ (K : I → Subgroup H) (Y : ∀ i, Finset (X i)),
      (∀ i, commutator H ≤ K i) ∧ (∀ i, (K i).index ≠ 0) ∧
      (∀ i, ∀ h : H, ∀ y ∈ Y i, (h : G) • y ∈ Y i) ∧
      (∀ i, ∀ y ∈ Y i, ∀ h : H, (h : G) • y = y → h ∈ K i) ∧
      ∀ a : ℕ, ∀ᶠ i in l,
        a ≤ (K i).index ∧ a * (Fintype.card (X i) - (Y i).card) ≤ Fintype.card (X i) := by
  let P : ∀ i, ℕ → Prop := fun i a => ∃ (K : Subgroup H) (Y : Finset (X i)),
    commutator H ≤ K ∧ a ≤ K.index ∧ (∀ h : H, ∀ y ∈ Y, (h : G) • y ∈ Y) ∧
      (∀ y ∈ Y, ∀ h : H, (h : G) • y = y → h ∈ K) ∧
      a * (Fintype.card (X i) - Y.card) ≤ Fintype.card (X i)
  have h0 (i : I) : P i 0 := ⟨⊤, ∅, le_top, Nat.zero_le _, by simp, by simp, by simp⟩
  have hb (i : I) (a : ℕ) (h : P i a) : a ≤ Fintype.card (X i) := by
    obtain ⟨K, Y, -, ha, -, hs, hc⟩ := h
    by_contra hlt
    push Not at hlt
    have hd : Fintype.card (X i) - Y.card = 0 := by
      by_contra h0'
      have : a ≤ a * (Fintype.card (X i) - Y.card) :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0')
      omega
    have hY : Y = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := Finset.card_le_univ Y
      omega
    obtain ⟨y⟩ : Nonempty (X i) := inferInstance
    have hst : MulAction.stabilizer H y ≤ K := fun h hh =>
      hs y (hY ▸ Finset.mem_univ y) h (MulAction.mem_stabilizer_iff.mp hh)
    have hdv := Subgroup.index_dvd_of_le hst
    have hi : (MulAction.stabilizer H y).index ≤ Fintype.card (X i) := by
      rw [MulAction.index_stabilizer, ← Nat.card_eq_fintype_card]
      exact Set.ncard_le_card _
    have hpos : 0 < (MulAction.stabilizer H y).index := by
      rw [MulAction.index_stabilizer]
      exact (Set.ncard_pos (Set.toFinite _)).mpr (MulAction.nonempty_orbit y)
    have := Nat.le_of_dvd hpos hdv
    omega
  have hA (i : I) : ∃ (K : Subgroup H) (Y : Finset (X i)),
      commutator H ≤ K ∧ Nat.findGreatest (P i) (Fintype.card (X i)) ≤ K.index ∧
      (∀ h : H, ∀ y ∈ Y, (h : G) • y ∈ Y) ∧ (∀ y ∈ Y, ∀ h : H, (h : G) • y = y → h ∈ K) ∧
      Nat.findGreatest (P i) (Fintype.card (X i)) * (Fintype.card (X i) - Y.card) ≤
        Fintype.card (X i) :=
    Nat.findGreatest_spec (Nat.zero_le _) (h0 i)
  choose K' Y' hK' using hA
  let A : I → ℕ := fun i => Nat.findGreatest (P i) (Fintype.card (X i))
  refine ⟨fun i => if A i = 0 then ⊤ else K' i, fun i => if A i = 0 then ∅ else Y' i,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs
    · exact le_top
    · exact (hK' i).1
  · dsimp only
    split_ifs with h
    · simp
    · have := (hK' i).2.1
      change A i ≤ _ at this
      omega
  · intro h y hy
    dsimp only at hy ⊢
    split_ifs at hy ⊢ with hA0
    · simp at hy
    · exact (hK' i).2.2.1 h y hy
  · intro y hy h hh
    dsimp only at hy ⊢
    split_ifs at hy ⊢ with hA0
    · simp at hy
    · exact (hK' i).2.2.2.1 y hy h hh
  · filter_upwards [hX H hn hg a] with i hi
    have ha : a ≤ A i := Nat.le_findGreatest (hb i a hi) hi
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simp
    · have hA0 : A i ≠ 0 := by omega
      simp only [hA0, ite_false]
      obtain ⟨-, h1, -, -, h2⟩ := hK' i
      exact ⟨ha.trans h1, (Nat.mul_le_mul_right _ ha).trans h2⟩

section Quotient

variable {H : Type u} [Group H]

abbrev abelianQuotient (K : Subgroup H) : Type u :=
  Group.Abelianization H ⧸ K.map Group.Abelianization.of

def abelianProjection (K : Subgroup H) : H →* abelianQuotient K :=
  (QuotientGroup.mk' _).comp Group.Abelianization.of

theorem abelianProjection_surjective (K : Subgroup H) :
    Function.Surjective (abelianProjection K) :=
  (QuotientGroup.mk'_surjective _).comp (Group.Abelianization.surjective_of H)

theorem abelianProjection_eq_one_iff {K : Subgroup H} (hK : commutator H ≤ K) (h : H) :
    abelianProjection K h = 1 ↔ h ∈ K := by
  have he : (K.map Group.Abelianization.of).comap Group.Abelianization.of = K :=
    Subgroup.comap_map_eq_self (by rw [Group.Abelianization.ker_of]; exact hK)
  change ((Group.Abelianization.of h : Group.Abelianization H) : abelianQuotient K) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, ← Subgroup.mem_comap, he]

theorem card_abelianQuotient {K : Subgroup H} (hK : commutator H ≤ K) :
    Nat.card (abelianQuotient K) = K.index :=
  K.index_map_eq (Group.Abelianization.surjective_of H)
    (by rw [Group.Abelianization.ker_of]; exact hK)

end Quotient

theorem exists_local_data {G I : Type u} [Group G] {X : I → Type u} [∀ i, MulAction G (X i)]
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (ω : Ultrafilter I)
    (hX : StabilizerGrowth G X ω) {H : Subgroup G} (hn : H ≠ ⊥) (hg : H.FG) :
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
      ∀ (F : Finset H) (δ ε : ℝ), 0 < δ → 0 < ε → ∀ᶠ i in (ω : Filter I),
        ∃ (B : Type u) (_ : Group B) (_ : Fintype B) (p : H →* B) (Y₀ : Finset (X i))
          (θ : X i → B), HasLocalHeight p χ F δ ∧ (∀ h : H, ∀ y ∈ Y₀, h • y ∈ Y₀) ∧
          (∀ h : H, ∀ y ∈ Y₀, θ (h • y) = p h * θ y) ∧
          ((Fintype.card (X i) - Y₀.card : ℕ) : ℝ) / Fintype.card (X i) ≤ ε := by
  obtain ⟨K, Y, hc, hi, hY, hs, he⟩ := exists_selection hX hn hg
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hg
  have (i : I) : Finite (abelianQuotient (K i)) :=
    Nat.finite_of_card_ne_zero (by rw [card_abelianQuotient (hc i)]; exact hi i)
  have ht : Tendsto (fun i => Nat.card (abelianQuotient (K i))) ω atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [he a] with i hi'
    rw [card_abelianQuotient (hc i)]
    exact hi'.1
  obtain ⟨χ, hχ, hh⟩ := exists_local_height (fun i => abelianProjection (K i))
    (fun i => abelianProjection_surjective _) ω ht
  refine ⟨χ, hχ, fun F δ ε hδ hε => ?_⟩
  obtain ⟨a, ha⟩ := exists_nat_gt (1 / ε)
  filter_upwards [hh F δ hδ, he a] with i h1 h2
  obtain ⟨θ, hθ⟩ := exists_equivariant (abelianProjection (K i)) (Y i) (hY i)
    fun y hy h hh' => (abelianProjection_eq_one_iff (hc i) h).mpr (hs i y hy h hh')
  have := Fintype.ofFinite (abelianQuotient (K i))
  refine ⟨abelianQuotient (K i), inferInstance, inferInstance, abelianProjection (K i), Y i, θ,
    h1, hY i, hθ, ?_⟩
  have hc' : (0 : ℝ) < Fintype.card (X i) := by exact_mod_cast Fintype.card_pos
  have hae : 1 ≤ (a : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at ha
    linarith
  have h2' : (a : ℝ) * ((Fintype.card (X i) - (Y i).card : ℕ) : ℝ) ≤ Fintype.card (X i) := by
    exact_mod_cast h2.2
  rw [div_le_iff₀ hc']
  have hd : (0 : ℝ) ≤ ((Fintype.card (X i) - (Y i).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_right hae hd
  have e2 := mul_le_mul_of_nonneg_left h2' hε.le
  nlinarith

theorem locallyIndicable_of_growth {G I : Type u} [Group G] {X : I → Type u}
    [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {l : Filter I}
    [l.NeBot] (hX : StabilizerGrowth G X l) : LocallyIndicable G := fun _H hn hg =>
  (exists_local_data (Ultrafilter.of l) (hX.mono (Ultrafilter.of_le l)) hn hg).imp
    fun _ h => h.1

end B0205
