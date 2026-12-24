module

public import B0100.PermutationModule
public import B0100.Marks
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0100

variable {G S : Type} [Group G] [Group S]

section Integral

variable [Fintype G] [Fintype S] {ι : G →* S}

open Classical in
noncomputable def pushforward (ι : G →* S) (F : G → ℤ) (s : S) : ℤ :=
  ∑ g, if ι g = s then F g else 0

omit [Fintype S] in
theorem pushforward_apply (hι : Function.Injective ι) (F : G → ℤ) (g : G) :
    pushforward ι F (ι g) = F g := by
  rw [pushforward, Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    exact fun h => hb (hι h)
  · simp

omit [Fintype S] in
theorem pushforward_of_notMem (F : G → ℤ) (s : S) (hs : s ∉ Set.range ι) :
    pushforward ι F s = 0 := by
  rw [pushforward]
  apply Finset.sum_eq_zero
  intro g _
  rw [ite_eq_right]
  exact fun h => hs ⟨g, h⟩

omit [Fintype S] in
theorem BiInvariant.pushforward (hι : Function.Injective ι) {B A : Subgroup G} {F : G → ℤ}
    (hF : BiInvariant B A F) : BiInvariant (B.map ι) (A.map ι) (pushforward ι F) := by
  rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩ s
  by_cases hs : s ∈ Set.range ι
  · obtain ⟨g, rfl⟩ := hs
    rw [← map_mul, ← map_mul, pushforward_apply hι, pushforward_apply hι, hF b hb a ha]
  · rw [pushforward_of_notMem _ _ hs, pushforward_of_notMem]
    rintro ⟨g, hg⟩
    apply hs
    refine ⟨b⁻¹ * g * a⁻¹, ?_⟩
    rw [map_mul, map_mul, hg, map_inv, map_inv]
    group

theorem convolution_pushforward (hι : Function.Injective ι) (F₁ F₂ : G → ℤ) (s : S) :
    convolution (pushforward ι F₁) (pushforward ι F₂) s =
      pushforward ι (convolution F₁ F₂) s := by
  have h1 : convolution (pushforward ι F₁) (pushforward ι F₂) s =
      ∑ g, F₁ g * pushforward ι F₂ ((ι g)⁻¹ * s) := by
    simp only [convolution, pushforward, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single (ι g)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1]
  by_cases hs : s ∈ Set.range ι
  · obtain ⟨u, rfl⟩ := hs
    rw [pushforward_apply hι, convolution]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← map_inv, ← map_mul, pushforward_apply hι]
  · rw [pushforward_of_notMem _ _ hs]
    apply Finset.sum_eq_zero
    intro g _
    rw [pushforward_of_notMem, mul_zero]
    rintro ⟨g', hg'⟩
    exact hs ⟨g * g', by rw [map_mul, hg', mul_inv_cancel_left]⟩

omit [Fintype S] in
theorem pushforward_indicator (hι : Function.Injective ι) (H : Subgroup G) (c : ℤ) (s : S) :
    pushforward ι (fun g => c * indicator H g) s = c * indicator (H.map ι) s := by
  classical
  by_cases hs : s ∈ Set.range ι
  · obtain ⟨g, rfl⟩ := hs
    rw [pushforward_apply hι]
    simp only [indicator, Subgroup.mem_map_iff_mem hι]
  · rw [pushforward_of_notMem _ _ hs, indicator, ite_eq_right, mul_zero]
    rintro ⟨g, -, rfl⟩
    exact hs ⟨g, rfl⟩

theorem IntegrallyEquivalent.map (hι : Function.Injective ι) {H₁ H₂ : Subgroup G}
    (h : IntegrallyEquivalent H₁ H₂) : IntegrallyEquivalent (H₁.map ι) (H₂.map ι) := by
  rw [integrallyEquivalent_iff_convolution] at h ⊢
  obtain ⟨F, F', hF, hF', h1, h2⟩ := h
  refine ⟨pushforward ι F, pushforward ι F', hF.pushforward hι, hF'.pushforward hι,
    fun s => ?_, fun s => ?_⟩
  · rw [convolution_pushforward hι, Subgroup.card_map_of_injective hι,
      show convolution F' F = fun g => (Nat.card H₂ : ℤ) * indicator H₁ g from funext h1]
    exact pushforward_indicator hι H₁ _ s
  · rw [convolution_pushforward hι, Subgroup.card_map_of_injective hι,
      show convolution F F' = fun g => (Nat.card H₁ : ℤ) * indicator H₂ g from funext h2]
    exact pushforward_indicator hι H₂ _ s

end Integral

section Solvable

theorem card_eq_of_solvablyEquivalent [Finite G] {H₁ H₂ : Subgroup G}
    (h : SolvablyEquivalent H₁ H₂) : Nat.card H₁ = Nat.card H₂ := by
  have hbot : Group.IsSolvable (⊥ : Subgroup G) := Group.isSolvable_of_comm fun a b => by
    rw [Subsingleton.elim a 1, one_mul, mul_one]
  obtain ⟨e, -⟩ := h ⊥ hbot
  have hi : H₁.index = H₂.index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact Nat.card_congr e
  have e1 := H₁.card_mul_index
  have e2 := H₂.card_mul_index
  rw [hi, ← e2] at e1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)) e1

theorem conj_mul_eq (s l : S) (x : S) : (s * x)⁻¹ * l * (s * x) = x⁻¹ * (s⁻¹ * l * s) * x := by
  group

theorem SolvablyEquivalent.map [Finite G] [Finite S] {ι : G →* S} (hι : Function.Injective ι)
    {H₁ H₂ : Subgroup G} (h : SolvablyEquivalent H₁ H₂) :
    SolvablyEquivalent (H₁.map ι) (H₂.map ι) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite S
  have hc := card_eq_of_solvablyEquivalent h
  rw [solvablyEquivalent_iff_conjugatorCount hc] at h
  rw [solvablyEquivalent_iff_conjugatorCount (by
    rw [Subgroup.card_map_of_injective hι, Subgroup.card_map_of_injective hι, hc])]
  intro L hL
  let P : Subgroup G → S → Prop := fun H x => ∀ l ∈ L, x⁻¹ * l * x ∈ H.map ι
  have hsum : ∀ H : Subgroup G, ∑ s : S, (Finset.univ.filter fun g : G => P H (s * ι g)).card =
      Fintype.card G * conjugatorCount (H.map ι) L := by
    intro H
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ g : G, (∑ s : S, if P H (s * ι g) then 1 else 0) =
        ∑ s : S, if P H s then 1 else 0 := fun g =>
      Equiv.sum_comp (Equiv.mulRight (ι g)) fun s => if P H s then 1 else 0
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    rw [conjugatorCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have heq : ∀ s : S, (Finset.univ.filter fun g : G => P H₁ (s * ι g)).card =
      (Finset.univ.filter fun g : G => P H₂ (s * ι g)).card := by
    intro s
    by_cases hr : ∀ l ∈ L, s⁻¹ * l * s ∈ ι.range
    · let L' := L.map (MulAut.conj s⁻¹).toMonoidHom
      let M := L'.comap ι
      have hL' : Group.IsSolvable L' := Group.isSolvable_of_surjective
        ((MulAut.conj s⁻¹).toMonoidHom.subgroupMap_surjective L)
      have hM : Group.IsSolvable M := Group.isSolvable_of_isSolvable_injective
        (f := ι.subgroupComap L') (fun x y hxy => Subtype.ext (hι (congrArg Subtype.val hxy)))
      have key : ∀ (H : Subgroup G) (g : G), P H (s * ι g) ↔ ∀ m ∈ M, g⁻¹ * m * g ∈ H := by
        intro H g
        constructor
        · intro hP m hm
          obtain ⟨l, hl, hlm⟩ := hm
          have := hP l hl
          rw [conj_mul_eq] at this
          have hlm' : s⁻¹ * l * s = ι m := by
            rw [← hlm]
            simp
          rw [hlm', ← map_inv, ← map_mul, ← map_mul, Subgroup.mem_map_iff_mem hι] at this
          exact this
        · intro hM' l hl
          obtain ⟨m, hm⟩ := hr l hl
          have hmM : m ∈ M := ⟨l, hl, by rw [hm]; simp⟩
          rw [conj_mul_eq, ← hm, ← map_inv, ← map_mul, ← map_mul, Subgroup.mem_map_iff_mem hι]
          exact hM' m hmM
      have hcount : ∀ H : Subgroup G, (Finset.univ.filter fun g : G => P H (s * ι g)).card =
          conjugatorCount H M := by
        intro H
        rw [conjugatorCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        exact Finset.filter_congr fun g _ => key H g
      rw [hcount, hcount]
      exact h M hM
    · push Not at hr
      obtain ⟨l, hl, hnot⟩ := hr
      have hempty : ∀ H : Subgroup G, (Finset.univ.filter fun g : G => P H (s * ι g)) = ∅ := by
        intro H
        apply Finset.filter_false_of_mem
        intro g _ hP
        have := hP l hl
        rw [conj_mul_eq] at this
        obtain ⟨y, -, hy⟩ := this
        apply hnot
        refine ⟨g * y * g⁻¹, ?_⟩
        rw [map_mul, map_mul, hy, map_inv]
        group
      rw [hempty, hempty]
  have h1 := hsum H₁
  have h2 := hsum H₂
  rw [Finset.sum_congr rfl fun s _ => heq s, h2] at h1
  exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos h1).symm

end Solvable

section Regular

open Equiv

theorem exists_notMem_of_card_lt {X : Type} [Fintype X] (s : Finset X)
    (h : s.card < Fintype.card X) : ∃ a, a ∉ s := by
  by_contra hne
  push Not at hne
  have hsub : (Finset.univ : Finset X) ⊆ s := fun a _ => hne a
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  omega

theorem normalCore_eq_bot_of_regular {X : Type} [Fintype X] (hX : 5 ≤ Fintype.card X)
    (R : Subgroup (Perm X)) (hR : ∀ σ ∈ R, ∀ τ ∈ R, ∀ x, σ x = τ x → σ = τ)
    (H : Subgroup (Perm X)) (hH : H ≤ R) : H.normalCore = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro π hπ
  rw [Subgroup.mem_bot]
  by_contra hπ1
  have hπR : π ∈ R := hH (H.normalCore_le hπ)
  have hfree : ∀ x, π x ≠ x := by
    intro x hx
    exact hπ1 (hR π hπR 1 R.one_mem x hx)
  have hne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hne
  obtain ⟨a, ha⟩ : ∃ a, a ∉ ({x, π x} : Finset X) := by
    apply exists_notMem_of_card_lt
    calc ({x, π x} : Finset X).card ≤ 2 := Finset.card_le_two
      _ < Fintype.card X := by omega
  obtain ⟨b, hb⟩ : ∃ b, b ∉ ({x, π x, a, π a} : Finset X) := by
    apply exists_notMem_of_card_lt
    calc ({x, π x, a, π a} : Finset X).card ≤ 4 := Finset.card_le_four
      _ < Fintype.card X := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  let τ := swap a b
  have hconj : τ * π * τ⁻¹ ∈ H.normalCore := (H.normalCore_normal).conj_mem π hπ τ
  have hconjR : τ * π * τ⁻¹ ∈ R := hH (H.normalCore_le hconj)
  have hx : (τ * π * τ⁻¹) x = π x := by
    simp only [τ, swap_inv, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
      swap_apply_of_ne_of_ne (Ne.symm ha.2) (Ne.symm hb.2.1)]
  have heq := hR _ hconjR π hπR x hx
  have hcomm : τ * π = π * τ := by
    calc τ * π = τ * π * τ⁻¹ * τ := by group
      _ = π * τ := by rw [heq]
  have := congrArg (fun σ : Perm X => σ a) hcomm
  simp only [Perm.mul_apply, τ, swap_apply_left] at this
  rw [swap_apply_of_ne_of_ne (hfree a) (Ne.symm hb.2.2.2)] at this
  exact hb.2.2.1 (π.injective this.symm)

noncomputable def regularEmbedding (K : Type) [Group K] [Finite K] :
    K →* Perm (Fin (Nat.card K)) :=
  (permCongrHom (Finite.equivFin K)).toMonoidHom.comp (MulAction.toPermHom K K)

theorem regularEmbedding_apply (K : Type) [Group K] [Finite K] (k : K)
    (x : Fin (Nat.card K)) :
    regularEmbedding K k x = Finite.equivFin K (k * (Finite.equivFin K).symm x) := rfl

theorem regularEmbedding_injective (K : Type) [Group K] [Finite K] :
    Function.Injective (regularEmbedding K) := by
  intro k k' h
  have := congrArg (fun σ => σ (Finite.equivFin K 1)) h
  simp only [regularEmbedding_apply, Equiv.symm_apply_apply, mul_one] at this
  exact (Finite.equivFin K).injective this

theorem normalCore_map_regularEmbedding (K : Type) [Group K] [Finite K]
    (hK : 5 ≤ Nat.card K) (H : Subgroup K) : (H.map (regularEmbedding K)).normalCore = ⊥ := by
  apply normalCore_eq_bot_of_regular (by simpa using hK) (regularEmbedding K).range
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ x hx
    simp only [regularEmbedding_apply] at hx
    have := mul_right_cancel ((Finite.equivFin K).injective hx)
    rw [this]
  · exact Subgroup.map_le_range (f := regularEmbedding K) H

end Regular

end B0100
