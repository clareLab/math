module

public import B0105.Multilinear.StrongInverseStep
public import B0055.Bounds
public import Mathlib.Order.Iterate

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

def WeakInverseWith (m C : ℕ) : Prop :=
  ∀ (K V ι H : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    [Fintype ι] [DecidableEq ι] [AddCommGroup H] [Module K H] [Fintype H]
    (I : Finset ι) (A : (ι → V) → H) (c : ℕ), I.card = m → IsMultilinear K I A →
    Fintype.card (ι → V) ≤ Fintype.card K ^ c * Nat.card {x // A x = 0} →
    ∃ (R : ℕ) (J : Fin R → Finset ι) (β : Fin R → (ι → V) → K), R ≤ polyBound C c ∧
      (∀ i, (J i).Nonempty ∧ J i ⊆ I ∧ IsMultilinear K (J i) (β i)) ∧
      ∀ x, (∀ i, β i x = 0) → A x = 0

def StrongInverseWith (m C : ℕ) : Prop :=
  ∀ (K V ι H : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    [Fintype ι] [DecidableEq ι] [AddCommGroup H] [Module K H] [Fintype H]
    (I : Finset ι) (A : (ι → V) → H) (c : ℕ), I.card = m → IsMultilinear K I A →
    Fintype.card (ι → V) ≤ Fintype.card K ^ c * Nat.card {x // A x = 0} →
    ∃ (R : ℕ) (J : Fin R → Finset ι) (β : Fin R → (ι → V) → K) (Λ : Fin R → (ι → V) → H),
      R ≤ polyBound C c ∧
      (∀ i, (J i).Nonempty ∧ J i ⊆ I ∧ IsMultilinear K (J i) (β i) ∧
        IsMultilinear K (I \ J i) (Λ i)) ∧
      ∀ x, A x = ∑ i, β i x • Λ i x

theorem WeakInverseWith.mono {m C C' : ℕ} (h : WeakInverseWith m C) (hC : C ≤ C') :
    WeakInverseWith m C' := by
  intro K V ι H _ _ _ _ _ _ _ _ _ _ I A c hI hA hc
  obtain ⟨R, J, β, hR, hJ, hβ⟩ := h K V ι H I A c hI hA hc
  exact ⟨R, J, β, hR.trans (polyBound_mono hC le_rfl), hJ, hβ⟩

def strongInverseBound (m Cw B : ℕ) : ℕ :=
  3 * B + B * polyBound Cw (regularityExponent m (3 * B)) + B * B

theorem regularityExponent_le {k k' r r' : ℕ} (hk : k ≤ k') (hr : r ≤ r') :
    regularityExponent k r ≤ regularityExponent k' r' := by
  unfold regularityExponent
  have := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 hr) 2)
  omega

theorem le_strongInverseBound (m Cw B : ℕ) : B ≤ strongInverseBound m Cw B := by
  unfold strongInverseBound
  omega

theorem exists_strongInverseBound_le (m Cw C₁ : ℕ) :
    ∃ C₂, ∀ a c, a ≤ polyBound C₁ c → strongInverseBound m Cw a ≤ polyBound C₂ c := by
  let Cr := 4 * m + 2 + (9 * (m + 1) * C₁ + 9 * (m + 1) + C₁)
  let Cp := Cw * (1 + Cr) ^ Cw + Cr * Cw
  refine ⟨3 * C₁ + 3 + C₁ + (C₁ * Cp + C₁ + Cp) + (C₁ * C₁ + C₁ + C₁), fun a c ha => ?_⟩
  have h3 := polyBound_mul (le_polyBound_const 3 c) ha
  have hr : regularityExponent m (3 * a) ≤
      polyBound ((4 * m + 2) + (9 * (m + 1) * C₁ + 9 * (m + 1) + C₁)) c := by
    have e : regularityExponent m (3 * a) = (4 * m + 2) + 9 * (m + 1) * a := by
      unfold regularityExponent
      ring
    rw [e]
    exact polyBound_add (le_polyBound_const _ c) (polyBound_mul (le_polyBound_const _ c) ha)
  have hp := polyBound_comp (C₂ := Cw) hr
  unfold strongInverseBound
  exact polyBound_add (polyBound_add h3 (polyBound_mul ha hp)) (polyBound_mul ha ha)

theorem exists_iterate_strongInverseBound_le (m Cw : ℕ) :
    ∀ j, ∃ C, ∀ c, (strongInverseBound m Cw)^[j] (polyBound Cw c) ≤ polyBound C c
  | 0 => ⟨Cw, fun _ => le_rfl⟩
  | j + 1 => by
    obtain ⟨C₁, hC₁⟩ := exists_iterate_strongInverseBound_le m Cw j
    obtain ⟨C₂, hC₂⟩ := exists_strongInverseBound_le m Cw C₁
    exact ⟨C₂, fun c => by rw [iterate_succ_apply']; exact hC₂ _ c (hC₁ c)⟩

section Iteration

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [Fintype V] {H : Type*} [AddCommGroup H] [Module K H]

theorem exists_strong_decomposition_aux {I : Finset ι} {m Cw : ℕ} (hIm : I.card ≤ m)
    (A : (ι → V) → H)
    (hW : ∀ J : Finset ι, J.card < m → ∀ (Γ : (ι → V) → V → K) (c : ℕ),
      IsMultilinear K J Γ →
      Fintype.card (ι → V) ≤ Fintype.card K ^ c * Nat.card {x // Γ x = 0} →
      ∃ (R : ℕ) (J' : Fin R → Finset ι) (δ : Fin R → (ι → V) → K), R ≤ polyBound Cw c ∧
        (∀ i, (J' i).Nonempty ∧ J' i ⊆ J ∧ IsMultilinear K (J' i) (δ i)) ∧
        ∀ x, (∀ i, δ i x = 0) → Γ x = 0) :
    ∀ (n : ℕ) (O : Finset (Finset ι)), O.card = n → (∀ J ∈ O, J.Nonempty ∧ J ⊆ I) →
      (∀ J ∈ O, ∀ J' : Finset ι, J'.Nonempty → J' ⊆ I → J'.card < J.card → J' ∈ O) →
      ∀ B, (∃ (A' : (ι → V) → H) (cond : List (Finset ι × ((ι → V) → K)))
        (terms : List (Finset ι × ((ι → V) → K) × ((ι → V) → H))),
        IsMultilinear K I A' ∧ cond.length ≤ B ∧ terms.length ≤ B ∧
        (∀ p ∈ cond, p.1 ∈ O ∧ IsMultilinear K p.1 p.2) ∧
        (∀ t ∈ terms, t.1.Nonempty ∧ t.1 ⊆ I ∧ IsMultilinear K t.1 t.2.1 ∧
          IsMultilinear K (I \ t.1) t.2.2) ∧
        (∀ x, A x = A' x + (terms.map fun t => t.2.1 x • t.2.2 x).sum) ∧
        ∀ x, (∀ p ∈ cond, p.2 x = 0) → A' x = 0) →
      ∃ terms : List (Finset ι × ((ι → V) → K) × ((ι → V) → H)),
        terms.length ≤ (strongInverseBound m Cw)^[n] B ∧
        (∀ t ∈ terms, t.1.Nonempty ∧ t.1 ⊆ I ∧ IsMultilinear K t.1 t.2.1 ∧
          IsMultilinear K (I \ t.1) t.2.2) ∧
        ∀ x, A x = (terms.map fun t => t.2.1 x • t.2.2 x).sum := by
  intro n
  induction n with
  | zero =>
    rintro O hO - - B ⟨A', cond, terms, -, -, hterms, hcond, ht, hA, hZ⟩
    have hO' : O = ∅ := card_eq_zero.1 hO
    refine ⟨terms, hterms, ht, fun x => ?_⟩
    have h0 : A' x = 0 := hZ x fun p hp => by
      have := (hcond p hp).1
      rw [hO'] at this
      exact absurd this (notMem_empty _)
    rw [hA x, h0, zero_add]
  | succ n ih =>
    rintro O hO hOI hOd B ⟨A', cond, terms, hA', hcondB, htermsB, hcond, ht, hA, hZ⟩
    have hOne : O.Nonempty := card_pos.1 (by omega)
    obtain ⟨S, hSO, hSmax⟩ := exists_max_image O Finset.card hOne
    obtain ⟨hSne, hSI⟩ := hOI S hSO
    have hScard : S.card ≤ m := (card_le_card hSI).trans hIm
    obtain ⟨s, ρ, y, cond', hs, hcond', hρ, hcond'mem, hZ'⟩ :=
      exists_strong_step (E := regularityExponent m (3 * B))
        (Rw := polyBound Cw (regularityExponent m (3 * B))) hSI hSne hA' cond
        (fun p hp => ⟨(hcond p hp).2, hSmax _ (hcond p hp).1⟩) hZ
        (regularityExponent_le hScard (by omega))
        fun c hc Γ hΓ hcard => hW (S.erase c)
          (by rw [card_erase_of_mem hc]; have := card_pos.2 hSne; omega) Γ _ hΓ hcard
    let A'' : (ι → V) → H := fun x => A' x - ∑ i, ρ i x • A' (S.piecewise (y i) x)
    let terms' := terms ++ List.ofFn fun i => (S, ρ i, fun x => A' (S.piecewise (y i) x))
    have hnew : ∀ i, IsMultilinear K I (fun x => ρ i x • A' (S.piecewise (y i) x)) := by
      intro i
      have h := (hρ i).smul (hA'.piecewise (J := S) (y i)) disjoint_sdiff
      rwa [union_sdiff_of_subset hSI] at h
    have hO'card : (O.erase S).card = n := by rw [card_erase_of_mem hSO]; omega
    refine ih (O.erase S) hO'card (fun J hJ => hOI J (mem_of_mem_erase hJ))
      (fun J hJ J' hJ'0 hJ'I hJ'J => mem_erase.2 ⟨fun h => ?_,
        hOd J (mem_of_mem_erase hJ) J' hJ'0 hJ'I hJ'J⟩)
      (strongInverseBound m Cw B) ⟨A'', cond', terms', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hSmax J (mem_of_mem_erase hJ)
      rw [h] at hJ'J
      omega
    · exact hA'.sub (IsMultilinear.sum univ fun i _ => hnew i)
    · have h1 : polyBound Cw (regularityExponent m (3 * B)) * cond.length ≤
          polyBound Cw (regularityExponent m (3 * B)) * B := Nat.mul_le_mul_left _ hcondB
      have h2 := Nat.mul_le_mul hcondB hcondB
      unfold strongInverseBound
      rw [mul_comm B (polyBound _ _)]
      rw [mul_comm cond.length (polyBound _ _)] at hcond'
      omega
    · simp only [terms', List.length_append, List.length_ofFn]
      unfold strongInverseBound
      have := Nat.zero_le (B * polyBound Cw (regularityExponent m (3 * B)) + B * B)
      omega
    · intro p hp
      obtain ⟨hpm, hp'⟩ := hcond'mem p hp
      refine ⟨mem_erase.2 ⟨?_, ?_⟩, hpm⟩
      · rcases hp' with ⟨q, -, hqS, hpq⟩ | ⟨q, -, hqS, hpq⟩ | ⟨-, hpS⟩
        · rwa [hpq]
        · intro h
          obtain ⟨c, hc⟩ := hSne
          have hc' : c ∈ q.1 \ S := by
            rw [← hpq, h]
            exact hc
          exact (mem_sdiff.1 hc').2 hc
        · exact hpS.ne
      · rcases hp' with ⟨q, hq, -, hpq⟩ | ⟨q, hq, hqS, hpq⟩ | ⟨hp0, hpS⟩
        · rw [hpq]
          exact (hcond q hq).1
        · have hqO := (hcond q hq).1
          obtain ⟨hq0, hqI⟩ := hOI _ hqO
          rw [hpq]
          by_cases hlt : (q.1 \ S).card < q.1.card
          · exact hOd _ hqO _ (by
              obtain ⟨c, hcq, hcS⟩ := not_subset.1 hqS
              exact ⟨c, mem_sdiff.2 ⟨hcq, hcS⟩⟩) (sdiff_subset.trans hqI) hlt
          · rw [eq_of_subset_of_card_le sdiff_subset (not_lt.1 hlt)]
            exact hqO
        · exact hOd S hSO _ hp0 (hpS.subset.trans hSI) (card_lt_card hpS)
    · intro t ht'
      rcases List.mem_append.1 ht' with ht' | ht'
      · exact ht t ht'
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht'
        exact ⟨hSne, hSI, hρ i, hA'.piecewise (y i)⟩
    · intro x
      simp only [terms', List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        A'']
      rw [hA x]
      simp only [comp_apply]
      abel
    · intro x hx
      simp only [A'']
      rw [hZ' x hx, sub_self]

theorem sum_map_eq_sum_get {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

end Iteration

theorem strongInverseWith_of_weakInverseWith {m Cw : ℕ} (hW : ∀ k ≤ m, WeakInverseWith k Cw) :
    ∃ C, StrongInverseWith m C := by
  obtain ⟨C, hC⟩ := exists_iterate_strongInverseBound_le m Cw (2 ^ m)
  refine ⟨C, fun K V ι H _ _ _ _ _ _ _ _ _ _ I A c hI hA hc => ?_⟩
  obtain ⟨R, J, β, hR, hJ, hβ⟩ := hW m le_rfl K V ι H I A c hI hA hc
  let O := I.powerset.filter fun J => J.Nonempty
  have hOcard : O.card ≤ 2 ^ m := by
    have := card_filter_le I.powerset fun J => J.Nonempty
    rwa [card_powerset, hI] at this
  have hinit : ∀ p ∈ List.ofFn (fun i => (J i, β i)), p.1 ∈ O ∧ IsMultilinear K p.1 p.2 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    obtain ⟨h1, h2, h3⟩ := hJ i
    exact ⟨mem_filter.2 ⟨mem_powerset.2 h2, h1⟩, h3⟩
  obtain ⟨terms, hterms, ht, hsum⟩ := exists_strong_decomposition_aux (m := m) (Cw := Cw)
    hI.le A (fun J hJ Γ c' hΓ hcard =>
      hW J.card hJ.le K V ι (V → K) J Γ c' rfl hΓ hcard) O.card O rfl
    (fun J hJ => ⟨(mem_filter.1 hJ).2, mem_powerset.1 (mem_filter.1 hJ).1⟩)
    (fun _ _ J' hJ'0 hJ'I _ => mem_filter.2 ⟨mem_powerset.2 hJ'I, hJ'0⟩)
    (polyBound Cw c) ⟨A, (List.ofFn fun i => (J i, β i)), [], hA, by simpa using hR,
      by simp, hinit, by simp, fun x => by simp, fun x hx => hβ x fun i =>
        hx _ (List.mem_ofFn.2 ⟨i, rfl⟩)⟩
  refine ⟨terms.length, fun i => (terms.get i).1, fun i => (terms.get i).2.1,
    fun i => (terms.get i).2.2, ?_, fun i => ht _ (List.mem_iff_get.2 ⟨i, rfl⟩), fun x => ?_⟩
  · calc terms.length ≤ (strongInverseBound m Cw)^[O.card] (polyBound Cw c) := hterms
      _ ≤ (strongInverseBound m Cw)^[2 ^ m] (polyBound Cw c) :=
        monotone_iterate_of_id_le (le_strongInverseBound m Cw) hOcard _
      _ ≤ polyBound C c := hC c
  · rw [hsum x, sum_map_eq_sum_get]

end

end B0105
