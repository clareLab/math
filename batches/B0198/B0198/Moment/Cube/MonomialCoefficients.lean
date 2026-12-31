module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0198.Moment.Cube

open Finset

variable {k : ℕ} {M : Type} [AddCommGroup M]

def monomialCoefficient (I : Finset (Fin k)) (t : (Fin k → ZMod 2) → M) : M :=
  ∑ e, if ∀ i ∈ I, e i = 1 then t e else 0

def unitVector (i : Fin k) : Fin k → ZMod 2 := Pi.single i 1

theorem zmod_two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem monomialCoefficient_add (I : Finset (Fin k)) (a b : (Fin k → ZMod 2) → M) :
    monomialCoefficient I (fun e => a e + b e) =
      monomialCoefficient I a + monomialCoefficient I b := by
  unfold monomialCoefficient
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem monomialCoefficient_map {N : Type} [AddCommGroup N] (φ : M →+ N) (I : Finset (Fin k))
    (t : (Fin k → ZMod 2) → M) :
    monomialCoefficient I (fun e => φ (t e)) = φ (monomialCoefficient I t) := by
  unfold monomialCoefficient
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem single_translate_apply (i : Fin k) (e : Fin k → ZMod 2) (j : Fin k) :
    (e + unitVector i) j = if j = i then e j + 1 else e j := by
  unfold unitVector
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem monomialCoefficient_translate_single (h2 : ∀ x : M, x + x = 0) (I : Finset (Fin k))
    (i : Fin k) (t : (Fin k → ZMod 2) → M) :
    monomialCoefficient I (fun e => t (e + unitVector i)) =
      if i ∈ I then monomialCoefficient (I.erase i) t + monomialCoefficient I t
      else monomialCoefficient I t := by
  have hinv : ∀ e : Fin k → ZMod 2, e + unitVector i + unitVector i = e := by
    intro e
    unfold unitVector
    rw [add_assoc, ← Pi.single_add]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, Pi.single_zero, add_zero]
  have shift : monomialCoefficient I (fun e => t (e + unitVector i)) =
      ∑ e, if ∀ j ∈ I, (e + unitVector i) j = 1 then t e else 0 := by
    unfold monomialCoefficient
    refine Fintype.sum_equiv (Equiv.addRight (unitVector i)) _ _ fun e => ?_
    simp only [Equiv.coe_addRight, hinv]
  rw [shift]
  split_ifs with hi
  · unfold monomialCoefficient
    have hsum : ∑ e, (if ∀ j ∈ I.erase i, e j = 1 then t e else 0) =
        ∑ e, ((if ∀ j ∈ I, e j = 1 then t e else 0) +
          (if ∀ j ∈ I, (e + unitVector i) j = 1 then t e else 0)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases zmod_two_cases (e i) with h0 | h1
      · have hB : ¬ ∀ j ∈ I, e j = 1 := fun h => by
          have := h i hi
          rw [h0] at this
          exact absurd this (by decide)
        have hC : (∀ j ∈ I, (e + unitVector i) j = 1) ↔ ∀ j ∈ I.erase i, e j = 1 := by
          constructor
          · intro h j hj
            have hji := (Finset.mem_erase.mp hj).1
            have := h j (Finset.mem_erase.mp hj).2
            rwa [single_translate_apply, ite_eq_right hji] at this
          · intro h j hj
            rw [single_translate_apply]
            split_ifs with hji
            · subst hji
              rw [h0]
              decide
            · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        rw [ite_eq_right hB, zero_add]
        exact if_congr hC.symm rfl rfl
      · have hB : (∀ j ∈ I, e j = 1) ↔ ∀ j ∈ I.erase i, e j = 1 := by
          constructor
          · exact fun h j hj => h j (Finset.mem_erase.mp hj).2
          · intro h j hj
            by_cases hji : j = i
            · subst hji
              exact h1
            · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        have hC : ¬ ∀ j ∈ I, (e + unitVector i) j = 1 := fun h => by
          have := h i hi
          rw [single_translate_apply, ite_eq_left rfl, h1] at this
          exact absurd this (by decide)
        rw [ite_eq_right hC, add_zero]
        exact if_congr hB.symm rfl rfl
    rw [hsum, Finset.sum_add_distrib, add_right_comm, h2, zero_add]
  · unfold monomialCoefficient
    refine Finset.sum_congr rfl fun e _ => ?_
    refine if_congr ?_ rfl rfl
    refine forall₂_congr fun j hj => ?_
    rw [single_translate_apply, ite_eq_right (fun h : j = i => hi (h ▸ hj))]

theorem monomialCoefficient_translate_of_lower (h2 : ∀ x : M, x + x = 0) (I : Finset (Fin k))
    (t : (Fin k → ZMod 2) → M) (hlow : ∀ J ⊂ I, monomialCoefficient J t = 0)
    (η : Fin k → ZMod 2) :
    monomialCoefficient I (fun e => t (e + η)) = monomialCoefficient I t := by
  have step : ∀ (i : Fin k) (t : (Fin k → ZMod 2) → M),
      (∀ J ⊂ I, monomialCoefficient J t = 0) →
      (∀ J ⊂ I, monomialCoefficient J (fun e => t (e + unitVector i)) = 0) ∧
        monomialCoefficient I (fun e => t (e + unitVector i)) = monomialCoefficient I t := by
    intro i t h
    refine ⟨fun J hJ => ?_, ?_⟩
    · rw [monomialCoefficient_translate_single h2]
      split_ifs
      · rw [h J hJ,
          h (J.erase i) (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset i J) hJ),
          zero_add]
      · exact h J hJ
    · rw [monomialCoefficient_translate_single h2]
      split_ifs with hi
      · rw [h (I.erase i) (Finset.erase_ssubset hi), zero_add]
      · rfl
  have gen : ∀ (s : Finset (Fin k)) (t : (Fin k → ZMod 2) → M),
      (∀ J ⊂ I, monomialCoefficient J t = 0) →
      (∀ J ⊂ I, monomialCoefficient J (fun e => t (e + ∑ i ∈ s, Pi.single i (η i))) = 0) ∧
        monomialCoefficient I (fun e => t (e + ∑ i ∈ s, Pi.single i (η i))) =
          monomialCoefficient I t := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro t h
      simpa using h
    | insert a s ha ih =>
      intro t h
      rw [Finset.sum_insert ha]
      have hre : (fun e => t (e + (Pi.single a (η a) + ∑ i ∈ s, Pi.single i (η i)))) =
          fun e => (fun e' => t (e' + ∑ i ∈ s, Pi.single i (η i))) (e + Pi.single a (η a)) := by
        funext e
        simp only [add_assoc]
      obtain ⟨h1, h2'⟩ := ih t h
      rw [hre]
      rcases zmod_two_cases (η a) with h0 | h0
      · simp only [h0, Pi.single_zero, add_zero]
        exact ⟨h1, h2'⟩
      · rw [h0]
        obtain ⟨k1, k2⟩ := step a _ h1
        exact ⟨k1, k2.trans h2'⟩
  have := (gen Finset.univ t hlow).2
  rwa [Finset.univ_sum_single] at this

theorem eq_zero_of_monomialCoefficient (t : (Fin k → ZMod 2) → M)
    (h : ∀ I, monomialCoefficient I t = 0) : t = 0 := by
  have main : ∀ n, ∀ e : Fin k → ZMod 2,
      (Finset.univ.filter fun i => e i ≠ 1).card = n → t e = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e he
      have hc := h (Finset.univ.filter fun i => e i = 1)
      unfold monomialCoefficient at hc
      rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)] at hc
      · rw [ite_eq_left (fun i hi => (Finset.mem_filter.mp hi).2)] at hc
        exact hc
      · intro b _ hb
        split_ifs with hcond
        · have hsub : (Finset.univ.filter fun i => b i ≠ 1) ⊂
              Finset.univ.filter fun i => e i ≠ 1 := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hei => ?_⟩
              exact (Finset.mem_filter.mp hi).2
                (hcond i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩))
            · apply hb
              funext i
              by_cases hei : e i = 1
              · exact (hcond i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)).trans hei.symm
              · have hbi : b i ≠ 1 := by
                  have : i ∈ Finset.univ.filter fun i => e i ≠ 1 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩
                  rw [← heq] at this
                  exact (Finset.mem_filter.mp this).2
                rcases zmod_two_cases (e i) with he0 | he1
                · rcases zmod_two_cases (b i) with hb0 | hb1
                  · rw [he0, hb0]
                  · exact absurd hb1 hbi
                · exact absurd he1 hei
          exact ih _ (he ▸ Finset.card_lt_card hsub) b rfl
        · rfl
  funext e
  exact main _ e rfl

theorem eq_zero_of_crossed {G : Type} [Group G] (h2 : ∀ x : M, x + x = 0) (ρ : G → M →+ M)
    (η : G → Fin k → ZMod 2) (δ : G → (Fin k → ZMod 2) → M)
    (hδ : ∀ g h e, δ (g * h) e = δ g e + ρ g (δ h (e + η g))) (Q : (G → M) → Prop)
    (hQ : ∀ I, Q fun g => monomialCoefficient I (δ g))
    (hsep : ∀ z : G → M, (∀ g h, z (g * h) = z g + ρ g (z h)) → Q z → ∀ g, z g = 0) :
    ∀ g, δ g = 0 := by
  have main : ∀ n, ∀ I : Finset (Fin k), I.card = n → ∀ g, monomialCoefficient I (δ g) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I hI
      refine hsep _ (fun g h => ?_) (hQ I)
      have hlow : ∀ J ⊂ I, monomialCoefficient J (δ h) = 0 :=
        fun J hJ => ih J.card (hI ▸ Finset.card_lt_card hJ) J rfl h
      calc monomialCoefficient I (δ (g * h))
          = monomialCoefficient I (fun e => δ g e + ρ g (δ h (e + η g))) := by
            congr 1
            funext e
            exact hδ g h e
        _ = monomialCoefficient I (δ g) + ρ g (monomialCoefficient I (fun e => δ h (e + η g))) := by
            rw [monomialCoefficient_add, monomialCoefficient_map]
        _ = monomialCoefficient I (δ g) + ρ g (monomialCoefficient I (δ h)) := by
            rw [monomialCoefficient_translate_of_lower h2 I _ hlow]
  intro g
  exact eq_zero_of_monomialCoefficient _ fun I => main _ I rfl g

end B0198.Moment.Cube
