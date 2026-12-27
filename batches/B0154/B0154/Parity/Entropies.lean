module

public import B0154.Info.Uniform

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω α β : Type} [Fintype Ω] {d : ℕ}

def addUnitVector (U : Ω → (Fin d → ZMod 2)) (Z : Ω → Fin d) : Ω → (Fin d → ZMod 2) :=
  fun ω => U ω + Pi.single (Z ω) 1

def withParity (X : Ω → α) (P : α → Finset (Fin d)) (U : Ω → (Fin d → ZMod 2)) :
    Ω → α × ((Fin d → ZMod 2) × ZMod 2) :=
  fun ω => (X ω, restrictParity (P (X ω)) (U ω))

omit [Fintype Ω] in
theorem single_add_single (z : Fin d) :
    (Pi.single z 1 + Pi.single z 1 : Fin d → ZMod 2) = 0 := by
  rw [← Pi.single_add, show (1 + 1 : ZMod 2) = 0 from rfl, Pi.single_zero]

omit [Fintype Ω] in
theorem restrictParity_add_single {P : Finset (Fin d)} {z : Fin d} (hz : z ∈ P)
    (u : Fin d → ZMod 2) : restrictParity P (u + Pi.single z 1) =
      ((restrictParity P u).1, (restrictParity P u).2 + 1) := by
  unfold restrictParity
  refine Prod.ext ?_ ?_
  · funext i
    by_cases hi : i ∈ P
    · simp [hi]
    · have hne : i ≠ z := fun h => hi (h ▸ hz)
      simp [hi, hne]
  · simp [sum_add_distrib, hz]

omit [Fintype Ω] in
theorem single_inj {z z' : Fin d} (h : (Pi.single z 1 : Fin d → ZMod 2) = Pi.single z' 1) :
    z = z' :=
  (Pi.single_left_inj one_ne_zero).1 h

omit [Fintype Ω] in
theorem mem_of_inter_eq {s t : Finset (Fin d)} {z : Fin d} (h : s ∩ t = {z}) : z ∈ s ∧ z ∈ t :=
  mem_inter.1 (h ▸ mem_singleton_self z)

theorem paletteParityLaw_entropies {μ : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → Fin d}
    {U : Ω → (Fin d → ZMod 2)} {P : α → Finset (Fin d)} {Q : β → Finset (Fin d)}
    (hμ : IsLaw μ) (hU : IsUniformIndep μ U (fun ω => (X ω, Y ω, Z ω)))
    (hPQ : ∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω}) :
    mutualInfo μ U (addUnitVector U Z) = d * log 2 - entropy μ Z ∧
    condMutualInfo μ U (withParity X P U) (addUnitVector U Z) = mutualInfo μ X Z ∧
    condMutualInfo μ (addUnitVector U Z) (withParity X P U) U = mutualInfo μ X Z ∧
    condMutualInfo μ U (withParity Y Q U) (addUnitVector U Z) = mutualInfo μ Y Z ∧
    condMutualInfo μ (addUnitVector U Z) (withParity Y Q U) U = mutualInfo μ Y Z ∧
    ingletonDeficit μ U (addUnitVector U Z) (withParity X P U) (withParity Y Q U) =
      entropy μ Z - mutualInfo μ X Z - mutualInfo μ Y Z - mutualInfo μ X Y := by
  set V := addUnitVector U Z with hV
  set A := withParity X P U with hA
  set B := withParity Y Q U with hB
  have hs := hU.sum_eq hμ.1
  have hsV : ∀ F : (Fin d → ZMod 2) → α × β × Fin d → ℝ,
      ∑ ω, μ ω * F (V ω) (X ω, Y ω, Z ω) =
        ∑ ω, μ ω * ((∑ u, F u (X ω, Y ω, Z ω)) / 2 ^ d) :=
    fun F => sum_eq_of_add hs (fun w => Pi.single w.2.2 1) F
  have uU : ∀ {T : Type} (g : Ω → T) (φ : α × β × Fin d → T),
      (∀ ω, g ω = φ (X ω, Y ω, Z ω)) → IsUniformIndep μ U g := fun g φ hg => by
    rw [show g = fun ω => φ (X ω, Y ω, Z ω) from funext hg]
    exact isUniformIndep_of_sum_eq hs φ
  have uV : ∀ {T : Type} (g : Ω → T) (φ : α × β × Fin d → T),
      (∀ ω, g ω = φ (X ω, Y ω, Z ω)) → IsUniformIndep μ V g := fun g φ hg => by
    rw [show g = fun ω => φ (X ω, Y ω, Z ω) from funext hg]
    exact isUniformIndep_of_sum_eq hsV φ
  have hHU : entropy μ U = d * log 2 := entropy_of_isUniformIndep hμ hs
  have hHV : entropy μ V = d * log 2 := entropy_of_isUniformIndep hμ hsV
  have hUV : ∀ ω, U ω = V ω + Pi.single (Z ω) 1 := fun ω => by
    simp only [hV, addUnitVector, add_assoc, single_add_single, add_zero]
  have hVinj : ∀ ω ω', U ω = U ω' → V ω = V ω' → Z ω = Z ω' := fun ω ω' h1 h2 => by
    simp only [hV, addUnitVector, h1, add_right_inj] at h2
    exact single_inj h2
  have hrpX : ∀ ω, 0 < μ ω → restrictParity (P (X ω)) (U ω) =
      ((restrictParity (P (X ω)) (V ω)).1, (restrictParity (P (X ω)) (V ω)).2 + 1) :=
    fun ω hω => by rw [hUV ω, restrictParity_add_single (mem_of_inter_eq (hPQ ω hω)).1]
  have hrpY : ∀ ω, 0 < μ ω → restrictParity (Q (Y ω)) (U ω) =
      ((restrictParity (Q (Y ω)) (V ω)).1, (restrictParity (Q (Y ω)) (V ω)).2 + 1) :=
    fun ω hω => by rw [hUV ω, restrictParity_add_single (mem_of_inter_eq (hPQ ω hω)).2]
  have uZ := uU Z (fun w => w.2.2) fun _ => rfl
  have uX := uU X (fun w => w.1) fun _ => rfl
  have uY := uU Y (fun w => w.2.1) fun _ => rfl
  have uXZ := uU (fun ω => (X ω, Z ω)) (fun w => (w.1, w.2.2)) fun _ => rfl
  have uYZ := uU (fun ω => (Y ω, Z ω)) (fun w => (w.2.1, w.2.2)) fun _ => rfl
  have uXY := uU (fun ω => (X ω, Y ω)) (fun w => (w.1, w.2.1)) fun _ => rfl
  have vX := uV X (fun w => w.1) fun _ => rfl
  have vY := uV Y (fun w => w.2.1) fun _ => rfl
  have e1 : entropy μ (fun ω => (U ω, V ω)) = d * log 2 + entropy μ Z :=
    entropy_eq_of_isUniformIndep hμ uZ fun ω ω' _ _ => by
      rw [Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, hVinj ω ω' h.1 h.2⟩, fun h => ⟨h.1, by
        simp only [hV, addUnitVector, h.1, h.2]⟩⟩
  have e2 : entropy μ (fun ω => (V ω, U ω)) = d * log 2 + entropy μ Z :=
    entropy_eq_of_isUniformIndep hμ uZ fun ω ω' _ _ => by
      rw [Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2, hVinj ω ω' h.2 h.1⟩, fun h => ⟨by
        simp only [hV, addUnitVector, h.1, h.2], h.1⟩⟩
  have e3 : ∀ {γ : Type} (W : Ω → γ) (R : γ → Finset (Fin d)),
      IsUniformIndep μ U W →
      entropy μ (fun ω => (U ω, withParity W R U ω)) = d * log 2 + entropy μ W ∧
      entropy μ (fun ω => (withParity W R U ω, U ω)) = d * log 2 + entropy μ W :=
    fun W R hW => ⟨entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [h.1, h.2]⟩⟩,
      entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, by rw [h.1, h.2]⟩, h.1⟩⟩⟩
  have e4 : ∀ {γ : Type} (W : Ω → γ) (R : γ → Finset (Fin d)),
      IsUniformIndep μ V W →
      (∀ ω, 0 < μ ω → restrictParity (R (W ω)) (U ω) =
        ((restrictParity (R (W ω)) (V ω)).1, (restrictParity (R (W ω)) (V ω)).2 + 1)) →
      entropy μ (fun ω => (V ω, withParity W R U ω)) = d * log 2 + entropy μ W ∧
      entropy μ (fun ω => (withParity W R U ω, V ω)) = d * log 2 + entropy μ W :=
    fun W R hW hr => ⟨entropy_eq_of_isUniformIndep hμ hW fun ω ω' h1 h2 => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [hr ω h1, hr ω' h2, h.1, h.2]⟩⟩,
      entropy_eq_of_isUniformIndep hμ hW fun ω ω' h1 h2 => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, by rw [hr ω h1, hr ω' h2, h.1, h.2]⟩,
        h.1⟩⟩⟩
  have e5 : ∀ {γ : Type} (W : Ω → γ) (R : γ → Finset (Fin d)),
      IsUniformIndep μ U (fun ω => (W ω, Z ω)) →
      entropy μ (fun ω => (U ω, V ω, withParity W R U ω)) =
        d * log 2 + entropy μ (fun ω => (W ω, Z ω)) ∧
      entropy μ (fun ω => (U ω, withParity W R U ω, V ω)) =
        d * log 2 + entropy μ (fun ω => (W ω, Z ω)) ∧
      entropy μ (fun ω => (V ω, withParity W R U ω, U ω)) =
        d * log 2 + entropy μ (fun ω => (W ω, Z ω)) :=
    fun W R hW => ⟨entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.2.1, hVinj ω ω' h.1 h.2.1⟩,
        fun h => ⟨h.1, by simp only [hV, addUnitVector, h.1, h.2.2], h.2.1, by rw [h.1, h.2.1]⟩⟩,
      entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.1.1, hVinj ω ω' h.1 h.2.2⟩,
        fun h => ⟨h.1, ⟨h.2.1, by rw [h.1, h.2.1]⟩, by simp only [hV, addUnitVector, h.1, h.2.2]⟩⟩,
      entropy_eq_of_isUniformIndep hμ hW fun ω ω' _ _ => by
      simp only [withParity, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2.2, h.2.1.1, hVinj ω ω' h.2.2 h.1⟩,
        fun h => ⟨by simp only [hV, addUnitVector, h.1, h.2.2], ⟨h.2.1, by rw [h.1, h.2.1]⟩,
          h.1⟩⟩⟩
  have hfree : ∀ ω ω', 0 < μ ω → 0 < μ ω' → A ω = A ω' → B ω = B ω' →
      ∀ i, (i ∉ P (X ω) ∨ i ∉ Q (Y ω)) → U ω i = U ω' i := by
    intro ω ω' _ _ hAe hBe i hi
    simp only [hA, hB, withParity, Prod.mk.injEq] at hAe hBe
    rcases hi with hi | hi
    · have := congrFun (congrArg Prod.fst hAe.2) i
      simp only [restrictParity, hAe.1] at this
      rw [← hAe.1] at this
      simpa [hi] using this
    · have := congrFun (congrArg Prod.fst hBe.2) i
      simp only [restrictParity, hBe.1] at this
      rw [← hBe.1] at this
      simpa [hi] using this
  have e6 : entropy μ (fun ω => (A ω, B ω)) = d * log 2 + entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_eq_of_isUniformIndep hμ uXY fun ω ω' h1 h2 => by
      constructor
      · intro h
        rw [Prod.mk.injEq] at h
        have hAe := h.1
        have hBe := h.2
        simp only [hA, hB, withParity, Prod.mk.injEq] at hAe hBe
        refine ⟨funext fun i => ?_, by rw [hAe.1, hBe.1]⟩
        by_cases hi : i ∉ P (X ω) ∨ i ∉ Q (Y ω)
        · exact hfree ω ω' h1 h2 h.1 h.2 i hi
        · push Not at hi
          have hiZ : i = Z ω := mem_singleton.1 (hPQ ω h1 ▸ mem_inter.2 hi)
          have hsum := congrArg Prod.snd hAe.2
          simp only [restrictParity] at hsum
          rw [← hAe.1, ← add_sum_erase _ _ hi.1, ← add_sum_erase _ _ hi.1] at hsum
          have hrest : ∑ j ∈ (P (X ω)).erase i, U ω j = ∑ j ∈ (P (X ω)).erase i, U ω' j := by
            refine sum_congr rfl fun j hj => hfree ω ω' h1 h2 h.1 h.2 j (Or.inr fun hjQ => ?_)
            have hjZ : j = Z ω := mem_singleton.1 (hPQ ω h1 ▸ mem_inter.2
              ⟨mem_of_mem_erase hj, hjQ⟩)
            exact ne_of_mem_erase hj (hjZ.trans hiZ.symm)
          rw [hrest] at hsum
          exact add_right_cancel hsum
      · rintro ⟨h1, h2⟩
        rw [Prod.mk.injEq] at h2
        simp only [hA, hB, withParity, h1, h2.1, h2.2]
  obtain ⟨eUAX, eAUX⟩ := e3 X P uX
  obtain ⟨eUBY, eBUY⟩ := e3 Y Q uY
  obtain ⟨eVAX, eAVX⟩ := e4 X P vX hrpX
  obtain ⟨eVBY, eBVY⟩ := e4 Y Q vY hrpY
  obtain ⟨eUVA, eUAV, eVAU⟩ := e5 X P uXZ
  obtain ⟨eUVB, eUBV, eVBU⟩ := e5 Y Q uYZ
  simp only [mutualInfo, condMutualInfo, ingletonDeficit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end

end B0154
