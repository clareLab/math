module

public import B0184.Finite.Sets

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω α β γ α' β' γ' : Type} [Fintype Ω]

def costEOf (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) : ℝ :=
  condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X

def costTOf (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (C : Ω → γ) (D : Ω → γ') : ℝ :=
  condMutualInfo μ X Y C + condMutualInfo μ X Y D + mutualInfo μ C D

theorem condMutualInfo_comp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α) (g : Ω → β)
    (h : Ω → γ) {φ : α → α'} {ψ : β → β'} {χ : γ → γ'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (hχ : Function.Injective χ) :
    condMutualInfo μ (fun ω => φ (f ω)) (fun ω => ψ (g ω)) (fun ω => χ (h ω)) =
      condMutualInfo μ f g h := by
  have e1 : entropy μ (fun ω => (φ (f ω), χ (h ω))) = entropy μ (fun ω => (f ω, h ω)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq, hφ.eq_iff, hχ.eq_iff]
  have e2 : entropy μ (fun ω => (ψ (g ω), χ (h ω))) = entropy μ (fun ω => (g ω, h ω)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq, hψ.eq_iff, hχ.eq_iff]
  have e3 : entropy μ (fun ω => (φ (f ω), ψ (g ω), χ (h ω))) =
      entropy μ (fun ω => (f ω, g ω, h ω)) :=
    entropy_congr hμ fun _ _ _ _ => by
      simp only [Prod.mk.injEq, hφ.eq_iff, hψ.eq_iff, hχ.eq_iff]
  simp only [condMutualInfo]
  rw [e1, e2, e3, entropy_comp_injective hμ h hχ]

theorem mutualInfo_comp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α) (g : Ω → β)
    {φ : α → α'} {ψ : β → β'} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    mutualInfo μ (fun ω => φ (f ω)) (fun ω => ψ (g ω)) = mutualInfo μ f g := by
  have e : entropy μ (fun ω => (φ (f ω), ψ (g ω))) = entropy μ (fun ω => (f ω, g ω)) :=
    entropy_congr hμ fun _ _ _ _ => by simp only [Prod.mk.injEq, hφ.eq_iff, hψ.eq_iff]
  simp only [mutualInfo]
  rw [e, entropy_comp_injective hμ f hφ, entropy_comp_injective hμ g hψ]

theorem costEOf_comp {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ)
    {φ : α → α'} {ψ : β → β'} {χ : γ → γ'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (hχ : Function.Injective χ) :
    costEOf μ (fun ω => φ (X ω)) (fun ω => ψ (Y ω)) (fun ω => χ (W ω)) = costEOf μ X Y W := by
  simp only [costEOf]
  rw [condMutualInfo_comp hμ X Y W hφ hψ hχ, condMutualInfo_comp hμ W X Y hχ hφ hψ,
    condMutualInfo_comp hμ W Y X hχ hψ hφ]

theorem costEOf_comp_aux {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β)
    (W : Ω → γ) {χ : γ → γ'} (hχ : Function.Injective χ) :
    costEOf μ X Y (fun ω => χ (W ω)) = costEOf μ X Y W :=
  costEOf_comp (φ := id) (ψ := id) hμ X Y W Function.injective_id Function.injective_id hχ

theorem costEOf_comp_source {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β)
    (W : Ω → γ) {φ : α → α'} {ψ : β → β'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) :
    costEOf μ (fun ω => φ (X ω)) (fun ω => ψ (Y ω)) W = costEOf μ X Y W :=
  costEOf_comp (χ := id) hμ X Y W hφ hψ Function.injective_id

theorem costTOf_comp {δ δ' : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β)
    (C : Ω → γ) (D : Ω → δ) {φ : α → α'} {ψ : β → β'} {χ : γ → γ'} {κ : δ → δ'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (hχ : Function.Injective χ)
    (hκ : Function.Injective κ) :
    costTOf μ (fun ω => φ (X ω)) (fun ω => ψ (Y ω)) (fun ω => χ (C ω)) (fun ω => κ (D ω)) =
      costTOf μ X Y C D := by
  simp only [costTOf]
  rw [condMutualInfo_comp hμ X Y C hφ hψ hχ, condMutualInfo_comp hμ X Y D hφ hψ hκ,
    mutualInfo_comp hμ C D hχ hκ]

theorem costTOf_comp_aux {δ δ' : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α)
    (Y : Ω → β) (C : Ω → γ) (D : Ω → δ) {χ : γ → γ'} {κ : δ → δ'}
    (hχ : Function.Injective χ) (hκ : Function.Injective κ) :
    costTOf μ X Y (fun ω => χ (C ω)) (fun ω => κ (D ω)) = costTOf μ X Y C D :=
  costTOf_comp (φ := id) (ψ := id) hμ X Y C D Function.injective_id Function.injective_id hχ hκ

theorem costTOf_comp_source {δ : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α)
    (Y : Ω → β) (C : Ω → γ) (D : Ω → δ) {φ : α → α'} {ψ : β → β'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    costTOf μ (fun ω => φ (X ω)) (fun ω => ψ (Y ω)) C D = costTOf μ X Y C D :=
  costTOf_comp (χ := id) (κ := id) hμ X Y C D hφ hψ Function.injective_id Function.injective_id

theorem costEOf_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) :
    0 ≤ costEOf μ X Y W :=
  add_nonneg (add_nonneg (condMutualInfo_nonneg hμ _ _ _) (condMutualInfo_nonneg hμ _ _ _))
    (condMutualInfo_nonneg hμ _ _ _)

theorem costTOf_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → α) (Y : Ω → β) (C : Ω → γ)
    (D : Ω → γ') : 0 ≤ costTOf μ X Y C D :=
  add_nonneg (add_nonneg (condMutualInfo_nonneg hμ _ _ _) (condMutualInfo_nonneg hμ _ _ _))
    (mutualInfo_nonneg hμ _ _)

variable {A B A' B' : Type}

theorem Extension.costE_eq {P : Table A B} (r : Extension P) :
    r.costE = costEOf r.μ r.X r.Y r.C := rfl

theorem Extension.costT_eq {P : Table A B} (r : Extension P) :
    r.costT = costTOf r.μ r.X r.Y r.C r.D := rfl

theorem Extension.costE_nonneg {P : Table A B} (r : Extension P) : 0 ≤ r.costE :=
  costEOf_nonneg r.isLaw _ _ _

theorem Extension.costT_nonneg {P : Table A B} (r : Extension P) : 0 ≤ r.costT :=
  costTOf_nonneg r.isLaw _ _ _ _

def Extension.ofRecords (P : Table A B) {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (C : Ω → α) (D : Ω → β)
    (h : law μ (fun i => (X i, Y i)) = P) : Extension P where
  Ω := Ω
  μ := μ
  isLaw := hμ
  X := X
  Y := Y
  C := fun i => code (C i)
  D := fun i => code (D i)
  marginal := h

section Records

variable {P : Table A B} {Ω₀ α₀ β₀ : Type} [Fintype Ω₀] [Fintype α₀] [Fintype β₀]
  {μ : Ω₀ → ℝ} {hμ : IsLaw μ} {X : Ω₀ → A} {Y : Ω₀ → B} {C : Ω₀ → α₀} {D : Ω₀ → β₀}
  {h : law μ (fun i => (X i, Y i)) = P}

theorem Extension.ofRecords_costE :
    (Extension.ofRecords P μ hμ X Y C D h).costE = costEOf μ X Y C := by
  have e : (Extension.ofRecords P μ hμ X Y C D h).costE =
      costEOf μ X Y (fun i => code (C i)) := rfl
  rw [e, costEOf_comp_aux hμ.1 X Y C code_injective]

theorem Extension.ofRecords_costT :
    (Extension.ofRecords P μ hμ X Y C D h).costT = costTOf μ X Y C D := by
  have e : (Extension.ofRecords P μ hμ X Y C D h).costT =
      costTOf μ X Y (fun i => code (C i)) (fun i => code (D i)) := rfl
  rw [e, costTOf_comp_aux hμ.1 X Y C D code_injective code_injective]

end Records

theorem law_pair_self [Fintype A] [Fintype B] (P : Table A B) :
    law P (fun i : A × B => (i.1, i.2)) = P := by
  funext z
  rw [law_def, sum_filter]
  simp

def Extension.base [Fintype A] [Fintype B] (P : Table A B) (hP : IsLaw P) : Extension P :=
  Extension.ofRecords P P hP Prod.fst Prod.snd (fun _ => ()) (fun _ => ()) (law_pair_self P)

theorem bddBelow_costE (P : Table A B) : BddBelow (Set.range fun r : Extension P => r.costE) :=
  ⟨0, by rintro _ ⟨r, rfl⟩; exact r.costE_nonneg⟩

theorem bddBelow_costT (P : Table A B) : BddBelow (Set.range fun r : Extension P => r.costT) :=
  ⟨0, by rintro _ ⟨r, rfl⟩; exact r.costT_nonneg⟩

theorem E_le {P : Table A B} (r : Extension P) : E P ≤ r.costE :=
  csInf_le (bddBelow_costE P) ⟨r, rfl⟩

theorem T_le {P : Table A B} (r : Extension P) : T P ≤ r.costT :=
  csInf_le (bddBelow_costT P) ⟨r, rfl⟩

theorem E_nonneg (P : Table A B) : 0 ≤ E P := by
  by_cases h : Nonempty (Extension P)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨r, rfl⟩; exact r.costE_nonneg)
  · rw [E, Set.range_eq_empty_iff.2 (not_nonempty_iff.1 h), Real.sInf_empty]

theorem T_nonneg (P : Table A B) : 0 ≤ T P := by
  by_cases h : Nonempty (Extension P)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨r, rfl⟩; exact r.costT_nonneg)
  · rw [T, Set.range_eq_empty_iff.2 (not_nonempty_iff.1 h), Real.sInf_empty]

theorem exists_costE_lt {P : Table A B} [Nonempty (Extension P)] {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Extension P, r.costE < E P + ε := by
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (E P) hε)
  exact ⟨r, hr⟩

theorem exists_costT_lt {P : Table A B} [Nonempty (Extension P)] {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Extension P, r.costT < T P + ε := by
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (T P) hε)
  exact ⟨r, hr⟩

theorem nonempty_extension [Fintype A] [Fintype B] {P : Table A B} (hP : IsLaw P) :
    Nonempty (Extension P) :=
  ⟨Extension.base P hP⟩

theorem le_E {P : Table A B} [Nonempty (Extension P)] {c : ℝ}
    (h : ∀ r : Extension P, c ≤ r.costE) : c ≤ E P :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨r, rfl⟩; exact h r)

theorem le_T {P : Table A B} [Nonempty (Extension P)] {c : ℝ}
    (h : ∀ r : Extension P, c ≤ r.costT) : c ≤ T P :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨r, rfl⟩; exact h r)

theorem E_le_of_forall {P : Table A B} [Nonempty (Extension P)] {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → E P ≤ c + ε) : E P ≤ c :=
  le_of_forall_pos_le_add h

theorem law_map_equiv {P : Table A B} (r : Extension P) (e₁ : A ≃ A') (e₂ : B ≃ B')
    (z : A' × B') :
    law r.μ (fun i => (e₁ (r.X i), e₂ (r.Y i))) z = P (e₁.symm z.1, e₂.symm z.2) := by
  have hm := congrFun r.marginal (e₁.symm z.1, e₂.symm z.2)
  rw [← hm, law_def, law_def]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
  rw [← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply]

def Extension.map {P : Table A B} {Q : Table A' B'} (r : Extension P) (e₁ : A ≃ A')
    (e₂ : B ≃ B') (h : ∀ z, Q z = P (e₁.symm z.1, e₂.symm z.2)) : Extension Q where
  Ω := r.Ω
  μ := r.μ
  isLaw := r.isLaw
  X := fun i => e₁ (r.X i)
  Y := fun i => e₂ (r.Y i)
  C := r.C
  D := r.D
  marginal := by
    funext z
    rw [law_map_equiv, h]

section Map

variable {P : Table A B} {Q : Table A' B'} (r : Extension P) (e₁ : A ≃ A') (e₂ : B ≃ B')
  (h : ∀ z, Q z = P (e₁.symm z.1, e₂.symm z.2))

theorem Extension.map_costE : (r.map e₁ e₂ h).costE = r.costE :=
  costEOf_comp_source r.isLaw.1 r.X r.Y r.C e₁.injective e₂.injective

theorem Extension.map_costT : (r.map e₁ e₂ h).costT = r.costT :=
  costTOf_comp_source r.isLaw.1 r.X r.Y r.C r.D e₁.injective e₂.injective

theorem Extension.map_cardC : (r.map e₁ e₂ h).cardC = r.cardC := rfl

theorem Extension.map_cardD : (r.map e₁ e₂ h).cardD = r.cardD := rfl

end Map

theorem costE_range_congr {P : Table A B} {Q : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, Q z = P (e₁.symm z.1, e₂.symm z.2)) :
    (Set.range fun r : Extension Q => r.costE) = Set.range fun r : Extension P => r.costE := by
  have h' : ∀ z, P z = Q (e₁.symm.symm z.1, e₂.symm.symm z.2) := fun z => by
    rw [h]
    simp
  ext c
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.map e₁.symm e₂.symm h', r.map_costE _ _ _⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.map e₁ e₂ h, r.map_costE _ _ _⟩

theorem costT_range_congr {P : Table A B} {Q : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, Q z = P (e₁.symm z.1, e₂.symm z.2)) :
    (Set.range fun r : Extension Q => r.costT) = Set.range fun r : Extension P => r.costT := by
  have h' : ∀ z, P z = Q (e₁.symm.symm z.1, e₂.symm.symm z.2) := fun z => by
    rw [h]
    simp
  ext c
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.map e₁.symm e₂.symm h', r.map_costT _ _ _⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.map e₁ e₂ h, r.map_costT _ _ _⟩

theorem E_congr {P : Table A B} {Q : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, Q z = P (e₁.symm z.1, e₂.symm z.2)) : E Q = E P := by
  rw [E, E, costE_range_congr e₁ e₂ h]

theorem T_congr {P : Table A B} {Q : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, Q z = P (e₁.symm z.1, e₂.symm z.2)) : T Q = T P := by
  rw [T, T, costT_range_congr e₁ e₂ h]

end B0184
