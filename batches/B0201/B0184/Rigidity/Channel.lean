module

public import B0184.Rigidity.Terms
public import B0184.FourCycle.Construction

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Entropies

variable {Ω α β γ : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem costEOf_eq_entropies (hμ : IsLaw μ) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) :
    costEOf μ X Y W = 2 * entropy μ (fun i => (X i, W i)) + 2 * entropy μ (fun i => (Y i, W i)) -
      3 * entropy μ (fun i => (X i, Y i, W i)) - entropy μ W +
      2 * entropy μ (fun i => (X i, Y i)) - entropy μ X - entropy μ Y := by
  have e1 : entropy μ (fun i => (W i, Y i)) = entropy μ (fun i => (Y i, W i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy μ (fun i => (W i, X i)) = entropy μ (fun i => (X i, W i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e3 : entropy μ (fun i => (W i, X i, Y i)) = entropy μ (fun i => (X i, Y i, W i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e4 : entropy μ (fun i => (W i, Y i, X i)) = entropy μ (fun i => (X i, Y i, W i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e5 : entropy μ (fun i => (Y i, X i)) = entropy μ (fun i => (X i, Y i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  simp only [costEOf, condMutualInfo]
  rw [e1, e2, e3, e4, e5]
  ring

theorem law_add_smul (a b : ℝ) (μ ν : Ω → ℝ) (f : Ω → α) (x : α) :
    law (fun i => a * μ i + b * ν i) f x = a * law μ f x + b * law ν f x := by
  simp only [law_def, sum_add_distrib, mul_sum]

end Entropies

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]

def IsChannel (κ : A × B → V → ℝ) : Prop := ∀ z, IsLaw (κ z)

def channelWeight (Q : Table A B) (κ : A × B → V → ℝ) (ω : (A × B) × V) : ℝ :=
  Q ω.1 * κ ω.1 ω.2

theorem isLaw_channelWeight {Q : Table A B} (hQ : IsLaw Q) {κ : A × B → V → ℝ}
    (hκ : IsChannel κ) : IsLaw (channelWeight Q κ) := by
  refine ⟨fun ω => mul_nonneg (hQ.1 _) ((hκ ω.1).1 _), ?_⟩
  unfold channelWeight
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, (hκ _).2, mul_one]
  exact hQ.2

theorem law_channelWeight_source {Q : Table A B} {κ : A × B → V → ℝ} (hκ : IsChannel κ) :
    law (channelWeight Q κ) (fun ω => (ω.1.1, ω.1.2)) = Q := by
  funext z
  change law (channelWeight Q κ) Prod.fst z = Q z
  rw [law_fst_prod]
  unfold channelWeight
  simp only [← mul_sum, (hκ z).2, mul_one]

def channelExtension {Q : Table A B} (hQ : IsLaw Q) {κ : A × B → V → ℝ} (hκ : IsChannel κ) :
    Extension Q :=
  Extension.ofRecords Q (channelWeight Q κ) (isLaw_channelWeight hQ hκ) (fun ω => ω.1.1)
    (fun ω => ω.1.2) (fun ω => ω.2) (fun _ => ()) (law_channelWeight_source hκ)

theorem channelExtension_costE {Q : Table A B} (hQ : IsLaw Q) {κ : A × B → V → ℝ}
    (hκ : IsChannel κ) : (channelExtension hQ hκ).costE =
      costEOf (channelWeight Q κ) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) :=
  Extension.ofRecords_costE

theorem E_le_channel {Q : Table A B} (hQ : IsLaw Q) {κ : A × B → V → ℝ} (hκ : IsChannel κ) :
    E Q ≤ costEOf (channelWeight Q κ) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) :=
  (E_le (channelExtension hQ hκ)).trans_eq (channelExtension_costE hQ hκ)

omit [Fintype A] [Fintype B] [Fintype V] in
theorem channelWeight_affine (Q : Table A B) (a b : ℝ) (κ κ' : A × B → V → ℝ) :
    channelWeight Q (fun z w => a * κ z w + b * κ' z w) =
      fun ω => a * channelWeight Q κ ω + b * channelWeight Q κ' ω := by
  funext ω
  unfold channelWeight
  ring

end B0184
