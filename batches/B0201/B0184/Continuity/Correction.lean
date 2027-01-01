module

public import B0184.Continuity.Coupling
public import B0184.Continuity.Distance

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

variable [Fintype B] {P Q : Table A B}

theorem conditional_info_continuity (hμ : IsLaw μ) (X Y : Ω → A × B) (C : Ω → U)
    {t : ℝ} (ht : errorProbability μ X Y ≤ t) :
    |condMutualInfo μ (fun i => (X i).1) (fun i => (X i).2) C -
      condMutualInfo μ (fun i => (Y i).1) (fun i => (Y i).2) C| ≤
      3 * entropyModulus (Fintype.card (A × B)) t := by
  obtain ⟨i, _⟩ := exists_pos_of_isLaw hμ
  have ha : Nonempty A := ⟨(X i).1⟩
  have hb : Nonempty B := ⟨(X i).2⟩
  have hc : Fintype.card A ≤ Fintype.card (A × B) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hd : Fintype.card B ≤ Fintype.card (A × B) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hx := entropy_continuity hμ _ _ C hc ((errorProbability_map hμ X Y Prod.fst).trans ht)
  have hy := entropy_continuity hμ _ _ C hd ((errorProbability_map hμ X Y Prod.snd).trans ht)
  have hz := entropy_continuity hμ X Y C le_rfl ht
  have e : ∀ F : Ω → A × B, entropy μ (fun i => ((F i).1, (F i).2, C i)) =
      entropy μ (fun i => (F i, C i)) := by
    intro F
    exact entropy_congr hμ.1 fun _ _ _ _ => by simp [Prod.ext_iff, and_assoc]
  simp only [condMutualInfo, e]
  rw [abs_le] at hx hy hz ⊢
  constructor <;> linarith

def Extension.correct (r : Extension P) (hQ : IsLaw Q) : Extension Q where
  Ω := r.Ω × (A × B)
  μ := corrected r.μ (fun i => (r.X i, r.Y i)) Q
  isLaw := isLaw_corrected r.isLaw _ hQ
  X := fun z => z.2.1
  Y := fun z => z.2.2
  C := fun z => r.C z.1
  D := fun z => r.D z.1
  marginal := corrected_snd r.isLaw _ hQ

theorem corrected_cmi (r : Extension P) (hQ : IsLaw Q) (C : r.Ω → ℕ)
    {t : ℝ} (ht : tv P Q ≤ t) :
    condMutualInfo (r.correct hQ).μ (r.correct hQ).X (r.correct hQ).Y (fun z => C z.1) ≤
      condMutualInfo r.μ r.X r.Y C + 3 * entropyModulus (cellCount P) t := by
  let Z := fun i => (r.X i, r.Y i)
  have hh := conditional_info_continuity (isLaw_corrected r.isLaw Z hQ)
    (fun z => Z z.1) Prod.snd (fun z => C z.1)
    (show errorProbability _ _ _ ≤ t by rw [corrected_error r.isLaw Z hQ, r.marginal]; exact ht)
  have he : condMutualInfo (corrected r.μ Z Q) (fun z => r.X z.1) (fun z => r.Y z.1)
      (fun z => C z.1) = condMutualInfo r.μ r.X r.Y C := by
    rw [condMutualInfo, condMutualInfo,
      corrected_entropy r.isLaw Z hQ (fun i => (r.X i, C i)),
      corrected_entropy r.isLaw Z hQ (fun i => (r.Y i, C i)),
      corrected_entropy r.isLaw Z hQ C,
      corrected_entropy r.isLaw Z hQ (fun i => (r.X i, r.Y i, C i))]
  change |condMutualInfo (corrected r.μ Z Q) (fun z => r.X z.1) (fun z => r.Y z.1)
      (fun z => C z.1) - condMutualInfo (r.correct hQ).μ (r.correct hQ).X
        (r.correct hQ).Y (fun z => C z.1)| ≤ 3 * entropyModulus (cellCount P) t at hh
  rw [he, abs_le] at hh
  linarith

theorem corrected_cost (r : Extension P) (hQ : IsLaw Q)
    {t : ℝ} (ht : tv P Q ≤ t) :
    (r.correct hQ).costT ≤ r.costT + 6 * entropyModulus (cellCount P) t := by
  have he : mutualInfo (r.correct hQ).μ (r.correct hQ).C (r.correct hQ).D =
      mutualInfo r.μ r.C r.D := by
    let Z := fun i => (r.X i, r.Y i)
    change mutualInfo (corrected r.μ Z Q) (fun z => r.C z.1) (fun z => r.D z.1) = _
    rw [mutualInfo, mutualInfo, corrected_entropy r.isLaw Z hQ r.C,
      corrected_entropy r.isLaw Z hQ r.D,
      corrected_entropy r.isLaw Z hQ (fun i => (r.C i, r.D i))]
  have hc := corrected_cmi r hQ r.C ht
  have hd := corrected_cmi r hQ r.D ht
  unfold Extension.costT
  rw [he]
  linarith!

theorem T_continuity_le (hp : IsLaw P) (hq : IsLaw Q) {t : ℝ} (ht : tv P Q ≤ t) :
    T Q ≤ T P + 6 * entropyModulus (cellCount P) t := by
  have := nonempty_extension hp
  rw [← sub_le_iff_le_add]
  exact le_T fun r => sub_le_iff_le_add.mpr ((T_le _).trans (corrected_cost r hq ht))

end B0184
