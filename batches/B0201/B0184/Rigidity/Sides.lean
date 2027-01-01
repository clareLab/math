module

public import B0184.Rigidity.Hybrid
public import B0184.Rigidity.Perturb

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B}

def rowChannel (P : Table A B) (K : A × B → V → ℝ) (x : A) (w : V) : ℝ :=
  if 0 < ∑ y, P (x, y) then (∑ y, P (x, y) * K (x, y) w) / ∑ y, P (x, y)
  else 1 / (Fintype.card V : ℝ)

theorem channelData_of_lower (hP : IsLaw P) {K : A × B → V → ℝ} (hK : IsChannel K) {κ : ℝ}
    (hκ : 0 < κ) (hl : ∀ z w, 0 < P z → κ ≤ K z w) : ChannelData P K (rowChannel P K) κ := by
  obtain ⟨z₀, -⟩ := exists_pos_of_isLaw hP
  have hV : 0 < (Fintype.card V : ℝ) := by
    have : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := (hK z₀).2
      simp at this
    exact_mod_cast Fintype.card_pos
  refine ⟨hK, fun x => ?_, fun x w => ?_, fun z w hz h0 => ?_, fun z w hz _ => hl z w hz, hκ⟩
  · unfold rowChannel
    split_ifs with hx
    · refine ⟨fun w => div_nonneg (sum_nonneg fun y _ => mul_nonneg (hP.1 _) ((hK _).1 w))
        hx.le, ?_⟩
      rw [← sum_div, sum_comm]
      simp only [← mul_sum, (hK _).2, mul_one]
      exact div_self hx.ne'
    · refine ⟨fun _ => by positivity, ?_⟩
      rw [sum_const, card_univ, nsmul_eq_mul]
      field_simp
  · unfold rowChannel
    split_ifs with hx
    · field_simp
    · have h0 : ∑ y, P (x, y) = 0 :=
        le_antisymm (not_lt.mp hx) (sum_nonneg fun y _ => hP.1 _)
      have he := (sum_eq_zero_iff_of_nonneg fun y _ => hP.1 (x, y)).mp h0
      rw [h0, zero_mul]
      exact sum_eq_zero fun y hy => by rw [he y hy, zero_mul]
  · exact absurd h0 (lt_of_lt_of_le hκ (hl z w hz)).ne'

theorem costEOf_symm {Ω α β γ : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → α)
    (Y : Ω → β) (W : Ω → γ) : costEOf μ X Y W = costEOf μ Y X W := by
  simp only [costEOf]
  rw [condInfo_comm hμ X Y W]
  ring

theorem costEOf_transpose {Q : Table A B} (hQ : IsLaw Q) {L : A × B → V → ℝ} (hL : IsChannel L) :
    costEOf (channelWeight (transpose Q) fun z => L (z.2, z.1)) (fun ω => ω.1.1)
        (fun ω => ω.1.2) (fun ω => ω.2) =
      costEOf (channelWeight Q L) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) := by
  have hT : IsLaw (transpose Q) := by
    refine ⟨fun z => hQ.1 _, ?_⟩
    rw [← hQ.2]
    exact Fintype.sum_equiv (Equiv.prodComm B A) _ _ fun _ => rfl
  have hL' : IsChannel (fun z : B × A => L (z.2, z.1)) := fun z => hL _
  have hμ := isLaw_channelWeight hT hL'
  have hν := isLaw_channelWeight hQ hL
  have hl : ∀ t, law (channelWeight (transpose Q) fun z => L (z.2, z.1))
      (fun ω => ((ω.1.2, ω.1.1), ω.2)) t = law (channelWeight Q L) id t := by
    rintro ⟨⟨x, y⟩, w⟩
    rw [law_eq_of_iff _ (g := id) (b := ((y, x), w)) fun ω => by
      simp only [id, Prod.ext_iff]
      tauto, law_id, law_id]
    rfl
  rw [costEOf_symm hμ]
  exact costEOf_eq_of_law hμ hν (fun ω => ((ω.1.2, ω.1.1), ω.2)) id hl

def columnPerturbed (P : Table A B) (K : A × B → V → ℝ) (t : B → V → ℝ) (v : ℝ) :
    A × B → V → ℝ :=
  fun z w => if 0 < P z then K z w + v * (K z w - t z.2 w) else K z w

omit [Fintype A] [Fintype B] [Fintype V] in
theorem columnPerturbed_eq (K : A × B → V → ℝ) (t : B → V → ℝ) (v : ℝ) :
    columnPerturbed P K t v =
      fun z => perturbed (transpose P) (fun z => K (z.2, z.1)) t v (z.2, z.1) := rfl

structure FullChannel (P : Table A B) (K : A × B → V → ℝ) (κ : ℝ) : Prop where
  channel : IsChannel K
  pos : 0 < κ
  lower : ∀ z w, 0 < P z → κ ≤ K z w
  optimal : costEOf (channelWeight P K) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) = E P

def columnChannel (P : Table A B) (K : A × B → V → ℝ) : B → V → ℝ :=
  rowChannel (transpose P) fun z => K (z.2, z.1)

variable {K : A × B → V → ℝ} {κ : ℝ}

theorem FullChannel.rowData (hP : IsLaw P) (h : FullChannel P K κ) :
    ChannelData P K (rowChannel P K) κ :=
  channelData_of_lower hP h.channel h.pos h.lower

theorem isLaw_transpose (hP : IsLaw P) : IsLaw (transpose P) := by
  refine ⟨fun z => hP.1 _, ?_⟩
  rw [← hP.2]
  exact Fintype.sum_equiv (Equiv.prodComm B A) _ _ fun _ => rfl

theorem FullChannel.columnData (hP : IsLaw P) (h : FullChannel P K κ) :
    ChannelData (transpose P) (fun z => K (z.2, z.1)) (columnChannel P K) κ :=
  channelData_of_lower (isLaw_transpose hP) (fun _ => h.channel _) h.pos
    fun _ w hz => h.lower _ w hz

theorem FullChannel.row_cost (hP : IsLaw P) (h : FullChannel P K κ) {v : ℝ}
    (hv : |v| ≤ κ / 2) :
    costEOf (channelWeight P (perturbed P K (rowChannel P K) v)) (fun ω => ω.1.1)
        (fun ω => ω.1.2) (fun ω => ω.2) ≤ E P + 12 * v ^ 2 / κ := by
  have d := h.rowData hP
  have hvm : |-v| ≤ κ / 2 := by rwa [abs_neg]
  have hopt := E_le_channel hP (d.perturbed_channel hvm)
  rw [← h.optimal] at hopt ⊢
  exact d.cost_perturbed hP hv hopt

theorem FullChannel.column_channel (hP : IsLaw P) (h : FullChannel P K κ) {v : ℝ}
    (hv : |v| ≤ κ / 2) : IsChannel (columnPerturbed P K (columnChannel P K) v) := fun z =>
  (h.columnData hP).perturbed_channel hv (z.2, z.1)

theorem FullChannel.column_cost (hP : IsLaw P) (h : FullChannel P K κ) {v : ℝ}
    (hv : |v| ≤ κ / 2) :
    costEOf (channelWeight P (columnPerturbed P K (columnChannel P K) v)) (fun ω => ω.1.1)
        (fun ω => ω.1.2) (fun ω => ω.2) ≤ E P + 12 * v ^ 2 / κ := by
  have d := h.columnData hP
  have hT := isLaw_transpose hP
  have hvm : |-v| ≤ κ / 2 := by rwa [abs_neg]
  have e1 : ∀ u : ℝ, |u| ≤ κ / 2 →
      costEOf (channelWeight P (columnPerturbed P K (columnChannel P K) u)) (fun ω => ω.1.1)
        (fun ω => ω.1.2) (fun ω => ω.2) =
      costEOf (channelWeight (transpose P)
          (perturbed (transpose P) (fun z => K (z.2, z.1)) (columnChannel P K) u))
        (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) := by
    intro u hu
    have hw : channelWeight P (columnPerturbed P K (columnChannel P K) u) =
        channelWeight (transpose (transpose P)) fun z =>
          perturbed (transpose P) (fun z => K (z.2, z.1)) (columnChannel P K) u (z.2, z.1) := by
      funext ω
      rfl
    rw [hw]
    exact costEOf_transpose (Q := transpose P) hT (d.perturbed_channel hu)
  have e0 : costEOf (channelWeight (transpose P) fun z => K (z.2, z.1)) (fun ω => ω.1.1)
      (fun ω => ω.1.2) (fun ω => ω.2) = E P := (costEOf_transpose hP h.channel).trans h.optimal
  have hopt := E_le_channel hP (h.column_channel hP hvm)
  rw [e1 (-v) hvm, ← e0] at hopt
  rw [e1 v hv, ← e0]
  exact d.cost_perturbed hT hv hopt

theorem FullChannel.row_thinning (hP : IsLaw P) (h : FullChannel P K κ) {v : ℝ} (hv0 : 0 < v)
    (hv : v ≤ κ / 2) :
    ThinningData P Prod.fst K (perturbed P K (rowChannel P K) v) (rowChannel P K)
      (1 / (1 + v)) := by
  have d := h.rowData hP
  have hva : |v| ≤ κ / 2 := by rwa [abs_of_pos hv0]
  refine ⟨h.channel, d.perturbed_channel hva, d.side,
    ⟨div_nonneg zero_le_one (by linarith), ?_⟩, fun z hz w => ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · have h1v : (1 : ℝ) + v ≠ 0 := (by linarith : (0 : ℝ) < 1 + v).ne'
    simp only [perturbed, hz, ↓reduceIte]
    field_simp
    ring

theorem FullChannel.column_thinning (hP : IsLaw P) (h : FullChannel P K κ) {v : ℝ}
    (hv0 : 0 < v) (hv : v ≤ κ / 2) :
    ThinningData P Prod.snd K (columnPerturbed P K (columnChannel P K) v) (columnChannel P K)
      (1 / (1 + v)) := by
  have d := h.columnData hP
  have hva : |v| ≤ κ / 2 := by rwa [abs_of_pos hv0]
  refine ⟨h.channel, h.column_channel hP hva, d.side,
    ⟨div_nonneg zero_le_one (by linarith), ?_⟩, fun z hz w => ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · have h1v : (1 : ℝ) + v ≠ 0 := (by linarith : (0 : ℝ) < 1 + v).ne'
    simp only [columnPerturbed, hz, ↓reduceIte]
    field_simp
    ring

end B0184
