module

public import B0184.Rigidity.Local

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]

theorem law_YW (μ : (A × B) × V → ℝ) (y : B) (w : V) :
    law μ (fun ω => (ω.1.2, ω.2)) (y, w) = ∑ x, μ ((x, y), w) := by
  rw [law_def, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single y]
  · rw [sum_eq_single w]
    · simp
    · intro v _ hv
      simp [hv]
    · intro h
      exact absurd (mem_univ w) h
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (mem_univ y) h

variable {P : Table A B} {m : ℕ} (r : Extension (power P (m + 1))) {K : A × B → V → ℝ}

omit [Fintype A] [Fintype B] in
theorem coord_markov (hK : IsChannel K) (C : r.Ω → ℕ) (i : Fin (m + 1)) (v₀ : V)
    (u : ℕ × ({j // j ≠ i} → V)) (z : A × B) (w : V) :
    law (blockLaw r K) (fun ω => ((C ω.1, rest i ω.2), source r ω.1 i, ω.2 i)) (u, z, w) =
      law (blockLaw r K) (fun ω => ((C ω.1, rest i ω.2), source r ω.1 i)) (u, z) * K z w := by
  have e1 : law (blockLaw r K) (fun ω => ((C ω.1, rest i ω.2), source r ω.1 i, ω.2 i))
      (u, z, w) = law (attach r.μ (source r) fun _ => K)
        (fun ω => ((C ω.1, source r ω.1 i), (ω.2 i, rest i ω.2))) ((u.1, z), (w, u.2)) :=
    law_eq_of_iff _ fun ω => by simp only [Prod.ext_iff]; tauto
  have e2 : law (blockLaw r K) (fun ω => ((C ω.1, rest i ω.2), source r ω.1 i)) (u, z) =
      law (attach r.μ (source r) fun _ => K)
        (fun ω => ((C ω.1, source r ω.1 i), rest i ω.2)) ((u.1, z), u.2) :=
    law_eq_of_iff _ fun ω => by simp only [Prod.ext_iff]; tauto
  rw [e1, e2, law_attach r.μ (source r) _ (fun ω => (C ω, source r ω i))
      (fun x => (x i, rest i x)),
    law_attach r.μ (source r) _ (fun ω => (C ω, source r ω i)) (rest i), sum_mul]
  refine sum_congr rfl fun ω hω => ?_
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω
  have h1 := law_productLaw_ignore (fun j => K (source r ω j)) i v₀ (fun v => v) (rest i)
    (ignores_rest i) w u.2
  have h2 := law_productLaw_ignore_single (q := fun j => K (source r ω j)) i (hK _) v₀ (rest i)
    (ignores_rest i) u.2
  have h3 : law (K (source r ω i)) (fun v => v) w = K (source r ω i) w := law_id _ _
  rw [h3, hω.2] at h1
  rw [h1, h2]
  ring

theorem coord_law (hP : IsLaw P) (hK : IsChannel K) (i : Fin (m + 1)) {γ : Type}
    (φ : (A × B) × V → γ) (c : γ) :
    law (blockLaw r K) (fun ω => φ (source r ω.1 i, ω.2 i)) c = law (channelWeight P K) φ c := by
  have h := law_attach_zipped_comp hP (law_source_power r) (fun _ a => hK a) r.isLaw.1
    (fun x => φ (x i)) c
  rw [law_productLaw_coord (fun _ => isLaw_channelWeight hP hK) i φ c] at h
  exact h

theorem row_posterior (hP : IsLaw P) {κ : ℝ} (h : FullChannel P K κ) (i : Fin (m + 1))
    {ω : r.Ω × (Fin (m + 1) → V)} (hω : 0 < blockLaw r K ω) (w : V) :
    rowChannel P K (source r ω.1 i).1 w =
      posterior (blockLaw r K) (fun ω => ω.2 i) (fun ω => (source r ω.1 i).1) ω w := by
  have hν := isLaw_blockLaw r h.channel
  unfold posterior
  rw [law_given]
  set x := (source r ω.1 i).1
  have hx : law (blockLaw r K) (fun ω => (source r ω.1 i).1) x = ∑ y, P (x, y) := by
    rw [coord_law r hP h.channel i (fun p => p.1.1) x, law_channelWeight_fst h.channel Prod.fst x,
      law_fst_prod]
  have hxw : law (blockLaw r K) (fun ω' => ((source r ω'.1 i).1, ω'.2 i)) (x, w) =
      ∑ y, P (x, y) * K (x, y) w := by
    rw [coord_law r hP h.channel i (fun p => (p.1.1, p.2)) (x, w), law_XW]
    rfl
  have hpos : 0 < ∑ y, P (x, y) := by
    rw [← hx]
    exact law_pos hν.1 _ hω
  rw [hx, hxw, (h.rowData hP).marginal x w]
  field_simp

theorem column_posterior (hP : IsLaw P) {κ : ℝ} (h : FullChannel P K κ) (i : Fin (m + 1))
    {ω : r.Ω × (Fin (m + 1) → V)} (hω : 0 < blockLaw r K ω) (w : V) :
    columnChannel P K (source r ω.1 i).2 w =
      posterior (blockLaw r K) (fun ω => ω.2 i) (fun ω => (source r ω.1 i).2) ω w := by
  have hν := isLaw_blockLaw r h.channel
  unfold posterior
  rw [law_given]
  set y := (source r ω.1 i).2
  have hy : law (blockLaw r K) (fun ω => (source r ω.1 i).2) y = ∑ x, P (x, y) := by
    rw [coord_law r hP h.channel i (fun p => p.1.2) y, law_channelWeight_fst h.channel Prod.snd y,
      law_snd_prod]
  have hyw : law (blockLaw r K) (fun ω' => ((source r ω'.1 i).2, ω'.2 i)) (y, w) =
      ∑ x, P (x, y) * K (x, y) w := by
    rw [coord_law r hP h.channel i (fun p => (p.1.2, p.2)) (y, w), law_YW]
    rfl
  have hpos : 0 < ∑ x, P (x, y) := by
    rw [← hy]
    exact law_pos hν.1 _ hω
  have hm := (h.columnData hP).marginal y w
  rw [hy, hyw]
  change ∑ x, P (x, y) * K (x, y) w = (∑ x, P (x, y)) * columnChannel P K y w at hm
  rw [hm]
  field_simp

theorem rowChannel_lower {κ : ℝ} (hl : ∀ z w, 0 < P z → κ ≤ K z w) (hP : IsLaw P) {x : A}
    (hx : 0 < ∑ y, P (x, y)) (w : V) : κ ≤ rowChannel P K x w := by
  unfold rowChannel
  simp only [hx, ↓reduceIte]
  rw [le_div_iff₀ hx, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rcases (hP.1 (x, y)).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hl _ w h0) h0.le

theorem label_normalizer (hP : IsLaw P) {κ : ℝ} (h : FullChannel P K κ) {z : A × B}
    (hz : 0 < P z) :
    0 < ∑ u, rowChannel P K z.1 u * columnChannel P K z.2 u / K z u := by
  obtain ⟨u₀, -⟩ := exists_pos_of_isLaw (h.channel z)
  have hx : 0 < ∑ y, P (z.1, y) :=
    lt_of_lt_of_le hz (single_le_sum (f := fun y => P (z.1, y)) (fun _ _ => hP.1 _) (mem_univ _))
  have hy : 0 < ∑ x, transpose P (z.2, x) :=
    lt_of_lt_of_le hz (single_le_sum (f := fun x => transpose P (z.2, x)) (fun _ _ => hP.1 _)
      (mem_univ z.1))
  have hc : ∀ u, κ ≤ columnChannel P K z.2 u := fun u =>
    rowChannel_lower (P := transpose P) (K := fun z => K (z.2, z.1))
      (fun _ w hz => h.lower _ w hz) (isLaw_transpose hP) hy u
  exact sum_pos (fun u _ => div_pos (mul_pos
    (lt_of_lt_of_le h.pos (rowChannel_lower h.lower hP hx u)) (lt_of_lt_of_le h.pos (hc u)))
    (lt_of_lt_of_le h.pos (h.lower z u hz))) ⟨u₀, mem_univ _⟩

end B0184
