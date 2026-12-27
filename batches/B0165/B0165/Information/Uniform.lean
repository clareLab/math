module

public import B0165.Information.Basic

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω L R S V : Type} [Fintype Ω]

theorem law_comp [Fintype S] (μ : Ω → ℝ) (f : Ω → S) (g : S → V) (v : V) :
    law μ (fun ω => g (f ω)) v = ∑ s ∈ univ.filter (fun s => g s = v), law μ f s := by
  unfold law
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => g (f ω) = v)
    (t := univ.filter fun s => g s = v) (g := f)]
  · refine sum_congr rfl fun s hs => sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨h ▸ hs, h⟩
  · intro ω hω
    simpa using hω

theorem entropy_eq_of_law_eq {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (c : ℝ)
    (h : ∀ ω, 0 < μ ω → law μ f (f ω) = c) : entropy μ f = -log c := by
  rw [entropy_eq hμ.1]
  calc ∑ ω, μ ω * -log (law μ f (f ω)) = ∑ ω, μ ω * -log c := by
        refine sum_congr rfl fun ω _ => ?_
        rcases (hμ.1 ω).eq_or_lt with h0 | h0
        · simp [← h0]
        · rw [h ω h0]
    _ = -log c := by rw [← sum_mul, hμ.2, one_mul]

theorem entropy_comp_eq {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S) (g : S → V) :
    entropy μ (fun ω => (f ω, g (f ω))) = entropy μ f :=
  entropy_congr hμ fun ω ω' _ _ => by
    constructor
    · intro h
      exact (Prod.mk.injEq _ _ _ _ ▸ h).1
    · intro h
      rw [h]

variable [Fintype L] [Fintype R]

theorem edgeCount_eq_sum (E : L → R → Prop) :
    (edgeCount E : ℝ) = ∑ x, ((univ.filter (E x)).card : ℝ) := by
  unfold edgeCount
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter, Nat.cast_sum]

theorem edgeCount_of_isBiregular {E : L → R → Prop} {d₁ d₂ : ℕ} (h : IsBiregular E d₁ d₂) :
    (edgeCount E : ℝ) = Fintype.card L * d₁ := by
  rw [edgeCount_eq_sum]
  simp [h.1]

theorem edgeCount_of_isBiregular' {E : L → R → Prop} {d₁ d₂ : ℕ} (h : IsBiregular E d₁ d₂) :
    (edgeCount E : ℝ) = Fintype.card R * d₂ := by
  have e : edgeCount E = edgeCount (fun (y : R) (x : L) => E x y) := by
    unfold edgeCount
    exact card_bij (fun p _ => (p.2, p.1)) (by simp) (by
      rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h
      simp [h.1, h.2]) (by
      rintro ⟨a, b⟩ hp
      exact ⟨(b, a), by simpa using hp, rfl⟩)
  rw [e, edgeCount_eq_sum]
  simp [h.2]

variable {E : L → R → Prop} {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}

theorem IsUniformEdge.law_pair (hE : IsUniformEdge E μ X Y) (p : L × R) :
    law μ (fun ω => (X ω, Y ω)) p = if E p.1 p.2 then 1 / (edgeCount E : ℝ) else 0 :=
  hE p.1 p.2

theorem IsUniformEdge.edge (hμ : ∀ ω, 0 ≤ μ ω) (hE : IsUniformEdge E μ X Y) {ω : Ω}
    (hω : 0 < μ ω) : E (X ω) (Y ω) := by
  have h := law_pos hμ (fun ω => (X ω, Y ω)) hω
  rw [hE] at h
  by_contra hc
  rw [ite_eq_right hc] at h
  exact lt_irrefl 0 h

theorem IsUniformEdge.edgeCount_pos (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) :
    0 < edgeCount E := by
  obtain ⟨ω, hω⟩ : ∃ ω, 0 < μ ω := by
    by_contra hc
    simp only [not_exists, not_lt] at hc
    have : ∑ ω, μ ω ≤ 0 := sum_nonpos fun ω _ => hc ω
    linarith [hμ.2]
  have h := law_pos hμ.1 (fun ω => (X ω, Y ω)) hω
  rw [hE, ite_eq_left (hE.edge hμ.1 hω)] at h
  rcases Nat.eq_zero_or_pos (edgeCount E) with h0 | h0
  · simp [h0] at h
  · exact h0

theorem IsUniformEdge.law_comp (hE : IsUniformEdge E μ X Y) (F : L × R → V) (v : V) :
    law μ (fun ω => F (X ω, Y ω)) v =
      ((univ.filter (fun p : L × R => E p.1 p.2 ∧ F p = v)).card : ℝ) / edgeCount E := by
  rw [B0165.law_comp μ (fun ω => (X ω, Y ω)) F v]
  simp_rw [hE.law_pair]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, filter_filter, nsmul_eq_mul]
  have e : (univ.filter fun p : L × R => F p = v ∧ E p.1 p.2) =
      univ.filter fun p : L × R => E p.1 p.2 ∧ F p = v := by
    ext p
    simp [and_comm]
  rw [e]
  ring

theorem IsUniformEdge.entropy_comp (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) (F : L × R → V)
    (N : ℕ) (hN : ∀ x y, E x y →
      (univ.filter (fun p : L × R => E p.1 p.2 ∧ F p = F (x, y))).card = N) :
    entropy μ (fun ω => F (X ω, Y ω)) = log (edgeCount E / N) := by
  rw [entropy_eq_of_law_eq hμ _ ((N : ℝ) / edgeCount E)]
  · rw [← log_inv, inv_div]
  · intro ω hω
    rw [hE.law_comp, hN _ _ (hE.edge hμ.1 hω)]

theorem card_filter_fst (x : L) :
    (univ.filter (fun p : L × R => E p.1 p.2 ∧ p.1 = x)).card = (univ.filter (E x)).card := by
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.2 ▸ hp.1
  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    simp only [mem_filter, mem_univ, true_and] at ha hc
    simp only at h
    rw [ha.2, hc.2, h]
  · intro b hb
    exact ⟨(x, b), by simpa using hb, rfl⟩

theorem card_filter_snd (y : R) :
    (univ.filter (fun p : L × R => E p.1 p.2 ∧ p.2 = y)).card =
      (univ.filter (fun x => E x y)).card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.2 ▸ hp.1
  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    simp only [mem_filter, mem_univ, true_and] at ha hc
    simp only at h
    rw [ha.2, hc.2, h]
  · intro a ha
    exact ⟨(a, y), by simpa using ha, rfl⟩

theorem card_filter_id (x : L) (y : R) (h : E x y) :
    (univ.filter (fun p : L × R => E p.1 p.2 ∧ p = (x, y))).card = 1 := by
  rw [card_eq_one]
  refine ⟨(x, y), ?_⟩
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · exact fun hp => hp.2
  · rintro rfl
    exact ⟨h, rfl⟩

theorem IsUniformEdge.entropy_pair (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) :
    entropy μ (fun ω => (X ω, Y ω)) = log (edgeCount E) := by
  have h := hE.entropy_comp hμ id 1 fun x y hxy => by simpa using card_filter_id x y hxy
  simpa using h

theorem IsUniformEdge.entropy_fst (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) {d₁ d₂ : ℕ}
    (hb : IsBiregular E d₁ d₂) : entropy μ X = log (Fintype.card L) := by
  have h := hE.entropy_comp hμ Prod.fst d₁ fun x _ _ => (card_filter_fst x).trans (hb.1 x)
  have hpos := hE.edgeCount_pos hμ
  rw [edgeCount_of_isBiregular hb] at h
  have hd : (d₁ : ℝ) ≠ 0 := by
    intro h0
    have := edgeCount_of_isBiregular hb
    rw [h0, mul_zero] at this
    exact hpos.ne' (by exact_mod_cast this)
  simpa [mul_div_assoc, div_self hd] using h

theorem IsUniformEdge.entropy_snd (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) {d₁ d₂ : ℕ}
    (hb : IsBiregular E d₁ d₂) : entropy μ Y = log (Fintype.card R) := by
  have h := hE.entropy_comp hμ Prod.snd d₂ fun _ y _ => (card_filter_snd y).trans (hb.2 y)
  have hpos := hE.edgeCount_pos hμ
  rw [edgeCount_of_isBiregular' hb] at h
  have hd : (d₂ : ℝ) ≠ 0 := by
    intro h0
    have := edgeCount_of_isBiregular' hb
    rw [h0, mul_zero] at this
    exact hpos.ne' (by exact_mod_cast this)
  simpa [mul_div_assoc, div_self hd] using h

theorem exists_isUniformEdge (E : L → R → Prop) (h : 0 < edgeCount E) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R),
      IsLaw μ ∧ IsUniformEdge E μ X Y := by
  refine ⟨{p : L × R // E p.1 p.2}, inferInstance, fun _ => 1 / (edgeCount E : ℝ),
    fun ω => ω.1.1, fun ω => ω.1.2, ⟨fun _ => by positivity, ?_⟩, ?_⟩
  · rw [sum_const, card_univ, Fintype.card_subtype, nsmul_eq_mul]
    have : ((univ.filter fun p : L × R => E p.1 p.2).card : ℝ) = edgeCount E := rfl
    rw [this]
    field_simp
  · intro x y
    unfold law
    dsimp only
    rw [sum_const, nsmul_eq_mul]
    split_ifs with hxy
    · have key : ∀ s : Finset {p : L × R // E p.1 p.2}, s = {⟨(x, y), hxy⟩} →
          (s.card : ℝ) * (1 / (edgeCount E : ℝ)) = 1 / (edgeCount E : ℝ) := fun s hs => by
        rw [hs, card_singleton, Nat.cast_one, one_mul]
      apply key
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        exact Subtype.ext h
      · rintro rfl
        rfl
    · have key : ∀ s : Finset {p : L × R // E p.1 p.2}, s = ∅ →
          (s.card : ℝ) * (1 / (edgeCount E : ℝ)) = 0 := fun s hs => by
        rw [hs, card_empty, Nat.cast_zero, zero_mul]
      apply key
      ext ω
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      apply hxy
      have := ω.2
      rw [show ω.1 = (x, y) from h] at this
      exact this

end

end B0165
