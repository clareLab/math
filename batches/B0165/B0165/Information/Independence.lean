module

public import B0165.Information.Uniform

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω S T U : Type} [Fintype Ω]

theorem law_congr_iff (μ : Ω → ℝ) {F : Ω → S} {G : Ω → T} {s : S} {t : T}
    (h : ∀ ω, F ω = s ↔ G ω = t) : law μ F s = law μ G t := by
  unfold law
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  exact h ω

theorem law_eq_zero_of_false (μ : Ω → ℝ) {F : Ω → S} {s : S} (h : ∀ ω, F ω ≠ s) :
    law μ F s = 0 := by
  unfold law
  refine sum_eq_zero fun ω hω => ?_
  simp only [mem_filter, mem_univ, true_and] at hω
  exact absurd hω (h ω)

theorem law_eq_sum_fiber [Fintype T] (μ : Ω → ℝ) (F : Ω → S) (G : Ω → T) (s : S) :
    law μ F s = ∑ t, law μ (fun ω => (F ω, G ω)) (s, t) := by
  simp only [law, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hF : F ω = s
  · rw [ite_eq_left hF, sum_eq_single (G ω)]
    · simp [hF]
    · intro t _ ht
      rw [ite_eq_right]
      simp only [Prod.mk.injEq, not_and]
      exact fun _ h => ht h.symm
    · simp
  · rw [ite_eq_right hF]
    refine (sum_eq_zero fun t _ => ?_).symm
    rw [ite_eq_right]
    simp only [Prod.mk.injEq, not_and]
    exact fun h => absurd h hF

theorem sum_law_middle [Fintype T] (μ : Ω → ℝ) (X : Ω → S) (Y : Ω → T) (A : Ω → U) (x : S)
    (a : U) : ∑ y, law μ (fun ω => (X ω, Y ω, A ω)) (x, y, a) =
      law μ (fun ω => (X ω, A ω)) (x, a) := by
  rw [law_eq_sum_fiber μ (fun ω => (X ω, A ω)) Y]
  refine sum_congr rfl fun y _ => law_congr_iff μ fun ω => ?_
  simp only [Prod.mk.injEq]
  tauto

theorem sum_law_first [Fintype S] (μ : Ω → ℝ) (X : Ω → S) (Y : Ω → T) (A : Ω → U) (y : T)
    (a : U) : ∑ x, law μ (fun ω => (X ω, Y ω, A ω)) (x, y, a) =
      law μ (fun ω => (Y ω, A ω)) (y, a) := by
  rw [law_eq_sum_fiber μ (fun ω => (Y ω, A ω)) X]
  refine sum_congr rfl fun x _ => law_congr_iff μ fun ω => ?_
  simp only [Prod.mk.injEq]
  tauto

theorem sum_law_pair_first [Fintype S] (μ : Ω → ℝ) (X : Ω → S) (A : Ω → U) (a : U) :
    ∑ x, law μ (fun ω => (X ω, A ω)) (x, a) = law μ A a := by
  rw [law_eq_sum_fiber μ A X]
  refine sum_congr rfl fun x _ => law_congr_iff μ fun ω => ?_
  simp only [Prod.mk.injEq]
  tauto

theorem condMutualInfo_eq_zero_of_factor [Fintype S] [Fintype T] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (X : Ω → S) (Y : Ω → T) (A : Ω → U) (f : S → U → ℝ) (h : T → U → ℝ)
    (hfac : ∀ x y a, law μ (fun ω => (X ω, Y ω, A ω)) (x, y, a) = f x a * h y a) :
    condMutualInfo μ X Y A = 0 := by
  rw [condMutualInfo_eq hμ.1]
  refine sum_eq_zero fun ω _ => ?_
  rcases (hμ.1 ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · have hxa : law μ (fun ω => (X ω, A ω)) (X ω, A ω) = f (X ω) (A ω) * ∑ y, h y (A ω) := by
      rw [← sum_law_middle μ X Y A, mul_sum]
      exact sum_congr rfl fun y _ => hfac _ _ _
    have hya : law μ (fun ω => (Y ω, A ω)) (Y ω, A ω) = h (Y ω) (A ω) * ∑ x, f x (A ω) := by
      rw [← sum_law_first μ X Y A, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hfac]
      ring
    have ha : law μ A (A ω) = (∑ x, f x (A ω)) * ∑ y, h y (A ω) := by
      rw [← sum_law_pair_first μ X A, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_law_middle μ X Y A, mul_sum]
      exact sum_congr rfl fun y _ => hfac _ _ _
    have hxya := hfac (X ω) (Y ω) (A ω)
    have p1 : 0 < law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω) := law_pos hμ.1 _ h0
    have p2 : 0 < law μ (fun ω => (X ω, A ω)) (X ω, A ω) := law_pos hμ.1 _ h0
    have p3 : 0 < law μ (fun ω => (Y ω, A ω)) (Y ω, A ω) := law_pos hμ.1 _ h0
    have key : law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω) * law μ A (A ω) =
        law μ (fun ω => (X ω, A ω)) (X ω, A ω) * law μ (fun ω => (Y ω, A ω)) (Y ω, A ω) := by
      rw [hxya, hxa, hya, ha]
      ring
    rw [key, div_self (mul_pos p2 p3).ne', log_one, mul_zero]

theorem mutualInfo_comp_le {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → S) (Y : Ω → T) (φ : S → U) :
    mutualInfo μ (fun ω => φ (X ω)) Y ≤ mutualInfo μ X Y := by
  have h := condMutualInfo_nonneg hμ X Y (fun ω => φ (X ω))
  have e1 : entropy μ (fun ω => (X ω, φ (X ω))) = entropy μ X := entropy_comp_eq hμ.1 X φ
  have e2 : entropy μ (fun ω => (X ω, Y ω, φ (X ω))) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_congr hμ.1 fun ω ω' _ _ => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by rw [h1]⟩
  have e3 : entropy μ (fun ω => (Y ω, φ (X ω))) = entropy μ (fun ω => (φ (X ω), Y ω)) :=
    entropy_congr hμ.1 fun ω ω' _ _ => by
      simp only [Prod.mk.injEq]
      tauto
  unfold condMutualInfo at h
  unfold mutualInfo
  rw [e1, e2, e3] at h
  linarith

theorem mutualInfo_comm {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → S) (Y : Ω → T) :
    mutualInfo μ X Y = mutualInfo μ Y X := by
  unfold mutualInfo
  rw [entropy_congr hμ (f := fun ω => (X ω, Y ω)) (g := fun ω => (Y ω, X ω))
    fun ω ω' _ _ => by simp only [Prod.mk.injEq]; tauto]
  ring

theorem mutualInfo_comp_comp_le {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → S) (Y : Ω → T)
    (φ : S → U) {W : Type} (ψ : T → W) :
    mutualInfo μ (fun ω => φ (X ω)) (fun ω => ψ (Y ω)) ≤ mutualInfo μ X Y := by
  refine (mutualInfo_comp_le hμ X (fun ω => ψ (Y ω)) φ).trans ?_
  rw [mutualInfo_comm hμ.1, mutualInfo_comm hμ.1 X Y]
  exact mutualInfo_comp_le hμ Y X ψ

theorem mutualInfo_eq_chain {μ : Ω → ℝ} (hμ : IsLaw μ) {W₁ W₂ : Type} (A : Ω → S) (B : Ω → T)
    (φ : S → W₁) (ψ : T → W₂) :
    mutualInfo μ A B = mutualInfo μ (fun ω => φ (A ω)) (fun ω => ψ (B ω)) +
      condMutualInfo μ A (fun ω => ψ (B ω)) (fun ω => φ (A ω)) +
      condMutualInfo μ A B (fun ω => ψ (B ω)) := by
  unfold mutualInfo condMutualInfo
  have e1 : entropy μ (fun ω => (A ω, φ (A ω))) = entropy μ A := entropy_comp_eq hμ.1 A φ
  have e2 : entropy μ (fun ω => (B ω, ψ (B ω))) = entropy μ B := entropy_comp_eq hμ.1 B ψ
  have e3 : entropy μ (fun ω => (A ω, ψ (B ω), φ (A ω))) =
      entropy μ (fun ω => (A ω, ψ (B ω))) :=
    entropy_congr hμ.1 fun ω ω' _ _ => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by rw [h1]⟩
  have e4 : entropy μ (fun ω => (A ω, B ω, ψ (B ω))) = entropy μ (fun ω => (A ω, B ω)) :=
    entropy_congr hμ.1 fun ω ω' _ _ => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by rw [h2]⟩
  have e5 : entropy μ (fun ω => (ψ (B ω), φ (A ω))) =
      entropy μ (fun ω => (φ (A ω), ψ (B ω))) :=
    entropy_congr hμ.1 fun ω ω' _ _ => by
      simp only [Prod.mk.injEq]
      tauto
  rw [e1, e2, e3, e4, e5]
  ring

section Cosets

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

def translate (x : V) (d : Finset V) : Finset V := d.image (x + ·)

def IsSubgroupSet (d : Finset V) : Prop := (0 : V) ∈ d ∧ ∀ a ∈ d, ∀ b ∈ d, a - b ∈ d

def IsComplementPair (d d' : Finset V) : Prop :=
  IsSubgroupSet d ∧ IsSubgroupSet d' ∧
    ∀ v : V, ∃! p : V × V, p.1 ∈ d ∧ p.2 ∈ d' ∧ p.1 + p.2 = v

omit [Fintype V] in
theorem translate_eq_translate_iff {d : Finset V} (hd : IsSubgroupSet d) (x y : V) :
    translate x d = translate y d ↔ x - y ∈ d := by
  constructor
  · intro h
    have hx : x ∈ translate x d := mem_image.2 ⟨0, hd.1, add_zero x⟩
    rw [h] at hx
    obtain ⟨e, he, hxe⟩ := mem_image.1 hx
    rw [← hxe]
    simpa using hd.2 e he 0 hd.1
  · intro h
    ext v
    simp only [translate, mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hneg : -e ∈ d := by simpa using hd.2 0 hd.1 e he
      have h1 : x - y - -e ∈ d := hd.2 _ h _ hneg
      refine ⟨x - y - -e, h1, by abel⟩
    · rintro ⟨e, he, rfl⟩
      have hneg : -e ∈ d := by simpa using hd.2 0 hd.1 e he
      have hyx : 0 - (x - y) ∈ d := hd.2 _ hd.1 _ h
      have h1 : 0 - (x - y) - -e ∈ d := hd.2 _ hyx _ hneg
      refine ⟨0 - (x - y) - -e, h1, by abel⟩

theorem card_translate_inter {d d' : Finset V} (h : IsComplementPair d d') (a b : Finset V) :
    (univ.filter fun x => translate x d = a ∧ translate x d' = b).card =
      if (∃ y, translate y d = a) ∧ ∃ y, translate y d' = b then 1 else 0 := by
  split_ifs with hab
  · obtain ⟨⟨y, rfl⟩, ⟨y', rfl⟩⟩ := hab
    obtain ⟨⟨δ, δ'⟩, ⟨hδ, hδ', hsum⟩, huniq⟩ := h.2.2 (y' - y)
    simp only at hδ hδ' hsum
    rw [card_eq_one]
    refine ⟨y + δ, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [translate_eq_translate_iff h.1, translate_eq_translate_iff h.2.1]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : y' - x ∈ d' := by simpa using h.2.1.2 _ h.2.1.1 _ h2
      have hu := huniq (x - y, y' - x) ⟨h1, h3, by rw [add_comm, sub_add_sub_cancel]⟩
      simp only [Prod.mk.injEq] at hu
      rw [← hu.1]
      abel
    · rintro rfl
      refine ⟨by simpa using hδ, ?_⟩
      have hy' : y' = y + (δ + δ') := by rw [hsum]; abel
      have : y + δ - y' = -δ' := by
        rw [hy']
        abel
      rw [this]
      simpa using h.2.1.2 _ h.2.1.1 _ hδ'
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩
    exact hab ⟨⟨x, h1⟩, ⟨x, h2⟩⟩

variable {W : Type} [Fintype W]

def differenceSet (a : Finset V) : Finset V := (a ×ˢ a).image fun p => p.1 - p.2

omit [Fintype V] in
theorem differenceSet_translate {d : Finset V} (hd : IsSubgroupSet d) (x : V) :
    differenceSet (translate x d) = d := by
  ext v
  simp only [differenceSet, translate, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨e, he, rfl⟩, ⟨e', he', rfl⟩⟩, rfl⟩
    simpa using hd.2 e he e' he'
  · intro hv
    exact ⟨x + v, x + 0, ⟨⟨v, hv, rfl⟩, ⟨0, hd.1, rfl⟩⟩, by abel⟩

omit [Fintype Ω] in
theorem entropy_congr_ae [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f g : Ω → S}
    (h : ∀ ω, 0 < μ ω → f ω = g ω) : entropy μ f = entropy μ g :=
  entropy_congr hμ fun ω ω' hω hω' => by rw [h ω hω, h ω' hω']

theorem law_translate_triple {μ : Ω → ℝ} (X : Ω → V) (D D' : Ω → Finset V)
    (hX : ∀ x d d', law μ (fun ω => (X ω, D ω, D' ω)) (x, d, d') =
      law μ (fun ω => (D ω, D' ω)) (d, d') / Fintype.card V) (a d' d : Finset V) :
    law μ (fun ω => (translate (X ω) (D ω), D' ω, D ω)) (a, d', d) =
      ((univ.filter fun x => translate x d = a).card : ℝ) *
        (law μ (fun ω => (D ω, D' ω)) (d, d') / Fintype.card V) := by
  rw [law_eq_sum_fiber μ _ X]
  have h1 : ∀ x, law μ (fun ω => ((translate (X ω) (D ω), D' ω, D ω), X ω)) ((a, d', d), x) =
      if translate x d = a then law μ (fun ω => (X ω, D ω, D' ω)) (x, d, d') else 0 := by
    intro x
    split_ifs with hx
    · refine law_congr_iff μ fun ω => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, h2, h3⟩, h4⟩
        exact ⟨h4, h3, h2⟩
      · rintro ⟨h4, h3, h2⟩
        exact ⟨⟨by rw [h4, h3]; exact hx, h2, h3⟩, h4⟩
    · refine law_eq_zero_of_false μ fun ω hω => ?_
      simp only [Prod.mk.injEq] at hω
      exact hx (by rw [← hω.2, ← hω.1.2.2]; exact hω.1.1)
  simp only [h1, hX]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem law_translate_pair {μ : Ω → ℝ} (X : Ω → V) (D D' : Ω → Finset V)
    (hX : ∀ x d d', law μ (fun ω => (X ω, D ω, D' ω)) (x, d, d') =
      law μ (fun ω => (D ω, D' ω)) (d, d') / Fintype.card V) (a b d' : Finset V) :
    law μ (fun ω => (translate (X ω) (D ω), translate (X ω) (D' ω), D' ω)) (a, b, d') =
      ∑ d : Finset V, ((univ.filter fun x => translate x d = a ∧ translate x d' = b).card : ℝ) *
        (law μ (fun ω => (D ω, D' ω)) (d, d') / Fintype.card V) := by
  rw [law_eq_sum_fiber μ _ (fun ω => (X ω, D ω))]
  have h1 : ∀ q : V × Finset V, law μ (fun ω => ((translate (X ω) (D ω),
      translate (X ω) (D' ω), D' ω), (X ω, D ω))) ((a, b, d'), q) =
      if translate q.1 q.2 = a ∧ translate q.1 d' = b then
        law μ (fun ω => (X ω, D ω, D' ω)) (q.1, q.2, d') else 0 := by
    rintro ⟨x₀, d₀⟩
    simp only
    split_ifs with hq
    · refine law_congr_iff μ fun ω => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, -, h3⟩, h4, h5⟩
        exact ⟨h4, h5, h3⟩
      · rintro ⟨h4, h5, h3⟩
        exact ⟨⟨by rw [h4, h5]; exact hq.1, by rw [h4, h3]; exact hq.2, h3⟩, h4, h5⟩
    · refine law_eq_zero_of_false μ fun ω hω => ?_
      simp only [Prod.mk.injEq] at hω
      exact hq ⟨by rw [← hω.2.1, ← hω.2.2]; exact hω.1.1,
        by rw [← hω.2.1, ← hω.1.2.2]; exact hω.1.2.1⟩
  simp only [h1]
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [hX]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem mutualInfo_translate_le {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → V) (D D' : Ω → Finset V)
    (hX : ∀ x d d', law μ (fun ω => (X ω, D ω, D' ω)) (x, d, d') =
      law μ (fun ω => (D ω, D' ω)) (d, d') / Fintype.card V)
    (hc : ∀ ω, 0 < μ ω → IsComplementPair (D ω) (D' ω)) :
    mutualInfo μ (fun ω => translate (X ω) (D ω)) (fun ω => translate (X ω) (D' ω)) ≤
      mutualInfo μ D D' := by
  set A := fun ω => translate (X ω) (D ω) with hA
  set B := fun ω => translate (X ω) (D' ω) with hB
  have hφ : ∀ ω, 0 < μ ω → differenceSet (A ω) = D ω := fun ω h =>
    differenceSet_translate (hc ω h).1 _
  have hψ : ∀ ω, 0 < μ ω → differenceSet (B ω) = D' ω := fun ω h =>
    differenceSet_translate (hc ω h).2.1 _
  have hchain := mutualInfo_eq_chain hμ A B differenceSet differenceSet
  have e1 : mutualInfo μ (fun ω => differenceSet (A ω)) (fun ω => differenceSet (B ω)) =
      mutualInfo μ D D' := by
    unfold mutualInfo
    rw [entropy_congr_ae hμ.1 hφ, entropy_congr_ae hμ.1 hψ,
      entropy_congr_ae hμ.1 (f := fun ω => (differenceSet (A ω), differenceSet (B ω)))
        (g := fun ω => (D ω, D' ω)) fun ω h => by rw [hφ ω h, hψ ω h]]
  have e2 : condMutualInfo μ A (fun ω => differenceSet (B ω)) (fun ω => differenceSet (A ω)) =
      condMutualInfo μ A D' D := by
    unfold condMutualInfo
    rw [entropy_congr_ae hμ.1 hφ,
      entropy_congr_ae hμ.1 (f := fun ω => (A ω, differenceSet (A ω)))
        (g := fun ω => (A ω, D ω)) fun ω h => by rw [hφ ω h],
      entropy_congr_ae hμ.1 (f := fun ω => (differenceSet (B ω), differenceSet (A ω)))
        (g := fun ω => (D' ω, D ω)) fun ω h => by rw [hφ ω h, hψ ω h],
      entropy_congr_ae hμ.1 (f := fun ω => (A ω, differenceSet (B ω), differenceSet (A ω)))
        (g := fun ω => (A ω, D' ω, D ω)) fun ω h => by rw [hφ ω h, hψ ω h]]
  have e3 : condMutualInfo μ A B (fun ω => differenceSet (B ω)) = condMutualInfo μ A B D' := by
    unfold condMutualInfo
    rw [entropy_congr_ae hμ.1 hψ,
      entropy_congr_ae hμ.1 (f := fun ω => (A ω, differenceSet (B ω)))
        (g := fun ω => (A ω, D' ω)) fun ω h => by rw [hψ ω h],
      entropy_congr_ae hμ.1 (f := fun ω => (B ω, differenceSet (B ω)))
        (g := fun ω => (B ω, D' ω)) fun ω h => by rw [hψ ω h],
      entropy_congr_ae hμ.1 (f := fun ω => (A ω, B ω, differenceSet (B ω)))
        (g := fun ω => (A ω, B ω, D' ω)) fun ω h => by rw [hψ ω h]]
  have z1 : condMutualInfo μ A D' D = 0 :=
    condMutualInfo_eq_zero_of_factor hμ A D' D
      (fun a d => ((univ.filter fun x => translate x d = a).card : ℝ) / Fintype.card V)
      (fun d' d => law μ (fun ω => (D ω, D' ω)) (d, d'))
      (fun a d' d => by rw [law_translate_triple X D D' hX]; ring)
  have hsupp : ∀ d d', 0 < law μ (fun ω => (D ω, D' ω)) (d, d') → IsComplementPair d d' := by
    intro d d' h
    by_contra hcon
    have h0 : law μ (fun ω => (D ω, D' ω)) (d, d') = 0 := by
      rw [law_eq_sum_pos hμ.1]
      refine sum_eq_zero fun ω hω => ?_
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω
      exact absurd (by rw [← hω.1.1, ← hω.1.2]; exact hc ω hω.2) hcon
    linarith
  have z2 : condMutualInfo μ A B D' = 0 := by
    refine condMutualInfo_eq_zero_of_factor hμ A B D'
      (fun a d' => ∑ d : Finset V, (if ∃ y, translate y d = a then (1 : ℝ) else 0) *
        (law μ (fun ω => (D ω, D' ω)) (d, d') / Fintype.card V))
      (fun b d' => if ∃ y, translate y d' = b then (1 : ℝ) else 0) (fun a b d' => ?_)
    rw [law_translate_pair X D D' hX, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rcases (law_nonneg hμ.1 (fun ω => (D ω, D' ω)) (d, d')).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · rw [card_translate_inter (hsupp d d' h0)]
      split_ifs <;> simp_all
  rw [hchain, e1, e2, e3, z1, z2, add_zero, add_zero]

end Cosets

end

end B0165
