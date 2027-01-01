module

public import B0206.Base.Carnot.HomogeneousStructure
public import B0206.Base.Carnot.SecondOrderExpansion
public import B0206.Base.Lie.BracketFiltration
public import B0206.Base.Lie.IteratedCommutator
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

namespace B0206.Base

open scoped InnerProductSpace

section Word

variable {α : Type*}

def commutatorWord [Neg α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: l => [a] ++ commutatorWord (b :: l) ++ [-a] ++
      ((commutatorWord (b :: l)).map Neg.neg).reverse

theorem map_commutatorWord {β : Type*} [Neg α] [Neg β] (f : α → β) (hf : ∀ x, f (-x) = -f x) :
    ∀ l : List α, (commutatorWord l).map f = commutatorWord (l.map f)
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    have ih := map_commutatorWord f hf (b :: l)
    have ih' : commutatorWord (f b :: l.map f) = (commutatorWord (b :: l)).map f := by
      rw [ih, List.map_cons]
    have e : ∀ W : List α, ((W.map Neg.neg).reverse).map f = ((W.map f).map Neg.neg).reverse :=
      fun W => by
        rw [List.map_reverse, List.map_map, List.map_map]
        congr 1
        exact List.map_congr_left fun x _ => hf x
    show ([a] ++ commutatorWord (b :: l) ++ [-a] ++
        ((commutatorWord (b :: l)).map Neg.neg).reverse).map f =
      [f a] ++ commutatorWord (f b :: l.map f) ++ [-f a] ++
        ((commutatorWord (f b :: l.map f)).map Neg.neg).reverse
    rw [ih', List.map_append, List.map_append, List.map_append, e]
    simp only [List.map_cons, List.map_nil, hf]

theorem mem_commutatorWord [InvolutiveNeg α] :
    ∀ (l : List α), ∀ w ∈ commutatorWord l, ∃ x ∈ l, w = x ∨ w = -x
  | [], w, hw => by simp [commutatorWord] at hw
  | [a], w, hw => ⟨a, by simp, Or.inl (by simpa [commutatorWord] using hw)⟩
  | a :: b :: l, w, hw => by
    simp only [commutatorWord, List.mem_append, List.mem_singleton, List.mem_reverse,
      List.mem_map] at hw
    rcases hw with ((h | hw) | h) | ⟨y, hy, rfl⟩
    · exact ⟨a, by simp, Or.inl h⟩
    · obtain ⟨x, hx, h⟩ := mem_commutatorWord (b :: l) w hw
      exact ⟨x, List.mem_cons_of_mem a hx, h⟩
    · exact ⟨a, by simp, Or.inr h⟩
    · obtain ⟨x, hx, h | h⟩ := mem_commutatorWord (b :: l) y hy
      · exact ⟨x, List.mem_cons_of_mem a hx, Or.inr (by rw [h])⟩
      · exact ⟨x, List.mem_cons_of_mem a hx, Or.inl (by rw [h, neg_neg])⟩

theorem sum_map_neg_eq [AddCommGroup α] (W : List α) : (W.map Neg.neg).sum = -W.sum := by
  induction W with
  | nil => simp
  | cons a W ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

theorem sum_commutatorWord [AddCommGroup α] (a b : α) (l : List α) :
    (commutatorWord (a :: b :: l)).sum = 0 := by
  simp only [commutatorWord, List.sum_append, List.sum_cons, List.sum_nil, List.sum_reverse,
    sum_map_neg_eq]
  abel

theorem length_commutatorWord_le [Neg α] : ∀ l : List α, (commutatorWord l).length ≤ 4 ^ l.length
  | [] => by simp [commutatorWord]
  | [a] => by simp [commutatorWord]
  | a :: b :: l => by
    have ih := length_commutatorWord_le (b :: l)
    simp only [commutatorWord, List.length_append, List.length_reverse,
      List.length_map, List.length_cons, List.length_nil] at ih ⊢
    have h1 : 1 ≤ 4 ^ (l.length + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ 4 (l.length + 1)]
    omega

def choices {β : Type*} : List (β × β) → List (List β)
  | [] => [[]]
  | pq :: l => (choices l).map (pq.1 :: ·) ++ (choices l).map (pq.2 :: ·)

theorem forall₂_of_mem_choices {β : Type*} :
    ∀ (l : List (β × β)), ∀ c ∈ choices l, List.Forall₂ (fun x pq => x = pq.1 ∨ x = pq.2) c l
  | [], c, hc => by
    simp only [choices, List.mem_singleton] at hc
    subst hc
    exact List.Forall₂.nil
  | pq :: l, c, hc => by
    simp only [choices, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · exact List.Forall₂.cons (Or.inl rfl) (forall₂_of_mem_choices l c' hc')
    · exact List.Forall₂.cons (Or.inr rfl) (forall₂_of_mem_choices l c' hc')

theorem length_choices {β : Type*} : ∀ l : List (β × β), (choices l).length = 2 ^ l.length
  | [] => rfl
  | pq :: l => by
    simp only [choices, List.length_append, List.length_map, length_choices l, List.length_cons,
      pow_succ]
    ring

theorem exists_mem_of_forall₂ {β γ : Type*} {R : β → γ → Prop} :
    ∀ {c : List β} {l : List γ}, List.Forall₂ R c l → ∀ x ∈ c, ∃ y ∈ l, R x y
  | _, _, List.Forall₂.nil, x, hx => by simp at hx
  | _, _, List.Forall₂.cons (a := a) (b := b) h hrest, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hxy⟩ := exists_mem_of_forall₂ hrest x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

end Word

section Bracket

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

omit [LieAlgebra ℝ 𝔤] in
theorem lie_list_sum (x : 𝔤) : ∀ L : List 𝔤, ⁅x, L.sum⁆ = (L.map fun y => ⁅x, y⁆).sum
  | [] => by simp
  | y :: L => by rw [List.sum_cons, lie_add, lie_list_sum x L, List.map_cons, List.sum_cons]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ι : V →ₗ[ℝ] 𝔤)

theorem rightNormedBracket_cons_map {x : V} {c : List V} (hc : c ≠ []) :
    rightNormedBracket ((x :: c).map ι) = ⁅ι x, rightNormedBracket (c.map ι)⁆ := by
  obtain ⟨y, c', rfl⟩ := List.exists_cons_of_ne_nil hc
  rfl

theorem rightNormedBracket_expand :
    ∀ l : List (V × V), l ≠ [] → rightNormedBracket (l.map fun pq => ι (pq.1 + pq.2)) =
      ((choices l).map fun c => rightNormedBracket (c.map ι)).sum
  | [], h => absurd rfl h
  | [pq], _ => by
    simp [choices, rightNormedBracket, map_add]
  | pq :: pq' :: l, _ => by
    have ih := rightNormedBracket_expand (pq' :: l) (List.cons_ne_nil _ _)
    have hne : ∀ c ∈ choices (pq' :: l), c ≠ [] := fun c hc h => by
      have := (forall₂_of_mem_choices _ c hc).length_eq
      rw [h] at this
      simp at this
    have hch : choices (pq :: pq' :: l) = (choices (pq' :: l)).map (pq.1 :: ·) ++
        (choices (pq' :: l)).map (pq.2 :: ·) := rfl
    show ⁅ι (pq.1 + pq.2), rightNormedBracket ((pq' :: l).map fun pq => ι (pq.1 + pq.2))⁆ = _
    rw [hch, ih, List.map_append, List.sum_append, List.map_map, List.map_map, map_add,
      add_lie, lie_list_sum, lie_list_sum, List.map_map, List.map_map]
    congr 1
    · congr 1
      exact List.map_congr_left fun c hc => (rightNormedBracket_cons_map ι (hne c hc)).symm
    · congr 1
      exact List.map_congr_left fun c hc => (rightNormedBracket_cons_map ι (hne c hc)).symm

theorem rightNormedBracket_map_eq_zero_of_mem_span {a : V} :
    ∀ c : List V, 2 ≤ c.length → (∀ x ∈ c, x ∈ Submodule.span ℝ {a}) →
      rightNormedBracket (c.map ι) = 0
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | [x, y], _, hc => by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hc x (by simp))
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (hc y (by simp))
    show ⁅ι (s • a), ι (t • a)⁆ = 0
    rw [map_smul, map_smul, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  | x :: y :: z :: c, _, hc => by
    have ih := rightNormedBracket_map_eq_zero_of_mem_span (y :: z :: c) (by simp)
      (fun w hw => hc w (List.mem_cons_of_mem _ hw))
    rw [rightNormedBracket_cons_map ι (List.cons_ne_nil _ _), ih, lie_zero]

end Bracket

section Scaling

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (K : Submodule ℝ V)

open Classical in
noncomputable def countIn : List V → ℕ
  | [] => 0
  | x :: c => (if x ∈ K then 1 else 0) + countIn c

open Classical in
noncomputable def scaledPairs (ε : ℝ) : ℕ → List V → List (ℝ × V)
  | _, [] => []
  | h, x :: c => if x ∈ K then (ε, x) :: scaledPairs ε h c else ((ε⁻¹) ^ h, x) :: scaledPairs ε 0 c

theorem map_snd_scaledPairs (ε : ℝ) : ∀ (h : ℕ) (c : List V),
    (scaledPairs K ε h c).map Prod.snd = c
  | _, [] => rfl
  | h, x :: c => by
    by_cases hx : x ∈ K
    · simp only [scaledPairs, hx, ite_true, List.map_cons, map_snd_scaledPairs ε h c]
    · simp only [scaledPairs, hx, ite_false, List.map_cons, map_snd_scaledPairs ε 0 c]

theorem prod_scaledPairs_of_forall (ε : ℝ) : ∀ (h : ℕ) (c : List V), (∀ x ∈ c, x ∈ K) →
    ((scaledPairs K ε h c).map Prod.fst).prod = ε ^ countIn K c
  | _, [], _ => by simp [scaledPairs, countIn]
  | h, x :: c, hc => by
    have hx : x ∈ K := hc x List.mem_cons_self
    have ih := prod_scaledPairs_of_forall ε h c fun y hy => hc y (List.mem_cons_of_mem _ hy)
    simp only [scaledPairs, hx, ite_true, List.map_cons, List.prod_cons, ih, countIn]
    ring

theorem prod_scaledPairs (ε : ℝ) : ∀ (h : ℕ) (c : List V), (∃ x ∈ c, x ∉ K) →
    ((scaledPairs K ε h c).map Prod.fst).prod = ε ^ countIn K c * (ε⁻¹) ^ h
  | _, [], hc => by simp at hc
  | h, x :: c, hc => by
    by_cases hx : x ∈ K
    · have hex : ∃ y ∈ c, y ∉ K := by
        obtain ⟨y, hy, hyK⟩ := hc
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hx hyK
        · exact ⟨y, hy, hyK⟩
      have ih := prod_scaledPairs ε h c hex
      simp only [scaledPairs, hx, ite_true, List.map_cons, List.prod_cons, ih, countIn]
      ring
    · have h0 : ((scaledPairs K ε 0 c).map Prod.fst).prod = ε ^ countIn K c := by
        by_cases hex : ∃ y ∈ c, y ∉ K
        · rw [prod_scaledPairs ε 0 c hex, pow_zero, mul_one]
        · push Not at hex
          exact prod_scaledPairs_of_forall K ε 0 c hex
      simp only [scaledPairs, hx, ite_false, List.map_cons, List.prod_cons, h0, countIn]
      ring

theorem mem_scaledPairs (ε : ℝ) : ∀ (h : ℕ) (c : List V), ∀ p ∈ scaledPairs K ε h c,
    p.2 ∈ c ∧ ((p.2 ∈ K ∧ p.1 = ε) ∨ (p.2 ∉ K ∧ (p.1 = (ε⁻¹) ^ h ∨ p.1 = 1)))
  | _, [], p, hp => by simp [scaledPairs] at hp
  | h, x :: c, p, hp => by
    by_cases hx : x ∈ K
    · simp only [scaledPairs, hx, ite_true, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨List.mem_cons_self, Or.inl ⟨hx, rfl⟩⟩
      · obtain ⟨h1, h2⟩ := mem_scaledPairs ε h c p hp
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · simp only [scaledPairs, hx, ite_false, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨List.mem_cons_self, Or.inr ⟨hx, Or.inl rfl⟩⟩
      · obtain ⟨h1, h2⟩ := mem_scaledPairs ε 0 c p hp
        refine ⟨List.mem_cons_of_mem _ h1, ?_⟩
        rcases h2 with h2 | ⟨h2, h3 | h3⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h2, Or.inr (by rw [h3, pow_zero])⟩
        · exact Or.inr ⟨h2, Or.inr h3⟩

theorem length_scaledPairs (ε : ℝ) : ∀ (h : ℕ) (c : List V), (scaledPairs K ε h c).length = c.length
  | _, [] => rfl
  | h, x :: c => by
    by_cases hx : x ∈ K
    · simp only [scaledPairs, hx, ite_true, List.length_cons, length_scaledPairs ε h c]
    · simp only [scaledPairs, hx, ite_false, List.length_cons, length_scaledPairs ε 0 c]

theorem countIn_lt_length : ∀ c : List V, (∃ x ∈ c, x ∉ K) → countIn K c < c.length
  | [], h => by simp at h
  | x :: c, h => by
    have hle : ∀ d : List V, countIn K d ≤ d.length := fun d => by
      induction d with
      | nil => simp [countIn]
      | cons y d ih =>
        simp only [countIn, List.length_cons]
        split_ifs <;> omega
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hyK⟩ := h
      have hy' : y ∈ c := by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hx hyK
        · exact hy
      have := countIn_lt_length c ⟨y, hy', hyK⟩
      simp only [countIn, hx, ite_true, List.length_cons]
      omega
    · have := hle c
      simp only [countIn, hx, ite_false, List.length_cons]
      omega

end Scaling

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

variable (h2 : 2 ≤ σ.step)
include h2

theorem groupProduct_commutatorWord :
    ∀ l : List 𝔤, σ.groupProduct (commutatorWord l) = σ.iteratedGroupCommutator l
  | [] => rfl
  | [a] => σ.groupProduct_singleton h2 a
  | a :: b :: l => by
    rw [commutatorWord, σ.groupProduct_append h2, σ.groupProduct_append h2,
      σ.groupProduct_append h2, σ.groupProduct_singleton h2, σ.groupProduct_singleton h2,
      σ.groupProduct_reverse_neg h2, groupProduct_commutatorWord (b :: l)]
    rfl

theorem groupProduct_flatten_of_mem :
    ∀ Ws : List (List 𝔤), (∀ W ∈ Ws, σ.groupProduct W ∈ σ.lowerCentralPiece σ.step) →
      σ.groupProduct Ws.flatten = (Ws.map σ.groupProduct).sum
  | [], _ => rfl
  | W :: Ws, hW => by
    rw [List.flatten_cons, σ.groupProduct_append h2,
      groupProduct_flatten_of_mem Ws (fun W' hW' => hW W' (List.mem_cons_of_mem _ hW')),
      List.map_cons, List.sum_cons]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ σ.step by omega)
    have hcomm : ⁅σ.groupProduct W, (Ws.map σ.groupProduct).sum⁆ = 0 := by
      have h := σ.lie_mem_lowerCentralPiece_add (hW W List.mem_cons_self)
        (show (Ws.map σ.groupProduct).sum ∈ σ.lowerCentralPiece 1 by
          rw [σ.lowerCentralPiece_one]; exact Submodule.mem_top)
      rwa [σ.lowerCentralPiece_step_succ, Submodule.mem_bot] at h
    rw [hk]
    exact bchProduct_of_lie_eq_zero k hcomm

end Stratification

end B0206.Base
