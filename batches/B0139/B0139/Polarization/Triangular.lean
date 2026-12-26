module

public import B0139.Polarization.Slice
public import B0139.Entropy.Sum

@[expose] public section

namespace B0139

open Finset Real Matrix B0061

section SumLaw

variable {Ω₁ Ω₂ G : Type*} [Fintype Ω₁] [Fintype Ω₂] [AddCommGroup G] [Fintype G]
  [DecidableEq G]

theorem law_add_prod (P₁ : Ω₁ → ℝ) (P₂ : Ω₂ → ℝ) (f : Ω₁ → G) (g : Ω₂ → G) (z : G) :
    law (fun ω : Ω₁ × Ω₂ => P₁ ω.1 * P₂ ω.2) (fun ω => f ω.1 + g ω.2) z =
      convLaw (law P₁ f) (law P₂ g) z := by
  have h := law_comp (fun ω : Ω₁ × Ω₂ => P₁ ω.1 * P₂ ω.2) (fun ω => (f ω.1, g ω.2))
    (fun ab : G × G => ab.1 + ab.2) z
  simp only at h
  rw [h]
  unfold convLaw
  refine sum_nbij' (fun ab => ab.2) (fun t => (z - t, t)) ?_ ?_ ?_ ?_ ?_
  · intro _ _
    exact mem_univ _
  · intro t _
    simp
  · intro ab hab
    obtain ⟨a, b⟩ := ab
    simp only [mem_filter, mem_univ, true_and] at hab
    simp [← hab]
  · intro t _
    rfl
  · intro ab hab
    obtain ⟨a, b⟩ := ab
    simp only [mem_filter, mem_univ, true_and] at hab
    rw [law_pair_prod, ← hab, add_sub_cancel_right, mul_comm]

omit [DecidableEq G] in
theorem convLaw_le {m w : G → ℝ} (hw : IsLaw w) {M : ℝ} (hm : ∀ u, m u ≤ M) (z : G) :
    convLaw m w z ≤ M := by
  unfold convLaw
  calc ∑ t, w t * m (z - t) ≤ ∑ t, w t * M :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hm _) (hw.1 t)
    _ = M := by rw [← sum_mul, hw.2, one_mul]

omit [AddCommGroup G] [Fintype G] in
theorem law_le_of_injective {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
    {φ : Ω → G} (hφ : Function.Injective φ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ ω, P ω ≤ M) (z : G) :
    law P φ z ≤ M := by
  unfold law
  by_cases h : ∃ u, φ u = z
  · obtain ⟨u, rfl⟩ := h
    have e : univ.filter (fun ω => φ ω = φ u) = {u} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hv => hφ hv, fun hv => by rw [hv]⟩
    rw [e, sum_singleton]
    exact hM u
  · push Not at h
    have e : univ.filter (fun ω => φ ω = z) = ∅ := by
      ext v
      simp [h v]
    rw [e, sum_empty]
    exact hM0

omit [AddCommGroup G] in
theorem isLaw_law {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : IsLaw P) (f : Ω → G) :
    IsLaw (law P f) :=
  ⟨law_nonneg hP.1 f, (sum_law P f).trans hP.2⟩

omit [AddCommGroup G] in
theorem entropyNats_eq_lawEntropy {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → G) :
    entropyNats P f = lawEntropy (law P f) := rfl

omit [AddCommGroup G] in
theorem law_id (m : G → ℝ) (a : G) : law m (fun u => u) a = m a := by
  unfold law
  rw [sum_filter]
  simp

omit [AddCommGroup G] in
theorem lawEntropy_law_injective {m : G → ℝ} {φ : G → G} (hφ : Function.Injective φ) :
    lawEntropy (law m φ) = lawEntropy m := by
  have h1 : entropyNats m φ = entropyNats m (fun u => u) :=
    entropyNats_comp_injective m (fun u => u) hφ
  have h2 : lawEntropy (law m fun u => u) = lawEntropy m :=
    sum_congr rfl fun a _ => by rw [law_id]
  calc lawEntropy (law m φ) = entropyNats m φ := rfl
    _ = entropyNats m (fun u => u) := h1
    _ = lawEntropy (law m fun u => u) := rfl
    _ = lawEntropy m := h2

end SumLaw

section SplitSum

variable {J X G : Type*} [Fintype J] [DecidableEq J] [Fintype X] [AddCommGroup G] [Fintype G]
  [DecidableEq G]

theorem law_prodLaw_add_splitAt {ν : J → X → ℝ} (a : J) (F : X → G)
    (H : ({j // j ≠ a} → X) → G) (z : G) :
    law (prodLaw ν) (fun ω => F (ω a) + H fun j => ω j) z =
      convLaw (law (ν a) F) (law (prodLaw fun j : {j // j ≠ a} => ν j) H) z := by
  have hP : ∀ ω, prodLaw ν ω = (fun w : X × ({j // j ≠ a} → X) =>
      ν a w.1 * prodLaw (fun j : {j // j ≠ a} => ν j) w.2) (Equiv.piSplitAt a (fun _ => X) ω) := by
    intro ω
    simp only [prodLaw, Equiv.piSplitAt_apply]
    exact Fintype.prod_eq_mul_prod_subtype_ne _ a
  have hF : (fun ω : J → X => F (ω a) + H fun j => ω j) =
      fun ω => (fun w : X × ({j // j ≠ a} → X) => F w.1 + H w.2)
        (Equiv.piSplitAt a (fun _ => X) ω) := rfl
  rw [hF, funext hP, law_comp_equiv (Equiv.piSplitAt a (fun _ => X))
    (fun w : X × ({j // j ≠ a} → X) => ν a w.1 * prodLaw (fun j : {j // j ≠ a} => ν j) w.2)
    (fun w => F w.1 + H w.2)]
  exact law_add_prod _ _ F H z

end SplitSum

section Row

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem entropyNats_row_sub_ge {m : Fin d → ZMod p → ℝ} (hm : ∀ j, IsLaw (m j))
    {A : Matrix (Fin d) (Fin d) (ZMod p)} {l₀ j₀ : Fin d} (hl : A l₀ l₀ ≠ 0) (hj : j₀ ≠ l₀)
    (hA : A l₀ j₀ ≠ 0) {M : ℝ} (hM : ∀ u, m j₀ u ≤ M) (hM1 : M ≤ 1) :
    (1 - M) * (log p - lawEntropy (m l₀)) / (16 * (p : ℝ) ^ 3) ≤
      entropyNats (prodLaw m) (fun x => (A *ᵥ x) l₀) - lawEntropy (m l₀) := by
  set H : ({j // j ≠ l₀} → ZMod p) → ZMod p := fun ρ => ∑ j : {j // j ≠ l₀}, A l₀ j * ρ j
  have hfun : (fun x : Fin d → ZMod p => (A *ᵥ x) l₀) =
      fun x => A l₀ l₀ * x l₀ + H fun j => x j := by
    funext x
    simp only [mulVec, dotProduct, H]
    exact Fintype.sum_eq_add_sum_subtype_ne _ l₀
  have hlaw : ∀ z, law (prodLaw m) (fun x => (A *ᵥ x) l₀) z =
      convLaw (law (m l₀) fun u => A l₀ l₀ * u)
        (law (prodLaw fun j : {j // j ≠ l₀} => m j) H) z := by
    intro z
    rw [hfun]
    exact law_prodLaw_add_splitAt l₀ (fun u => A l₀ l₀ * u) H z
  have hent : entropyNats (prodLaw m) (fun x => (A *ᵥ x) l₀) =
      lawEntropy (convLaw (law (m l₀) fun u => A l₀ l₀ * u)
        (law (prodLaw fun j : {j // j ≠ l₀} => m j) H)) := by
    rw [entropyNats_eq_lawEntropy]
    unfold lawEntropy
    exact sum_congr rfl fun z _ => by rw [hlaw]
  have hinj : ∀ c : ZMod p, c ≠ 0 → Function.Injective fun u : ZMod p => c * u :=
    fun c hc u v huv => mul_left_cancel₀ hc huv
  have hrest : IsLaw (prodLaw fun j : {j // j ≠ l₀} => m j) := isLaw_prodLaw fun j => hm j
  have hwM : ∀ z, law (prodLaw fun j : {j // j ≠ l₀} => m j) H z ≤ M := by
    intro z
    set j₀' : {j // j ≠ l₀} := ⟨j₀, hj⟩
    set H' : ({j : {j // j ≠ l₀} // j ≠ j₀'} → ZMod p) → ZMod p :=
      fun ρ => ∑ j : {j : {j // j ≠ l₀} // j ≠ j₀'}, A l₀ j * ρ j
    have hfun' : H = fun ρ => A l₀ j₀ * ρ j₀' + H' fun j => ρ j := by
      funext ρ
      simp only [H, H']
      exact Fintype.sum_eq_add_sum_subtype_ne _ j₀'
    rw [hfun', law_prodLaw_add_splitAt j₀' (fun u => A l₀ j₀ * u) H' z]
    refine convLaw_le (isLaw_law (isLaw_prodLaw fun j => hm _) H') (fun u => ?_) z
    exact law_le_of_injective (hinj _ hA) ((hm j₀).1 0 |>.trans (hM 0)) hM u
  have hmain := lawEntropy_convLaw_sub_ge (isLaw_law (hm l₀) fun u => A l₀ l₀ * u)
    (isLaw_law hrest H) hwM hM1
  rw [lawEntropy_law_injective (hinj _ hl)] at hmain
  rw [hent]
  exact hmain

end Row

section Chain

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

noncomputable def rowsEntropy (m : Fin d → ZMod p → ℝ) (A : Matrix (Fin d) (Fin d) (ZMod p))
    (B : Finset (Fin d)) : ℝ :=
  entropyNats (prodLaw m) (fun x => fun i : ↥B => (A *ᵥ x) i)

theorem entropyNats_id_eq (m : ZMod p → ℝ) : entropyNats m (fun u => u) = lawEntropy m :=
  sum_congr rfl fun a _ => by rw [law_id]

theorem rowsEntropy_empty {m : Fin d → ZMod p → ℝ} (hm : ∀ j, IsLaw (m j))
    (A : Matrix (Fin d) (Fin d) (ZMod p)) : rowsEntropy m A ∅ = 0 := by
  unfold rowsEntropy
  rw [entropyNats_congr (prodLaw m) (g := fun _ => ()) fun x x' => by
    simp only [funext_iff, IsEmpty.forall_iff]]
  exact entropyNats_const (isLaw_prodLaw hm) ()

theorem rowsEntropy_singleton (m : Fin d → ZMod p → ℝ) (A : Matrix (Fin d) (Fin d) (ZMod p))
    (l : Fin d) : rowsEntropy m A {l} = entropyNats (prodLaw m) (fun x => (A *ᵥ x) l) := by
  unfold rowsEntropy
  refine entropyNats_congr _ fun x x' => ?_
  simp only [funext_iff, Subtype.forall, mem_singleton, forall_eq]

theorem rowsEntropy_univ {m : Fin d → ZMod p → ℝ} (hm : ∀ j, IsLaw (m j))
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A) :
    rowsEntropy m A univ = ∑ l, lawEntropy (m l) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have h := entropyNats_prodLaw hm (fun (_ : Fin d) (u : ZMod p) => u)
  unfold rowsEntropy
  rw [entropyNats_congr (prodLaw m) (g := fun x : Fin d → ZMod p => fun j => x j) fun x x' => ?_]
  · exact h.trans (sum_congr rfl fun l _ => entropyNats_id_eq (m l))
  simp only [funext_iff, Subtype.forall, mem_univ, true_implies]
  constructor
  · intro h
    have h1 : A *ᵥ x = A *ᵥ x' := funext h
    have := congrArg (fun v => A⁻¹ *ᵥ v) h1
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, funext_iff] using this
  · intro h i
    rw [show x = x' from funext h]

set_option synthInstance.maxSize 1024 in
theorem rowsEntropy_insert_sub_ge {m : Fin d → ZMod p → ℝ} (hm : ∀ j, IsLaw (m j))
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hlow : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) {l : Fin d} {B : Finset (Fin d)} (hB : ∀ b ∈ B, b < l) :
    lawEntropy (m l) ≤ rowsEntropy m A (insert l B) - rowsEntropy m A B := by
  have hP := isLaw_prodLaw hm
  have hlB : l ∉ B := fun h => lt_irrefl l (hB l h)
  have hZB : ∀ x x' : Fin d → ZMod p, (∀ j, j ≠ l ∧ j < l → x j = x' j) →
      ∀ i ∈ B, (A *ᵥ x) i = (A *ᵥ x') i := by
    intro x x' hw i hi
    simp only [mulVec, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp [hlow i j hij]
    · have hjl : j < l := lt_of_le_of_lt (not_lt.1 hij) (hB i hi)
      rw [hw j ⟨hjl.ne, hjl⟩]
  have hZl : ∀ x x' : Fin d → ZMod p, (∀ j, j ≠ l ∧ j < l → x j = x' j) →
      ((A *ᵥ x) l = (A *ᵥ x') l ↔ x l = x' l) := by
    intro x x' hw
    have hsplit : ∀ y : Fin d → ZMod p, (A *ᵥ y) l =
        A l l * y l + ∑ j ∈ univ.erase l, A l j * y j :=
      fun y => (add_sum_erase univ (fun j => A l j * y j) (mem_univ l)).symm
    have hrest : ∑ j ∈ univ.erase l, A l j * x j = ∑ j ∈ univ.erase l, A l j * x' j := by
      refine sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with h | h
      · rw [hw j ⟨h.ne, h⟩]
      · simp [hlow l j h]
    rw [hsplit, hsplit, hrest, add_left_inj]
    exact ⟨fun h => mul_left_cancel₀ (hdiag l) h, fun h => by rw [h]⟩
  have e1 : rowsEntropy m A (insert l B) = entropyNats (prodLaw m)
      (fun x => ((A *ᵥ x) l, fun i : ↥B => (A *ᵥ x) i)) := by
    unfold rowsEntropy
    refine entropyNats_congr _ fun x x' => ?_
    simp only [Prod.mk.injEq, funext_iff, Subtype.forall, mem_insert, forall_eq_or_imp]
  have h2 := entropyNats_triple_le hP (fun x => (A *ᵥ x) l)
    (fun x => fun j : Fin d => if j ≠ l ∧ j < l then some (x j) else none)
    (fun x => fun i : ↥B => (A *ᵥ x) i)
  have hW : ∀ x x' : Fin d → ZMod p,
      ((fun j : Fin d => if j ≠ l ∧ j < l then some (x j) else none) =
        fun j : Fin d => if j ≠ l ∧ j < l then some (x' j) else none) ↔
      ∀ j, j ≠ l ∧ j < l → x j = x' j := fun x x' => option_restrict_eq_iff _ x x'
  have e3 : entropyNats (prodLaw m) (fun x => ((A *ᵥ x) l,
      (fun j : Fin d => if j ≠ l ∧ j < l then some (x j) else none),
      fun i : ↥B => (A *ᵥ x) i)) =
      entropyNats (prodLaw m) (fun x => (x l,
        fun j : Fin d => if j ≠ l ∧ j < l then some (x j) else none)) := by
    refine entropyNats_congr _ fun x x' => ?_
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, hW]
    simp only [funext_iff, Subtype.forall]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨(hZl x x' h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hZl x x' h2).2 h1, h2, hZB x x' h2⟩
  have e4 : entropyNats (prodLaw m) (fun x =>
      ((fun j : Fin d => if j ≠ l ∧ j < l then some (x j) else none),
        fun i : ↥B => (A *ᵥ x) i)) =
      entropyNats (prodLaw m) (fun x => ((),
        fun j : Fin d => if j ≠ l ∧ j < l then some (x j) else none)) := by
    refine entropyNats_congr _ fun x x' => ?_
    rw [Prod.mk.injEq, Prod.mk.injEq, hW]
    simp only [funext_iff, Subtype.forall, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, hZB x x' h⟩⟩
  have hs1 : entropyNats (prodLaw m) (fun x => (x l,
      fun j : Fin d => if j ≠ l ∧ j < l then some (x j) else none)) =
      entropyNats (m l) (fun u => u) + entropyNats (prodLaw fun j : {j // j ≠ l} => m j)
        (fun ρ => fun j : Fin d => if h : j ≠ l ∧ j < l then some (ρ ⟨j, h.1⟩) else none) :=
    entropyNats_prodLaw_splitAt hm l (fun u => u)
      (fun ρ => fun j : Fin d => if h : j ≠ l ∧ j < l then some (ρ ⟨j, h.1⟩) else none)
  have hs2 : entropyNats (prodLaw m) (fun x => ((),
      fun j : Fin d => if j ≠ l ∧ j < l then some (x j) else none)) =
      entropyNats (m l) (fun _ => ()) + entropyNats (prodLaw fun j : {j // j ≠ l} => m j)
        (fun ρ => fun j : Fin d => if h : j ≠ l ∧ j < l then some (ρ ⟨j, h.1⟩) else none) :=
    entropyNats_prodLaw_splitAt hm l (fun _ => ())
      (fun ρ => fun j : Fin d => if h : j ≠ l ∧ j < l then some (ρ ⟨j, h.1⟩) else none)
  have h0 := entropyNats_const (hm l) ()
  have hid := entropyNats_id_eq (m l)
  rw [e1]
  unfold rowsEntropy
  linarith

theorem sum_lawEntropy_le_rowsEntropy {m : Fin d → ZMod p → ℝ} (hm : ∀ j, IsLaw (m j))
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hlow : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (B : Finset (Fin d)) :
    ∑ l ∈ B, lawEntropy (m l) ≤ rowsEntropy m A B := by
  induction B using Finset.induction_on_max with
  | empty => rw [rowsEntropy_empty hm, sum_empty]
  | insert l B hB ih =>
    have hlB : l ∉ B := fun h => lt_irrefl l (hB l h)
    rw [sum_insert hlB]
    have := rowsEntropy_insert_sub_ge hm hlow hdiag hB
    linarith

theorem bern_rowsEntropy_sub_ge {m : Fin d → ZMod p → ℝ} (hm : ∀ j, IsLaw (m j))
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A) (hlow : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (l₀ : Fin d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * (1 - s) ^ (d - 1) *
        (entropyNats (prodLaw m) (fun x => (A *ᵥ x) l₀) - lawEntropy (m l₀)) ≤
      bern s univ (rowsEntropy m A) - s * rowsEntropy m A univ := by
  set c := entropyNats (prodLaw m) (fun x => (A *ᵥ x) l₀) - lawEntropy (m l₀)
  have hL : ∀ B ⊆ (univ : Finset (Fin d)), (∑ l, lawEntropy (m l) * (if l ∈ B then 1 else 0)) +
      c * (if B = {l₀} then 1 else 0) ≤ rowsEntropy m A B := by
    intro B _
    have hsum : ∑ l, lawEntropy (m l) * (if l ∈ B then 1 else 0) = ∑ l ∈ B, lawEntropy (m l) := by
      simp [mul_ite, mul_one, mul_zero, sum_ite_mem]
    rw [hsum]
    by_cases hB : B = {l₀}
    · subst hB
      rw [ite_eq_left rfl, mul_one, sum_singleton, rowsEntropy_singleton]
      simp only [c]
      linarith
    · rw [ite_eq_right hB, mul_zero, add_zero]
      exact sum_lawEntropy_le_rowsEntropy hm hlow hdiag B
  have hb := bern_mono hs0 hs1 hL
  rw [bern_add, bern_sum, bern_const_mul, bern_eq_singleton (mem_univ l₀)] at hb
  simp only [bern_const_mul, bern_mem (mem_univ _)] at hb
  rw [rowsEntropy_univ hm hA]
  rw [← sum_mul, card_univ, Fintype.card_fin] at hb
  nlinarith

end Chain

end B0139
