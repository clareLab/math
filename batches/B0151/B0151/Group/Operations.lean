module

public import B0151.Group.Commutation
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace B0151

section Composition

variable {α ι κ : Type*} (φ : ι → α → α) (ψ : κ → α → α) {T : Set α}

def composeList (l : List ι) (f : α) : α := l.foldr φ f

theorem composeList_nil (f : α) : composeList φ [] f = f := rfl

theorem composeList_cons (n : ι) (l : List ι) (f : α) :
    composeList φ (n :: l) f = φ n (composeList φ l f) := rfl

theorem composeList_append (l l' : List ι) (f : α) :
    composeList φ (l ++ l') f = composeList φ l (composeList φ l' f) :=
  List.foldr_append

variable {φ ψ}

theorem composeList_mem (hT : ∀ n, ∀ f ∈ T, φ n f ∈ T) (l : List ι) {f : α} (hf : f ∈ T) :
    composeList φ l f ∈ T := by
  induction l with
  | nil => exact hf
  | cons n l ih => exact hT n _ ih

theorem composeList_perm (hT : ∀ n, ∀ f ∈ T, φ n f ∈ T)
    (hc : ∀ n m, ∀ f ∈ T, φ n (φ m f) = φ m (φ n f)) {l l' : List ι} (h : l.Perm l')
    {f : α} (hf : f ∈ T) : composeList φ l f = composeList φ l' f := by
  induction h with
  | nil => rfl
  | cons n _ ih => rw [composeList_cons, composeList_cons, ih]
  | swap n m l =>
    simp only [composeList_cons]
    exact hc m n _ (composeList_mem hT l hf)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem composeList_comm_single (hψT : ∀ m, ∀ f ∈ T, ψ m f ∈ T) (n : ι) (l' : List κ)
    (hcross : ∀ m ∈ l', ∀ f ∈ T, φ n (ψ m f) = ψ m (φ n f)) {f : α}
    (hf : f ∈ T) : φ n (composeList ψ l' f) = composeList ψ l' (φ n f) := by
  induction l' with
  | nil => rfl
  | cons m l' ih =>
    rw [composeList_cons, composeList_cons,
      ← ih fun m' hm' => hcross m' (List.mem_cons_of_mem m hm'),
      hcross m List.mem_cons_self _ (composeList_mem hψT l' hf)]

theorem composeList_comm (hφT : ∀ n, ∀ f ∈ T, φ n f ∈ T) (hψT : ∀ m, ∀ f ∈ T, ψ m f ∈ T)
    (l : List ι) (l' : List κ) (hcross : ∀ n ∈ l, ∀ m ∈ l', ∀ f ∈ T, φ n (ψ m f) = ψ m (φ n f))
    {f : α} (hf : f ∈ T) :
    composeList φ l (composeList ψ l' f) = composeList ψ l' (composeList φ l f) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [composeList_cons, composeList_cons,
      ih fun n' hn' => hcross n' (List.mem_cons_of_mem n hn'),
      composeList_comm_single hψT n l' (hcross n List.mem_cons_self) (composeList_mem hφT l hf)]

end Composition

section Words

variable {G : Type*} [Group G]

def conjugateWord (w : List (G × Bool)) (f : G) : G :=
  (w.map fun p => if p.2 then conjugate f p.1 else (conjugate f p.1)⁻¹).prod

theorem conjugateWord_nil (f : G) : conjugateWord [] f = 1 := rfl

theorem conjugateWord_cons (p : G × Bool) (w : List (G × Bool)) (f : G) :
    conjugateWord (p :: w) f =
      (if p.2 then conjugate f p.1 else (conjugate f p.1)⁻¹) * conjugateWord w f := rfl

theorem conjugateWord_one (w : List (G × Bool)) : conjugateWord w 1 = 1 := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [conjugateWord_cons, ih, one_conjugate]; simp

theorem conjugate_conjugateWord {w : List (G × Bool)} {g : G} (h : ∀ p ∈ w, Commute p.1 g)
    (f : G) : conjugate (conjugateWord w f) g = conjugateWord w (conjugate f g) := by
  induction w with
  | nil => exact one_conjugate g
  | cons p w ih =>
    rw [conjugateWord_cons, conjugateWord_cons, conjugate_mul_left,
      ih fun q hq => h q (List.mem_cons_of_mem p hq)]
    split_ifs
    · rw [conjugate_comm (h p List.mem_cons_self)]
    · rw [conjugate_inv, conjugate_comm (h p List.mem_cons_self)]

variable {T : Subgroup G} (hT : ∀ u ∈ T, ∀ v ∈ T, Commute u v)

theorem conjugateWord_mem {w : List (G × Bool)} (hw : ∀ p ∈ w, ∀ u ∈ T, conjugate u p.1 ∈ T)
    {f : G} (hf : f ∈ T) : conjugateWord w f ∈ T := by
  induction w with
  | nil => exact one_mem T
  | cons p w ih =>
    rw [conjugateWord_cons]
    refine mul_mem ?_ (ih fun q hq => hw q (List.mem_cons_of_mem p hq))
    split_ifs
    · exact hw p List.mem_cons_self f hf
    · exact inv_mem (hw p List.mem_cons_self f hf)

include hT

theorem conjugateWord_mul {w : List (G × Bool)} (hw : ∀ p ∈ w, ∀ u ∈ T, conjugate u p.1 ∈ T)
    {f f' : G} (hf : f ∈ T) (hf' : f' ∈ T) :
    conjugateWord w (f * f') = conjugateWord w f * conjugateWord w f' := by
  induction w with
  | nil => simp [conjugateWord_nil]
  | cons p w ih =>
    have hw' : ∀ q ∈ w, ∀ u ∈ T, conjugate u q.1 ∈ T := fun q hq => hw q (List.mem_cons_of_mem p hq)
    have h1 := hw p List.mem_cons_self f hf
    have h2 := hw p List.mem_cons_self f' hf'
    have h3 := conjugateWord_mem hw' hf
    rw [conjugateWord_cons, conjugateWord_cons, conjugateWord_cons, ih hw', conjugate_mul_left]
    split_ifs
    · simp only [mul_assoc]
      rw [← mul_assoc (conjugate f' p.1), (hT _ h2 _ h3).eq, mul_assoc]
    · rw [mul_inv_rev, (hT _ h2 _ h1).inv_inv.eq]
      simp only [mul_assoc]
      rw [← mul_assoc (conjugate f' p.1)⁻¹, (hT _ h2 _ h3).inv_left.eq, mul_assoc]

theorem conjugateWord_inv {w : List (G × Bool)} (hw : ∀ p ∈ w, ∀ u ∈ T, conjugate u p.1 ∈ T)
    {f : G} (hf : f ∈ T) : conjugateWord w f⁻¹ = (conjugateWord w f)⁻¹ := by
  have := conjugateWord_mul hT hw hf (inv_mem hf)
  rw [mul_inv_cancel, conjugateWord_one] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem conjugateWord_comm {w w' : List (G × Bool)}
    (hw : ∀ p ∈ w, ∀ u ∈ T, conjugate u p.1 ∈ T) (hw' : ∀ p ∈ w', ∀ u ∈ T, conjugate u p.1 ∈ T)
    (hc : ∀ p ∈ w, ∀ p' ∈ w', Commute p'.1 p.1) {f : G} (hf : f ∈ T) :
    conjugateWord w (conjugateWord w' f) = conjugateWord w' (conjugateWord w f) := by
  induction w with
  | nil => rw [conjugateWord_nil, conjugateWord_nil, conjugateWord_one]
  | cons p w ih =>
    have hwq : ∀ q ∈ w, ∀ u ∈ T, conjugate u q.1 ∈ T := fun q hq => hw q (List.mem_cons_of_mem p hq)
    have h1 := hw p List.mem_cons_self f hf
    have hs : (if p.2 then conjugate f p.1 else (conjugate f p.1)⁻¹) ∈ T := by
      split_ifs
      · exact h1
      · exact inv_mem h1
    rw [conjugateWord_cons, conjugateWord_cons, ih hwq fun q hq => hc q (List.mem_cons_of_mem p hq),
      conjugate_conjugateWord (hc p List.mem_cons_self),
      conjugateWord_mul hT hw' hs (conjugateWord_mem hwq hf)]
    split_ifs
    · rfl
    · rw [conjugateWord_inv hT hw' h1]

end Words

end B0151
