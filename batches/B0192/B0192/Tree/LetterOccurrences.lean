module

public import B0192.Tree.PresentationIntersection
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.List.Chain

@[expose] public section

namespace B0192

open FreeGroup (mk mul_mk mk_eq_inv_of mk_eq_of IsReduced isReduced_cons_cons)

universe u

variable {ι : Type u}

theorem mk_mem_letterSubgroup (L : List (ι × Bool)) (S : Set ι)
    (h : ∀ x ∈ L, x.1 ∈ S) : mk L ∈ letterSubgroup S := by
  induction L with
  | nil => exact one_mem _
  | cons p L ih =>
    have hp : FreeGroup.of p.1 ∈ letterSubgroup S :=
      Subgroup.subset_closure ⟨p.1, h p List.mem_cons_self, rfl⟩
    rw [show mk (p :: L) = mk [p] * mk L from rfl]
    refine mul_mem ?_ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases p with ⟨x, _ | _⟩
    · rw [mk_eq_inv_of]
      exact inv_mem hp
    rw [mk_eq_of]
    exact hp

def HasConsistentSigns (L : List (ι × Bool)) : Prop :=
  ∀ x b c, (x, b) ∈ L → (x, c) ∈ L → b = c

theorem consistentSigns_of_consecutive (L : List (ι × Bool))
    (h : ∀ U V W x b c, L = U ++ (x, b) :: (V ++ (x, c) :: W) →
      (∀ y ∈ V, y.1 ≠ x) → b = c) : HasConsistentSigns L := by
  have he (V : List (ι × Bool)) (U W : List (ι × Bool)) (x : ι) (b c : Bool)
      (hl : L = U ++ (x, b) :: (V ++ (x, c) :: W)) : b = c := by
    induction hn : V.length using Nat.strong_induction_on generalizing V U W b c with
    | ind n ih =>
      by_cases hv : ∀ y ∈ V, y.1 ≠ x
      · exact h U V W x b c hl hv
      push Not at hv
      obtain ⟨⟨y, d⟩, hy, hx⟩ := hv
      change y = x at hx
      subst y
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
      rw [List.append_assoc, List.cons_append] at hl
      simp only [List.length_append, List.length_cons] at hn
      have h₁ : b = d := ih A.length (by omega) A U (B ++ (x, c) :: W) b d hl rfl
      have h₂ : d = c := ih B.length (by omega) B (U ++ (x, b) :: A) W d c
        (by simpa only [List.append_assoc, List.cons_append] using hl) rfl
      exact h₁.trans h₂
  have ht (U T : List (ι × Bool)) (hl : L = U ++ T) : HasConsistentSigns T := by
    induction T generalizing U with
    | nil => simp [HasConsistentSigns]
    | cons p T ih =>
      have hi := ih (U ++ [p]) (by simpa using hl)
      intro x b c hb hc
      rcases List.mem_cons.mp hb with rfl | hb'
      · rcases List.mem_cons.mp hc with heq | hc
        · exact (Prod.mk.inj heq).2.symm
        obtain ⟨V, W, rfl⟩ := List.append_of_mem hc
        exact he V U W x b c hl
      rcases List.mem_cons.mp hc with rfl | hc'
      · obtain ⟨V, W, rfl⟩ := List.append_of_mem hb'
        exact (he V U W x c b hl).symm
      exact hi x b c hb' hc'
  exact ht [] L rfl

theorem consistentSigns_of_freeOn (L : List (ι × Bool)) (hr : IsReduced L)
    (hf : ∀ p ∈ L, FreeOn {mk L} {p.1}ᶜ)
    (h : ∀ U V W x b c, L = U ++ (x, b) :: (V ++ (x, c) :: W) →
      b ≠ c → mk V ∈ Subgroup.normalClosure {mk L}) : HasConsistentSigns L := by
  classical
  apply consistentSigns_of_consecutive
  intro U V W x b c he hv
  by_contra hn
  have hx : (x, b) ∈ L := by rw [he]; simp
  have hm := hf _ hx _ (mk_mem_letterSubgroup V _ hv) (h U V W x b c he hn)
  rw [he] at hr
  have hs : IsReduced ((x, b) :: (V ++ (x, c) :: W)) := List.IsChain.right_of_append hr
  have ht' : IsReduced (V ++ (x, c) :: W) := List.IsChain.tail hs
  have ht : IsReduced V := List.IsChain.left_of_append ht'
  have he' : V = [] := by
    rw [← ht.reduce_eq, ← FreeGroup.toWord_mk, hm]
    rfl
  subst V
  exact hn ((isReduced_cons_cons.mp hs).1 rfl)

end B0192
