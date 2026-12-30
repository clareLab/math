module

public import B0192.Coproduct.HNN
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace B0192.RingHNNExtension

universe u

open Finsupp HNNWord

variable {E D : Type u} [Ring E] [Ring D] {f g : E →+* D}
  (l : LeftBasis f) (r : LeftBasis g)

theorem shift_apply (x : Reduced l.B r.B →₀ D) (p : Reduced l.B r.B × Option l.B) :
    l.repr (x p.1) p.2 = r.repr ((shift l r x) (letterEquiv p).1) (letterEquiv p).2 := by
  have he : coordEquiv r _ (shift l r x) = Finsupp.domCongr letterEquiv (coordEquiv l _ x) := by
    simp [shift]
  have hh := congrArg (fun y => y (letterEquiv p)) he
  have hc {h : E →+* D} (β : LeftBasis h) {W : Type u} (a : W →₀ D) (q : W × Option β.B) :
      coordEquiv β W a q = β.repr (a q.1) q.2 := by
    rcases q with ⟨b, c⟩
    simp [coordEquiv]
  simpa [Finsupp.domCongr, equivMapDomain_apply, hc] using hh.symm

theorem shift_symm_apply (x : Reduced l.B r.B →₀ D) (p : Reduced l.B r.B × Option r.B) :
    r.repr ((shift l r x) p.1) p.2 =
      l.repr (x (letterEquiv.symm p).1) (letterEquiv.symm p).2 := by
  simpa only [Equiv.apply_symm_apply] using (shift_apply l r x (letterEquiv.symm p)).symm

theorem left_length {w : Reduced l.B r.B} (o : Option l.B)
    (h : o ≠ none ∨ ∀ t s, w.val ≠ Sum.inr t :: s) :
    w.val.length < (letterEquiv (w, o) : Reduced l.B r.B × Option r.B).1.val.length := by
  rcases w with ⟨_ | ⟨a | b, s⟩, hw⟩
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_self _
  · cases o with
    | none => exact (h.elim (fun h => h rfl) (fun h => h b s rfl)).elim
    | some t => exact Nat.lt_succ_self _

theorem right_length {w : Reduced l.B r.B} (o : Option r.B)
    (h : o ≠ none ∨ ∀ t s, w.val ≠ Sum.inl t :: s) :
    w.val.length < (letterEquiv.symm (w, o) : Reduced l.B r.B × Option l.B).1.val.length := by
  rcases w with ⟨_ | ⟨a | b, s⟩, hw⟩
  · exact Nat.lt_succ_self _
  · cases o with
    | none => exact (h.elim (fun h => h rfl) (fun h => h a s rfl)).elim
    | some t => exact Nat.lt_succ_self _
  · exact Nat.lt_succ_self _

theorem shift_maximal (x : Reduced l.B r.B →₀ D) (w : Reduced l.B r.B)
    (h : ∀ v : Reduced l.B r.B, w.val.length < v.val.length →
      x v = 0 ∧ shift l r x v = 0) :
    (∃ c : E, x w = f c) ∧ (∃ d : E, shift l r x w = g d) ∧
    ((∀ t s, w.val ≠ Sum.inr t :: s) → x w = 0) ∧
    ((∀ t s, w.val ≠ Sum.inl t :: s) → shift l r x w = 0) := by
  have hx (o : Option l.B) (ho : o ≠ none ∨ ∀ t s, w.val ≠ Sum.inr t :: s) :
      l.repr (x w) o = 0 := by
    refine (shift_apply l r x (w, o)).trans ?_
    rw [(h _ (left_length l r o ho)).2, map_zero]
    rfl
  have hy (o : Option r.B) (ho : o ≠ none ∨ ∀ t s, w.val ≠ Sum.inl t :: s) :
      r.repr (shift l r x w) o = 0 := by
    refine (shift_symm_apply l r x (w, o)).trans ?_
    rw [(h _ (right_length l r o ho)).1, map_zero]
    rfl
  refine ⟨⟨l.repr (x w) none, ?_⟩, ⟨r.repr (shift l r x w) none, ?_⟩,
    fun hn => ?_, fun hn => ?_⟩
  · apply l.repr.injective
    rw [← mul_one (f _), l.repr_mul, l.repr_one, smul_single, smul_eq_mul, mul_one]
    ext (_ | a)
    · simp
    · simpa using hx (some a) (Or.inl (by simp))
  · apply r.repr.injective
    rw [← mul_one (g _), r.repr_mul, r.repr_one, smul_single, smul_eq_mul, mul_one]
    ext (_ | a)
    · simp
    · simpa using hy (some a) (Or.inl (by simp))
  · apply l.repr.injective
    rw [map_zero]
    exact Finsupp.ext fun o => hx o (Or.inr hn)
  · apply r.repr.injective
    rw [map_zero]
    exact Finsupp.ext fun o => hy o (Or.inr hn)

end B0192.RingHNNExtension
