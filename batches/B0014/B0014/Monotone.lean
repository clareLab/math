module

public import B0014.Anf

@[expose] public section

namespace B0014

open Finset Module Statements

variable {n m : ℕ} {ax : Fin m → BoolFun n}

theorem refutes_mono {a a' t t' : ℕ} {Rep Rep' : BoolFun n → Prop} (ha : a ≤ a') (ht : t ≤ t')
    (hRep : ∀ f, Rep f → Rep' f) (h : Refutes ax a t Rep) : Refutes ax a' t' Rep' := by
  obtain ⟨len, L, hlast, hL⟩ := h
  refine ⟨len, L, hlast, fun l => ?_⟩
  rcases hL l with h1 | ⟨hR, P, Q, hP, hQ, hlt, himp⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hRep _ hR, P, Q, hP.trans ha, hQ.trans ht, hlt, himp⟩

theorem scalarSpan_coefficientSpan {core : Finset (BoolFun n)} {f : BoolFun n} (u : ℕ)
    (h : ScalarSpan core f) : CoefficientSpan u core f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun T => fun _ => c T, fun T _ => ?_, ?_⟩
  · exact (degree_const (c T)).le.trans (Nat.zero_le u)
  · rw [hc]
    refine Finset.sum_congr rfl fun T _ => ?_
    funext x
    rfl

theorem BinaryScalarRefutation.toShared {d : ℕ} {core : Finset (BoolFun n)} (a t u : ℕ)
    (ha : 2 ≤ a) (h : BinaryScalarRefutation ax d core) : SharedRefutation ax a t d u core :=
  ⟨h.1, refutes_mono ha (Nat.zero_le t) (fun _ hf => scalarSpan_coefficientSpan u hf) h.2⟩

end B0014
