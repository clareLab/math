module

public import B0192.GraphRing.PathShift

@[expose] public section

noncomputable section

namespace B0192.InvolutiveGraph

open Finsupp RingHNNExtension

universe u

variable {Γ : InvolutiveGraph.{u}} {E : Γ.A → Type u} {D : Γ.V → Type u}
  [∀ a, Ring (E a)] [∀ x, Ring (D x)] {f : ∀ a, E a →+* D (Γ.src a)}
  (l : ∀ a, LeftBasis (f a)) {o : Γ.V} {a b : Γ.A}
  {R : Type*} [Ring R] (p : ∀ x, D x →+* R) (t : Γ.A → R)

def pathProduct : List (Γ.Letter (fun j => (l j).B)) → R
  | [] => 1
  | ⟨j, k⟩ :: m => t j * p (Γ.src j) ((l j).vec k) * pathProduct m

theorem crossing_product (hab : Γ.rev a = b) (ht : t a * t b = 1)
    (x : Γ.Coordinate (fun j => (l j).B) o a) :
    let y := crossing _ o hab x
    t a * p (Γ.src a) ((l a).vec x.2) * pathProduct l p t x.1.val =
      p (Γ.src b) ((l b).vec y.2) * pathProduct l p t y.1.val := by
  intro y
  have he : Appends x y ∨ Appends y x := crossing_spec hab x
  rcases he with h | h
  · rw [h.1, h.2, LeftBasis.vec_none, map_one, one_mul, pathProduct]
  · rw [h.1, h.2, LeftBasis.vec_none, map_one, mul_one, pathProduct,
      ← mul_assoc, ← mul_assoc, ht, one_mul]

def pathSum {x : Γ.V} (v : PathSpace l o x) : R :=
  v.sum fun w d => p x d * pathProduct l p t w.val

theorem pathSum_add {x : Γ.V} (v w : PathSpace l o x) :
    pathSum l p t (v + w) = pathSum l p t v + pathSum l p t w :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])

theorem pathSum_single {x : Γ.V} (w : Γ.ReducedPath (fun j => (l j).B) o x) (d : D x) :
    pathSum l p t (single w d) = p x d * pathProduct l p t w.val :=
  Finsupp.sum_single_index (by simp)

theorem pathSum_empty (o : Γ.V) :
    pathSum l p t (single (Γ.emptyPath (fun j => (l j).B) o) 1) = 1 := by
  rw [pathSum_single, map_one, one_mul]
  rfl

theorem pathSum_mapRange {x : Γ.V} (d : D x) (v : PathSpace l o x) :
    pathSum l p t (mapRange (d * ·) (mul_zero _) v) = p x d * pathSum l p t v := by
  rw [pathSum, Finsupp.sum_mapRange_index (fun _ => by simp), pathSum]
  simp only [Finsupp.sum, Finset.mul_sum, map_mul, mul_assoc]

theorem pathSum_shift (hab : Γ.rev a = b) (e : E a ≃+* E b)
    (ht : t a * t b = 1)
    (hc : ∀ c, t a * p (Γ.src a) (f a c) = p (Γ.src b) (f b (e c)) * t a)
    (v : PathSpace l o (Γ.src a)) :
    pathSum l p t (pathShift l o hab e v) = t a * pathSum l p t v := by
  obtain ⟨u, rfl⟩ := (coordEquiv (l a) _).symm.surjective v
  induction u using Finsupp.induction_linear with
  | zero => simp [pathSum]
  | add u v hu hv => rw [map_add, map_add, pathSum_add, pathSum_add, hu, hv, mul_add]
  | single x c =>
    let y := crossing _ o hab x
    have he : pathShift l o hab e ((coordEquiv (l a) _).symm (single x c)) =
        (coordEquiv (l b) _).symm (single y (e c)) := by
      simp [pathShift, y]
    rw [he, coordEquiv_symm_single, coordEquiv_symm_single, pathSum_single, pathSum_single,
      map_mul, map_mul]
    have h := crossing_product l p t hab ht x
    change t a * _ * _ = p (Γ.src b) ((l b).vec y.2) * _ at h
    rw [mul_assoc, ← h, ← mul_assoc, ← mul_assoc, ← hc]
    simp only [mul_assoc]

end B0192.InvolutiveGraph

end
