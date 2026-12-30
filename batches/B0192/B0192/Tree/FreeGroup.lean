module

public import B0192.Propositions
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace B0192

open SimpleGraph
open FreeGroup (of)

universe u

variable {ι : Type u}

theorem freeGroup_edge_potential (c : FreeGroup ι → ι → ℤ) :
    ∃ p : FreeGroup ι → ℤ, ∀ x a, p (x * of a) = p x + c x a := by
  let t (a : ι) : Equiv.Perm (FreeGroup ι → ℤ) :=
    { toFun := fun f x => c x a + f (x * of a)
      invFun := fun f x => f (x * (of a)⁻¹) - c (x * (of a)⁻¹) a
      left_inv := fun f => funext fun x => by simp
      right_inv := fun f => funext fun x => by simp }
  let h := FreeGroup.lift t
  have he (y : FreeGroup ι) (f : FreeGroup ι → ℤ) (x : FreeGroup ι) :
      h y f x = h y 0 x + f (x * y) := by
    induction y generalizing f x with
    | one => simp
    | of a =>
      rw [show h (of a) = t a from FreeGroup.lift_apply_of]
      simp [t]
    | inv_of a _ =>
      rw [map_inv, show h (of a) = t a from FreeGroup.lift_apply_of]
      change f (x * (of a)⁻¹) - c (x * (of a)⁻¹) a =
        0 - c (x * (of a)⁻¹) a + f (x * (of a)⁻¹)
      omega
    | mul a b ha hb =>
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, ha (h b 0), hb f,
        add_assoc, mul_assoc]
  refine ⟨fun x => h x 0 1, fun x a => ?_⟩
  change h (x * of a) 0 1 = h x 0 1 + c x a
  rw [map_mul, Equiv.Perm.mul_apply, he, one_mul,
    show h (of a) = t a from FreeGroup.lift_apply_of]
  simp [t]

def freeGroupGraph (ι : Type u) : SimpleGraph (FreeGroup ι) where
  Adj x y := ∃ a : ι, x * of a = y ∨ y * of a = x
  symm := ⟨fun _ _ ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  loopless := by
    obtain ⟨p, hp⟩ := freeGroup_edge_potential (ι := ι) (fun _ _ => 1)
    refine ⟨fun x h => ?_⟩
    obtain ⟨a, h⟩ := h
    have hh := hp x a
    rw [h.elim id id] at hh
    omega

theorem freeGroupGraph_reachable (x y : FreeGroup ι) :
    (freeGroupGraph ι).Reachable x (x * y) := by
  induction y generalizing x with
  | one => rw [mul_one]
  | of a => exact (show (freeGroupGraph ι).Adj x (x * of a) from ⟨a, .inl rfl⟩).reachable
  | inv_of a _ =>
    exact (show (freeGroupGraph ι).Adj x (x * (of a)⁻¹) from
      ⟨a, .inr (inv_mul_cancel_right x _)⟩).reachable
  | mul a b ha hb => rw [← mul_assoc]; exact (ha x).trans (hb _)

theorem freeGroupGraph_bridge (x : FreeGroup ι) (a : ι) :
    (freeGroupGraph ι).IsBridge s(x, x * of a) := by
  classical
  obtain ⟨p, hp⟩ := freeGroup_edge_potential
    (fun y b => if y = x ∧ b = a then 1 else 0)
  let Γ := (freeGroupGraph ι).deleteEdges {s(x, x * of a)}
  have ht (y z : FreeGroup ι) (h : Γ.Adj y z) (b : ι) (hb : y * of b = z) : p y = p z := by
    have hn : ¬ (y = x ∧ b = a) := by
      rintro ⟨rfl, rfl⟩
      exact (deleteEdges_adj.mp h).2 (by rw [← hb]; exact Set.mem_singleton _)
    rw [← hb, hp, ite_eq_right hn, add_zero]
  have he (y z) (q : Γ.Walk y z) : p y = p z := by
    induction q with
    | nil => rfl
    | cons h q ih =>
      refine Eq.trans ?_ ih
      obtain ⟨b, hb | hb⟩ := (deleteEdges_adj.mp h).1
      · exact ht _ _ h b hb
      · exact (ht _ _ h.symm b hb).symm
  rw [isBridge_iff]
  rintro ⟨q⟩
  have hh := he _ _ q
  rw [hp, ite_eq_left ⟨rfl, rfl⟩] at hh
  omega

theorem freeGroupGraph_isTree (ι : Type u) : (freeGroupGraph ι).IsTree := by
  refine { preconnected := fun x y => ?_, nonempty := inferInstance,
           isAcyclic := isAcyclic_iff_forall_adj_isBridge.mpr ?_ }
  · simpa using freeGroupGraph_reachable x (x⁻¹ * y)
  rintro x y ⟨a, h | h⟩
  · rw [← h]
    exact freeGroupGraph_bridge x a
  · rw [← h, Sym2.eq_swap]
    exact freeGroupGraph_bridge y a

theorem freeGroupGraph_no_inversion (g : FreeGroup ι) {x y : FreeGroup ι}
    (h : (freeGroupGraph ι).Adj x y) (hx : g * x = y) (hy : g * y = x) : False := by
  obtain ⟨p, hp⟩ := freeGroup_edge_potential (ι := ι) (fun _ _ => 1)
  have he (a : ι) (x y : FreeGroup ι) (h : x * of a = y)
      (hx : g * x = y) (hy : g * y = x) : False := by
    have hh := hp x a
    have hk := hp (g * x) a
    rw [mul_assoc, h, hx, hy] at hk
    rw [h] at hh
    omega
  obtain ⟨a, h | h⟩ := h
  · exact he a x y h hx hy
  · exact he a y x h hy hx

end B0192
