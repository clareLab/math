module

public import B0079.Join.Cover
public import B0079.Network.Copies

@[expose] public section

namespace B0079

open B0073 Finset

noncomputable section

theorem sum_divergence_eq_zero {V A M : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    [AddCommGroup M] {ends : A → V × V} {m : A → M} (hm : IsCirculation ends m)
    (P : V → Prop) [DecidablePred P] :
    ∑ a, ((if P (ends a).2 then m a else 0) - (if P (ends a).1 then m a else 0)) = 0 := by
  rw [← sum_divergence_filter]
  exact Finset.sum_eq_zero fun v _ => hm v

namespace Gluing

variable {n : ℕ} {N : Fin n → Network} (W : Gluing N)

def gadgetOf : W.Vertex → Option W.L
  | .inl (u, _) => some u
  | .inr _ => none

def copyOf : W.Vertex → Option (Σ t, W.R t)
  | .inl _ => none
  | .inr ⟨t, κ, _⟩ => some ⟨t, κ⟩

variable {M : Type*} [AddCommGroup M] (m : W.join.E ⊕ W.join.S → M)

def entryValue (p : W.L × Fin n) : M := m (.inl (.inr (.inr (p.1, p.2, true))))

def exitValue (p : W.L × Fin n) : M := m (.inl (.inr (.inr (p.1, p.2, false))))

def difference (p : W.L × Fin n) : M := W.entryValue m p - W.exitValue m p

theorem sum_join {M : Type*} [AddCommGroup M] (f : W.join.E ⊕ W.join.S → M) :
    ∑ a, f a = (∑ u, (f (.inl (.inl (u, true))) + f (.inl (.inl (u, false))))) +
      (∑ t, ∑ κ : W.R t, ∑ e : (N t).E, f (.inl (.inr (.inl ⟨t, κ, e⟩)))) +
      (∑ p : W.L × Fin n,
        (f (.inl (.inr (.inr (p.1, p.2, true)))) + f (.inl (.inr (.inr (p.1, p.2, false)))))) +
      ∑ u, f (.inr u) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_bool]
  abel

theorem gadget_sum {m : W.join.E ⊕ W.join.S → M}
    (hm : IsCirculation W.join.augmentedEnds m) (u : W.L) :
    ∑ t, W.difference m (u, t) = 0 := by
  have h := sum_divergence_eq_zero hm (fun v => W.gadgetOf v = some u)
  rw [sum_join] at h
  simp only [join, Network.augmentedEnds, joinEnds, gadgetOf, Option.some.injEq,
    reduceCtorEq, ite_false, sub_self, add_zero, Finset.sum_const_zero, zero_add,
    sub_zero, zero_sub] at h
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_prod_fst_eq] at h
  simp only [difference, entryValue, exitValue, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact neg_add_eq_zero.mp h

theorem copy_sum {m : W.join.E ⊕ W.join.S → M}
    (hm : IsCirculation W.join.augmentedEnds m) (t : Fin n) (κ : W.R t) :
    ∑ p : W.L × Fin n, (if (⟨p.2, (W.equiv p.2 p.1).1⟩ : Σ t, W.R t) = ⟨t, κ⟩ then
      W.difference m p else 0) = 0 := by
  have h := sum_divergence_eq_zero hm (fun v => W.copyOf v = some ⟨t, κ⟩)
  rw [sum_join] at h
  simp only [join, Network.augmentedEnds, joinEnds, copyOf, Option.some.injEq,
    reduceCtorEq, ite_false, sub_self, add_zero, Finset.sum_const_zero, zero_add,
    sub_zero, zero_sub] at h
  simp only [difference, entryValue, exitValue]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
  split_ifs
  · abel
  · simp

theorem isCirculation_difference {m : W.join.E ⊕ W.join.S → M}
    (hm : IsCirculation W.join.augmentedEnds m) :
    IsCirculation W.gluingEnds (W.difference m) := by
  rintro (u | ⟨t, κ⟩)
  · unfold divergence
    simp only [gluingEnds, Finset.sum_filter, reduceCtorEq, ite_false, Finset.sum_const_zero,
      zero_sub, Sum.inl.injEq, neg_eq_zero]
    rw [sum_prod_fst_eq]
    exact W.gadget_sum hm u
  · unfold divergence
    simp only [gluingEnds, Finset.sum_filter, reduceCtorEq, ite_false, Finset.sum_const_zero,
      sub_zero, Sum.inr.injEq]
    exact W.copy_sum hm t κ

end Gluing

end

end B0079
