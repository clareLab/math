module

public import B0192.Tree.LetterMultiplicity

public section

namespace B0192

open FreeGroup (mk mul_mk mk_eq_inv_of mk_eq_of IsReduced)

universe u

variable {ι H : Type u} [Group H]

theorem nodup_of_prefix_values (L : List (ι × Bool)) (hr : IsReduced L)
    (hf : ∀ p ∈ L, FreeOn {mk L} {p.1}ᶜ)
    (q : FreeGroup ι →* H) (f : ι → H)
    (hq : ∀ U V x b, L = U ++ (x, b) :: V →
      q (mk U) = if b then f x else f x * q (FreeGroup.of x))
    (hk : ∀ M : List (ι × Bool), (∀ p ∈ M, p ∈ L) → q (mk M) = 1 →
      mk M ∈ Subgroup.normalClosure {mk L}) :
    (L.map Prod.fst).Nodup := by
  classical
  have he (U V W : List (ι × Bool)) (x : ι) (b c : Bool)
      (hl : L = U ++ (x, b) :: (V ++ (x, c) :: W)) :
      (if b then f x else f x * q (FreeGroup.of x)) * q (mk [(x, b)]) * q (mk V) =
        if c then f x else f x * q (FreeGroup.of x) := by
    have hh := hq (U ++ [(x, b)] ++ V) W x c (by simpa using hl)
    rw [← mul_mk, ← mul_mk, map_mul, map_mul, hq _ _ _ _ hl] at hh
    exact hh
  have hs : HasConsistentSigns L := by
    apply consistentSigns_of_freeOn L hr hf
    intro U V W x b c hl hn
    refine hk V ?_ ?_
    · intro p hp
      rw [hl]
      simp [hp]
    have hh := he U V W x b c hl
    cases b <;> cases c <;> first | exact (hn rfl).elim |
      simpa only [Bool.false_eq_true, ite_false, ite_true, mk_eq_inv_of, mk_eq_of, map_inv,
        mul_inv_cancel_right, mul_eq_left] using hh
  apply nodup_of_consistentSigns L hs
  intro U V W x b hl
  refine hk _ ?_ ?_
  · intro p hp
    rw [hl]
    simp at hp ⊢
    tauto
  have hh := he U V W x b b hl
  rw [mul_assoc, mul_eq_left, ← map_mul, mul_mk] at hh
  exact hh

end B0192
