module

public import B0192.Tree.LetterOccurrences
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

public section

namespace B0192

open FreeGroup (mk mul_mk mk_eq_inv_of mk_eq_of)

universe u

variable {ι : Type u} [DecidableEq ι]

theorem exists_letter_count (x : ι) (b : Bool) :
    ∃ p : FreeGroup ι →* Multiplicative ℤ, ∀ L : List (ι × Bool),
      (∀ c, (x, c) ∈ L → c = b) → (p (mk L)).toAdd = ((L.map Prod.fst).count x : ℤ) := by
  let f (y : ι) : Multiplicative ℤ :=
    if y = x then Multiplicative.ofAdd (if b then 1 else -1) else 1
  let p := FreeGroup.lift f
  refine ⟨p, ?_⟩
  intro L h
  induction L with
  | nil => rw [show mk ([] : List (ι × Bool)) = 1 from rfl, map_one]; rfl
  | cons a L ih =>
    obtain ⟨y, c⟩ := a
    have hh := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    rw [show mk ((y, c) :: L) = mk [(y, c)] * mk L from rfl,
      map_mul, toAdd_mul, hh, List.map_cons]
    by_cases hy : y = x
    · subst y
      obtain rfl := h c List.mem_cons_self
      cases c <;> simp [p, mk_eq_inv_of, mk_eq_of, f, add_comm]
    cases c <;> simp [p, mk_eq_inv_of, mk_eq_of, f, hy]

theorem letter_count_dvd {L M : List (ι × Bool)} (x : ι) (b : Bool)
    (h : ∀ c, (x, c) ∈ L → c = b) (h' : ∀ c, (x, c) ∈ M → c = b)
    (hm : mk M ∈ Subgroup.normalClosure {mk L}) :
    (L.map Prod.fst).count x ∣ (M.map Prod.fst).count x := by
  obtain ⟨p, hp⟩ := exists_letter_count x b
  let N := Subgroup.zpowers (p (mk L))
  have hk : Subgroup.normalClosure {mk L} ≤ N.comap p :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers _))
  obtain ⟨k, he⟩ := Subgroup.mem_zpowers_iff.mp (show p (mk M) ∈ N from hk hm)
  have he' := congrArg Multiplicative.toAdd he
  rw [toAdd_zpow, smul_eq_mul, hp L h, hp M h'] at he'
  have hd : ((L.map Prod.fst).count x : ℤ) ∣ ((M.map Prod.fst).count x : ℤ) :=
    ⟨k, he'.symm.trans (mul_comm _ _)⟩
  exact_mod_cast hd

theorem nodup_of_consistentSigns (L : List (ι × Bool)) (hs : HasConsistentSigns L)
    (h : ∀ U V W x b, L = U ++ (x, b) :: (V ++ (x, b) :: W) →
      mk ((x, b) :: V) ∈ Subgroup.normalClosure {mk L}) : (L.map Prod.fst).Nodup := by
  suffices ∀ U T, L = U ++ T → (T.map Prod.fst).Nodup from this [] L rfl
  intro U T he
  induction T generalizing U with
  | nil => simp
  | cons p T ih =>
    obtain ⟨x, b⟩ := p
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (U ++ [(x, b)]) (by simpa using he)⟩
    intro hm
    obtain ⟨⟨y, c⟩, hy, hx⟩ := List.mem_map.mp hm
    change y = x at hx
    subst y
    have hb : (x, b) ∈ L := by rw [he]; simp
    have hc : c = b := hs x c b (by rw [he]; simp [hy]) hb
    subst c
    obtain ⟨V, W, rfl⟩ := List.append_of_mem hy
    have hd := letter_count_dvd x b (fun d hd => hs x d b hd hb)
      (fun d hd => hs x d b (by rw [he]; simp at hd ⊢; tauto) hb) (h U V W x b he)
    rw [he] at hd
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

end B0192
