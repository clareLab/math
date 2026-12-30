module

public import B0192.Tree.Amalgamation
public import Mathlib.Data.List.Induction

@[expose] public section

namespace B0192

universe u

variable {A B P : Type u} [Group A] [Group B] [Group P]
  (l : A →* P) (r : B →* P)

def alternatingProduct (L : List (A × B)) : P :=
  (L.map fun x => l x.1 * r x.2).prod

theorem alternatingProduct_nil : alternatingProduct l r [] = 1 := rfl

theorem alternatingProduct_cons (x : A × B) (L : List (A × B)) :
    alternatingProduct l r (x :: L) = l x.1 * r x.2 * alternatingProduct l r L := by
  simp [alternatingProduct]

theorem alternatingProduct_append (L M : List (A × B)) :
    alternatingProduct l r (L ++ M) = alternatingProduct l r L * alternatingProduct l r M := by
  simp [alternatingProduct]

theorem alternatingProduct_rotate (L M : List (A × B)) :
    IsConj (alternatingProduct l r (L ++ M)) (alternatingProduct l r (M ++ L)) := by
  rw [alternatingProduct_append, alternatingProduct_append]
  exact isConj_iff.mpr ⟨alternatingProduct l r M, by simp [mul_assoc]⟩

variable {l r}

theorem IsAmalgam.exists_alternatingProduct {a : A} {b : B} (h : IsAmalgam l r a b)
    (w : P) : ∃ L, alternatingProduct l r L = w := by
  apply h.induction (fun x => ∃ L, alternatingProduct l r L = x)
  · exact fun x => ⟨[(x, 1)], by simp [alternatingProduct]⟩
  · exact fun y => ⟨[(1, y)], by simp [alternatingProduct]⟩
  rintro _ _ ⟨L, rfl⟩ ⟨M, rfl⟩
  exact ⟨_, alternatingProduct_append l r L M⟩

theorem alternatingProduct_shorter {L : List (A × B)} {x : A × B}
    (hx : x ∈ L) (hl : 2 ≤ L.length) (h : x.1 = 1 ∨ x.2 = 1) :
    ∃ M, IsConj (alternatingProduct l r L) (alternatingProduct l r M) ∧ M.length < L.length := by
  obtain ⟨S, T, rfl⟩ := List.append_of_mem hx
  have hc := alternatingProduct_rotate l r S (x :: T)
  rw [List.cons_append] at hc
  suffices ∀ U : List (A × B), U ≠ [] →
      ∃ M, IsConj (alternatingProduct l r (x :: U)) (alternatingProduct l r M) ∧
        M.length = U.length by
    have hu : T ++ S ≠ [] := by
      intro he
      have hh := congrArg List.length he
      simp only [List.length_append, List.length_cons, List.length_nil] at hl hh
      omega
    obtain ⟨M, hm, he⟩ := this _ hu
    refine ⟨M, hc.trans hm, ?_⟩
    rw [he, List.length_append, List.length_append, List.length_cons]
    omega
  intro U hu
  rcases h with ha | hb
  · induction U using List.reverseRecOn with
    | nil => exact (hu rfl).elim
    | append_singleton U y _ =>
      refine ⟨U ++ [(y.1, y.2 * x.2)], ?_, by simp⟩
      have hr := alternatingProduct_rotate l r [x] (U ++ [y])
      apply hr.trans
      suffices alternatingProduct l r ((U ++ [y]) ++ [x]) =
          alternatingProduct l r (U ++ [(y.1, y.2 * x.2)]) by rw [this]
      simp [alternatingProduct, ha, mul_assoc]
  obtain ⟨y, U, rfl⟩ := List.exists_cons_of_ne_nil hu
  refine ⟨(x.1 * y.1, y.2) :: U, ?_, rfl⟩
  suffices alternatingProduct l r (x :: y :: U) =
      alternatingProduct l r ((x.1 * y.1, y.2) :: U) by rw [this]
  simp [alternatingProduct, hb, mul_assoc]

theorem IsAmalgam.exists_cyclically_reduced {a : A} {b : B} (h : IsAmalgam l r a b)
    {w : P} (hl : ∀ x, ¬ IsConj w (l x)) (hr : ∀ y, ¬ IsConj w (r y)) :
    ∃ L, IsConj w (alternatingProduct l r L) ∧ 0 < L.length ∧
      (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) ∧
      ∀ M, IsConj w (alternatingProduct l r M) → L.length ≤ M.length := by
  classical
  let p (n : ℕ) := ∃ L, IsConj w (alternatingProduct l r L) ∧ L.length = n
  obtain ⟨U, hu⟩ := h.exists_alternatingProduct w
  have hp : ∃ n, p n := ⟨_, U, by rw [hu], rfl⟩
  obtain ⟨L, hc, he⟩ := Nat.find_spec hp
  have hm (M) (hh : IsConj w (alternatingProduct l r M)) : L.length ≤ M.length :=
    he.trans_le (Nat.find_min' hp ⟨M, hh, rfl⟩)
  have hn : L ≠ [] := by
    rintro rfl
    apply hl 1
    rwa [map_one]
  refine ⟨L, hc, List.length_pos_iff.mpr hn, ?_, hm⟩
  intro x hx
  by_contra! hh
  have hd : x.1 = 1 ∨ x.2 = 1 := or_iff_not_imp_left.mpr hh
  by_cases ht : 2 ≤ L.length
  · obtain ⟨M, hM, hlt⟩ := alternatingProduct_shorter (l := l) (r := r) hx ht hd
    exact hlt.not_ge (hm M (hc.trans hM))
  obtain ⟨y, U, rfl⟩ := List.exists_cons_of_ne_nil hn
  have hu : U = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at ht; omega)
  subst U
  have hxy : x = y := List.mem_singleton.mp hx
  subst x
  rcases hd with ha | hb
  · apply hr y.2
    simpa [alternatingProduct, ha] using hc
  apply hl y.1
  simpa [alternatingProduct, hb] using hc

end B0192
