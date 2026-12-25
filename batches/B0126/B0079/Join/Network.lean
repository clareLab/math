module

public import B0079.Schedule.Underlying
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace B0079

open B0073

noncomputable section

structure Gluing {n : ℕ} (N : Fin n → Network) where
  L : Type
  R : Fin n → Type
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  [fintypeR : ∀ t, Fintype (R t)]
  [decEqR : ∀ t, DecidableEq (R t)]
  equiv : ∀ t, L ≃ R t × (N t).S

attribute [instance] Gluing.fintypeL Gluing.decEqL Gluing.fintypeR Gluing.decEqR

namespace Gluing

variable {n : ℕ} {N : Fin n → Network} (W : Gluing N)

abbrev Vertex : Type := (W.L × Fin 4) ⊕ (Σ t, W.R t × (N t).V)

abbrev Edge : Type := (W.L × Bool) ⊕ ((Σ t, W.R t × (N t).E) ⊕ (W.L × Fin n × Bool))

def joinEnds : W.Edge → W.Vertex × W.Vertex
  | .inl (u, false) => (.inl (u, 0), .inl (u, 1))
  | .inl (u, true) => (.inl (u, 2), .inl (u, 3))
  | .inr (.inl ⟨t, κ, e⟩) => (.inr ⟨t, κ, ((N t).ends e).1⟩, .inr ⟨t, κ, ((N t).ends e).2⟩)
  | .inr (.inr (u, t, true)) =>
    (.inl (u, 1), .inr ⟨t, (W.equiv t u).1, (N t).src (W.equiv t u).2⟩)
  | .inr (.inr (u, t, false)) =>
    (.inr ⟨t, (W.equiv t u).1, (N t).snk (W.equiv t u).2⟩, .inl (u, 2))

abbrev join : Network where
  V := W.Vertex
  E := W.Edge
  S := W.L
  ends := W.joinEnds
  cap _ := 1
  src u := .inl (u, 0)
  snk u := .inl (u, 3)

theorem sigma_eq_iff {t : Fin n} {a a' : W.R t × (N t).V} :
    (⟨t, a⟩ : Σ t, W.R t × (N t).V) = ⟨t, a'⟩ ↔ a = a' := by
  constructor
  · intro h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro rfl
    rfl

theorem inner_inj (hN : ∀ t, (N t).IsSimple) {t t' : Fin n} {κ : W.R t} {κ' : W.R t'}
    {e : (N t).E} {e' : (N t').E}
    (h : W.joinEnds (.inr (.inl ⟨t, κ, e⟩)) = W.joinEnds (.inr (.inl ⟨t', κ', e'⟩)) ∨
      W.joinEnds (.inr (.inl ⟨t, κ, e⟩)) = (W.joinEnds (.inr (.inl ⟨t', κ', e'⟩))).swap) :
    (⟨t, κ, e⟩ : Σ t, W.R t × (N t).E) = ⟨t', κ', e'⟩ := by
  have key : t = t' := by
    rcases h with h | h
    · have h1 := congrArg Prod.fst h
      simp only [joinEnds] at h1
      exact (Sigma.mk.inj (Sum.inr.inj h1)).1
    · have h1 := congrArg Prod.fst h
      simp only [joinEnds, Prod.fst_swap] at h1
      exact (Sigma.mk.inj (Sum.inr.inj h1)).1
  subst key
  rcases h with h | h
  · simp only [joinEnds, Prod.mk.injEq, Sum.inr.injEq, sigma_eq_iff] at h
    obtain ⟨⟨rfl, h1⟩, -, h2⟩ := h
    rw [(hN t).2 e e' (Or.inl (Prod.ext h1 h2))]
  · simp only [joinEnds, Prod.swap_prod_mk, Prod.mk.injEq, Sum.inr.injEq, sigma_eq_iff] at h
    obtain ⟨⟨rfl, h1⟩, -, h2⟩ := h
    rw [(hN t).2 e e' (Or.inr (Prod.ext h1 h2))]

theorem isSimple_join (hN : ∀ t, (N t).IsSimple) : W.join.IsSimple := by
  constructor
  · rintro (⟨u, _ | _⟩ | ⟨t, κ, e⟩ | ⟨u, t, _ | _⟩) h <;>
      simp only [join, joinEnds, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
        sigma_eq_iff, true_and, Fin.reduceEq, and_false] at h
    exact (hN t).1 e h
  · rintro (⟨u, _ | _⟩ | ⟨t, κ, e⟩ | ⟨u, t, _ | _⟩) (⟨u', _ | _⟩ | ⟨t', κ', e'⟩ | ⟨u', t', _ | _⟩)
      h
    all_goals first
      | exact congrArg (fun x => Sum.inr (Sum.inl x)) (W.inner_inj hN h)
      | (simp only [join, joinEnds, Prod.swap_prod_mk, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, reduceCtorEq, and_false, false_and, or_false, Fin.reduceEq,
          and_true, and_self] at h ⊢; done)
      | (simp only [join, joinEnds, Prod.swap_prod_mk, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, reduceCtorEq, and_false, or_false, Fin.reduceEq,
          and_true, and_self] at h ⊢
         first
          | exact h
          | exact ⟨h.1, (Sigma.mk.inj h.2).1⟩
          | exact ⟨h.2, (Sigma.mk.inj h.1).1⟩)

theorem hasLeafTerminals_join : W.join.HasLeafTerminals := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun u => ⟨?_, ?_⟩⟩
  · simpa [join] using h
  · simpa [join] using h
  · simp [join] at h
  · refine Finset.card_eq_one.mpr ⟨.inl (u, false), Finset.ext fun e => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    rcases e with ⟨u', _ | _⟩ | ⟨t, κ, e⟩ | ⟨u', t, _ | _⟩ <;> simp [join, joinEnds]
  · refine Finset.card_eq_one.mpr ⟨.inl (u, true), Finset.ext fun e => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    rcases e with ⟨u', _ | _⟩ | ⟨t, κ, e⟩ | ⟨u', t, _ | _⟩ <;> simp [join, joinEnds]

end Gluing

end

end B0079
