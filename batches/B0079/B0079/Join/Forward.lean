module

public import B0079.Join.Network
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace B0079

open B0073

noncomputable section

universe u

namespace Gluing

variable {n : ℕ} {N : Fin n → Network} (W : Gluing N) {F : Type u} [Field F] {k : ℕ}

def embed (t : Fin n) (κ : W.R t) : ((N t).S × Fin k → F) →ₗ[F] (W.L × Fin k → F) where
  toFun c p := if (W.equiv t p.1).1 = κ then c ((W.equiv t p.1).2, p.2) else 0
  map_add' c d := by
    ext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a c := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem embed_single (t : Fin n) (κ : W.R t) (i : (N t).S) (j : Fin k) :
    W.embed (F := F) t κ (Pi.single (i, j) 1) = Pi.single ((W.equiv t).symm (κ, i), j) 1 := by
  ext ⟨u, j'⟩
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq]
  by_cases hu : W.equiv t u = (κ, i)
  · have hu' : u = (W.equiv t).symm (κ, i) := (Equiv.eq_symm_apply _).mpr hu
    rw [hu]
    simp [hu']
  · have hu' : u ≠ (W.equiv t).symm (κ, i) := fun h => hu ((Equiv.eq_symm_apply _).mp h)
    have h1 : ¬ (u = (W.equiv t).symm (κ, i) ∧ j' = j) := fun h => hu' h.1
    simp only [h1, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 h2.1) hu
    · rfl
    · rfl

abbrev Outer : Type := (W.L × Bool) ⊕ (W.L × Bool)

variable (t : Fin n)

def outerSender : W.Outer → W.join.V
  | .inl (u, false) => .inl (u, 0)
  | .inl (u, true) => .inl (u, 2)
  | .inr (u, true) => .inl (u, 1)
  | .inr (u, false) => .inr ⟨t, (W.equiv t u).1, (N t).snk (W.equiv t u).2⟩

def outerReceiver : W.Outer → W.join.V
  | .inl (u, false) => .inl (u, 1)
  | .inl (u, true) => .inl (u, 3)
  | .inr (u, true) => .inr ⟨t, (W.equiv t u).1, (N t).src (W.equiv t u).2⟩
  | .inr (u, false) => .inl (u, 2)

def outerTime (H : ℕ) : W.Outer → ℕ
  | .inl (_, false) => 0
  | .inl (_, true) => H + 3
  | .inr (_, true) => 1
  | .inr (_, false) => H + 2

def outerEdge : W.Outer → W.join.E
  | .inl p => .inl p
  | .inr (u, b) => .inr (.inr (u, t, b))

def outerSession : W.Outer → W.L
  | .inl (u, _) => u
  | .inr (u, _) => u

theorem ends_outerEdge (o : W.Outer) :
    W.join.ends (W.outerEdge t o) = (W.outerSender t o, W.outerReceiver t o) := by
  rcases o with ⟨u, _ | _⟩ | ⟨u, _ | _⟩ <;> rfl

theorem outerEdge_injective : Function.Injective (W.outerEdge t) := by
  rintro (⟨u, b⟩ | ⟨u, b⟩) (⟨u', b'⟩ | ⟨u', b'⟩) h <;>
    simp only [outerEdge, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, true_and]
      at h ⊢
  all_goals exact h

variable {m : ℕ} (C : ScheduledCode F (toGraphNetwork (N t)) m k)

def horizon : ℕ := Finset.univ.sup C.time + 1

theorem time_lt_horizon (τ : C.ι) : C.time τ < horizon t C :=
  Nat.lt_succ_of_le (Finset.le_sup (f := C.time) (Finset.mem_univ τ))

abbrev Index : Type := (W.Outer × Fin k) ⊕ (W.R t × C.ι)

def joinSender : W.Index t C → W.join.V
  | .inl (o, _) => W.outerSender t o
  | .inr (κ, τ) => .inr ⟨t, κ, C.sender τ⟩

def joinReceiver : W.Index t C → W.join.V
  | .inl (o, _) => W.outerReceiver t o
  | .inr (κ, τ) => .inr ⟨t, κ, C.receiver τ⟩

def joinTime : W.Index t C → ℕ
  | .inl (o, _) => W.outerTime (horizon t C) o
  | .inr (_, τ) => C.time τ + 2

def joinCoeff : W.Index t C → W.L × Fin k → F
  | .inl (o, j) => Pi.single (W.outerSession o, j) 1
  | .inr (κ, τ) => W.embed t κ (C.coeff τ)

def joinEdge : W.Index t C → W.join.E
  | .inl (o, _) => W.outerEdge t o
  | .inr (κ, τ) => .inr (.inl ⟨t, κ, Underlying.codeEdge C τ⟩)

theorem mk_joinEdge (x : W.Index t C) :
    s((W.join.ends (W.joinEdge t C x)).1, (W.join.ends (W.joinEdge t C x)).2) =
      s(W.joinSender t C x, W.joinReceiver t C x) := by
  rcases x with ⟨o, j⟩ | ⟨κ, τ⟩
  · show s((W.join.ends (W.outerEdge t o)).1, (W.join.ends (W.outerEdge t o)).2) = _
    rw [ends_outerEdge]
    rfl
  · exact congrArg (Sym2.map fun x : (N t).V => (Sum.inr ⟨t, κ, x⟩ : W.join.V))
      (Underlying.mk_codeEdge C τ)

theorem map_knowledge_le (κ : W.R t) (x : (N t).V) (n₀ : ℕ) :
    (knowledge F (toGraphNetwork (N t)) C.receiver C.time C.coeff x n₀).map (W.embed t κ) ≤
      knowledge F (toGraphNetwork W.join) (W.joinReceiver t C) (W.joinTime t C) (W.joinCoeff t C)
        (.inr ⟨t, κ, x⟩) (n₀ + 2) := by
  refine (Submodule.map_span_le _ _ _).mpr ?_
  rintro f (⟨⟨i, j⟩, hi, rfl⟩ | ⟨τ, hτ, hlt, rfl⟩)
  · rw [embed_single]
    have hw : W.equiv t ((W.equiv t).symm (κ, i)) = (κ, i) := Equiv.apply_symm_apply _ _
    refine coeff_mem_knowledge (N := toGraphNetwork W.join) (W.joinReceiver t C)
      (W.joinTime t C) (W.joinCoeff t C)
      (.inl (.inr ((W.equiv t).symm (κ, i), true), j)) ?_ ?_
    · show (Sum.inr ⟨t, (W.equiv t ((W.equiv t).symm (κ, i))).1,
        (N t).src (W.equiv t ((W.equiv t).symm (κ, i))).2⟩ : W.join.V) = _
      rw [hw]
      exact congrArg (fun y => (Sum.inr ⟨t, κ, y⟩ : W.join.V)) hi
    · show 1 < n₀ + 2
      omega
  · refine coeff_mem_knowledge (N := toGraphNetwork W.join) (W.joinReceiver t C)
      (W.joinTime t C) (W.joinCoeff t C)
      (.inr (κ, τ)) ?_ ?_
    · exact congrArg (fun y => (Sum.inr ⟨t, κ, y⟩ : W.join.V)) hτ
    · show C.time τ + 2 < n₀ + 2
      omega

theorem knowledge_le_horizon (x : (N t).V) (n₀ : ℕ) :
    knowledge F (toGraphNetwork (N t)) C.receiver C.time C.coeff x n₀ ≤
      knowledge F (toGraphNetwork (N t)) C.receiver C.time C.coeff x (horizon t C) := by
  refine Submodule.span_mono ?_
  rintro f (h | ⟨τ, hτ, -, rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨τ, hτ, time_lt_horizon t C τ, rfl⟩

theorem card_subtype_sum {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ] (f : α ⊕ β → γ)
    (e : γ) : Fintype.card {x // f x = e} =
      Fintype.card {a // f (.inl a) = e} + Fintype.card {b // f (.inr b) = e} := by
  rw [Fintype.card_congr (Equiv.subtypeSum (p := fun x => f x = e)), Fintype.card_sum]

theorem card_fiber_le (hkm : k ≤ m) (e : W.join.E) :
    Fintype.card {x // W.joinEdge t C x = e} ≤ m := by
  rw [card_subtype_sum]
  by_cases ho : Nonempty {p : W.Outer × Fin k // W.joinEdge t C (.inl p) = e}
  · obtain ⟨⟨p₀, hp₀⟩⟩ := ho
    have hi : Fintype.card {q : W.R t × C.ι // W.joinEdge t C (.inr q) = e} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨⟨κ, τ⟩, hq⟩ => ?_⟩
      rw [← hp₀] at hq
      rcases p₀ with ⟨⟨u, b⟩ | ⟨u, b⟩, j⟩ <;>
        simp [joinEdge, outerEdge] at hq
    rw [hi, add_zero]
    refine le_trans (Fintype.card_le_of_injective (fun p => p.1.2) ?_) ?_
    · rintro ⟨⟨o, j⟩, h⟩ ⟨⟨o', j'⟩, h'⟩ hj
      have hoo : o = o' := W.outerEdge_injective t (h.trans h'.symm)
      have hjj : j = j' := hj
      subst hoo hjj
      rfl
    · rw [Fintype.card_fin]
      exact hkm
  · rw [not_nonempty_iff] at ho
    rw [Fintype.card_eq_zero_iff.mpr ho, zero_add]
    by_cases hq : Nonempty {q : W.R t × C.ι // W.joinEdge t C (.inr q) = e}
    · obtain ⟨⟨⟨κ₀, τ₀⟩, hq₀⟩⟩ := hq
      have key : ∀ q : {q : W.R t × C.ι // W.joinEdge t C (.inr q) = e},
          q.1.1 = κ₀ ∧ Underlying.codeEdge C q.1.2 = Underlying.codeEdge C τ₀ := by
        rintro ⟨⟨κ, τ⟩, h⟩
        rw [← hq₀] at h
        simp only [joinEdge, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
          Prod.mk.injEq] at h
        exact h
      refine le_trans (Fintype.card_le_of_injective (fun q => (⟨q.1.2, (key q).2⟩ :
        {τ // Underlying.codeEdge C τ = Underlying.codeEdge C τ₀})) ?_)
        (Underlying.card_codeEdge_le C _)
      rintro ⟨⟨κ, τ⟩, h⟩ ⟨⟨κ', τ'⟩, h'⟩ hτ
      have h1 := (key ⟨⟨κ, τ⟩, h⟩).1
      have h2 := (key ⟨⟨κ', τ'⟩, h'⟩).1
      have h3 : τ = τ' := congrArg Subtype.val hτ
      simp only at h1 h2
      subst h1 h2 h3
      rfl
    · rw [not_nonempty_iff] at hq
      rw [Fintype.card_eq_zero_iff.mpr hq]
      exact Nat.zero_le m

include C in
theorem nonempty_joinCode (hN : ∀ t, (N t).IsSimple) (hkm : k ≤ m) :
    Nonempty (ScheduledCode F (toGraphNetwork W.join) m k) := by
  have hS := W.isSimple_join hN
  refine ⟨{
    ι := W.Index t C
    sender := W.joinSender t C
    receiver := W.joinReceiver t C
    time := W.joinTime t C
    coeff := W.joinCoeff t C
    adj := fun x => Underlying.adj_of_mk hS (W.joinEdge t C x) (W.mk_joinEdge t C x)
    causal := fun x => ?_
    decodes := fun u j => ⟨horizon t C + 4, ?_⟩
    usage := Underlying.usage_le_of_edge hS _ _ (W.joinEdge t C) (W.mk_joinEdge t C)
      (W.card_fiber_le t C hkm) }⟩
  · rcases x with ⟨⟨u, _ | _⟩ | ⟨u, _ | _⟩, j⟩ | ⟨κ, τ⟩
    · exact single_mem_knowledge (N := toGraphNetwork W.join) _ _ _ (u, j) rfl
    · exact coeff_mem_knowledge (N := toGraphNetwork W.join) (W.joinReceiver t C)
        (W.joinTime t C) (W.joinCoeff t C) (.inl (.inr (u, false), j)) rfl
        (by show horizon t C + 2 < horizon t C + 3; omega)
    · have hw : (W.equiv t).symm ((W.equiv t u).1, (W.equiv t u).2) = u :=
        Equiv.symm_apply_apply _ _
      obtain ⟨n₀, hn₀⟩ := C.decodes (W.equiv t u).2 j
      have h1 := W.map_knowledge_le t C (W.equiv t u).1 ((N t).snk (W.equiv t u).2) (horizon t C)
        (Submodule.mem_map_of_mem (knowledge_le_horizon t C _ n₀ hn₀))
      rw [embed_single, hw] at h1
      exact h1
    · exact coeff_mem_knowledge (N := toGraphNetwork W.join) (W.joinReceiver t C)
        (W.joinTime t C) (W.joinCoeff t C) (.inl (.inl (u, false), j)) rfl (by show 0 < 1; omega)
    · exact W.map_knowledge_le t C κ (C.sender τ) (C.time τ)
        (Submodule.mem_map_of_mem (C.causal τ))
  · exact coeff_mem_knowledge (N := toGraphNetwork W.join) (W.joinReceiver t C)
      (W.joinTime t C) (W.joinCoeff t C)
      (.inl (.inl (u, true), j)) rfl (by show horizon t C + 3 < horizon t C + 4; omega)

end Gluing

end

end B0079
