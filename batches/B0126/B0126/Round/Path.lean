module

public import B0126.Round.Main
public import B0126.Flow.Forwarding

@[expose] public section

universe u

namespace B0126

open B0073 B0073.Network
open scoped ENNReal

namespace Network

def pathNetwork : B0073.Network where
  V := Fin 3
  E := Fin 2
  S := Unit
  ends e := (e.castSucc, e.succ)
  cap _ := 1
  src _ := 0
  snk _ := 2

theorem pathNetwork_hasLeafTerminals : pathNetwork.HasLeafTerminals := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => show (0 : Fin 3) ≠ 2 by decide,
    fun _ => ⟨?_, ?_⟩⟩
  · show (Finset.univ.filter fun e : Fin 2 =>
      (e.castSucc, e.succ).1 = (0 : Fin 3) ∨ (e.castSucc, e.succ).2 = 0).card = 1
    decide
  · show (Finset.univ.filter fun e : Fin 2 =>
      (e.castSucc, e.succ).1 = (2 : Fin 3) ∨ (e.castSucc, e.succ).2 = 2).card = 1
    decide

theorem pathNetwork_achievesRate (F : Type*) [Field F] : pathNetwork.AchievesRate F 1 1 :=
  achievesRate_of_walks (fun _ => [((0 : Fin 2), true), ((1 : Fin 2), true)])
    (fun _ => isWalk_cons.mpr ⟨rfl, isWalk_cons.mpr ⟨rfl, isWalk_nil.mpr rfl⟩⟩)
    (by decide)

theorem pathNetwork_linearCodingCapacity (F : Type*) [Field F] :
    pathNetwork.linearCodingCapacity F = 1 :=
  linearCodingCapacity_eq_one _ pathNetwork_hasLeafTerminals (fun _ => rfl) () one_pos
    (pathNetwork_achievesRate F)

theorem pathNetwork_lt_of_roundAchievesRate (F : Type*) [Field F] {k T : ℕ} (hT : 0 < T)
    (h : Network.RoundAchievesRate pathNetwork F k T) : k < T := by
  classical
  obtain ⟨R, hcap, hcaus, hdec⟩ := h
  have hrec : ∀ (e : Fin 2) (b : Bool), (if b then e.succ else e.castSucc) = (2 : Fin 3) →
      e = 1 ∧ b = true := by decide
  set S : Finset (pathNetwork.S × Fin k → F) := (Finset.Ico 1 T).biUnion fun τ =>
    (((R τ).filter fun t => decide (t.edge = (1 : Fin 2))).map (·.codingVector)).toFinset
    with hSdef
  have hsub : pathNetwork.knowledge Prod.fst ((List.range T).flatMap R) (2 : Fin 3) ≤
      Submodule.span F (S : Set (pathNetwork.S × Fin k → F)) := by
    apply Submodule.span_le.mpr
    rintro x (⟨j, hj, rfl⟩ | ⟨t, ht, hrt, rfl⟩)
    · exact absurd hj (show ¬ ((0 : Fin 3) = 2) by decide)
    · obtain ⟨τ, hτ, htR⟩ := List.mem_flatMap.mp ht
      have hτT := List.mem_range.mp hτ
      obtain ⟨he, hb⟩ := hrec t.edge t.forward hrt
      rcases Nat.eq_zero_or_pos τ with rfl | hτ0
      · have hk := hcaus 0 hT t htR
        have hs : pathNetwork.sender t = (1 : Fin 3) := by
          obtain ⟨e, b, y⟩ := t
          simp only at he hb
          subst he hb
          rfl
        rw [hs] at hk
        have hbot : pathNetwork.knowledge Prod.fst ((List.range 0).flatMap R) (1 : Fin 3) ≤
            Submodule.span F (S : Set (pathNetwork.S × Fin k → F)) := by
          apply Submodule.span_le.mpr
          rintro y (⟨j, hj, rfl⟩ | ⟨t', ht', -, rfl⟩)
          · exact absurd hj (show ¬ ((0 : Fin 3) = 1) by decide)
          · simp at ht'
        exact hbot hk
      · apply Submodule.subset_span
        rw [Finset.mem_coe, hSdef, Finset.mem_biUnion]
        refine ⟨τ, Finset.mem_Ico.mpr ⟨hτ0, hτT⟩, ?_⟩
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨t, List.mem_filter.mpr ⟨htR, by simpa using he⟩, rfl⟩
  have hS : S.card ≤ T - 1 := by
    calc S.card ≤ ∑ τ ∈ Finset.Ico 1 T, ((((R τ).filter fun t =>
          decide (t.edge = (1 : Fin 2))).map (·.codingVector)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ τ ∈ Finset.Ico 1 T, 1 := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          calc _ ≤ (((R τ).filter fun t =>
                  decide (t.edge = (1 : Fin 2))).map (·.codingVector)).length :=
                List.toFinset_card_le _
            _ = pathNetwork.load (R τ) (1 : Fin 2) := by
              simp [load, List.countP_eq_length_filter]
              rfl
            _ ≤ 1 := hcap τ (Finset.mem_Ico.mp hτ).2 (1 : Fin 2)
      _ = T - 1 := by simp
  have hmem : ∀ a, (Pi.single ((), a) 1 : pathNetwork.S × Fin k → F) ∈
      Submodule.span F (S : Set (pathNetwork.S × Fin k → F)) := fun a => hsub (hdec ((), a))
  have hli : LinearIndependent F fun a : Fin k =>
      (Pi.single ((), a) 1 : pathNetwork.S × Fin k → F) := by
    have := (Pi.basisFun F (pathNetwork.S × Fin k)).linearIndependent.comp
      (fun a : Fin k => (((), a) : pathNetwork.S × Fin k)) fun a b hab => (Prod.ext_iff.mp hab).2
    convert this using 1
    funext a
    simp [Pi.basisFun_apply]
  have hli' : LinearIndependent F fun a : Fin k =>
      (⟨_, hmem a⟩ : Submodule.span F (S : Set (pathNetwork.S × Fin k → F))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 := finrank_span_finset_le_card (R := F) S
  rw [Fintype.card_fin] at h1
  have := h1.trans (h2.trans hS)
  omega

end Network

open Network in
theorem round_capacity : Statements.RoundCapacity.{u} :=
  ⟨fun N F _ => roundCapacity_eq_linearCodingCapacity N F, pathNetwork, fun _ => rfl,
    Fintype.card_unit, fun F _ => ⟨pathNetwork_linearCodingCapacity F, pathNetwork_achievesRate F,
      fun _ _ hT h => pathNetwork_lt_of_roundAchievesRate F hT h⟩⟩

end B0126
