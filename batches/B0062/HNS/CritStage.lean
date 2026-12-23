module

public import HNS.StageFinal

/-!
# Building a stage from a permutation model with cores

`exists_stage`: a permutation model of `G` with a family of pairwise disjoint,
non-empty, cleanly expanding cores, actors `τ`, and a set `Bas` off which the
model is multiplicative on short words, twisted by the actors, and injective on
short words, gives a `Stage` whose enlarged bad set is bounded by a constant
times `|Bas| + |leak| + |out|`.
-/

@[expose] public section

namespace HNS

open Finset

variable {G : Type} [Group G] {S : Finset G}

open Classical in
/-- The points of the cores that a generator moves out of their core. -/
noncomputable def leakSet {N : ℕ} (act : G → Equiv.Perm (Fin N)) (S : Finset G)
    (cores : Finset (Finset (Fin N))) : Finset (Fin N) :=
  cores.biUnion fun K ↦ K.filter fun x ↦ ∃ s : ↥S, act (s : G) x ∉ K

/-- The points in no core. -/
def outSet {N : ℕ} (cores : Finset (Finset (Fin N))) : Finset (Fin N) :=
  univ \ cores.biUnion id

namespace Stage

variable {J : Type} {β : J → G ≃* G} {R : ℕ} {h : ℝ} (St : Stage S β R h)

theorem mem_bad₂ {x : Fin St.N} :
    x ∈ St.Bad₂ ↔ x ∈ St.Bad ∨ ∃ j, St.τ j x ∈ St.Bad ∨ (St.τ j).symm x ∈ St.Bad := by
  classical
  unfold Bad₂
  rw [Finset.mem_union, Finset.mem_filter]
  simp

/-- The enlarged bad set is at most `1 + 2|J|` times the bad set. -/
theorem card_bad₂_le [Fintype J] : St.Bad₂.card ≤ (1 + 2 * Fintype.card J) * St.Bad.card := by
  classical
  have hsub : St.Bad₂ ⊆ St.Bad ∪ (univ : Finset J).biUnion
      (fun j ↦ pre (St.τ j) St.Bad ∪ pre (St.τ j).symm St.Bad) := by
    intro x hx
    rcases St.mem_bad₂.mp hx with hx | ⟨j, hj⟩
    · exact Finset.mem_union_left _ hx
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      rcases hj with hj | hj
      · exact Finset.mem_union_left _ (mem_pre.mpr hj)
      · exact Finset.mem_union_right _ (mem_pre.mpr hj)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le St.Bad ((univ : Finset J).biUnion
    (fun j ↦ pre (St.τ j) St.Bad ∪ pre (St.τ j).symm St.Bad))
  have h3 : ((univ : Finset J).biUnion
      (fun j ↦ pre (St.τ j) St.Bad ∪ pre (St.τ j).symm St.Bad)).card ≤
      ∑ _j : J, (St.Bad.card + St.Bad.card) := by
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun j _ ↦ ?_))
    have h5 := Finset.card_union_le (pre (St.τ j) St.Bad) (pre (St.τ j).symm St.Bad)
    rw [card_pre, card_pre] at h5
    exact h5
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
  have h4 : (1 + 2 * Fintype.card J) * St.Bad.card =
      St.Bad.card + Fintype.card J * (St.Bad.card + St.Bad.card) := by ring
  omega

end Stage

/-- **A stage from a permutation model with cores.** -/
theorem exists_stage {J : Type} [Fintype J] (β : J → G ≃* G) (R : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (N : ℕ) (act : G → Equiv.Perm (Fin N)) (hone : act 1 = 1)
    (cores : Finset (Finset (Fin N)))
    (hdisj : ∀ K ∈ cores, ∀ D ∈ cores, K ≠ D → Disjoint K D)
    (hne : ∀ K ∈ cores, K.Nonempty)
    (hclean : ∀ K ∈ cores, ∀ U : Finset (Fin N), U ⊆ K → 2 * U.card ≤ K.card →
      γ * U.card ≤ 4 * (outEdges (fun s : ↥S ↦ act (s : G)) U K : ℝ))
    (τ : J → Equiv.Perm (Fin N)) (Bas : Finset (Fin N))
    (hmul : ∀ x, x ∉ Bas → ∀ (s : ↥S) (u : List ↥S), u.length < R →
      act ((s : G) * wordValue u) x = act (s : G) (act (wordValue u) x))
    (htwist : ∀ j x, x ∉ Bas → ∀ u : List ↥S, u.length ≤ R →
      τ j (act (wordValue u) x) = act (β j (wordValue u)) (τ j x))
    (hinj : ∀ x, x ∉ Bas → ∀ u u' : List ↥S, u.length ≤ R → u'.length ≤ R →
      wordValue u ≠ wordValue u' → act (wordValue u) x ≠ act (wordValue u') x) :
    ∃ St : Stage S β R (γ / 4), St.N = N ∧
      St.Bad₂.card ≤ (1 + 2 * Fintype.card J) *
        ((2 + (1 + S.card) ^ R) * (Bas.card + (leakSet act S cores).card) +
          (outSet cores).card) := by
  classical
  obtain ⟨Leak, hLeak⟩ : ∃ Leak : Finset (Fin N), Leak = leakSet act S cores := ⟨_, rfl⟩
  obtain ⟨Out, hOut⟩ : ∃ Out : Finset (Fin N), Out = outSet cores := ⟨_, rfl⟩
  rw [← hLeak, ← hOut]
  have hleak : ∀ K ∈ cores, ∀ x ∈ K, x ∉ Bas ∪ Leak → ∀ s : ↥S, act (s : G) x ∈ K := by
    intro K hK x hxK hx s
    by_contra hnot
    apply hx
    apply Finset.mem_union_right
    rw [hLeak]
    unfold leakSet
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hxK, s, hnot⟩⟩
  -- core models
  have hcmex : ∀ K : Finset (Fin N), ∃ cm : CoreModel S act R K,
      K ∈ cores → cm.B.card ≤ (1 + S.card) ^ R * (K ∩ (Bas ∪ Leak)).card := by
    intro K
    by_cases hK : K ∈ cores
    · obtain ⟨cm, hcm⟩ := exists_coreModel act hone K (Bas ∪ Leak) R (hleak K hK)
        (fun x hx s u hu ↦ hmul x (fun hb ↦ hx (Finset.mem_union_left _ hb)) s u hu)
        (fun x hx u hu hv ↦ by
          have h1 := hinj x (fun hb ↦ hx (Finset.mem_union_left _ hb)) u [] hu
            (Nat.zero_le _) (by simpa using hv)
          simpa [hone] using h1)
      exact ⟨cm, fun _ ↦ hcm⟩
    · obtain ⟨ρ, hρ⟩ := exists_completed_family (fun s : ↥S ↦ act (s : G)) K
      exact ⟨⟨ρ, univ, hρ, fun x hx ↦ absurd (Finset.mem_univ x) hx,
        ⟨fun _ _ _ _ _ x hx ↦ absurd (Finset.mem_univ x) hx,
          fun _ _ _ x hx ↦ absurd (Finset.mem_univ x) hx⟩⟩, fun hK' ↦ absurd hK' hK⟩
  choose cm hcm using hcmex
  obtain ⟨Bloc, hBloc⟩ : ∃ Bloc : Finset (Fin N),
      Bloc = cores.biUnion (fun K ↦ (cm K).B.map (Function.Embedding.subtype _)) := ⟨_, rfl⟩
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (Fin N), Bad = Bas ∪ Leak ∪ Out ∪ Bloc := ⟨_, rfl⟩
  have hBasLk : ∀ x, x ∉ Bad → x ∉ Bas ∪ Leak := fun x hx hb ↦
    hx (by rw [hBad]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hb))
  have hBas : ∀ x, x ∉ Bad → x ∉ Bas := fun x hx hb ↦
    hBasLk x hx (Finset.mem_union_left _ hb)
  have hOu : ∀ x, x ∉ Bad → x ∉ Out := fun x hx hb ↦
    hx (by rw [hBad]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hb))
  have hBl : ∀ x, x ∉ Bad → x ∉ Bloc := fun x hx hb ↦
    hx (by rw [hBad]; exact Finset.mem_union_right _ hb)
  -- the size of the bad set
  have hcardBloc : Bloc.card ≤ (1 + S.card) ^ R * (Bas.card + Leak.card) := by
    have h1 : Bloc.card ≤ ∑ K ∈ cores, (cm K).B.card := by
      rw [hBloc]
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ ↦ ?_))
      rw [Finset.card_map]
    have h2 : ∑ K ∈ cores, (cm K).B.card ≤
        ∑ K ∈ cores, (1 + S.card) ^ R * (K ∩ (Bas ∪ Leak)).card :=
      Finset.sum_le_sum (fun K hK ↦ hcm K hK)
    have h3 : ∑ K ∈ cores, (K ∩ (Bas ∪ Leak)).card ≤ (Bas ∪ Leak).card :=
      sum_card_inter_le cores (fun K ↦ K) hdisj (Bas ∪ Leak)
    have h4 := Finset.card_union_le Bas Leak
    rw [← Finset.mul_sum] at h2
    calc Bloc.card ≤ (1 + S.card) ^ R * ∑ K ∈ cores, (K ∩ (Bas ∪ Leak)).card :=
          le_trans h1 h2
      _ ≤ (1 + S.card) ^ R * (Bas.card + Leak.card) :=
          Nat.mul_le_mul_left _ (le_trans h3 h4)
  have hcardBad : Bad.card ≤ (2 + (1 + S.card) ^ R) * (Bas.card + Leak.card) + Out.card := by
    have h1 : Bad.card ≤ Bas.card + Leak.card + Out.card + Bloc.card := by
      rw [hBad]
      exact card_union4_le Bas Leak Out Bloc
    have h2 : (2 + (1 + S.card) ^ R) * (Bas.card + Leak.card) =
        2 * (Bas.card + Leak.card) + (1 + S.card) ^ R * (Bas.card + Leak.card) := by ring
    omega
  refine ⟨{ N := N
            act := act
            act_one := hone
            cores := cores
            disj := hdisj
            nonempty := hne
            cm := cm
            expand := fun K hK A ↦ completed_expansion (fun s : ↥S ↦ act (s : G)) K hγ
              (hclean K hK) (cm K).ρ (cm K).hρ A
            τ := τ
            Bad := Bad
            bad_out := ?_
            bad_leak := fun K hK x hxK hx s ↦ hleak K hK x hxK (hBasLk x hx) s
            bad_loc := ?_
            bad_twist := fun j x hx u hu ↦ htwist j x (hBas x hx) u hu
            bad_inj := fun x hx u u' hu hu' hv ↦ hinj x (hBas x hx) u u' hu hu' hv },
    rfl, ?_⟩
  · intro x hx
    have h1 := hOu x hx
    rw [hOut] at h1
    unfold outSet at h1
    rw [Finset.mem_sdiff] at h1
    have h2 : x ∈ cores.biUnion id := by
      by_contra hnot
      exact h1 ⟨Finset.mem_univ x, hnot⟩
    obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp h2
    exact ⟨K, hK, hxK⟩
  · intro K hK x hx hxB
    apply hBl (x : Fin N) hx
    rw [hBloc]
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_map.mpr ⟨x, hxB, rfl⟩⟩
  · exact le_trans (Stage.card_bad₂_le _) (Nat.mul_le_mul_left _ hcardBad)

end HNS
