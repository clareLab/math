module

public import B0188.ProP.FreeExtension

@[expose] public section

open B0183

namespace B0188

open Filter Topology

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem SeparatingChain.exists_refinement (ch : SeparatingChain G)
    (P : OpenNormalSubgroup G → Prop)
    (hP : ∀ U, ∃ V ≤ U, P V) :
    ∃ c : SeparatingChain G, ∀ n, c.subgroup n ≤ ch.subgroup n ∧ P (c.subgroup n) := by
  choose f hf hp using hP
  let V : ℕ → OpenNormalSubgroup G := fun n =>
    Nat.rec (motive := fun _ => OpenNormalSubgroup G) (f (ch.subgroup 0))
      (fun i W => f (W ⊓ ch.subgroup (i + 1))) n
  have hv : ∀ n, V n ≤ ch.subgroup n ∧ P (V n) := by
    rintro (_ | n)
    · exact ⟨hf _, hp _⟩
    exact ⟨(hf _).trans inf_le_right, hp _⟩
  have ha : Antitone V :=
    antitone_nat_of_succ_le fun i => (hf (V i ⊓ ch.subgroup (i + 1))).trans inf_le_left
  exact ⟨⟨V, ha, fun g hg => ch.separates g fun i => (hv i).1 (hg i)⟩, hv⟩

variable [IsTopologicalGroup G] [CompactSpace G]

theorem tendsto_atBot_iff_separatingChain (ch : SeparatingChain G)
    {Y : Type v} (f : OpenNormalSubgroup G → Y) (l : Filter Y) :
    Tendsto f atBot l ↔ ∀ c : SeparatingChain G, Tendsto (fun n => f (c.subgroup n)) atTop l := by
  refine ⟨fun h c => h.comp c.tendsto_atBot, ?_⟩
  intro h s hs
  change ∀ᶠ U in atBot, f U ∈ s
  have : Nonempty (OpenNormalSubgroup G) := ⟨ch.subgroup 0⟩
  rw [eventually_atBot]
  by_contra! hbad
  obtain ⟨c, hc⟩ := SeparatingChain.exists_refinement ch (fun U => f U ∉ s) hbad
  have hh : ∀ᶠ i in atTop, f (c.subgroup i) ∈ s := h c hs
  obtain ⟨n, hn⟩ := hh.exists
  exact (hc n).2 hn

theorem rankLimit_iff_tendsto_atBot (ch : SeparatingChain G)
    {R : Type v} [CommRing R] [IsDomain R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) (LocalizedGroupAlgebra G R)) (d : ℝ) :
    RankLimit A d ↔ Tendsto (normalizedRank A) atBot (𝓝 d) :=
  (tendsto_atBot_iff_separatingChain ch (normalizedRank A) (𝓝 d)).symm

end B0188
