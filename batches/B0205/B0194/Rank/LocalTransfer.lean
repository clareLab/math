module

public import B0194.Rank.LocalSubgroups
public import B0194.Rank.RelativeMaximality

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type*} [Group G] {d : ℕ}

theorem finite_subset_of_directed_cover (S : Set (Subgroup G)) (hs : DirectedOn (· ≤ ·) S)
    (hc : ∀ g : G, ∃ H ∈ S, g ∈ H) (s : Finset G) :
    ∃ H ∈ S, ∀ g ∈ s, g ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨H, hH, _⟩ := hc 1
    exact ⟨H, hH, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨H, hH, hg⟩ := hc g
    obtain ⟨K, hK, hk⟩ := ih
    obtain ⟨L, hL, h1, h2⟩ := hs H hH K hK
    refine ⟨L, hL, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h1 hg
    · exact h2 (hk _ hx)

theorem local_of_union {P : Subgroup G → Prop} (S : Set (Subgroup G))
    (hs : DirectedOn (· ≤ ·) S) (hc : ∀ g : G, ∃ H ∈ S, g ∈ H) (hp : ∀ H ∈ S, P H)
    (s : Finset G) : ∃ H : Subgroup G, (∀ g ∈ s, g ∈ H) ∧ P H := by
  obtain ⟨H, hH, he⟩ := finite_subset_of_directed_cover S hs hc s
  exact ⟨H, he, hp H hH⟩

theorem integralRanks_unionClosed : UnionClosed.{u} (fun G _ => IntegralRanks G) := by
  intro G _ S hs hc hp m n A
  obtain ⟨H, hH, B, rfl⟩ := exists_subgroup_matrix (fun H => IntegralRanks H)
    (local_of_union S hs hc hp) A
  rw [vnRank_map_subtype]
  exact hH m n B

theorem integralRanks_subgroupClosed : SubgroupClosed.{u} (fun G _ => IntegralRanks G) := by
  intro G _ H h m n A
  rw [← vnRank_map_subtype H A]
  exact h m n _

theorem twistEntry_mapDomain (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (H : Subgroup G)
    (x : MonoidAlgebra ℂ H) (a b : Fin d) :
    twistEntry π (MonoidAlgebra.mapDomain ((↑) : H → G) x) a b =
      MonoidAlgebra.mapDomain ((↑) : H → G) (twistEntry (π.comp H.subtype) x a b) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [twistEntry_zero]
  | add x y hx hy =>
    rw [MonoidAlgebra.mapDomain_add, twistEntry_add, twistEntry_add, MonoidAlgebra.mapDomain_add,
      hx, hy]
  | single g c =>
    rw [MonoidAlgebra.mapDomain_single, twistEntry_single, twistEntry_single,
      MonoidAlgebra.mapDomain_single]
    rfl

theorem vnRank_twist_map_subtype (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (H : Subgroup G) {m n : ℕ} (B : Mat (MonoidAlgebra ℂ H) m n) :
    vnRank (twist π (B.map (MonoidAlgebra.mapDomain ((↑) : H → G)))) =
      vnRank (twist (π.comp H.subtype) B) := by
  rw [← vnRank_map_subtype H (twist (π.comp H.subtype) B)]
  exact congrArg vnRank (Matrix.ext fun p q => twistEntry_mapDomain π H (B p.1 q.1) p.2 q.2)

theorem twists_of_local (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (h : ∀ s : Finset G, ∃ H : Subgroup G, (∀ g ∈ s, g ∈ H) ∧ Twists (π.comp H.subtype)) :
    Twists π := by
  intro m n A
  obtain ⟨H, ht, B, rfl⟩ := exists_subgroup_matrix (fun H => Twists (π.comp H.subtype)) h A
  rw [vnRank_twist_map_subtype, vnRank_map_subtype]
  exact ht _ _ _

theorem twists_of_subgroup (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (ht : Twists π)
    (H : Subgroup G) : Twists (π.comp H.subtype) := by
  intro m n A
  rw [← vnRank_twist_map_subtype, ht, vnRank_map_subtype]

variable {k : Subfield ℂ} (s : SylvesterRank (MonoidAlgebra k G))

theorem dominates_subgroup (hd : ∀ m n A, tauFun k G m n A ≤ s.rank A) (H : Subgroup G) :
    ∀ m n B, tauFun k H m n B ≤ (s.comap (MonoidAlgebra.mapDomainRingHom k H.subtype)).rank B := by
  intro m n B
  rw [tauFun, ← tau_map_subtype k H B]
  exact hd _ _ _

theorem maximalRank_unionClosed (k : Subfield ℂ) :
    UnionClosed.{u} (fun G _ => IsMaximalRank (tauFun k G)) := by
  intro G _ S hs hc hp s hd m n A
  obtain ⟨H, hH, B, rfl⟩ := exists_subgroup_matrix (fun H => IsMaximalRank (tauFun k H))
    (local_of_union S hs hc hp) A
  rw [tauFun, tau_map_subtype]
  exact hH _ (dominates_subgroup s hd H) _ _ B

theorem relativelyMaximal_of_local (K : Subgroup G)
    (h : ∀ t : Finset G, ∃ H : Subgroup G, (∀ g ∈ t, g ∈ H) ∧
      RelativelyMaximal k H (K.comap H.subtype)) : RelativelyMaximal k G K := by
  intro s hd he m n A
  obtain ⟨H, hH, B, rfl⟩ := exists_subgroup_matrix
    (fun H => RelativelyMaximal k H (K.comap H.subtype)) h A
  rw [tau_map_subtype]
  refine hH _ (dominates_subgroup s hd H) ?_ _ _ B
  intro m n D
  let L := K.comap H.subtype
  let f : L →* K := (H.subtype.comp L.subtype).codRestrict K fun x => x.property
  have eq : (D.map (MonoidAlgebra.mapDomain ((↑) : L → H))).map
      (MonoidAlgebra.mapDomain ((↑) : H → G)) =
      (D.map (MonoidAlgebra.mapDomain f)).map (MonoidAlgebra.mapDomain ((↑) : K → G)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply]
    induction D i j using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero]
    | add x y hx hy => simp only [MonoidAlgebra.mapDomain_add, hx, hy]
    | single g c => simp only [MonoidAlgebra.mapDomain_single]; rfl
  change s.rank ((D.map (MonoidAlgebra.mapDomain ((↑) : L → H))).map
    (MonoidAlgebra.mapDomain ((↑) : H → G))) = _
  rw [← tau_map_subtype k H, eq]
  exact he _ _ _

end B0194
