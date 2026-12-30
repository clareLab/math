module

public import B0192.Criteria.CommutingSquares.Transfer
public import B0192.Criteria.CommutingSquares.AbelianSubgroup
public import B0192.Descent.FreeProduct

public section

namespace B0192.CommutingSquares

open MulAction

universe u

variable {G Q K : Type u} [Group G] [Group Q] [DivisionRing K]

theorem finite_separation [IsMulFG G] (S : Set (Character G))
    (h : ∀ x : G, x ≠ 1 → ∃ χ ∈ S, (χ x).toAdd ≠ 0) :
    ∃ F : Finset (Character G), (F : Set (Character G)) ⊆ S ∧
      ∀ x : G, (∀ χ ∈ F, χ x = 1) → x = 1 := by
  classical
  let H := Subgroup.closure S
  have := isMulFG_characterGroup H
  obtain ⟨A, ha⟩ := Subgroup.exists_of_isMulFG H
  have hm (a : A) : a.val ∈ H := by rw [← ha]; exact Subgroup.subset_closure a.2
  choose f hf hg using fun a : A => exists_finset_subset_of_mem_closure (hm a)
  let F := Finset.univ.biUnion f
  refine ⟨F, ?_, fun x hx => ?_⟩
  · intro y hy
    obtain ⟨a, _, hh⟩ := Finset.mem_biUnion.mp hy
    exact hf a hh
  let ev : Character G →* Multiplicative ℤ := MonoidHom.mk' (fun a => a x) (fun _ _ => rfl)
  have he : H ≤ ev.ker := by
    rw [← ha, Subgroup.closure_le]
    intro a ha'
    let b : A := ⟨a, ha'⟩
    have hu : (f b : Set (Character G)) ⊆ F := fun _ h' =>
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, h'⟩
    have hk : Subgroup.closure (F : Set (Character G)) ≤ ev.ker :=
      (Subgroup.closure_le _).mpr fun y hy => hx y hy
    exact hk (Subgroup.closure_mono hu (hg b))
  by_contra hn
  obtain ⟨χ, hχ, hn'⟩ := h x hn
  exact hn' (congrArg Multiplicative.toAdd (show χ x = 1 from he (Subgroup.subset_closure hχ)))

theorem linnell_of_actions (K : Type u) [DivisionRing K]
    (ht : IsTorsionFreeGroup G) (hv : IsVirtuallyLocallyIndicable G)
    (N : Subgroup G) [N.FiniteIndex] (F : Finset (Character N))
    (ha : ∀ χ ∈ F, ∃ T : TreeAction G, ∀ (x : N) (v : T.V), x.val • v = v → χ x = 1)
    (H : Type u) [Group H] (i : H →* G) (hi : Function.Injective i)
    (hh : ∀ x : H, ∀ h : i x ∈ N, (∀ χ ∈ F, χ ⟨i x, h⟩ = 1) → i x = 1) :
    HasLinnellDivisionRings K H := by
  classical
  revert H
  induction F using Finset.induction_on with
  | empty =>
    intro H _ i hi hh
    have he (x : H) : x = 1 := by
      obtain ⟨n, hn, _, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
        N.index_ne_zero_of_finite (i x)
      rw [← map_pow] at h
      have hz := hh (x ^ n) h (by simp)
      rw [map_pow] at hz
      exact hi ((ht (i x) (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hz⟩)).trans
        (map_one i).symm)
    have : Subsingleton H := ⟨fun x y => (he x).trans (he y).symm⟩
    exact (virtualIndicability_and_linnell_of_hughesFree K
      (isLewin_of_subsingleton H).isHughesFreeEmbeddable).2
  | @insert χ F _ ih =>
    intro H _ i hi hh
    obtain ⟨T, hT⟩ := ha χ (Finset.mem_insert_self _ _)
    let U := T.compHom i
    have hV (v : U.V) : HasLinnellDivisionRings K (stabilizer H v) := by
      let L := stabilizer H v
      refine ih (fun ψ hψ => ha ψ (Finset.mem_insert_of_mem hψ)) L
        (i.comp L.subtype) (hi.comp L.subtype_injective) ?_
      intro x hx h'
      refine hh x.val hx (fun ψ hψ => ?_)
      rcases Finset.mem_insert.mp hψ with rfl | hm
      · exact hT ⟨i x.val, hx⟩ v x.2
      exact h' ψ hm
    intro X
    obtain ⟨M, hM, hf, hl⟩ := hv.of_injective i hi
    have hex (v : U.V) : ∃ j : DivRep (X.sub (stabilizer H v)), X.IsLinnell _ j := by
      obtain ⟨j, hj, _⟩ := hV v (X.restrict _)
      exact ⟨_, X.isLinnell_of_restrict _ hj⟩
    choose j hj using hex
    exact (graphDescent H K U M X j (isTorsionFreeGroup_of_injective i hi ht) hl hj).1

theorem linnell_of_abelian_kernel [IsMulFG G] [Finite Q] (ht : IsTorsionFreeGroup G)
    (p : G →* Q) (hp : Function.Surjective p) (hc : ∀ a b : p.ker, a * b = b * a)
    (hi : ∀ q : Q, q * q = 1) :
    IsVirtuallyLocallyIndicable G ∧ HasLinnellDivisionRings K G := by
  classical
  choose s hs using hp
  have := fg_kernel s hs
  have hk := isTorsionFreeGroup_subgroup ht p.ker
  have hv : IsVirtuallyLocallyIndicable G :=
    ⟨p.ker, inferInstance, inferInstance, locallyIndicable hk hc⟩
  let S : Set (Character p.ker) :=
    {χ | (∃ x, (χ x).toAdd ≠ 0) ∧ ∀ q, Eigen p s χ q}
  have h (x : p.ker) (hx : x ≠ 1) : ∃ χ ∈ S, (χ x).toAdd ≠ 0 := by
    let _ := Fintype.ofFinite Q
    obtain ⟨φ, hφ⟩ := exists_character hk hc x hx
    obtain ⟨χ, hχ, he⟩ := exists_eigen_character s hs hc hi (comm_of_sq hi) x φ hφ Finset.univ
    exact ⟨χ, ⟨⟨x, hχ⟩, fun q => he q (Finset.mem_univ _)⟩, hχ⟩
  obtain ⟨F, hf, hm⟩ := finite_separation S h
  refine ⟨hv, linnell_of_actions K ht hv p.ker F ?_ G (MonoidHom.id G)
    Function.injective_id ?_⟩
  · intro χ hχ
    exact exists_action s hs hc χ (hf hχ).1 (hf hχ).2
  intro x hx h'
  exact congrArg Subtype.val (hm ⟨x, hx⟩ h')

end B0192.CommutingSquares
