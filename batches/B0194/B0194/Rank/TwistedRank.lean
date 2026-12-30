module

public import B0194.Rank.Amplification
public import B0194.Rank.TreeRankComparison
public import B0194.Rank.VirtualTreeRanks

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u

variable {G : Type u} [Group G] {d : ℕ} (π : G →* GeneralLinearGroup (Fin d) ℂ)

def twistRingHom : MonoidAlgebra ℂ G →+* Mat (MonoidAlgebra ℂ G) d d where
  toFun x := fun a b => twistEntry π x a b
  map_zero' := Matrix.ext fun a b => twistEntry_zero π a b
  map_one' := Matrix.ext fun a b => by rw [Matrix.one_apply]; exact twistEntry_one π a b
  map_add' x y := Matrix.ext fun a b => twistEntry_add π x y a b
  map_mul' x y := Matrix.ext fun a b => twistEntry_mul π x y a b

section Positive

variable [NeZero d]

def twistedRank : SylvesterRank (MonoidAlgebra ℂ G) :=
  ((vnRankSylvester G).amplification (Fin d)).comap (twistRingHom π)

theorem twistedRank_apply {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    (twistedRank π).rank A = vnRank (twist π A) / d := by
  change (vnRankSylvester G).rankOf (twist π A) / Fintype.card (Fin d) = _
  rw [rankOf_vnRankSylvester, Fintype.card_fin]

theorem twistedRank_agrees_iff (H : Subgroup G) :
    AgreesOnSubgroup (twistedRank π) H ↔ Twists (π.comp H.subtype) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold AgreesOnSubgroup Twists
  simp only [twistedRank_apply, show ⇑H.subtype = ((↑) : H → G) from rfl,
    vnRank_twist_map_subtype, div_eq_iff hd, mul_comm _ (d : ℝ)]

end Positive

theorem twists_of_dimension_zero (hd : d = 0) : Twists π := by
  subst d
  apply twists_of_trivial
  intro g
  apply Units.ext
  exact Matrix.ext fun i => Fin.elim0 i

namespace TreeAction

variable {T : TreeAction G}

theorem vnRank_twist_le_of_selection
    (hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x)))
    (hv : ∀ v, Twists (π.comp (T.stab v).subtype))
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    vnRank (twist π A) ≤ d * vnRank A := by
  by_cases hd : d = 0
  · exact (twists_of_dimension_zero π hd m n A).le
  let : NeZero d := ⟨hd⟩
  have he := rank_le_of_agreesOnSubgroup hs (twistedRank π)
    (fun v => (twistedRank_agrees_iff π _).mpr (hv v)) A
  rwa [twistedRank_apply, div_le_iff₀ (by positivity : (0 : ℝ) < d), mul_comm _ (d : ℝ)] at he

theorem vnRank_twist_le_of_local
    (h : ∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      (∀ w, T.graph.Adj v w → HasCoamenableSeries ((T.stab w).subgroupOf (T.stab v))) ∧
        Twists (π.comp (T.stab v).subtype))
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    vnRank (twist π A) ≤ d * vnRank A := by
  apply vnRank_twist_le_of_selection π
    (selectionPreserved_of_local (T := T) (fun v => (h v).imp_right And.left)) _ A
  intro v
  rcases h v with hl | hh
  · apply twists_of_local
    intro S
    obtain ⟨L, hs, hv⟩ := hl S
    exact ⟨L, hs, hv.twists _⟩
  exact hh.2

end TreeAction

end B0194
