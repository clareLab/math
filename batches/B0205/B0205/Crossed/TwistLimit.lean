module

public import B0205.Crossed.TwistWindow
public import B0194.Rank.CosetHeight
public import B0194.Rank.RankLimit

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix Filter Topology
open scoped Classical

universe u

variable {E : Type*} {R : Type*} [DivisionRing E] [Ring R]

theorem le_of_forall_pos_mul_le {a b : ℝ} (h : ∀ δ > 0, a ≤ (1 + δ) * b) : a ≤ b := by
  have ht : Tendsto (fun δ : ℝ => (1 + δ) * b) (𝓝[>] 0) (𝓝 ((1 + 0) * b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_const.add continuous_id).mul continuous_const).tendsto 0)
  have h1 := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => h δ hδ)
  simpa using h1

theorem locallyIndicable_of_growing {G I : Type u} [Group G] (P : FiniteQuotientFamily G I)
    (l : Filter I) [l.NeBot] (hP : P.Growing l) : LocallyIndicable G := by
  intro H hH hfg
  obtain ⟨χ, hχ, _⟩ := P.exists_height (ω := Ultrafilter.of l) H hfg
    ((hP H hH hfg).mono_left (Ultrafilter.of_le l))
  exact ⟨χ, hχ⟩

namespace CrossedProduct

def CyclicInvariant {G : Type*} [Group G] (C : CrossedProduct E G R) (r : SylvesterRank R)
    {H : Subgroup G} (χ : H →* Multiplicative ℤ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (m n : ℕ) (A : Mat R m n), (∀ i j, C.IsSupportedIn H (A i j)) →
    r.rankOf (C.twistFlat (cyclicShift χ N) A) = N * r.rank A

def LocallyCyclicInvariant {G : Type*} [Group G] (C : CrossedProduct E G R)
    (r : SylvesterRank R) : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ C.CyclicInvariant r χ

theorem exists_inverse_finset {G : Type*} [Group G] (C : CrossedProduct E G R) {H : Subgroup G}
    {m n : ℕ} (A : Mat R m n) (hA : ∀ i j, C.IsSupportedIn H (A i j)) :
    ∃ F : Finset H, ∀ i j, ∀ g ∈ (C.coeff (A i j)).support, ∃ hg : g ∈ H,
      (⟨g, hg⟩ : H)⁻¹ ∈ F := by
  refine ⟨(Finset.univ.biUnion fun p : Fin m × Fin n =>
    (C.coeff (A p.1 p.2)).support.subtype (· ∈ H)).image (·⁻¹), ?_⟩
  intro i j g hg
  refine ⟨hA i j g hg, Finset.mem_image.mpr ⟨⟨g, hA i j g hg⟩, ?_, rfl⟩⟩
  exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_subtype.mpr hg⟩

theorem limit_locallyCyclicInvariant {G I : Type u} [Group G] (C : CrossedProduct E G R)
    (P : FiniteQuotientFamily G I) (ω : Ultrafilter I) (hP : P.Growing (ω : Filter I))
    (s r : SylvesterRank R)
    (hr : ∀ m n (A : Mat R m n),
      Tendsto (fun i => (C.twistRank s (leftAction (P.π i))).rank A) ω (𝓝 (r.rank A))) :
    C.LocallyCyclicInvariant r := by
  intro H hH hfg
  obtain ⟨χ, hχ, hloc⟩ := P.exists_height H hfg (hP H hH hfg)
  refine ⟨χ, hχ, fun N _ m n A hA => ?_⟩
  obtain ⟨F, hF⟩ := C.exists_inverse_finset A hA
  have hx : Tendsto (fun i => (C.twistRank s (leftAction (P.π i))).rankOf
      (C.twistFlat (cyclicShift χ N) A)) ω (𝓝 (r.rankOf (C.twistFlat (cyclicShift χ N) A))) :=
    hr _ _ _
  have hy := hr m n A
  have key : ∀ δ > 0, (N : ℝ) * r.rank A ≤ (1 + δ) * r.rankOf (C.twistFlat (cyclicShift χ N) A) ∧
      r.rankOf (C.twistFlat (cyclicShift χ N) A) ≤ (1 + δ) * (N * r.rank A) := by
    intro δ hδ
    have h1 : ∀ᶠ i in (ω : Filter I),
        (N : ℝ) * (C.twistRank s (leftAction (P.π i))).rank A ≤
          (1 + δ) * (C.twistRank s (leftAction (P.π i))).rankOf
            (C.twistFlat (cyclicShift χ N) A) ∧
        (C.twistRank s (leftAction (P.π i))).rankOf (C.twistFlat (cyclicShift χ N) A) ≤
          (1 + δ) * (N * (C.twistRank s (leftAction (P.π i))).rank A) := by
      filter_upwards [hloc F δ hδ] with i hi
      obtain ⟨e1, e2⟩ := C.twist_window_estimate s (P.π i) χ N A F hF hi
      rw [twistRank_rank, twistRank_rankOf, twistFlat_twistFlat, s.rankOf_submatrix_equiv]
      have hq : (0 : ℝ) < Fintype.card (P.Q i) := by exact_mod_cast Fintype.card_pos
      change (N : ℝ) * (s.rankOf (C.twistFlat (leftAction (P.π i)) A) / _) ≤ _ ∧ _
      constructor
      · rw [mul_div_assoc', mul_div_assoc']
        exact div_le_div_of_nonneg_right e1 hq.le
      · rw [mul_div_assoc', mul_div_assoc']
        exact div_le_div_of_nonneg_right e2 hq.le
    exact ⟨le_of_tendsto_of_tendsto (hy.const_mul _) (hx.const_mul _) (h1.mono fun i h => h.1),
      le_of_tendsto_of_tendsto hx ((hy.const_mul _).const_mul _) (h1.mono fun i h => h.2)⟩
  exact le_antisymm (le_of_forall_pos_mul_le fun δ hδ => (key δ hδ).2)
    (le_of_forall_pos_mul_le fun δ hδ => (key δ hδ).1)

end CrossedProduct

end B0205
