module

public import B0205.Permutation.LiftedEmbedding
public import B0205.Permutation.ActionWindow
public import B0205.Permutation.StabilizerSelection

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology MonoidAlgebra
open scoped Classical

universe u

theorem eq_of_eventually_close {I : Type*} {l : Filter I} [l.NeBot] {f g : I → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ ε > 0, ∀ᶠ i in l, |f i - g i| ≤ ε) : a = b := by
  by_contra hab
  have hd : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hε : 0 < |a - b| / 4 := by positivity
  obtain ⟨i, h1, h2, h3⟩ := ((Metric.tendsto_nhds.mp hf _ hε).and
    ((Metric.tendsto_nhds.mp hg _ hε).and (h _ hε))).exists
  rw [Real.dist_eq] at h1 h2
  have h4 : |a - b| ≤ |a - f i| + |f i - g i| + |g i - b| := by
    calc |a - b| = |(a - f i) + (f i - g i) + (g i - b)| := by
          congr 1
          ring
      _ ≤ |a - f i| + |f i - g i| + |g i - b| := abs_add_three _ _ _
  rw [abs_sub_comm a (f i)] at h4
  linarith

theorem inverseSupport_groupMatrix_subset {E H : Type*} [DivisionRing E] [Group H] {m n : ℕ}
    (a : H → Mat E m n) (T : Finset H) :
    inverseSupport (groupMatrix a T) ⊆ T.image Inv.inv := by
  intro g hg
  obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hg
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_image_of_mem _ (groupMatrix_support a T p.1 p.2 hx)

variable {G I : Type u} [Group G] {X : I → Type u} [∀ i, MulAction G (X i)]
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (ω : Ultrafilter I)
  {Ec : I → Type u} [∀ i, DivisionRing (Ec i)]

def permFamily : ∀ i, MonoidAlgebra (Ec i) G →+* Matrix (X i) (X i) (Ec i) := fun _ => permRep

theorem tendsto_permRank {m n : ℕ} (A : ∀ i, Mat (MonoidAlgebra (Ec i) G) m n) :
    Tendsto (fun i => permRank (X i) (A i)) ω
      (𝓝 ((MatrixUltraproduct.rank ω Ec X).rank ((liftMatrix (permFamily (X := X)) A).map
        (MatrixUltraproduct.mk ω Ec X)))) := by
  refine (tendsto_liftMatrix ω (permFamily (X := X) (Ec := Ec)) A).congr fun i => ?_
  unfold permRank
  rw [← representationMatrix_permRep]
  rfl

theorem cyclicInvariant_permutation (hX : StabilizerGrowth G X ω) {E : Type u} [DivisionRing E]
    (c : E →+* DivisionUltraproduct ω Ec) {H : Subgroup G} (hn : H ≠ ⊥) (hg : H.FG) :
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
      CyclicInvariant ((MatrixUltraproduct.rank ω Ec X).comap
        (embedding ω (permFamily (X := X)) c)) χ := by
  obtain ⟨χ, hχ, hloc⟩ := exists_local_data ω hX hn hg
  refine ⟨χ, hχ, ?_⟩
  intro C _ _ b T m n a l s e f
  rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, embedding_cyclicExpansion,
    embedding_subgroupSum]
  have h1 := tendsto_permRank (X := X) ω
    (fun i => cyclicExpansion χ b T (fun g j k => representative ω c (a g j k) i) e f)
  have h2 := tendsto_permRank (X := X) ω
    (fun i => subgroupSum (G := G) T (fun g j k => representative ω c (a g j k) i))
  set R₁ := (MatrixUltraproduct.rank ω Ec X).rank ((liftMatrix (permFamily (X := X))
    fun i => cyclicExpansion χ b T (fun g j k => representative ω c (a g j k) i) e f).map
      (MatrixUltraproduct.mk ω Ec X)) with hR₁
  set R₂ := (MatrixUltraproduct.rank ω Ec X).rank ((liftMatrix (permFamily (X := X))
    fun i => subgroupSum (G := G) T (fun g j k => representative ω c (a g j k) i)).map
      (MatrixUltraproduct.mk ω Ec X)) with hR₂
  let M : ∀ i, Mat (MonoidAlgebra (Ec i) H) m n := fun i =>
    groupMatrix (fun g j k => representative ω c (a g j k) i) T
  let tw : I → ℝ := fun i => @permRank (Ec i) H (X i × C) _ _ (twistAction χ b) _ m n (M i)
  let pr : I → ℝ := fun i => permRank (X i) (M i)
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h1' : Tendsto tw ω (𝓝 (R₁ / Fintype.card C)) := by
    refine (h1.div_const (Fintype.card C : ℝ)).congr fun i => ?_
    rw [eq_comm, eq_div_iff hc.ne', mul_comm]
    exact (permRank_cyclicExpansion (X := X i) χ b T
      (fun g j k => representative ω c (a g j k) i) e f).symm
  have h2' : Tendsto pr ω (𝓝 R₂) := h2.congr fun i => permRank_subgroupSum _ _
  have hclose : ∀ ε > 0, ∀ᶠ i in (ω : Filter I), |tw i - pr i| ≤ ε := by
    intro ε hε
    have hδ : 0 < ε / (2 * (n + 1)) := by positivity
    have hε' : 0 < ε / (2 * (m + 1)) := by positivity
    filter_upwards [hloc (T.image Inv.inv) _ _ hδ hε'] with i hi
    obtain ⟨B, _, _, p, Y₀, θ, hh, hY, hθ, hd⟩ := hi
    have hsub : inverseSupport (M i) ⊆ T.image Inv.inv := by
      convert inverseSupport_groupMatrix_subset
        (fun g j k => representative ω c (a g j k) i) T
    have hb := twist_permRank_le (M i) p χ b (hasLocalHeight_mono hh hsub) Y₀ hY θ hθ
    have hm : (m : ℝ) * ((Fintype.card (X i) - Y₀.card : ℕ) : ℝ) / Fintype.card (X i) ≤
        m * (ε / (2 * (m + 1))) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)
    have hn' : ε / (2 * (n + 1)) * n ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hm' : (m : ℝ) * (ε / (2 * (m + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    change |tw i - pr i| ≤ _ at hb
    linarith
  have he := eq_of_eventually_close h1' h2' hclose
  rw [div_eq_iff hc.ne'] at he
  rw [he, mul_comm]

theorem exists_hughesFree_permutation (hX : StabilizerGrowth G X ω) {E : Type u}
    [DivisionRing E] (c : E →+* DivisionUltraproduct ω Ec) :
    ∃ (D : Type u) (_ : DivisionRing D) (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ ∧
      ∀ m n (A : Mat (MonoidAlgebra E G) m n),
        (MatrixUltraproduct.rank ω Ec X).rank (A.map (embedding ω (permFamily (X := X)) c)) =
          rowRank (A.map φ) :=
  exists_hughesFree_of_embedding ω _ c fun _ hn hg => cyclicInvariant_permutation ω hX c hn hg

end B0205
