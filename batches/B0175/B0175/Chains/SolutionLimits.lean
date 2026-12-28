module

public import Lueck.Theorem
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace B0175

open Filter Topology Lueck Module

theorem relIndex_eq_pow_of_hasPowerIndex {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {N N' : Subgroup G} (le : N' ≤ N) (h' : HasPowerIndex p N') : ∃ e, N'.relIndex N = p ^ e := by
  obtain ⟨e, he⟩ := h'
  have hdvd : N'.relIndex N ∣ p ^ e := by
    rw [← he, ← Subgroup.relIndex_mul_index le]
    exact dvd_mul_right _ _
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨i, hi⟩

theorem relIndex_pos_of_finiteIndex {G : Type*} [Group G] (H K : Subgroup G) [H.FiniteIndex] :
    0 < H.relIndex K := by
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := K)
  exact Subgroup.relIndex_pos

variable (S : Lueck.Setting)

noncomputable def solutionsPullback {N N' : Subgroup S.G} [N.Normal] [N'.Normal] (le : N' ≤ N) :
    S.solutions N →ₗ[S.F] S.solutions N' where
  toFun f := ⟨fun x => f.1 (QuotientGroup.map N' N (MonoidHom.id S.G) le x), fun g => by
    have h := f.2 (QuotientGroup.map N' N (MonoidHom.id S.G) le g)
    have e : ∀ u : S.G, QuotientGroup.map N' N (MonoidHom.id S.G) le (g * (u : S.G ⧸ N')) =
        QuotientGroup.map N' N (MonoidHom.id S.G) le g * (u : S.G ⧸ N) := fun u => by
      rw [map_mul]
      rfl
    simp only [e]
    exact h⟩
  map_add' f f' := rfl
  map_smul' c f := rfl

theorem solutionsPullback_injective {N N' : Subgroup S.G} [N.Normal] [N'.Normal]
    (le : N' ≤ N) : Function.Injective (solutionsPullback S le) := by
  intro f f' h
  apply Subtype.ext
  funext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have := congr_arg (fun f : S.solutions N' => f.1 (g : S.G ⧸ N')) h
  exact this

theorem finrank_solutions_le_of_le {N N' : Subgroup S.G} [N.Normal] [N'.Normal]
    [N'.FiniteIndex] (le : N' ≤ N) :
    finrank S.F (S.solutions N) ≤ finrank S.F (S.solutions N') :=
  LinearMap.finrank_le_finrank_of_injective (solutionsPullback_injective S le)

instance finiteIndex_K (i : ℕ) : (S.K i).FiniteIndex :=
  (Setting.hasPowerIndex_K i).finiteIndex

theorem inf_K_le_H (m i : ℕ) : S.N (m + 2) ⊓ S.K i ≤ S.H :=
  inf_le_left.trans (Setting.N_le_H (Nat.le_add_left 2 m))

theorem ν_inf_K_antitone (i : ℕ) : Antitone fun m => S.ν (S.N (m + 2) ⊓ S.K i) := by
  refine antitone_nat_of_succ_le fun m => ?_
  have le : S.N (m + 1 + 2) ⊓ S.K i ≤ S.N (m + 2) ⊓ S.K i :=
    inf_le_inf_right _ (Setting.N_antitone (by omega))
  exact S.ν_antitone le (inf_K_le_H S m i) (relIndex_eq_pow_of_hasPowerIndex S.prime.out le
    ((Setting.hasPowerIndex_N _).inf (Setting.hasPowerIndex_K i)))

theorem ν_nonneg (N : Subgroup S.G) [N.Normal] : 0 ≤ S.ν N :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ν_inf_K_le (m i : ℕ) : S.ν (S.N (m + 2) ⊓ S.K i) ≤ (S.q : ℝ) ^ 2 / (S.K i).index :=
  Setting.ν_le (inf_K_le_H S m i) inf_le_right

theorem inv_index_K_le_ν (m i : ℕ) : 1 / ((S.K i).index : ℝ) ≤ S.ν (S.N (m + 2) ⊓ S.K i) := by
  have hm : 2 ≤ m + 2 := Nat.le_add_left 2 m
  have hone := Setting.one_le_ν (S := S) hm
  have hpos : (0 : ℝ) < (S.N (m + 2)).relIndex S.H := by
    exact_mod_cast relIndex_pos_of_finiteIndex _ _
  have hKpos : (0 : ℝ) < (S.K i).index := by exact_mod_cast Subgroup.index_pos
  have hpos' : (0 : ℝ) < (S.N (m + 2) ⊓ S.K i).relIndex S.H := by
    exact_mod_cast relIndex_pos_of_finiteIndex _ _
  unfold Setting.ν at hone ⊢
  rw [one_le_div hpos] at hone
  have hdim : (finrank S.F (S.solutions (S.N (m + 2))) : ℝ) ≤
      finrank S.F (S.solutions (S.N (m + 2) ⊓ S.K i)) := by
    exact_mod_cast finrank_solutions_le_of_le S inf_le_left
  have hrel : ((S.N (m + 2) ⊓ S.K i).relIndex S.H : ℝ) ≤
      (S.N (m + 2)).relIndex S.H * (S.K i).index := by
    have h1 := Subgroup.relIndex_inf_le (H := S.N (m + 2)) (K := S.K i) (L := S.H)
    have h2 : (S.K i).relIndex S.H ≤ (S.K i).index := by
      rw [← Subgroup.relIndex_top_right]
      exact Subgroup.relIndex_le_of_le_right le_top
        (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero)
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
  rw [div_le_div_iff₀ hKpos hpos', one_mul]
  calc ((S.N (m + 2) ⊓ S.K i).relIndex S.H : ℝ)
      ≤ (S.N (m + 2)).relIndex S.H * (S.K i).index := hrel
    _ ≤ finrank S.F (S.solutions (S.N (m + 2))) * (S.K i).index :=
        mul_le_mul_of_nonneg_right hone hKpos.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hdim hKpos.le

theorem exists_tendsto_ν_inf_K (i : ℕ) : ∃ a : ℝ,
    Tendsto (fun m => S.ν (S.N (m + 2) ⊓ S.K i)) atTop (𝓝 a) ∧
      1 / ((S.K i).index : ℝ) ≤ a ∧ a ≤ (S.q : ℝ) ^ 2 / (S.K i).index := by
  have hbdd : BddBelow (Set.range fun m => S.ν (S.N (m + 2) ⊓ S.K i)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact ν_nonneg S _⟩
  have ht := tendsto_atTop_ciInf (ν_inf_K_antitone S i) hbdd
  exact ⟨_, ht, ge_of_tendsto' ht fun m => inv_index_K_le_ν S m i,
    le_of_tendsto' ht fun m => ν_inf_K_le S m i⟩

theorem tendsto_ν_inf_K_of_tendsto {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun m => S.ν (S.N (m + 2) ⊓ S.K (b m))) atTop (𝓝 0) := by
  have hq : Tendsto (fun m => (S.q : ℝ) ^ 2 / (S.K (b m)).index) atTop (𝓝 0) := by
    have hidx : Tendsto (fun m => ((S.K (b m)).index : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Setting.tendsto_index_K.comp hb)
    exact hidx.const_div_atTop _
  exact squeeze_zero (fun m => ν_nonneg S _) (fun m => ν_inf_K_le S m (b m)) hq

end B0175
