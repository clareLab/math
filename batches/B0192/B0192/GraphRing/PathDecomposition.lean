module

public import B0192.GraphRing.PathMatrix

public section

namespace B0192.CrossedProduct

universe u

open Matrix

variable {K G V : Type u} [DivisionRing K] [Group G] [MulAction G V]
  {X : CrossedProduct K G} {H : Subgroup (⊤ : Subgroup G)}
  {μ κ : Type} [DecidableEq μ] [DecidableEq κ]
  {x : μ → V} {y z : κ → V} {A : Matrix μ κ (X.subgroupRing H)} {n : ℕ}

theorem IsPathMatrix.add_single (ha : X.IsPathMatrix H x y z n A)
    (a : μ) (b : κ) (c : X.subgroupRing H) :
    ∃ m, X.IsPathMatrix H x y z m (A + single a b c) := by
  classical
  let L := H.map (⊤ : Subgroup G).subtype
  obtain ⟨f, hf⟩ := X.sub_subset_termSet L c.2
  let t (g : L) (d : K) : X.subgroupRing H := ⟨X.coeff d * X.unit g,
    mul_mem (X.coeff_mem_sub L d) (X.unit_mem_sub g.2)⟩
  have he : c = f.sum t := by
    refine Subtype.ext ?_
    rw [← hf]
    exact (map_finsuppSum (X.sub L).subtype f t).symm
  rw [he]
  unfold Finsupp.sum
  induction f.support using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Matrix.single_zero, add_zero]; exact ⟨n, ha⟩
  | insert g S hg ih =>
    rw [Finset.sum_insert hg, Matrix.single_add, add_comm (single a b _), ← add_assoc]
    obtain ⟨m, hm⟩ := ih
    by_cases h : f g = 0
    · have h₀ : t g (f g) = 0 := Subtype.ext (by
        change X.coeff (f g) * X.unit g = 0
        rw [h, map_zero, zero_mul])
      rw [h₀, Matrix.single_zero, add_zero]
      exact ⟨m, hm⟩
    let u := X.termUnit ⊤ (f g) h (Subgroup.mem_top (g : G))
    have hu : X.degree ⊤ u ∈ H := by
      obtain ⟨r, hr, hr'⟩ := g.2
      have hh : X.degree ⊤ u = r := Subtype.ext
        ((X.degree_termUnit ⊤ (f g) h _).trans hr'.symm)
      rw [hh]
      exact hr
    refine ⟨m + 1, .add hm a b ((X.degree ⊤ u : G)⁻¹ • x a) _ (.unit u hu ?_ _ rfl)⟩
    rw [smul_inv_smul]

theorem exists_pathMatrix [Fintype μ] [Fintype κ] (A : Matrix μ κ (X.subgroupRing H))
    (x : μ → V) (y z : κ → V) : ∃ n, X.IsPathMatrix H x y z n A := by
  have hs {α : Type} (S : Finset α) (f : α → Matrix μ κ (X.subgroupRing H))
      (h : ∀ i B n, X.IsPathMatrix H x y z n B →
        ∃ m, X.IsPathMatrix H x y z m (B + f i))
      (B : Matrix μ κ (X.subgroupRing H)) (n : ℕ) (hb : X.IsPathMatrix H x y z n B) :
      ∃ m, X.IsPathMatrix H x y z m (B + ∑ i ∈ S, f i) := by
    classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero]; exact ⟨_, hb⟩
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, add_comm (f i), ← add_assoc]
      obtain ⟨m, hm⟩ := ih
      exact h i _ m hm
  have h₀ : X.IsPathMatrix H x y z 0 0 := .incidence _ fun _ _ => .zero
  have h := hs Finset.univ (fun i => ∑ j, single i j (A i j))
    (fun i => hs Finset.univ _ (fun j _ _ h => h.add_single i j (A i j))) 0 0 h₀
  rw [zero_add, ← Matrix.matrix_eq_sum_single A] at h
  exact h

end B0192.CrossedProduct
