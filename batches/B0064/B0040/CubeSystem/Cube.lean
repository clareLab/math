module

public import B0040.CubeSystem.Layers

@[expose] public section

namespace B0040

variable {p : ℕ}

theorem xMat_apply (i : Fin p) (R S : Co p) :
    xMat p i R S = if i ∈ S ∧ R = S.erase i then 1 else 0 := rfl

theorem xMat_mul_apply (i j : Fin p) (R S : Co p) :
    (xMat p i * xMat p j) R S =
      if j ∈ S ∧ i ∈ S.erase j ∧ R = (S.erase j).erase i then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (S.erase j)]
  · by_cases hj : j ∈ S <;>
      by_cases h2 : i ∈ S.erase j ∧ R = (S.erase j).erase i <;> simp [xMat_apply, hj, h2]
  · intro U _ hU
    simp [xMat_apply, hU]
  · simp

theorem xMat_commute (i j : Fin p) : xMat p i * xMat p j = xMat p j * xMat p i := by
  ext R S
  rw [xMat_mul_apply, xMat_mul_apply]
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [Finset.erase_right_comm (s := S) (a := j) (b := i)]
    have hc : (j ∈ S ∧ i ∈ S.erase j) ↔ (i ∈ S ∧ j ∈ S.erase i) := by
      simp only [Finset.mem_erase]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, Ne.symm h2, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, Ne.symm h2, h1⟩⟩
    simp only [← and_assoc, hc]

theorem xMat_sq (i : Fin p) : xMat p i * xMat p i = 0 := by
  ext R S
  rw [xMat_mul_apply]
  simp

theorem one_add_xMat_mul_apply (i : Fin p) (M : Matrix (Co p) (Co p) (ZMod p)) (R S : Co p) :
    ((1 + xMat p i) * M) R S = M R S + if i ∉ R then M (insert i R) S else 0 := by
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hi : i ∈ R
  · rw [ite_eq_right (not_not.mpr hi)]
    refine Finset.sum_eq_zero fun U _ => ?_
    have : ¬ (i ∈ U ∧ R = U.erase i) := fun ⟨_, h⟩ => by
      rw [h] at hi
      exact Finset.notMem_erase i U hi
    simp [xMat_apply, this]
  · rw [ite_eq_left hi, Finset.sum_eq_single (insert i R)]
    · simp [xMat_apply, Finset.erase_insert hi]
    · intro U _ hU
      have : ¬ (i ∈ U ∧ R = U.erase i) := fun ⟨h1, h2⟩ =>
        hU (by rw [h2, Finset.insert_erase h1])
      simp [xMat_apply, this]
    · simp

def sigL (l : List (Fin p)) : Matrix (Co p) (Co p) (ZMod p) := (l.map fun i => 1 + xMat p i).prod

theorem sigL_apply : ∀ (l : List (Fin p)), l.Nodup → ∀ R S : Co p,
    sigL l R S = if R ⊆ S ∧ S \ R ⊆ l.toFinset then 1 else 0
  | [], _, R, S => by
    rw [sigL, List.map_nil, List.prod_nil, Matrix.one_apply]
    rw [List.toFinset_nil]
    by_cases h : R = S
    · subst h
      simp
    · have : ¬ (R ⊆ S ∧ S \ R ⊆ ∅) := fun ⟨h1, h2⟩ =>
        h (Finset.Subset.antisymm h1 (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.subset_empty.mp h2)))
      rw [ite_eq_right h, ite_eq_right this]
  | i :: l, hn, R, S => by
    rw [List.nodup_cons] at hn
    rw [sigL, List.map_cons, List.prod_cons, ← sigL, one_add_xMat_mul_apply,
      sigL_apply l hn.2, sigL_apply l hn.2, List.toFinset_cons]
    by_cases hiS : i ∈ S <;> by_cases hiR : i ∈ R
    · have e1 : S \ R ⊆ insert i l.toFinset ↔ S \ R ⊆ l.toFinset := by
        constructor
        · intro h x hx
          rcases Finset.mem_insert.mp (h hx) with rfl | h'
          · exact absurd hiR (Finset.mem_sdiff.mp hx).2
          · exact h'
        · exact fun h => h.trans (Finset.subset_insert _ _)
      simp [hiR, e1]
    · have e1 : ¬ S \ R ⊆ l.toFinset := fun h =>
        hn.1 (List.mem_toFinset.mp (h (Finset.mem_sdiff.mpr ⟨hiS, hiR⟩)))
      have e2 : (insert i R ⊆ S ∧ S \ insert i R ⊆ l.toFinset) ↔
          (R ⊆ S ∧ S \ R ⊆ insert i l.toFinset) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(Finset.subset_insert _ _).trans h1, fun x hx => ?_⟩
          by_cases hxi : x = i
          · exact hxi ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (h2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
              fun h => (Finset.mem_insert.mp h).elim hxi (Finset.mem_sdiff.mp hx).2⟩))
        · rintro ⟨h1, h2⟩
          refine ⟨Finset.insert_subset hiS h1, fun x hx => ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
          rcases Finset.mem_insert.mp (h2 (Finset.mem_sdiff.mpr ⟨hx.1, hx.2.2⟩)) with h | h
          · exact absurd h hx.2.1
          · exact h
      rw [ite_eq_right (fun h => e1 h.2), zero_add, ite_eq_left hiR]
      by_cases hc : R ⊆ S ∧ S \ R ⊆ insert i l.toFinset
      · rw [ite_eq_left hc, ite_eq_left (e2.mpr hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt e2.mp hc)]
    · have e : ¬ R ⊆ S := fun h => hiS (h hiR)
      simp [hiR, e]
    · have e1 : S \ R ⊆ insert i l.toFinset ↔ S \ R ⊆ l.toFinset := by
        constructor
        · intro h x hx
          rcases Finset.mem_insert.mp (h hx) with rfl | h'
          · exact absurd (Finset.mem_sdiff.mp hx).1 hiS
          · exact h'
        · exact fun h => h.trans (Finset.subset_insert _ _)
      have e2 : ¬ insert i R ⊆ S := fun h => hiS (h (Finset.mem_insert_self _ _))
      simp [hiR, e1, e2]

def nMat (p : ℕ) : Matrix (Co p) (Co p) (ZMod p) := ∑ i, xMat p i

end B0040
