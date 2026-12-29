module

public import B0181.Flock.Projection

@[expose] public section

noncomputable section

open B0178

namespace B0181

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ} {a b : α → ℤ} {B : Finset α}

def normalizedRow {W : Submodule K (α → K)} (hB : Function.Bijective (restrictTo W ↑B))
    (i : α) : α → K :=
  (hB.surjective (fun j => if (j : α) = i then 1 else 0)).choose.val

omit [Fintype α] in
theorem normalizedRow_mem {W : Submodule K (α → K)}
    (hB : Function.Bijective (restrictTo W ↑B)) (i : α) : normalizedRow hB i ∈ W :=
  (hB.surjective (fun j => if (j : α) = i then 1 else 0)).choose.property

omit [Fintype α] in
theorem normalizedRow_apply {W : Submodule K (α → K)}
    (hB : Function.Bijective (restrictTo W ↑B)) (i : α) {j : α} (hj : j ∈ B) :
    normalizedRow hB i j = if j = i then 1 else 0 :=
  congrFun (hB.surjective (fun k => if (k : α) = i then 1 else 0)).choose_spec ⟨j, hj⟩

omit [Fintype α] in
theorem normalizedRow_unique {W : Submodule K (α → K)}
    (hB : Function.Bijective (restrictTo W ↑B)) (i : α) {w : α → K} (hw : w ∈ W)
    (h : ∀ j ∈ B, w j = if j = i then 1 else 0) : w = normalizedRow hB i := by
  have he : (⟨w, hw⟩ : W) = ⟨normalizedRow hB i, normalizedRow_mem hB i⟩ :=
    hB.1 (funext fun j => (h _ j.property).trans (normalizedRow_apply hB i j.property).symm)
  exact congrArg Subtype.val he

theorem normalizedRow_eq_of_le (hV : IsFlock K r V)
    (ha : Function.Bijective (restrictTo (V a) ↑B)) (hab : a ≤ b)
    {i : α} (hi : a i = b i) (h : ∀ j ∉ B, a j = b j) :
    ∃ hb : Function.Bijective (restrictTo (V b) ↑B), normalizedRow hb i = normalizedRow ha i := by
  apply induction_of_le (P := fun c =>
    ∃ hc : Function.Bijective (restrictTo (V c) ↑B), normalizedRow hc i = normalizedRow ha i)
    hab ⟨ha, rfl⟩
  rintro c j hac hcb ⟨hc, he⟩
  have hlt : a j < b j := by
    have h₁ : c j + 1 ≤ b j := by simpa using hcb j
    have h₂ : a j ≤ c j := hac j
    omega
  have hji : j ≠ i := fun e => hlt.ne (e.symm ▸ hi)
  have hj : j ∈ B := Classical.byContradiction fun hn => hlt.ne (h j hn)
  have hd := bijective_restrictTo_add_single_of_mem hV (Finset.mem_coe.mpr hj) hc
  refine ⟨hd, Eq.trans ?_ he⟩
  apply normalizedRow_unique hc i _ (fun k hk => normalizedRow_apply hd i hk)
  have hz : zeroAt K j (normalizedRow hd i) = normalizedRow hd i := by
    funext k
    rw [zeroAt_apply]
    split_ifs with hk
    · subst k
      rw [normalizedRow_apply hd i hj, ite_eq_right hji]
    · rfl
  have hm : normalizedRow hd i ∈ V c ⊓ LinearMap.ker (LinearMap.proj j) := by
    rw [hV.2]
    exact ⟨_, normalizedRow_mem hd i, hz⟩
  exact hm.1

theorem normalizedRow_eq_of_agree (hV : IsFlock K r V)
    (ha : Function.Bijective (restrictTo (V a) ↑B))
    (hb : Function.Bijective (restrictTo (V b) ↑B)) (i j : α)
    (h : ∀ k ∈ B, a k = b k) (hj : a j = b j) :
    normalizedRow ha i j = normalizedRow hb i j := by
  let J := insert j B
  have hj' : j ∈ J := Finset.mem_insert_self _ _
  have hs : B ⊆ J := Finset.subset_insert _ _
  have hu {c : α → ℤ} (hc : Function.Bijective (restrictTo (V c) ↑B)) :
      r ≤ projectionRank V c J := by
    have he := card_inter_le_projectionRank hV hc J
    rwa [Finset.inter_eq_left.mpr hs, card_eq_of_bijective hV hc] at he
  have he := map_coordinateProjection_eq_of_maximal hV (J := J)
    (a := a) (b := b) (fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hj
      · exact h k hk)
    (fun c => (projectionRank_le c J).trans_eq (hV.1 c)) (hu ha) (hu hb)
  have hm : coordinateProjection K (J : Set α) (normalizedRow ha i) ∈
      (V b).map (coordinateProjection K (J : Set α)) := by
    rw [← he]
    exact ⟨_, normalizedRow_mem ha i, rfl⟩
  obtain ⟨w, hw, hwe⟩ := hm
  have h' (k : α) (hk : k ∈ J) : w k = normalizedRow ha i k := by
    have := congrFun hwe k
    simpa [coordinateProjection_apply, hk] using this
  have hw' := normalizedRow_unique hb i hw fun k hk =>
    (h' k (hs hk)).trans (normalizedRow_apply ha i hk)
  exact (h' j hj').symm.trans (congrFun hw' j)

theorem normalizedRow_eq_of_eq (hV : IsFlock K r V)
    (ha : Function.Bijective (restrictTo (V a) ↑B))
    (hb : Function.Bijective (restrictTo (V b) ↑B)) {i j : α}
    (hi : a i = b i) (hj : a j = b j) :
    normalizedRow ha i j = normalizedRow hb i j := by
  let c := fun k => if k ∈ B then max (a k) (b k) else a k
  let d := fun k => if k ∈ B then max (a k) (b k) else b k
  have hac : a ≤ c := fun k => by unfold c; split <;> simp
  have hbd : b ≤ d := fun k => by unfold d; split <;> simp
  obtain ⟨hc, h₁⟩ := normalizedRow_eq_of_le hV ha hac (i := i) (by simp [c, hi])
    (fun k hk => by simp [c, hk])
  obtain ⟨hd, h₂⟩ := normalizedRow_eq_of_le hV hb hbd (i := i) (by simp [d, hi])
    (fun k hk => by simp [d, hk])
  rw [← h₁, ← h₂]
  exact normalizedRow_eq_of_agree hV hc hd i j (fun k hk => by simp [c, d, hk])
    (by simp [c, d, hj])

end B0181
