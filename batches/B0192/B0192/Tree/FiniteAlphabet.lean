module

public import B0192.Tree.RootOrder

public section

namespace B0192

universe u

variable {ι : Type u}

theorem exists_nonpower_root [DecidableEq ι] {r : FreeGroup ι} (hr : r ≠ 1) :
    ∃ (w : FreeGroup ι) (n : ℕ), w ≠ 1 ∧ 0 < n ∧ r = w ^ n ∧
      ∀ (y : FreeGroup ι) (m : ℕ), 2 ≤ m → w ≠ y ^ m := by
  classical
  by_cases h : ∃ (y : FreeGroup ι) (m : ℕ), 2 ≤ m ∧ r = y ^ m
  · obtain ⟨y, m, hm, hy⟩ := h
    have hh : y ≠ 1 := fun e => hr (by rw [hy, e, one_pow])
    have hl : y.toWord.length < r.toWord.length := by
      rw [hy]
      exact toWord_length_pow y hh m hm
    obtain ⟨w, n, hw, hn, he, hf⟩ := exists_nonpower_root hh
    exact ⟨w, n * m, hw, Nat.mul_pos hn (by omega), by rw [hy, he, pow_mul], hf⟩
  exact ⟨r, 1, hr, Nat.one_pos, (pow_one _).symm, fun y m hm he => h ⟨y, m, hm, he⟩⟩
termination_by r.toWord.length

theorem exists_finite_alphabet (r : FreeGroup ι)
    (L : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {r})) (hl : L.FG) :
    ∃ (s : Finset ι) (w : FreeGroup s)
      (j : (FreeGroup s ⧸ Subgroup.normalClosure {w}) →*
        (FreeGroup ι ⧸ Subgroup.normalClosure {r})), Function.Injective j ∧ L ≤ j.range := by
  classical
  let p := QuotientGroup.mk' (Subgroup.normalClosure {r})
  obtain ⟨T, ht, hf⟩ := (Subgroup.fg_iff _).mp hl
  let t := hf.toFinset
  have ht' : Subgroup.closure (t : Set _) = L := by simpa [t] using ht
  choose b hb using fun x : t => QuotientGroup.mk_surjective x.val
  choose u hu using fun x : FreeGroup ι => finite_support_freeGroup x
  let s := u r ∪ Finset.univ.biUnion (fun x : t => u (b x))
  let a := FreeGroup.map (Subtype.val : s → ι)
  have ha (x : FreeGroup ι) (hx : u x ⊆ s) : x ∈ a.range :=
    hu _ _ (fun i hi => ⟨FreeGroup.of ⟨i, hx hi⟩, rfl⟩)
  obtain ⟨w, hw⟩ := ha r Finset.subset_union_left
  let d := FreeGroup.lift fun i : ι => if h : i ∈ s then FreeGroup.of (⟨i, h⟩ : s) else 1
  have hd : d.comp a = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    change d (FreeGroup.of i.val) = FreeGroup.of i
    simp [d, i.2]
  have hwd : d r = w := by rw [← hw]; exact DFunLike.congr_fun hd w
  let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
  have h₁ : Subgroup.normalClosure {w} ≤ (p.comp a).ker := by
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change p (a w) = 1
    rw [hw]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have h₂ : Subgroup.normalClosure {r} ≤ (q.comp d).ker := by
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change q (d r) = 1
    rw [hwd]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  let j := QuotientGroup.lift _ _ h₁
  let z := QuotientGroup.lift _ _ h₂
  refine ⟨s, w, j, Function.LeftInverse.injective (g := z) ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg q (DFunLike.congr_fun hd y)
  rw [← ht', Subgroup.closure_le]
  intro x hx
  let v : t := ⟨x, hx⟩
  obtain ⟨y, hy⟩ := ha (b v) (fun _ hi => Finset.mem_union.mpr
    (.inr (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hi⟩)))
  exact ⟨q y, (congrArg p hy).trans (hb v)⟩

end B0192
