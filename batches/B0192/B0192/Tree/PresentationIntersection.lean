module

public import B0192.CrossedProduct.AlphabetPartition
public import B0192.Tree.GroupPushout

@[expose] public section

namespace B0192

universe u

variable {ι : Type u}

def FreeOn (R : Set (FreeGroup ι)) (S : Set ι) : Prop :=
  ∀ x ∈ letterSubgroup S, x ∈ Subgroup.normalClosure R → x = 1

variable {R T : Set (FreeGroup ι)} {S U V : Set ι}

theorem letterSubgroup_mono (h : S ⊆ U) : letterSubgroup S ≤ letterSubgroup U :=
  Subgroup.closure_mono (Set.image_mono h)

theorem FreeOn.mono (h : FreeOn R U) (hs : S ⊆ U) : FreeOn R S :=
  fun x hx => h x (letterSubgroup_mono hs hx)

theorem FreeOn.injective (h : FreeOn R S) :
    Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure R)).comp
      (letterSubgroup S).subtype) := by
  intro x y he
  apply Subtype.ext
  apply mul_inv_eq_one.mp
  apply h _ (mul_mem x.2 (inv_mem y.2))
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  exact mul_inv_eq_one.mpr he

theorem eq_on_letters {G : Type u} [Group G] {f g : FreeGroup ι →* G}
    (h : ∀ i ∈ S, f (FreeGroup.of i) = g (FreeGroup.of i)) :
    ∀ x ∈ letterSubgroup S, f x = g x := by
  intro x hx
  exact letterSubgroup_ext S f (g.comp (letterSubgroup S).subtype) h ⟨x, hx⟩

theorem normalClosure_union_intersection (hR : R ⊆ letterSubgroup S)
    (hT : T ⊆ letterSubgroup U) (hS : FreeOn R (S ∩ U)) (hU : FreeOn T (S ∩ U))
    (x : FreeGroup ι) (hx : x ∈ letterSubgroup S)
    (hn : x ∈ Subgroup.normalClosure (R ∪ T)) : x ∈ Subgroup.normalClosure R := by
  classical
  let D : Bool → Type u := fun b =>
    FreeGroup ι ⧸ Subgroup.normalClosure (if b then T else R)
  let _ : ∀ b, Group (D b) := fun b =>
    inferInstanceAs (Group (FreeGroup ι ⧸ Subgroup.normalClosure (if b then T else R)))
  let j := (letterSubgroup (S ∩ U)).subtype
  let a : ∀ b, letterSubgroup (S ∩ U) →* D b :=
    fun b => (QuotientGroup.mk' (Subgroup.normalClosure (if b then T else R))).comp j
  have ha : ∀ b, Function.Injective (a b) := by
    rintro (_ | _)
    · exact hS.injective
    · exact hU.injective
  obtain ⟨G, _, l, r, hl, _, he⟩ := exists_amalgam_embeddings (D := D) a ha
  let p := QuotientGroup.mk' (Subgroup.normalClosure R)
  let q := QuotientGroup.mk' (Subgroup.normalClosure T)
  let f := FreeGroup.lift fun i =>
    if i ∈ S then l (p (FreeGroup.of i)) else r (q (FreeGroup.of i))
  have hf : ∀ y ∈ letterSubgroup S, f y = l (p y) := by
    apply eq_on_letters (g := l.comp p)
    intro i hi
    simp [f, hi]
  have hg : ∀ y ∈ letterSubgroup U, f y = r (q y) := by
    apply eq_on_letters (g := r.comp q)
    intro i hi
    by_cases h : i ∈ S
    · rw [show f (FreeGroup.of i) = l (p (FreeGroup.of i)) by simp [f, h]]
      exact he ⟨_, Subgroup.subset_closure ⟨i, ⟨h, hi⟩, rfl⟩⟩
    simp [f, h]
  have hk : Subgroup.normalClosure (R ∪ T) ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro y (hy | hy)
    · have h : p y = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hy)
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hf _ (hR hy), h, map_one]
    have h : q y = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hy)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hg _ (hT hy), h, map_one]
  have hz := MonoidHom.mem_ker.mp (hk hn)
  rw [hf x hx, ← map_one l] at hz
  exact (QuotientGroup.eq_one_iff _).mp (hl hz)

end B0192
