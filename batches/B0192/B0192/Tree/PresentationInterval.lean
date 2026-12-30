module

public import B0192.Tree.PresentationIntersection
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0192

universe u

variable {ι : Type u} {I : Type*}

def HasSubpresentationEmbeddings (r : I → FreeGroup ι) (s : I → Set ι) (F : Finset I) : Prop :=
  ∀ i ∈ F, ∀ x ∈ letterSubgroup (s i), x ∈ Subgroup.normalClosure (r '' (F : Set I)) →
    x ∈ Subgroup.normalClosure {r i}

variable (r : I → FreeGroup ι) (s : I → Set ι)

theorem subpresentation_union {F A B : Finset I} [DecidableEq I] (he : F = A ∪ B)
    {U V W : Set ι} (ha : ∀ i ∈ A, s i ⊆ U) (hb : ∀ i ∈ B, s i ⊆ V)
    (hr : ∀ i ∈ F, r i ∈ letterSubgroup (s i))
    (hf : FreeOn (r '' (A : Set I)) (U ∩ V)) (hg : FreeOn (r '' (B : Set I)) (U ∩ V))
    (hp : HasSubpresentationEmbeddings r s A) (hq : HasSubpresentationEmbeddings r s B)
    (hw : W ⊆ U) (hk : FreeOn (r '' (A : Set I)) W) :
    HasSubpresentationEmbeddings r s F ∧ FreeOn (r '' (F : Set I)) W := by
  subst F
  have hA : r '' (A : Set I) ⊆ letterSubgroup U := by
    rintro _ ⟨i, hi, rfl⟩
    exact letterSubgroup_mono (ha i hi) (hr i (Finset.mem_union_left _ hi))
  have hB : r '' (B : Set I) ⊆ letterSubgroup V := by
    rintro _ ⟨i, hi, rfl⟩
    exact letterSubgroup_mono (hb i hi) (hr i (Finset.mem_union_right _ hi))
  constructor
  · intro i hi x hx hn
    rw [Finset.coe_union, Set.image_union] at hn
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hp i hi x hx (normalClosure_union_intersection hA hB hf hg x
        (letterSubgroup_mono (ha i hi) hx) hn)
    rw [Set.union_comm] at hn
    rw [Set.inter_comm] at hf hg
    exact hq i hi x hx (normalClosure_union_intersection hB hA hg hf x
      (letterSubgroup_mono (hb i hi) hx) hn)
  intro x hx hn
  rw [Finset.coe_union, Set.image_union] at hn
  exact hk x hx (normalClosure_union_intersection hA hB hf hg x (letterSubgroup_mono hw hx) hn)

def lowerLetters (D : Set ι) (d : ι → ℤ) (z : ℤ) : Set ι :=
  {x | x ∈ D → d x < z}

theorem subpresentation_interval (F : Finset I) (hn : F.Nonempty)
    (D : Set ι) (d : ι → ℤ) (f : I → ℤ) (l h : ℤ)
    (hr : ∀ i ∈ F, r i ∈ letterSubgroup (s i))
    (hs : ∀ i ∈ F, ∀ x ∈ s i, x ∈ D → f i + l ≤ d x ∧ d x ≤ f i + h)
    (hp : ∀ A : Finset I, A.Nonempty → A ⊆ F → ∀ z, (∀ i ∈ A, f i = z) →
      HasSubpresentationEmbeddings r s A ∧
      ∀ t ∈ ({z + l, z + h} : Set ℤ),
        FreeOn (r '' (A : Set I)) {x | x ∈ D → d x ≠ t})
    (m : ℤ) (hm : ∀ i ∈ F, m ≤ f i) :
    HasSubpresentationEmbeddings r s F ∧
      FreeOn (r '' (F : Set I)) (lowerLetters D d (m + h)) := by
  classical
  induction F using Finset.strongInductionOn generalizing d f l h m with
  | _ F ih =>
    obtain ⟨b, hb, hmax⟩ := F.exists_max_image f hn
    by_cases he : ∀ i ∈ F, f i = f b
    · obtain ⟨ha, hf⟩ := hp F hn (Finset.Subset.refl _) _ he
      refine ⟨ha, (hf _ (Or.inr rfl)).mono ?_⟩
      intro x hx hd
      exact ne_of_lt (lt_of_lt_of_le (hx hd) (add_le_add_left (hm b hb) _))
    let A := F.filter fun i => f i < f b
    let B := F.filter fun i => f i = f b
    have ha : A ⊂ F := by
      refine ⟨Finset.filter_subset _ _, fun hh => ?_⟩
      exact (lt_irrefl _ (Finset.mem_filter.mp (hh hb)).2)
    have hna : A.Nonempty := by
      by_contra ht
      apply he
      intro i hi
      exact (hmax i hi).eq_or_lt.resolve_right fun h =>
        ht ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
    have hnb : B.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    have heq : F = A ∪ B := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hi => ((hmax i hi).lt_or_eq).imp (And.intro hi) (And.intro hi),
        fun h => h.elim And.left And.left⟩
    obtain ⟨pa, fa⟩ := ih A ha hna d f l h (fun i hi => hr i (ha.1 hi))
      (fun i hi => hs i (ha.1 hi)) (fun C hc hC => hp C hc (hC.trans ha.1)) m
      (fun i hi => hm i (ha.1 hi))
    obtain ⟨_, ga⟩ := ih A ha hna (fun x => -d x) (fun i => -f i) (-h) (-l)
      (fun i hi => hr i (ha.1 hi)) (by
        intro i hi x hx hd
        have := hs i (ha.1 hi) x hx hd
        omega) (by
        intro C hc hC z hz
        obtain ⟨pc, fc⟩ := hp C hc (hC.trans ha.1) (-z) (by
          intro i hi
          have := hz i hi
          omega)
        refine ⟨pc, ?_⟩
        intro t ht
        have he' : -t ∈ ({-z + l, -z + h} : Set ℤ) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
          omega
        exact (fc _ he').mono fun x hx hd h => hx hd (by omega))
      (1 - f b) (by
        intro i hi
        have := (Finset.mem_filter.mp hi).2
        omega)
    obtain ⟨pb, fb⟩ := hp B hnb (Finset.filter_subset _ _) (f b)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    let U := lowerLetters D d (f b + h)
    let V := lowerLetters D (fun x => -d x) (1 - f b + -l)
    refine subpresentation_union r s heq (U := U) (V := V) ?_ ?_ hr
      (ga.mono Set.inter_subset_right) ((fb _ (Or.inr rfl)).mono ?_) pa pb ?_ fa
    · intro i hi x hx hd
      obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hi
      have := hs i hi x hx hd
      omega
    · intro i hi x hx hd
      obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hi
      have := hs i hi x hx hd
      change -d x < 1 - f b + -l
      omega
    · exact fun _ hx hd => ne_of_lt (hx.1 hd)
    intro x hx hd
    have := hm b hb
    have hh := hx hd
    omega

end B0192
