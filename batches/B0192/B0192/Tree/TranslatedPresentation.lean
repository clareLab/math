module

public import B0192.LocallyIndicable.TranslationHeight
public import B0192.Tree.PresentationInterval

@[expose] public section

namespace B0192

universe u

variable {G : Type u} [Group G]

def translatedLetters (S : Finset G) (a : G) : Set G :=
  (fun x => a * x) '' (S : Set G)

theorem subpresentation_translates (hg : IsLocallyIndicable G)
    (r : G → FreeGroup G) (S : Finset G)
    (hr : ∀ a, r a ∈ letterSubgroup (translatedLetters S a))
    (hf : ∀ a, ∀ x ∈ S, FreeOn {r a} {a * x}ᶜ)
    (F : Finset G) (hn : F.Nonempty) (U : Set G)
    (he : ∀ a ∈ F, ∀ b ∈ F, ∀ x, a * x ∈ U ↔ b * x ∈ U)
    (hu : ∃ x ∈ S, ∀ a ∈ F, a * x ∈ U) :
    HasSubpresentationEmbeddings r (translatedLetters S) F ∧ FreeOn (r '' (F : Set G)) Uᶜ := by
  classical
  induction F using Finset.strongInductionOn generalizing U with
  | _ F ih =>
    obtain ⟨b, hb⟩ := hn
    obtain ⟨u, hsu, hu⟩ := hu
    by_cases h : ∃ a ∈ F, a ≠ b
    · obtain ⟨D, d, f, hd, hdu, hne, hχ⟩ :=
        hg.exists_translation_height F b h u U (hu b hb) (fun a ha => he a ha b hb)
      let E := S.filter fun x => b * x ∈ D
      have hE : E.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hsu, hd⟩⟩
      obtain ⟨v, hv, hl⟩ := E.exists_min_image (fun x => d (b * x)) hE
      obtain ⟨w, hw, hh⟩ := E.exists_max_image (fun x => d (b * x)) hE
      obtain ⟨c, _, hc⟩ := F.exists_min_image f ⟨b, hb⟩
      have hs (a) (ha : a ∈ F) (y) (hy : y ∈ translatedLetters S a) (hd : y ∈ D) :
          f a + d (b * v) ≤ d y ∧ d y ≤ f a + d (b * w) := by
        obtain ⟨x, hx, rfl⟩ := hy
        have hx' : x ∈ E := Finset.mem_filter.mpr ⟨hx, (hχ a ha x).1.mp hd⟩
        rw [(hχ a ha x).2 hd]
        exact ⟨by have := hl x hx'; omega, by have := hh x hx'; omega⟩
      suffices HasSubpresentationEmbeddings r (translatedLetters S) F ∧
          FreeOn (r '' (F : Set G)) (lowerLetters D d (f c + d (b * w))) from
        ⟨this.1, this.2.mono fun _ hx hd => False.elim (hx (hdu hd))⟩
      refine subpresentation_interval r (translatedLetters S) F ⟨b, hb⟩ D d f
        (d (b * v)) (d (b * w)) (fun a _ => hr a) hs ?_ (f c) hc
      intro A hn ha z hz
      have ht : A ⊂ F := by
        refine ⟨ha, fun h => ?_⟩
        obtain ⟨a, ha, hne⟩ := hne
        exact hne ((hz a (h ha)).trans (hz b (h hb)).symm)
      have hi (y : G) (hy : y ∈ E) :
          HasSubpresentationEmbeddings r (translatedLetters S) A ∧
          FreeOn (r '' (A : Set G)) {x | x ∈ D → d x ≠ z + d (b * y)} := by
        let V := {x | x ∈ D ∧ d x = z + d (b * y)}
        have hp (a) (h : a ∈ A) (x) :
            a * x ∈ V ↔ b * x ∈ D ∧ d (b * x) = d (b * y) := by
          obtain ⟨hi, ht⟩ := hχ a (ha h) x
          constructor
          · rintro ⟨hd, he⟩
            rw [ht hd, hz a h, add_right_inj] at he
            exact ⟨hi.mp hd, he⟩
          rintro ⟨hd, he⟩
          exact ⟨hi.mpr hd, by rw [ht (hi.mpr hd), hz a h, he]⟩
        obtain ⟨hs', hf'⟩ := ih A ht hn V
          (fun a ha b hb x => (hp a ha x).trans (hp b hb x).symm)
          ⟨y, (Finset.mem_filter.mp hy).1, fun a ha =>
            (hp a ha y).mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩⟩
        exact ⟨hs', hf'.mono fun _ h h' => h h'.1 h'.2⟩
      refine ⟨(hi v hv).1, ?_⟩
      rintro t (rfl | ht)
      · exact (hi v hv).2
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact (hi w hw).2
    have heq : F = {b} := by
      ext a
      rw [Finset.mem_singleton]
      exact ⟨fun ha => by_contra fun h' => h ⟨a, ha, h'⟩, fun h => h.symm ▸ hb⟩
    have hh := hu b hb
    rw [heq]
    constructor
    · intro a ha x _ hx
      simp only [Finset.mem_singleton] at ha
      simpa only [ha, Finset.coe_singleton, Set.image_singleton] using hx
    rw [Finset.coe_singleton, Set.image_singleton]
    exact (hf b u hsu).mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hh))

end B0192
