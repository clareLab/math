module

public import B0096.Realisation.Homology
public import B0096.Homology.Subdivision

@[expose] public section

namespace B0096

noncomputable section

open Finsupp Pointwise

section HeightOrdered

variable {V : Type} [DecidableEq V] {Γ : Type} [Group Γ] [MulAction Γ V]
  {L : AbstractSimplicialComplex V} (height : V → ℕ)

abbrev heightAction (hL : IsInvariant Γ L) (hh : ∀ (g : Γ) v, height (g • v) = height v)
    (n : ℕ) : MulAction Γ (heightSet L height n) where
  smul g σ := ⟨fun i => g • σ.1 i, by
    refine ⟨fun i j hij => ?_, ?_⟩
    · simpa [hh] using σ.2.1 hij
    · obtain ⟨s, hs, le⟩ := σ.2.2
      refine ⟨g • s, hL g s hs, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact Finset.smul_mem_smul_finset (le ⟨i, rfl⟩)⟩
  one_smul σ := Subtype.ext (funext fun _ => one_smul Γ _)
  mul_smul g h σ := Subtype.ext (funext fun _ => mul_smul g h _)

variable {height}

def heightFace {n : ℕ} (σ : heightSet L height n) : L.faces :=
  ⟨Finset.univ.image σ.1, by
    obtain ⟨s, hs, le⟩ := σ.2.2
    refine L.isRelLowerSet_faces.mem_of_le hs ?_ (Finset.univ_nonempty.image _)
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact le ⟨i, rfl⟩⟩

theorem mem_heightFace {n : ℕ} (σ : heightSet L height n) (i : Fin (n + 1)) :
    σ.1 i ∈ (heightFace σ).1 :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

def lowestVertex (_hinj : ∀ s ∈ L.faces, Set.InjOn height s) (s : L.faces) : V :=
  (Finset.exists_min_image s.1 height (L.isRelLowerSet_faces.prop_of_mem s.2)).choose

omit [DecidableEq V] in
theorem lowestVertex_spec (hinj : ∀ s ∈ L.faces, Set.InjOn height s) (s : L.faces) :
    lowestVertex hinj s ∈ s.1 ∧ ∀ v ∈ s.1, height (lowestVertex hinj s) ≤ height v :=
  (Finset.exists_min_image s.1 height (L.isRelLowerSet_faces.prop_of_mem s.2)).choose_spec

theorem isAcyclicCarrier_height [∀ n, MulAction Γ (heightSet L height n)] [MulAction Γ L.faces]
    (hinj : ∀ s ∈ L.faces, Set.InjOn height s)
    (hact : ∀ n (g : Γ) (σ : heightSet L height n) (i : Fin (n + 1)), (g • σ).1 i = g • σ.1 i)
    (hface : ∀ (g : Γ) (s : L.faces), (g • s).1 = g • s.1) (k : Type) [Field k] :
    IsAcyclicCarrier (H := Γ) (k := k) (Θ := fun n => heightSet L height n)
      (orderedBoundary (isFaceClosed_heightSet L height)) (fun _ σ => heightFace σ) := by
  refine isAcyclicCarrier_of_strictCone (isFaceClosed_heightSet L height) _ ?_ ?_
    (lowestVertex hinj) ?_ ?_ ?_
  · intro n g σ
    apply Subtype.ext
    rw [hface]
    change Finset.univ.image (g • σ).1 = g • Finset.univ.image σ.1
    rw [show (g • σ).1 = fun i => g • σ.1 i from funext (hact n g σ), Finset.smul_finset_def,
      Finset.image_image]
    rfl
  · intro n σ i
    change Finset.univ.image (σ.1 ∘ i.succAbove) ⊆ Finset.univ.image σ.1
    intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro n σ p hσ hne
    have hlow := lowestVertex_spec hinj p
    have hmem : ∀ i, σ.1 i ∈ p.1 := fun i => hσ (mem_heightFace σ i)
    have hlt : height (lowestVertex hinj p) < height (σ.1 0) :=
      lt_of_le_of_ne (hlow.2 _ (hmem 0)) fun e => hne (hinj p.1 p.2 (hmem 0) hlow.1 e.symm)
    have hcons : ∀ i, (Fin.cons (lowestVertex hinj p) σ.1 : Fin (n + 2) → V) i ∈ p.1 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hlow.1
      · simpa using hmem j
    refine ⟨⟨?_, p.1, p.2, ?_⟩, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j =>
          simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
          exact hlt.trans_le (σ.2.1.monotone (Fin.zero_le j))
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          simp only [Function.comp_apply, Fin.cons_succ]
          exact σ.2.1 (Fin.succ_lt_succ_iff.1 hij)
    · rintro _ ⟨i, rfl⟩
      exact hcons i
    · change Finset.univ.image _ ⊆ p.1
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact hcons i
  · intro n σ h
    have := h.1 (show (0 : Fin (n + 2)) < 1 from Fin.zero_lt_one)
    simp at this
  · intro p
    have hlow := lowestVertex_spec hinj p
    refine ⟨⟨fun _ => lowestVertex hinj p, fun i j hij => ?_, p.1, p.2, ?_⟩, rfl, ?_⟩
    · exact absurd hij (by rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; exact lt_irrefl _)
    · rintro _ ⟨i, rfl⟩
      exact hlow.1
    · change Finset.univ.image _ ⊆ p.1
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact hlow.1

theorem quotientBetti_eq_betti_height (k : Type) [Field k]
    [∀ n, MulAction Γ (orderedSet L n)] [∀ n, MulAction Γ (heightSet L height n)]
    [MulAction Γ L.faces]
    (hord : ∀ n (g : Γ) (f : orderedSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (hact : ∀ n (g : Γ) (σ : heightSet L height n) (i : Fin (n + 1)), (g • σ).1 i = g • σ.1 i)
    (hface : ∀ (g : Γ) (s : L.faces), (g • s).1 = g • s.1)
    (hfree : ∀ (g : Γ) (v : V), g • v = v → g = 1)
    (hinj : ∀ s ∈ L.faces, Set.InjOn height s) (Λ : Subgroup Γ) (n : ℕ) :
    quotientBetti k L Λ n =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ (heightSet L height n) →₀ k)
        (fun n => descend Λ (orderedBoundary (k := k) (isFaceClosed_heightSet L height) n)) n := by
  rw [quotientBetti_eq_betti_ordered k hord]
  exact betti_descend_eq_of_carriers Λ
    (fun g {p q} hpq => by
      change (g • p).1 ⊆ (g • q).1
      rw [hface, hface]
      exact Finset.smul_finset_subset_smul_finset hpq)
    (fun n g f h => ordered_free hord hfree n g f h)
    (fun n g σ h => hfree g (σ.1 0) (by rw [← hact, h]))
    (isEquivariant_orderedBoundary _ hord) (isEquivariant_orderedBoundary _ hact)
    (isComplex_orderedBoundary _) (isComplex_orderedBoundary _)
    (augmentation_orderedBoundary_zero _) (augmentation_orderedBoundary_zero _)
    (isAcyclicCarrier_ordered hord hface k) (isAcyclicCarrier_height hinj hact hface k) n

end HeightOrdered

abbrev coverAction (G X : Type) [Group G] : MulAction G (G × X) where
  smul g x := ((g * x.1 : G), x.2)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul g h x := Prod.ext (mul_assoc g h x.1) rfl

attribute [local instance] coverAction

theorem coverAction_smul {G X : Type} [Group G] (g : G) (x : G × X) : g • x = (g * x.1, x.2) :=
  rfl

namespace System

open Vertex

variable {S : Type} [Finite S] [DecidableEq S] (A : System S) {Γ : Type} [Group Γ]
  [DecidableEq Γ] (ψ : FreeGroup S →* Γ)

instance : DecidableEq A.Vertex := Classical.decEq _

def periodicComplex : AbstractSimplicialComplex (Γ × A.Vertex) :=
  (A.labels.map ψ).cover

def periodicHeight (x : Γ × A.Vertex) : ℕ := height x.2

variable {A ψ}

omit [DecidableEq S] [DecidableEq Γ] in
theorem sheet_eq {s : Finset (Γ × A.Vertex)} (hs : s ∈ (A.periodicComplex ψ).faces)
    {x y : Γ × A.Vertex} (hx : x ∈ s) (hy : y ∈ s) :
    x.1 * ψ (A.labels.label x.2 y.2) = y.1 :=
  hs.2.2 x hx y hy

omit [DecidableEq S] [DecidableEq Γ] in
theorem snd_injOn {s : Finset (Γ × A.Vertex)} (hs : s ∈ (A.periodicComplex ψ).faces) :
    Set.InjOn Prod.snd (s : Set (Γ × A.Vertex)) := by
  intro x hx y hy e
  refine Prod.ext ?_ e
  have h := sheet_eq hs hx hy
  rw [e, Cocycle.label_self, map_one, mul_one] at h
  exact h

variable (A ψ)

omit [DecidableEq S] in
theorem isInvariant_periodicComplex : IsInvariant Γ (A.periodicComplex ψ) := by
  intro g s ⟨hne, hspan, hsheet⟩
  refine ⟨hne.smul_finset, ?_, ?_⟩
  · convert hspan using 1
    ext v
    simp only [Finset.coe_smul_finset, Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g • x, ⟨x, hx, rfl⟩, rfl⟩
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_smul_finset.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_smul_finset.1 hy
    change g * x'.1 * _ = g * y'.1
    rw [mul_assoc]
    exact congrArg (g * ·) (hsheet x' hx' y' hy')

omit [Finite S] [DecidableEq S] [DecidableEq Γ] in
theorem free_periodicComplex (g : Γ) (x : Γ × A.Vertex) (h : g • x = x) : g = 1 :=
  mul_eq_right.1 (congrArg Prod.fst h)

omit [DecidableEq S] [DecidableEq Γ] in
theorem finite_orbits_periodicComplex :
    Finite (MulAction.orbitRel.Quotient Γ (Γ × A.Vertex)) := by
  refine Finite.of_surjective (fun v : A.Vertex => Quotient.mk _ ((1 : Γ), v)) ?_
  refine Quotient.ind fun x => ⟨x.2, Quotient.sound ?_⟩
  refine MulAction.orbitRel_apply.2 ⟨x.1⁻¹, Prod.ext ?_ rfl⟩
  change x.1⁻¹ * x.1 = 1
  exact inv_mul_cancel _

omit [DecidableEq S] [DecidableEq Γ] in
theorem locallyFinite_periodicComplex (v : Γ × A.Vertex) :
    {s | s ∈ (A.periodicComplex ψ).faces ∧ v ∈ s}.Finite := by
  classical
  refine Set.Finite.of_finite_image (f := fun s => s.image Prod.snd) (Set.toFinite _) ?_
  rintro s ⟨hs, hv⟩ s' ⟨hs', hv'⟩ e
  have key : ∀ {t t'} (ht : t ∈ (A.periodicComplex ψ).faces) (hvt : v ∈ t)
      (ht' : t' ∈ (A.periodicComplex ψ).faces) (hvt' : v ∈ t'),
      t.image Prod.snd = t'.image Prod.snd → t ⊆ t' := by
    intro t t' ht hvt ht' hvt' e x hx
    obtain ⟨x', hx', hxx'⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem Prod.snd hx)
    have h1 := sheet_eq ht hvt hx
    have h2 := sheet_eq ht' hvt' hx'
    have : x' = x := Prod.ext (by rw [← h2, ← h1, hxx']) hxx'
    exact this ▸ hx'
  exact le_antisymm (key hs hv hs' hv' e) (key hs' hv' hs hv e.symm)

omit [DecidableEq S] [DecidableEq Γ] in
theorem card_face_le {s : Finset (Γ × A.Vertex)}
    (hs : s ∈ (A.periodicComplex ψ).faces) : s.card ≤ 4 := by
  classical
  obtain ⟨t, ht, le⟩ := hs.2.1
  rw [← Finset.card_image_of_injOn (snd_injOn hs)]
  refine le_trans (Finset.card_le_card ?_) (card_le_four A ht)
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
  exact le ⟨x, hx, rfl⟩

omit [DecidableEq S] in
theorem isGreatest_card_periodicComplex [Nonempty A.Equation] :
    IsGreatest (Finset.card '' (A.periodicComplex ψ).faces) 4 := by
  classical
  obtain ⟨⟨t, ht, ht4⟩, -⟩ := isGreatest_card A (Classical.arbitrary A.Equation)
  obtain ⟨u, hu⟩ := A.complex.isRelLowerSet_faces.prop_of_mem ht
  let s : Finset (Γ × A.Vertex) := t.image fun w => (ψ (A.labels.label u w), w)
  have hinj : Set.InjOn (fun w => ((ψ (A.labels.label u w), w) : Γ × A.Vertex)) t :=
    fun a _ b _ e => congrArg Prod.snd e
  refine ⟨⟨s, ⟨⟨_, Finset.mem_image_of_mem _ hu⟩, ⟨t, ht, ?_⟩, ?_⟩, ?_⟩,
    Set.forall_mem_image.2 fun s hs => card_face_le A ψ hs⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact hw
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    change ψ _ * ψ _ = ψ _
    rw [← map_mul, (A.labels).mul_label ⟨t, ht, by simp [Set.insert_subset_iff, hu, ha, hb]⟩]
  · rw [show s.card = t.card from Finset.card_image_of_injOn hinj, ht4]

omit [DecidableEq S] [DecidableEq Γ] in
theorem injOn_periodicHeight {s : Finset (Γ × A.Vertex)}
    (hs : s ∈ (A.periodicComplex ψ).faces) :
    Set.InjOn (periodicHeight (A := A) (Γ := Γ)) (s : Set (Γ × A.Vertex)) := by
  intro x hx y hy e
  refine snd_injOn hs hx hy ?_
  obtain ⟨t, ht, le⟩ := hs.2.1
  exact (spans_iff.1 ⟨t, ht, le⟩).distinct ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ e

variable (N : Subgroup Γ) [N.Normal]

def quotientMap {n : ℕ}
    (σ : heightSet (A.periodicComplex ψ) (periodicHeight (A := A) (Γ := Γ)) n) :
    A.coverSet ((QuotientGroup.mk' N).comp ψ) n :=
  ⟨fun j => ((σ.1 j).1, (σ.1 j).2), σ.2.1, by
    classical
    obtain ⟨s, hs, le⟩ := σ.2.2
    refine ⟨s.image fun x => ((x.1 : Γ ⧸ N), x.2), ⟨hs.1.image _, ?_, ?_⟩, ?_⟩
    · convert hs.2.1 using 1
      ext v
      simp
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      change ((a.1 : Γ ⧸ N)) * ((ψ (A.labels.label a.2 b.2) : Γ) : Γ ⧸ N) = (b.1 : Γ ⧸ N)
      rw [← QuotientGroup.mk_mul, sheet_eq hs ha hb]
    · rintro _ ⟨j, rfl⟩
      exact Finset.mem_image_of_mem _ (le ⟨j, rfl⟩)⟩

end System

end

end B0096

