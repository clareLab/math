module

public import B0096.Homology.Ordered
public import B0096.SimplicialComplex.Basic
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace B0096

noncomputable section

open Finsupp Pointwise

variable {V : Type} [DecidableEq V] {Γ : Type} [Group Γ] [MulAction Γ V]
  (L : AbstractSimplicialComplex V)

def orderedSet (n : ℕ) : Set (Fin (n + 1) → V) :=
  {f | ∃ s ∈ L.faces, ∀ i, f i ∈ s}

omit [DecidableEq V] in
theorem isFaceClosed_orderedSet : IsFaceClosed (orderedSet L) :=
  fun _ _ hf i => by
    obtain ⟨s, hs, h⟩ := hf
    exact ⟨s, hs, fun j => h (i.succAbove j)⟩

variable {L}

abbrev orderedAction (hL : IsInvariant Γ L) (n : ℕ) : MulAction Γ (orderedSet L n) where
  smul g f := ⟨fun i => g • f.1 i, by
    obtain ⟨s, hs, hf⟩ := f.2
    exact ⟨g • s, hL g s hs, fun i => Finset.smul_mem_smul_finset (hf i)⟩⟩
  one_smul f := Subtype.ext (funext fun _ => one_smul Γ _)
  mul_smul g h f := Subtype.ext (funext fun _ => mul_smul g h _)

abbrev faceAction (hL : IsInvariant Γ L) : MulAction Γ L.faces where
  smul g s := ⟨g • s.1, hL g s.1 s.2⟩
  one_smul s := Subtype.ext (one_smul Γ s.1)
  mul_smul g h s := Subtype.ext (mul_smul g h s.1)

def imageFace {n : ℕ} (f : orderedSet L n) : L.faces :=
  ⟨Finset.univ.image f.1, by
    obtain ⟨s, hs, hf⟩ := f.2
    refine L.isRelLowerSet_faces.mem_of_le hs ?_ (Finset.univ_nonempty.image _)
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact hf i⟩

theorem isAcyclicCarrier_ordered [∀ n, MulAction Γ (orderedSet L n)] [MulAction Γ L.faces]
    (hact : ∀ n (g : Γ) (f : orderedSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (hface : ∀ (g : Γ) (s : L.faces), (g • s).1 = g • s.1) (k : Type) [Field k] :
    IsAcyclicCarrier (H := Γ) (k := k) (Θ := fun n => orderedSet L n)
      (orderedBoundary (isFaceClosed_orderedSet L))
      (fun _ f => imageFace f) := by
  refine isAcyclicCarrier_of_cone (isFaceClosed_orderedSet L) _ ?_ ?_
    (fun p => (L.isRelLowerSet_faces.prop_of_mem p.2).choose) ?_ ?_
  · intro n g f
    apply Subtype.ext
    rw [hface]
    change Finset.univ.image (g • f).1 = g • Finset.univ.image f.1
    rw [show (g • f).1 = fun i => g • f.1 i from funext (hact n g f), Finset.smul_finset_def,
      Finset.image_image]
    rfl
  · intro n f i
    change Finset.univ.image (f.1 ∘ i.succAbove) ⊆ Finset.univ.image f.1
    intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro n f p hf
    have ha := (L.isRelLowerSet_faces.prop_of_mem p.2).choose_spec
    have himg : ∀ i, f.1 i ∈ p.1 := fun i =>
      hf (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hmem : ∀ i, (Fin.cons (L.isRelLowerSet_faces.prop_of_mem p.2).choose f.1 :
        Fin (n + 2) → V) i ∈ p.1 := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using himg j
    refine ⟨⟨p.1, p.2, hmem⟩, ?_⟩
    change Finset.univ.image _ ⊆ p.1
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact hmem i
  · intro p
    obtain ⟨v, hv⟩ := L.isRelLowerSet_faces.prop_of_mem p.2
    refine ⟨⟨fun _ => v, p.1, p.2, fun _ => hv⟩, ?_⟩
    change Finset.univ.image (fun _ => v) ⊆ p.1
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact hv

variable (L) in
def chainSet (n : ℕ) : Set (Fin (n + 1) → L.faces) :=
  {f | StrictAnti f}

omit [DecidableEq V] in
variable (L) in
theorem isFaceClosed_chainSet : IsFaceClosed (chainSet L) :=
  fun _ _ hf i => StrictAnti.comp_strictMono hf (Fin.strictMono_succAbove i)

omit [DecidableEq V] in
theorem mem_chainSet {n : ℕ} {f : Fin (n + 1) → L.faces} : f ∈ chainSet L n ↔ StrictAnti f :=
  Iff.rfl

theorem smul_finset_lt_smul_finset_iff (g : Γ) (s t : Finset V) : g • s < g • t ↔ s < t := by
  simp only [ssubset_iff_subset_not_subset,
    Finset.smul_finset_subset_smul_finset_iff]

abbrev chainAction (hL : IsInvariant Γ L) (n : ℕ) : MulAction Γ (chainSet L n) where
  smul g f := ⟨fun i => ⟨g • (f.1 i).1, hL g _ (f.1 i).2⟩, mem_chainSet.2 fun i j hij => by
    change g • (f.1 j).1 < g • (f.1 i).1
    rw [smul_finset_lt_smul_finset_iff]
    exact mem_chainSet.1 f.2 hij⟩
  one_smul f := Subtype.ext (funext fun _ => Subtype.ext (one_smul Γ _))
  mul_smul g h f := Subtype.ext (funext fun _ => Subtype.ext (mul_smul g h _))

omit [DecidableEq V] [MulAction Γ V] in
theorem isAcyclicCarrier_chain [∀ n, MulAction Γ (chainSet L n)] [MulAction Γ L.faces]
    (hact : ∀ n (g : Γ) (f : chainSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (k : Type) [Field k] :
    IsAcyclicCarrier (H := Γ) (k := k) (Θ := fun n => chainSet L n)
      (orderedBoundary (isFaceClosed_chainSet L)) (fun _ f => f.1 0) := by
  refine isAcyclicCarrier_of_strictCone (isFaceClosed_chainSet L) _ ?_ ?_ id ?_ ?_ ?_
  · intro n g f
    exact hact n g f 0
  · intro n f i
    exact StrictAnti.antitone (mem_chainSet.1 f.2) (Fin.zero_le _)
  · intro n f p hf hne
    have hlt : f.1 0 < p := lt_of_le_of_ne hf hne
    have hf' := mem_chainSet.1 f.2
    refine ⟨mem_chainSet.2 fun i j hij => ?_, le_rfl⟩
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        rw [Fin.cons_succ, Fin.cons_zero]
        exact lt_of_le_of_lt (hf'.antitone (Fin.zero_le j)) hlt
      | succ i =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hf' (Fin.succ_lt_succ_iff.1 hij)
  · intro n f h
    exact absurd (mem_chainSet.1 h (Fin.succ_pos 0)) (by simp)
  · intro p
    refine ⟨⟨fun _ => p, mem_chainSet.2 fun i j hij => ?_⟩, rfl, le_rfl⟩
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j] at hij
    exact absurd hij (lt_irrefl _)

theorem eq_one_of_smul_finset_eq [IsMulTorsionFree Γ]
    (hfree : ∀ (g : Γ) (v : V), g • v = v → g = 1) {g : Γ} {s : Finset V} (hs : s.Nonempty)
    (h : g • s = s) : g = 1 := by
  classical
  obtain ⟨v, hv⟩ := hs
  have hpow : ∀ m : ℕ, g ^ m • v ∈ s := by
    intro m
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      rw [pow_succ', mul_smul, ← h]
      exact Finset.smul_mem_smul_finset ih
  obtain ⟨a, b, hab, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => (⟨g ^ m • v, hpow m⟩ : s))
  have heq' : g ^ a • v = g ^ b • v := congrArg Subtype.val heq
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · have h1 : g ^ (b - a) • (g ^ a • v) = g ^ a • v := by
      rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hlt.le, heq']
    exact (pow_eq_one_iff_left (by omega)).1 (hfree _ _ h1)
  · have h1 : g ^ (a - b) • (g ^ b • v) = g ^ b • v := by
      rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hlt.le, heq']
    exact (pow_eq_one_iff_left (by omega)).1 (hfree _ _ h1)

theorem chain_free [IsMulTorsionFree Γ] [∀ n, MulAction Γ (chainSet L n)] [MulAction Γ L.faces]
    (hact : ∀ n (g : Γ) (f : chainSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (hface : ∀ (g : Γ) (s : L.faces), (g • s).1 = g • s.1)
    (hfree : ∀ (g : Γ) (v : V), g • v = v → g = 1) (n : ℕ) (g : Γ) (f : chainSet L n)
    (h : g • f = f) : g = 1 := by
  have h0 : (g • f.1 0).1 = (f.1 0).1 := by
    rw [← hact, h]
  rw [hface] at h0
  exact eq_one_of_smul_finset_eq hfree (L.isRelLowerSet_faces.prop_of_mem (f.1 0).2) h0

omit [DecidableEq V] in
theorem ordered_free [∀ n, MulAction Γ (orderedSet L n)]
    (hact : ∀ n (g : Γ) (f : orderedSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (hfree : ∀ (g : Γ) (v : V), g • v = v → g = 1) (n : ℕ) (g : Γ) (f : orderedSet L n)
    (h : g • f = f) : g = 1 :=
  hfree g (f.1 0) (by rw [← hact, h])

omit [DecidableEq V] in
variable (L) in
def orderedSimplexEquiv (n : ℕ) : OrderedSimplex L n ≃ orderedSet L n :=
  Equiv.subtypeEquivRight fun _ => Iff.rfl

omit [DecidableEq V] in
theorem orbitSetoid_iff [∀ n, MulAction Γ (orderedSet L n)]
    (hact : ∀ n (g : Γ) (f : orderedSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (Λ : Subgroup Γ) (n : ℕ) (a b : OrderedSimplex L n) :
    orbitSetoid L Λ n a b ↔
      MulAction.orbitRel Λ (orderedSet L n) (orderedSimplexEquiv L n a)
        (orderedSimplexEquiv L n b) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨⟨g⁻¹, Λ.inv_mem hg⟩, Subtype.ext (funext fun i => ?_)⟩
    change ((g⁻¹ • orderedSimplexEquiv L n b : orderedSet L n) : Fin (n + 1) → V) i = a.1 i
    rw [hact]
    change g⁻¹ • b.1 i = a.1 i
    rw [← h i, inv_smul_smul]
  · rintro ⟨g, hg⟩
    refine ⟨(g : Γ)⁻¹, Λ.inv_mem g.2, fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val hg) i
    change ((g : Γ) • orderedSimplexEquiv L n b : orderedSet L n).1 i = a.1 i at h
    rw [hact] at h
    change (g : Γ)⁻¹ • a.1 i = b.1 i
    rw [← h]
    exact inv_smul_smul _ _

def quotientSimplexEquiv [∀ n, MulAction Γ (orderedSet L n)]
    (hact : ∀ n (g : Γ) (f : orderedSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (Λ : Subgroup Γ) (n : ℕ) :
    QuotientSimplex L Λ n ≃ MulAction.orbitRel.Quotient Λ (orderedSet L n) :=
  Quotient.congr (orderedSimplexEquiv L n) (orbitSetoid_iff hact Λ n)

omit [DecidableEq V] in
theorem quotientBetti_eq_betti (k : Type) [Field k] (Λ : Subgroup Γ) (n : ℕ) :
    quotientBetti k L Λ n = betti (C := fun n => QuotientSimplex L Λ n →₀ k)
      (quotientBoundary k L Λ) n := by
  cases n <;> rfl

omit [DecidableEq V] in
theorem quotientBetti_eq_betti_ordered (k : Type) [Field k] [∀ n, MulAction Γ (orderedSet L n)]
    (hact : ∀ n (g : Γ) (f : orderedSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (Λ : Subgroup Γ) (n : ℕ) :
    quotientBetti k L Λ n =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ (orderedSet L n) →₀ k)
        (fun n => descend Λ (orderedBoundary (k := k) (isFaceClosed_orderedSet L) n)) n := by
  rw [quotientBetti_eq_betti]
  refine betti_eq_of_linearEquiv
    (fun n => Finsupp.domLCongr (R := k) (quotientSimplexEquiv hact Λ n)) (fun m x => ?_) n
  have hequiv : ∀ m, IsEquivariant (H := Γ) (orderedBoundary (k := k)
      (isFaceClosed_orderedSet L) m) := fun m =>
    isEquivariant_orderedBoundary _ hact m
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single σ c =>
    induction σ using Quotient.inductionOn with
    | h a =>
    have e1 : (Finsupp.domLCongr (R := k) (quotientSimplexEquiv hact Λ (m + 1)))
        (single (Quotient.mk _ a) c) =
          orbitProjection Λ (single (orderedSimplexEquiv L (m + 1) a) c) := by
      rw [Finsupp.domLCongr_single, orbitProjection_single]
      rfl
    rw [e1, descend_orbitProjection Λ (hequiv m), quotientBoundary, linearCombination_single,
      orderedBoundary_single, map_smul, map_smul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, Finsupp.domLCongr_single, orbitProjection_single]
    rfl

theorem quotientBetti_eq_betti_chain [IsMulTorsionFree Γ] (k : Type) [Field k]
    [∀ n, MulAction Γ (orderedSet L n)] [∀ n, MulAction Γ (chainSet L n)] [MulAction Γ L.faces]
    (hord : ∀ n (g : Γ) (f : orderedSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (hch : ∀ n (g : Γ) (f : chainSet L n) (i : Fin (n + 1)), (g • f).1 i = g • f.1 i)
    (hface : ∀ (g : Γ) (s : L.faces), (g • s).1 = g • s.1)
    (hfree : ∀ (g : Γ) (v : V), g • v = v → g = 1) (Λ : Subgroup Γ) (n : ℕ) :
    quotientBetti k L Λ n =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ (chainSet L n) →₀ k)
        (fun n => descend Λ (orderedBoundary (k := k) (isFaceClosed_chainSet L) n)) n := by
  rw [quotientBetti_eq_betti_ordered k hord]
  exact betti_descend_eq_of_carriers Λ
    (fun g {p q} hpq => by
      change (g • p).1 ⊆ (g • q).1
      rw [hface, hface]
      exact Finset.smul_finset_subset_smul_finset hpq)
    (fun n g f h => ordered_free hord hfree n g f h)
    (fun n g f h => chain_free hch hface hfree n g f h)
    (isEquivariant_orderedBoundary _ hord) (isEquivariant_orderedBoundary _ hch)
    (isComplex_orderedBoundary _) (isComplex_orderedBoundary _)
    (augmentation_orderedBoundary_zero _) (augmentation_orderedBoundary_zero _)
    (isAcyclicCarrier_ordered hord hface k) (isAcyclicCarrier_chain hch k) n

end

end B0096
