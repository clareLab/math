module

public import B0198.RamifiedCharacters.Algebra.ProcyclicLifting
import Mathlib.Topology.Homeomorph.Lemmas

public section

namespace B0198.RamifiedCharacters

variable {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private theorem cyclic_closed (x : E) : IsClosed (procyclicSubgroup x : Set E) := by
  rw [procyclic_closure]
  exact isClosed_closure

private theorem cyclic_self (x : E) : x ∈ procyclicSubgroup x := by
  change x ∈ (procyclicSubgroup x : Set E)
  rw [procyclic_closure]
  exact subset_closure ⟨1, pow_one x⟩

private theorem cyclic_image [CompactSpace G] (π : E →* G) (hp : Continuous π) (x : E) :
    π '' (procyclicSubgroup x : Set E) = (procyclicSubgroup (π x) : Set G) := by
  rw [procyclic_closure, procyclic_closure,
    (hp.isClosedMap.closure_image_eq_of_continuous hp _).symm, ← Set.range_comp]
  simp only [Function.comp_def, map_pow]

private theorem cyclic_conjugate [T2Space E] (x y : E) (q : ℕ) (rel : y * x = x ^ q * y)
    (b a : E) (hb : b ∈ procyclicSubgroup y) (ha : a ∈ procyclicSubgroup x) :
    b * a * b⁻¹ ∈ procyclicSubgroup x := by
  have step (z : E) (hz : z ∈ procyclicSubgroup x) : y * z * y⁻¹ ∈ procyclicSubgroup x := by
    change z ∈ (procyclicSubgroup x : Set E) at hz
    rw [procyclic_closure] at hz
    refine closure_minimal (t := (fun u => y * u * y⁻¹) ⁻¹' (procyclicSubgroup x : Set E))
      ?_ ((cyclic_closed x).preimage (by fun_prop)) hz
    rintro _ ⟨n, rfl⟩
    change y * x ^ n * y⁻¹ ∈ procyclicSubgroup x
    rw [← conj_pow, rel, mul_inv_cancel_right]
    exact (procyclicSubgroup x).pow_mem ((procyclicSubgroup x).pow_mem (cyclic_self x) q) n
  change b ∈ (procyclicSubgroup y : Set E) at hb
  rw [procyclic_closure] at hb
  refine closure_minimal (t := (fun u => u * a * u⁻¹) ⁻¹' (procyclicSubgroup x : Set E))
    ?_ ((cyclic_closed x).preimage (by fun_prop)) hb
  rintro _ ⟨n, rfl⟩
  change y ^ n * a * (y ^ n)⁻¹ ∈ procyclicSubgroup x
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', mul_inv_rev, mul_assoc y (y ^ n), ← mul_assoc _ _ y⁻¹,
      mul_assoc y]
    exact step _ ih

omit [IsTopologicalGroup E] [CompactSpace E] [IsTopologicalGroup G] in
private theorem compact_section (π : E →* G) (hp : Continuous π)
    (S : Set E) (hs : IsCompact S) (one : (1 : E) ∈ S)
    (mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (bij : Set.BijOn π S Set.univ) :
    ∃ s : G →* E, Continuous s ∧ (∀ g, π (s g) = g) ∧ ∀ a ∈ S, s (π a) = a := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let f : S → G := fun a => π a
  have hb : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (bij.injOn a.prop b.prop h), fun g => ?_⟩
    obtain ⟨a, ha, e⟩ := bij.surjOn (Set.mem_univ g)
    exact ⟨⟨a, ha⟩, e⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
    (hp.comp continuous_subtype_val)
  let t (g : G) : E := e.symm g
  have sec (g : G) : π (t g) = g := e.apply_symm_apply g
  have ht (g : G) : t g ∈ S := (e.symm g).prop
  let s : G →* E :=
    { toFun := t
      map_one' := bij.injOn (ht 1) one (by rw [sec, map_one])
      map_mul' := fun g h => bij.injOn (ht _) (mul _ (ht g) _ (ht h))
        (by rw [sec, map_mul, sec, sec]) }
  exact ⟨s, continuous_subtype_val.comp e.symm.continuous, sec,
    fun a ha => bij.injOn (ht _) ha (sec _)⟩

theorem tame_section : Statements.TameSection := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ π hp _ ker τ φ q it ip fac rel x y hx hy
  constructor
  · rintro ⟨s, _, _, rfl, rfl⟩
    rw [← map_mul, rel, map_mul, map_pow]
  intro eq
  let X := procyclicSubgroup x
  let Y := procyclicSubgroup y
  let S : Set E := (fun p : E × E => p.1 * p.2) '' ((X : Set E) ×ˢ (Y : Set E))
  have mem (a b : E) (ha : a ∈ X) (hb : b ∈ Y) : a * b ∈ S := ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  have hs : IsCompact S :=
    ((cyclic_closed x).isCompact.prod (cyclic_closed y).isCompact).image
      (continuous_fst.mul continuous_snd)
  have one : (1 : E) ∈ S := by simpa using mem _ _ X.one_mem Y.one_mem
  have mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ _ ⟨⟨c, d⟩, ⟨hc, hd⟩, rfl⟩
    have h := mem _ _ (X.mul_mem ha (cyclic_conjugate x y q eq b c hb hc)) (Y.mul_mem hb hd)
    simpa only [mul_assoc, inv_mul_cancel_left] using h
  have ix := cyclic_image π hp x
  have iy := cyclic_image π hp y
  rw [hx] at ix
  rw [hy] at iy
  have mx {a : E} (h : a ∈ X) : π a ∈ procyclicSubgroup τ :=
    (show π a ∈ (procyclicSubgroup τ : Set G) from ix ▸ Set.mem_image_of_mem π h)
  have my {a : E} (h : a ∈ Y) : π a ∈ procyclicSubgroup φ :=
    (show π a ∈ (procyclicSubgroup φ : Set G) from iy ▸ Set.mem_image_of_mem π h)
  have bij : Set.BijOn π S Set.univ := by
    refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
    · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ _ ⟨⟨c, d⟩, ⟨hc, hd⟩, rfl⟩ e
      have h := @fac.1
        (⟨π a, mx ha⟩, ⟨π b, my hb⟩)
        (⟨π c, mx hc⟩, ⟨π d, my hd⟩)
        (by simpa only [map_mul] using e)
      have ac := procyclic_lifting π hp ker x (hx.symm ▸ it) ha hc
        (congrArg (fun p => (p.1 : G)) h)
      have bd := procyclic_lifting π hp ker y (hy.symm ▸ ip) hb hd
        (congrArg (fun p => (p.2 : G)) h)
      exact congrArg₂ (· * ·) ac bd
    · intro g _
      obtain ⟨⟨a, b⟩, e⟩ := fac.2 g
      obtain ⟨c, hc, ec⟩ := show (a : G) ∈ π '' (X : Set E) from ix.symm ▸ a.prop
      obtain ⟨d, hd, ed⟩ := show (b : G) ∈ π '' (Y : Set E) from iy.symm ▸ b.prop
      exact ⟨_, mem c d hc hd, by rw [map_mul, ec, ed]; exact e⟩
  obtain ⟨s, cs, sec, inv⟩ := compact_section π hp S hs one mul bij
  refine ⟨s, cs, sec, hx ▸ inv x ?_, hy ▸ inv y ?_⟩
  · simpa using mem _ _ (cyclic_self x) Y.one_mem
  · simpa using mem _ _ X.one_mem (cyclic_self y)

end B0198.RamifiedCharacters
