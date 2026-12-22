module

public import B0012.Core
public import B0012.Pack
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0012.Kernel
open Statements Finset

variable {d n k h : ℕ} {f : CNF} {c e : Clause} {K L : ClauseSet}
  {ps : List Block} {a b : Assignment}

def forbidden (ps : List Block) (K : ClauseSet) (c : Clause) :=
  ((exist ps ∪ vars K) ×ˢ (univ : Finset Bool)) \ c.toFinset

theorem swap (loss : Lose K ps a) (inside : ∀ l ∈ e, l.1 ∈ scope ps)
    (falsifiable : ∃ z, ¬ Holds e z) (free : Disjoint e.toFinset (forbidden ps K c)) :
    Lose (insert e (K.erase c)) ps a := by
  obtain ⟨z, dead⟩ := falsifiable
  let D := scope ps \ (exist ps ∪ vars K)
  have no : Disjoint D (exist ps) :=
    disjoint_left.mpr fun _ m v => (mem_sdiff.mp m).2 (mem_union_left _ v)
  apply lose_transfer ps D z no (fun _ _ => rfl) (fun _ hit out =>
    (out (mem_sdiff.mp hit).1).elim) _ loss
  rintro g _ ⟨q, hq, miss⟩
  by_cases eq : q = c
  · subst q
    refine ⟨e, mem_insert_self .., fun yes => ?_⟩
    obtain ⟨l, hl, trueAt⟩ := List.any_eq_true.mp yes
    by_cases inD : l.1 ∈ D
    · exact dead (List.any_eq_true.mpr ⟨l, hl, by simpa [put, inD] using trueAt⟩)
    have old : l.1 ∈ exist ps ∪ vars K :=
      by_contra fun out => inD (mem_sdiff.mpr ⟨inside _ hl, out⟩)
    have keep : l ∈ c.toFinset := by
      by_contra absent
      exact disjoint_left.mp free (List.mem_toFinset.mpr hl)
        (mem_sdiff.mpr ⟨mem_product.mpr ⟨old, mem_univ _⟩, absent⟩)
    exact miss (List.any_eq_true.mpr
      ⟨l, List.mem_toFinset.mp keep, by simpa [put, inD] using trueAt⟩)
  refine ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨eq, hq⟩), fun yes => ?_⟩
  obtain ⟨l, hl, trueAt⟩ := List.any_eq_true.mp yes
  have off : l.1 ∉ D := fun v => (mem_sdiff.mp v).2 (mem_union_right _ (mem_vars hq hl))
  exact miss (List.any_eq_true.mpr ⟨l, hl, by simpa [put, off] using trueAt⟩)

theorem shrink {K : ClauseSet} (rep : Represents d h f L) (closed : vars f.toFinset ⊆ scope ps)
    (width : Width f d) (hcard : 2 * ((exist ps).card + d * n) ≤ h)
    (loss : Lose K ps a) (sub : K ⊆ f.toFinset) (small : K.card ≤ n) :
    Lose L ps a := by
  classical
  by_cases done : K ⊆ L
  · exact monotone done loss
  obtain ⟨c, hc, must⟩ := Finset.not_subset.mp done
  have drop : (K.erase c \ L) ⊂ (K \ L) := by
    refine ⟨fun i hi => ?_, fun back => ?_⟩
    · obtain ⟨erase, out⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_erase.mp erase).2, out⟩
    · exact (mem_erase.mp (mem_sdiff.mp (back (mem_sdiff.mpr ⟨hc, must⟩))).1).1 rfl
  by_cases red : Lose (K.erase c) ps a
  · exact shrink rep closed width hcard red ((erase_subset ..).trans sub)
      ((card_le_card (erase_subset ..)).trans small)
  obtain ⟨z, _, dead⟩ := witness loss red
  have safe : (forbidden ps K c).card ≤ h := by
    apply (card_le_card sdiff_subset).trans
    rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm]
    have w : ∀ q ∈ K, q.length ≤ d := fun q hq => width q (List.mem_toFinset.mp (sub hq))
    have cap := (vars_bound w).trans (Nat.mul_le_mul_left d small)
    exact (Nat.mul_le_mul_left 2 ((card_union_le ..).trans
      (Nat.add_le_add_left cap _))).trans hcard
  have own : Disjoint c.toFinset (forbidden ps K c) :=
    disjoint_left.mpr fun _ m hit => (mem_sdiff.mp hit).2 m
  obtain ⟨e, he, free⟩ := rep.replace c (List.mem_toFinset.mp (sub hc))
    (nonTautological_iff.mpr ⟨z, dead⟩) _ safe own
  have changed :=
    swap loss (fun _ hl => closed (mem_vars (rep.sub he) hl)) (rep.falsifiable _ he) free
  have keep : insert e (K.erase c) ⊆ f.toFinset :=
    insert_subset_iff.mpr ⟨rep.sub he, (erase_subset ..).trans sub⟩
  have size := (card_insert_le e (K.erase c)).trans ((card_erase_add_one hc).trans_le small)
  exact shrink rep closed width hcard changed keep size
termination_by (K \ L).card
decreasing_by
  · exact card_lt_card drop
  · apply card_lt_card
    refine Finset.ssubset_of_subset_of_ssubset ?_ drop
    intro i hi
    obtain ⟨mem, out⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_insert.mp mem).resolve_left (by rintro rfl;exact out he), out⟩

theorem trim_iff (ps : List Block) (matchOld : ∀ i ∈ vars K, a i = b i) :
    Lose K ps a ↔ Lose K (trim (vars K) ps) b := by
  induction ps generalizing a b with
  | nil =>
    have same (x y : Assignment) (eq : ∀ i ∈ vars K, x i = y i) :
        Falsified K x → Falsified K y := by
      rintro ⟨c, hc, no⟩
      refine ⟨c, hc, fun h => no ?_⟩
      obtain ⟨l, hl, e⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨l, hl, by rw [eq l.1 (mem_vars hc hl)];exact e⟩
    exact ⟨same a b matchOld, same b a (fun i hi => (matchOld i hi).symm)⟩
  | cons p ps ih =>
    have next (y x : Assignment) : Lose K ps (step a p y x) ↔
        Lose K (trim (vars K) ps) (step b (p.1 ∩ vars K, p.2 ∩ vars K) y x) := by
      apply ih
      intro i hi
      simp [step, put, hi, matchOld i hi]
    constructor
    · rintro ⟨y, bad⟩
      exact ⟨y, fun x => (next y x).mp (bad x)⟩
    rintro ⟨y, bad⟩
    exact ⟨y, fun x => (next y x).mpr (bad x)⟩

theorem size (width : Width f d) (k t : ℕ) :
    (reduce f k d t).card ≤ bound k d (t+1) :=
  (represents _ width).count.size

theorem active (width : Width f d) (k t : ℕ) :
    (vars (reduce f k d t)).card ≤ d * bound k d (t+1) := by
  have rep := represents (2 * (k + d * bound k d t)) width
  have n : narrow (reduce f k d t) d := fun c h =>
    width c (List.mem_toFinset.mp (rep.sub h))
  exact (vars_bound n).trans (Nat.mul_le_mul_left _ (size width k t))

theorem equivalent (closed : vars f.toFinset ⊆ scope ps)
    (width : Width f d) (cap : (exist ps).card ≤ k) :
    Lose f.toFinset ps a ↔ Lose (reduce f k d ps.length) ps a := by
  have rep := represents (2 * (k + d * bound k d ps.length)) width
  refine ⟨fun loss => ?_, monotone rep.sub⟩
  have h : ∀ c ∈ f.toFinset, c.length ≤ d := fun c hc => width c (List.mem_toFinset.mp hc)
  obtain ⟨R, sub, tiny, bad⟩ := small_core ps d k cap _ _ h loss
  exact shrink rep closed width (n := bound k d ps.length) (by omega) bad sub tiny

theorem kernel (closed : vars f.toFinset ⊆ scope ps)
    (width : Width f d) (cap : (exist ps).card ≤ k) :
    let L := reduce f k d ps.length
    L.card ≤ bound k d (ps.length+1) ∧ (vars L).card ≤ d * bound k d (ps.length+1) ∧
      (Lose f.toFinset ps a ↔ Lose L (trim (vars L) ps) a) :=
  ⟨size width k _, active width k _, (equivalent closed width cap).trans
    (trim_iff _ (fun _ _ => rfl))⟩

theorem trim_plays (V : Finset ℕ) (ps : List Block) :
    plays (trim V ps) ≤ 2 ^ (ps.length * (2 * V.card)) := by
  induction ps with
  | nil => simp [plays, trim]
  | cons p ps ih =>
    rw [show trim V (p :: ps) = (p.1 ∩ V, p.2 ∩ V) :: trim V ps from rfl, plays,
      List.length_cons, Nat.succ_mul, Nat.add_comm, pow_add]
    apply Nat.mul_le_mul _ ih
    rw [← pow_add, two_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right))

theorem poly_kernel : PolyKernel := by
  intro f ps d k a width
  have few := active width k ps.length
  refine ⟨size width k _, few, fun closed cap => (kernel (a := a) closed width cap).2.2, ?_⟩
  exact (trim_plays _ _).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 few)).trans_eq (by ring)))

end B0012.Kernel
