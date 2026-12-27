module

public import B0151.Membership.FreeReduction
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

namespace B0151

open FreeGroup

def relatorFactor (R : List (List (ℕ × Bool))) (t : List (ℕ × Bool) × ℕ × Bool) :
    List (ℕ × Bool) :=
  t.1 ++ (bif t.2.2 then R.getD t.2.1 [] else invRev (R.getD t.2.1 [])) ++ invRev t.1

def certificateWord (R : List (List (ℕ × Bool))) (C : List (List (ℕ × Bool) × ℕ × Bool)) :
    List (ℕ × Bool) :=
  C.flatMap (relatorFactor R)

theorem mk_relatorFactor (R : List (List (ℕ × Bool))) (v : List (ℕ × Bool)) (i : ℕ) (e : Bool) :
    mk (relatorFactor R (v, i, e)) =
      mk v * (bif e then mk (R.getD i []) else (mk (R.getD i []))⁻¹) * (mk v)⁻¹ := by
  cases e
  · show mk (v ++ invRev (R.getD i []) ++ invRev v) = mk v * (mk (R.getD i []))⁻¹ * (mk v)⁻¹
    rw [← mul_mk, ← mul_mk, ← inv_mk, ← inv_mk]
  · show mk (v ++ R.getD i [] ++ invRev v) = mk v * mk (R.getD i []) * (mk v)⁻¹
    rw [← mul_mk, ← mul_mk, ← inv_mk]

theorem mk_relatorFactor_not (R : List (List (ℕ × Bool))) (v : List (ℕ × Bool)) (i : ℕ)
    (e : Bool) : mk (relatorFactor R (v, i, !e)) = (mk (relatorFactor R (v, i, e)))⁻¹ := by
  rw [mk_relatorFactor, mk_relatorFactor]
  cases e <;> simp

theorem mk_certificateWord (R : List (List (ℕ × Bool)))
    (C : List (List (ℕ × Bool) × ℕ × Bool)) :
    mk (certificateWord R C) = (C.map fun t => mk (relatorFactor R t)).prod := by
  induction C with
  | nil => simp [certificateWord, ← one_eq_mk]
  | cons t C ih =>
    simp only [certificateWord] at ih ⊢
    rw [List.flatMap_cons, ← mul_mk, List.map_cons, List.prod_cons, ih]

theorem exists_certificate_of_mem (R : List (List (ℕ × Bool))) {g : FreeGroup ℕ}
    (hg : g ∈ Subgroup.normalClosure {r | r ∈ R.map mk}) :
    ∃ C, mk (certificateWord R C) = g := by
  have hg' : g ∈ Subgroup.closure (Group.conjugatesOfSet {r | r ∈ R.map mk}) := hg
  refine Subgroup.closure_induction (p := fun g _ => ∃ C, mk (certificateWord R C) = g)
    (fun x hx => ?_) ⟨[], by simp [mk_certificateWord]⟩ (fun x y _ _ hx hy => ?_)
    (fun x _ hx => ?_) hg'
  · obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hax
    have ha' : a ∈ R.map mk := ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨[(toWord c, i, true)], ?_⟩
    simp [mk_certificateWord, mk_relatorFactor, mk_toWord, List.getD_eq_getElem?_getD, hi]
  · obtain ⟨C, rfl⟩ := hx
    obtain ⟨D, rfl⟩ := hy
    refine ⟨C ++ D, ?_⟩
    rw [mk_certificateWord, List.map_append, List.prod_append, ← mk_certificateWord,
      ← mk_certificateWord]
  · obtain ⟨C, rfl⟩ := hx
    refine ⟨(C.map fun t => (t.1, t.2.1, !t.2.2)).reverse, ?_⟩
    rw [mk_certificateWord, mk_certificateWord, List.prod_inv_reverse]
    simp only [List.map_reverse, List.map_map]
    congr 3
    funext t
    obtain ⟨v, i, e⟩ := t
    exact mk_relatorFactor_not R v i e

theorem mem_of_certificate (R : List (List (ℕ × Bool))) (C : List (List (ℕ × Bool) × ℕ × Bool)) :
    mk (certificateWord R C) ∈ Subgroup.normalClosure {r | r ∈ R.map mk} := by
  rw [mk_certificateWord]
  refine list_prod_mem fun g hg => ?_
  obtain ⟨⟨v, i, e⟩, -, rfl⟩ := List.mem_map.mp hg
  have hr : mk (R.getD i []) ∈ Subgroup.normalClosure {r | r ∈ R.map mk} := by
    by_cases hi : i < R.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact Subgroup.subset_normalClosure (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        ← one_eq_mk]
      exact one_mem _
  rw [mk_relatorFactor]
  cases e
  · exact Subgroup.normalClosure_normal.conj_mem _ (inv_mem hr) _
  · exact Subgroup.normalClosure_normal.conj_mem _ hr _

theorem mem_normalClosure_iff (R : List (List (ℕ × Bool))) (u : List (ℕ × Bool)) :
    mk u ∈ Subgroup.normalClosure {r | r ∈ R.map mk} ↔
      ∃ C, reduce (invRev u ++ certificateWord R C) = [] := by
  have key : ∀ C, reduce (invRev u ++ certificateWord R C) = [] ↔
      mk (certificateWord R C) = mk u := fun C => by
    rw [← toWord_mk, toWord_eq_nil_iff, ← mul_mk, ← inv_mk, inv_mul_eq_one, eq_comm]
  constructor
  · intro h
    obtain ⟨C, hC⟩ := exists_certificate_of_mem R h
    exact ⟨C, (key C).mpr hC⟩
  · rintro ⟨C, hC⟩
    rw [← (key C).mp hC]
    exact mem_of_certificate R C

theorem primrec_relatorFactor : Primrec₂ relatorFactor := by
  have hr : Primrec fun p : List (List (ℕ × Bool)) × (List (ℕ × Bool) × ℕ × Bool) =>
      p.1.getD p.2.2.1 [] :=
    (Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hr (primrec_invRev.comp hr)))
    (primrec_invRev.comp (Primrec.fst.comp Primrec.snd))

theorem primrec_certificateWord : Primrec₂ certificateWord :=
  Primrec.list_flatMap (f := fun p : List (List (ℕ × Bool)) × List (List (ℕ × Bool) × ℕ × Bool) =>
    p.2) (g := fun p t => relatorFactor p.1 t) Primrec.snd
    (primrec_relatorFactor.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

end B0151
