module

public import B0143.Statements.Main
public import B0073.BravermanHe.Girth

@[expose] public section

namespace B0143.BravermanHe

open B0073 B0073.BravermanHe

open Finset

def certificateArc : certificateNetwork.E ⊕ certificateNetwork.S → Fin 910
  | .inl e => e.val
  | .inr s => s.val

def arcOf (q : Fin 910) : certificateNetwork.E ⊕ certificateNetwork.S :=
  if h : q.val ∈ sessionIncidences then .inr ⟨q, h⟩ else .inl ⟨q, h⟩

theorem certificateArc_arcOf (q : Fin 910) : certificateArc (arcOf q) = q := by
  unfold arcOf
  split_ifs <;> rfl

theorem arcOf_certificateArc (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    arcOf (certificateArc a) = a := by
  rcases a with e | s
  · have h : (certificateArc (.inl e)).val ∉ sessionIncidences := e.2
    simp only [arcOf]
    rw [dite_eq_right h]
    rfl
  · have h : (certificateArc (.inr s)).val ∈ sessionIncidences := s.2
    simp only [arcOf]
    rw [dite_eq_left h]
    rfl

theorem certificateArc_injective : Function.Injective certificateArc := by
  intro a a' h
  rw [← arcOf_certificateArc a, ← arcOf_certificateArc a', h]

theorem augmentedEnds_certificate (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    certificateNetwork.augmentedEnds a = certificateEnds (certificateArc a).val := by
  cases a <;> rfl

def certificateIncidence (a : certificateNetwork.E ⊕ certificateNetwork.S) : ℕ × ℕ :=
  incidences.getD (certificateArc a).val (0, 0)

theorem getD_incidences_mem (q : ℕ) (hq : q < 910) : incidences.getD q (0, 0) ∈ incidences := by
  have h : q < incidences.length := by
    rw [length_incidences]
    exact hq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem certificateIncidence_mem (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    certificateIncidence a ∈ incidences :=
  getD_incidences_mem _ (certificateArc a).isLt

theorem certificateIncidence_injective : Function.Injective certificateIncidence := by
  intro a a' h
  have h1 : (certificateArc a).val < incidences.length := by
    rw [length_incidences]
    exact (certificateArc a).isLt
  have h2 : (certificateArc a').val < incidences.length := by
    rw [length_incidences]
    exact (certificateArc a').isLt
  rw [certificateIncidence, certificateIncidence, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, Option.getD_some, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]
    at h
  exact certificateArc_injective (Fin.ext ((List.Nodup.getElem_inj_iff nodup_incidences).1 h))

theorem certificateEnds_val (q : ℕ) (hq : q < 910) :
    (certificateEnds q).1.val = (incidences.getD q (0, 0)).1 ∧
      (certificateEnds q).2.val = (incidences.getD q (0, 0)).2 := by
  have hm := mem_incidences.1 (getD_incidences_mem q hq)
  exact ⟨vertex_val (by omega), vertex_val hm.2.2.1⟩

theorem augmentedEnds_certificate_val (a : certificateNetwork.E ⊕ certificateNetwork.S) :
    (certificateNetwork.augmentedEnds a).1.val = (certificateIncidence a).1 ∧
      (certificateNetwork.augmentedEnds a).2.val = (certificateIncidence a).2 := by
  rw [augmentedEnds_certificate]
  exact certificateEnds_val _ (certificateArc a).isLt

theorem joins_certificateIncidence {a : certificateNetwork.E ⊕ certificateNetwork.S} {x y : Fin 182}
    (h : Joins certificateNetwork.augmentedEnds a x y) :
    (x.val, y.val) = certificateIncidence a ∨ (y.val, x.val) = certificateIncidence a := by
  obtain ⟨h1, h2⟩ := augmentedEnds_certificate_val a
  rcases h with h | h <;> rw [h] at h1 h2
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)

theorem certificateIncidence_eq_of_joins {a : certificateNetwork.E ⊕ certificateNetwork.S}
    {x y : Fin 182}
    (h : Joins certificateNetwork.augmentedEnds a x y) :
    certificateIncidence a = if x.val < 91 then (x.val, y.val) else (y.val, x.val) := by
  have hm := mem_incidences.1 (certificateIncidence_mem a)
  rcases joins_certificateIncidence h with h1 | h1 <;> rw [← h1] at hm ⊢ <;> split_ifs <;>
    simp_all
  omega

theorem adjacent_of_joins_certificate {a : certificateNetwork.E ⊕ certificateNetwork.S}
    {x y : Fin 182}
    (h : Joins certificateNetwork.augmentedEnds a x y) :
    (x.val < 91 ∧ (x.val, y.val) ∈ incidences ∧ 91 ≤ y.val) ∨
      (91 ≤ x.val ∧ (y.val, x.val) ∈ incidences ∧ y.val < 91) := by
  have hmem := certificateIncidence_mem a
  have hb := mem_incidences.1 hmem
  rcases joins_certificateIncidence h with h1 | h1
  · rw [← h1] at hb hmem
    exact Or.inl ⟨hb.1, hmem, hb.2.1⟩
  · rw [← h1] at hb hmem
    exact Or.inr ⟨hb.2.1, hmem, hb.1⟩

theorem certificate_cycle_length_ge_six :
    ∀ (n : ℕ) (c : Fin (n + 1) → certificateNetwork.E ⊕ certificateNetwork.S)
      (v : Fin (n + 1) → certificateNetwork.V),
      IsCycle certificateNetwork.augmentedEnds c v → 6 ≤ n + 1 := by
  intro n c v ⟨hc, hv, hj⟩
  have hside : ∀ i, decide ((v (i + 1)).val < 91) ≠ decide ((v i).val < 91) := by
    intro i
    rcases adjacent_of_joins_certificate (hj i) with h | h <;>
      simp only [ne_eq, decide_eq_decide] <;> omega
  have hodd := even_of_alternating (fun i => decide ((v i).val < 91)) hside
  by_contra hlt
  have hn : n = 1 ∨ n = 3 := by omega
  rcases hn with rfl | rfl
  · have e1 : (0 : Fin 2) + 1 = 1 := rfl
    have e2 : (1 : Fin 2) + 1 = 0 := rfl
    have j0 := hj 0
    have j1 := hj 1
    rw [e1] at j0
    rw [e2] at j1
    have h0 := certificateIncidence_eq_of_joins j0
    have h1 := certificateIncidence_eq_of_joins j1
    have hs := hside 0
    rw [e1] at hs
    have : certificateIncidence (c 0) = certificateIncidence (c 1) := by
      rw [h0, h1]
      by_cases hx : (v 0).val < 91 <;> by_cases hy : (v 1).val < 91 <;> simp_all
    exact absurd (hc (certificateIncidence_injective this)) (by decide)
  · have e0 : (0 : Fin 4) + 1 = 1 := rfl
    have e1 : (1 : Fin 4) + 1 = 2 := rfl
    have e2 : (2 : Fin 4) + 1 = 3 := rfl
    have e3 : (3 : Fin 4) + 1 = 0 := rfl
    have j0 := adjacent_of_joins_certificate (hj 0)
    have j1 := adjacent_of_joins_certificate (hj 1)
    have j2 := adjacent_of_joins_certificate (hj 2)
    have j3 := adjacent_of_joins_certificate (hj 3)
    rw [e0] at j0
    rw [e1] at j1
    rw [e2] at j2
    rw [e3] at j3
    have h02 : (v 0).val ≠ (v 2).val := fun h => absurd (hv (Fin.ext h)) (by decide)
    have h13 : (v 1).val ≠ (v 3).val := fun h => absurd (hv (Fin.ext h)) (by decide)
    rcases j0 with ⟨p0, a01, l1⟩ | ⟨l0, a10, p1⟩
    · rcases j1 with ⟨p1, -, -⟩ | ⟨-, a21, p2⟩
      · omega
      rcases j2 with ⟨-, a23, l3⟩ | ⟨l2, -, -⟩
      · rcases j3 with ⟨p3, -, -⟩ | ⟨-, a03, -⟩
        · omega
        have n01 := mem_neighbors a01
        have n21 := mem_neighbors a21
        have n23 := mem_neighbors a23
        have n03 := mem_neighbors a03
        exact no_four_cycle _ n01.1 _ n21.1 h02 _ n01.2.2.2 _ n03.2.2.2 (by omega)
          n21.2.2.2 n23.2.2.2
      · omega
    · rcases j1 with ⟨-, a12, l2⟩ | ⟨l1, -, -⟩
      · rcases j2 with ⟨p2, -, -⟩ | ⟨-, a32, p3⟩
        · omega
        rcases j3 with ⟨-, a30, -⟩ | ⟨l3, -, -⟩
        · have n10 := mem_neighbors a10
          have n12 := mem_neighbors a12
          have n32 := mem_neighbors a32
          have n30 := mem_neighbors a30
          exact no_four_cycle _ n10.1 _ n30.1 h13 _ n10.2.2.2 _ n12.2.2.2 (by omega)
            n30.2.2.2 n32.2.2.2
        · omega
      · omega

end B0143.BravermanHe
