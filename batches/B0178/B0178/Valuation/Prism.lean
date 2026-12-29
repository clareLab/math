module

public import B0178.Configuration.Prism
public import B0178.Valuation.Rank3

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ}

theorem prismMatroid_isBase_of_mem {a b c : PrismPoint N l} (L : PrismLine N l)
    (ha : L.Mem a) (hb : L.Mem b) (hab : a ≠ b) (hc : ¬ L.Mem c) :
    (prismMatroid N l).IsBase ↑({c, a, b} : Finset (PrismPoint N l)) := by
  have hca : c ≠ a := fun h => hc (h.symm ▸ ha)
  have hcb : c ≠ b := fun h => hc (h.symm ▸ hb)
  rw [prismMatroid_isBase_iff hca hcb hab]
  rintro J ⟨hj, ha', hb'⟩
  have hjl : J = L := Option.some.inj
    ((lineThrough_eq_some hab ha' hb').symm.trans (lineThrough_eq_some hab ha hb))
  exact hc (hjl ▸ hj)

theorem PrismPoint.IsLinePoint.mem_X {x : PrismPoint N l} (hx : IsLinePoint x) :
    (PrismLine.X : PrismLine N l).Mem x := by
  rcases hx with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial

variable {R : Type} [AddCommGroup R] [LinearOrder R]
  {ν : Finset (PrismPoint N l) → R}

def prismDifference (ν : Finset (PrismPoint N l) → R) (x : PrismPoint N l) : R :=
  ν {B, A, x} - ν {B, P, x}

def prismWeight (ν : Finset (PrismPoint N l) → R) (x : PrismPoint N l) : R :=
  prismDifference ν x - prismDifference ν X1

theorem prism_exterior_exchange (hν : IsMatroidValuation (prismMatroid N l) ν)
    {x o : PrismPoint N l} (hx : IsLinePoint x) (hA : x ≠ A) (hP : x ≠ P)
    (ho : ¬ (PrismLine.X : PrismLine N l).Mem o) :
    ν {x, o, A} - ν {x, o, P} = prismDifference ν x := by
  have hm := hx.mem_X
  have hb : ¬ (PrismLine.X : PrismLine N l).Mem B := by simp [PrismLine.Mem]
  have hoA : o ≠ A := fun h => ho (h.symm ▸ (show PrismLine.Mem .X A from trivial))
  have hoP : o ≠ P := fun h => ho (h.symm ▸ (show PrismLine.Mem .X P from trivial))
  have hox : o ≠ x := fun h => ho (h.symm ▸ hm)
  have hbx : B ≠ x := fun h => hb (h.symm ▸ hm)
  rw [triple_swap₁₂ x o A, triple_swap₂₃ o x A, triple_swap₁₂ x o P, triple_swap₂₃ o x P]
  exact exterior_exchange_eq hν hoA hoP hox (by simp) (by simp) hbx hA.symm hP.symm
    (by simp) (prismMatroid_isBase_of_mem .X trivial hm hA.symm ho)
    (prismMatroid_isBase_of_mem .X trivial hm hP.symm ho)
    (prismMatroid_isBase_of_mem .X trivial hm hA.symm hb)
    (prismMatroid_isBase_of_mem .X trivial hm hP.symm hb)
    (prismMatroid_not_isBase .X trivial trivial hm)

theorem prismDifference_eq (hν : IsMatroidValuation (prismMatroid N l) ν)
    {x o a b : PrismPoint N l} (hx : IsLinePoint x) (hA : x ≠ A) (hP : x ≠ P)
    (ho : ¬ PrismLine.Mem .X o) (ha : ¬ PrismLine.Mem .X a) (hb : ¬ PrismLine.Mem .X b)
    (hao : a ≠ o) (hbo : b ≠ o) (hab : a ≠ b)
    (U V D : PrismLine N l)
    (huo : U.Mem o) (hua : U.Mem a) (huA : U.Mem A) (huP : ¬ U.Mem P)
    (hvo : V.Mem o) (hvb : V.Mem b) (hvP : V.Mem P) (hvA : ¬ V.Mem A)
    (hda : D.Mem a) (hdb : D.Mem b) (hdx : D.Mem x) (hdB : ¬ D.Mem B) :
    prismDifference ν x = (ν {b, o, A} - ν {b, A, P}) - (ν {a, o, P} - ν {a, A, P}) := by
  have hne {u v : PrismPoint N l} (hu : ¬ PrismLine.Mem .X u) (hv : PrismLine.Mem .X v) :
      u ≠ v := fun h => hu (h.symm ▸ hv)
  have hm := hx.mem_X
  rw [← prism_exterior_exchange hν hx hA hP ho]
  refine gate_eq (e := B) hν hao (hne ha trivial) (hne ha trivial) hbo (hne hb trivial)
    (hne hb trivial) (hne ho hm).symm hA hP hab (hne ha hm) (hne hb hm)
    (fun h => hdB (h.symm ▸ hda)) (fun h => hdB (h.symm ▸ hdb)) (fun h => hdB (h.symm ▸ hdx))
    (prismMatroid_isBase_of_mem .X trivial trivial (by simp) ha)
    (prismMatroid_isBase_of_mem .X trivial trivial (by simp) hb)
    (prismMatroid_not_isBase .X hm trivial trivial) ?_ ?_
    (prismMatroid_not_isBase V hvb hvo hvP) ?_ ?_ (prismMatroid_not_isBase U hua huo huA)
    (prismMatroid_not_isBase D hda hdb hdx)
    (prismMatroid_isBase_of_mem D hdb hdx (hne hb hm) hdB)
    (prismMatroid_isBase_of_mem D hda hdx (hne ha hm) hdB)
    (prismMatroid_isBase_of_mem D hda hdb hab hdB)
  · rw [triple_swap₁₃]
    exact prismMatroid_isBase_of_mem U huo hua hao.symm huP
  · rw [triple_swap₁₂]
    exact prismMatroid_isBase_of_mem .X hm trivial hP ho
  · rw [triple_swap₁₃]
    exact prismMatroid_isBase_of_mem V hvo hvb hbo.symm hvA
  · rw [triple_swap₁₂]
    exact prismMatroid_isBase_of_mem .X hm trivial hA ho

theorem prismWeight_chainOut (hν : IsMatroidValuation (prismMatroid N l) ν)
    (q : PrismParam N) (k : Fin (chainKinds l).length) :
    prismWeight ν (chainOut q k) =
      prismWeight ν (chainIn₁ q k) + prismWeight ν (chainIn₂ q k) := by
  let g := gate (l := l) q k
  have h {x : PrismPoint N l} (hx : IsLinePoint x) (hA : x ≠ A) (hP : x ≠ P)
      (i j : Fin 5) (hi : i = 1 ∨ i = 2) (hj : j = 3 ∨ j = 4) (D : PrismLine N l)
      (hD : ∀ t, D.Mem t ↔ t = g i ∨ t = g j ∨ t = x) :
      prismDifference ν x =
        (ν {g j, g 0, A} - ν {g j, A, P}) - (ν {g i, g 0, P} - ν {g i, A, P}) := by
    have hBx : B ≠ x := by
      intro he
      have hm := hx.mem_X
      rw [← he] at hm
      exact hm
    refine prismDifference_eq hν hx hA hP (o := g 0) (a := g i) (b := g j)
      (by simp [g, PrismLine.Mem]) (by simp [g, PrismLine.Mem]) (by simp [g, PrismLine.Mem])
      ?_ ?_ ?_ (.gateU q k) (.gateV q k) D ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ((hD _).mpr (Or.inl rfl)) ((hD _).mpr (Or.inr (Or.inl rfl)))
      ((hD _).mpr (Or.inr (Or.inr rfl))) (by rw [hD]; simp [g, hBx])
    all_goals first
      | solve | simp [g, PrismLine.Mem]
      | solve | rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          simp [g, PrismLine.Mem]
  have h₀ := h (x := X1) (by simp [IsLinePoint]) (by simp) (by simp)
    1 3 (by simp) (by simp) (.gate1 q k) (fun _ => Iff.rfl)
  have h₁ := h (isLinePoint_chainIn₁ q k) (by simp) (by simp)
    2 3 (by simp) (by simp) (.gateX q k) (fun _ => Iff.rfl)
  have h₂ := h (isLinePoint_chainIn₂ q k) (by simp) (by simp)
    1 4 (by simp) (by simp) (.gateY q k) (fun _ => Iff.rfl)
  have h₃ := h (isLinePoint_chainOut q k) (by simp) (by simp)
    2 4 (by simp) (by simp) (.gateZ q k) (fun _ => Iff.rfl)
  simp only [prismWeight, h₀, h₁, h₂, h₃]
  abel

end B0178
