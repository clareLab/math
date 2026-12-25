module

public import B0122.Lattice.ProductOverlap

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {L N : ℕ}

def labelSiteA (L j : ℕ) : Site := (50 * (L : ℤ) - 2 - j, 50 * (L : ℤ) + 1)

def labelSiteC (L j : ℕ) : Site := (50 * (L : ℤ) + 1 + j, 50 * (L : ℤ) + 1)

theorem labelSiteA_mem_box (hL : 1 ≤ L) {j : ℕ} (hj : j < L) : labelSiteA L j ∈ box L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hj' : (j : ℤ) < L := by exact_mod_cast hj
  rw [mem_box_iff]
  dsimp only [labelSiteA]
  omega

theorem labelSiteC_mem_box (hL : 1 ≤ L) {j : ℕ} (hj : j < L) : labelSiteC L j ∈ box L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hj' : (j : ℤ) < L := by exact_mod_cast hj
  rw [mem_box_iff]
  dsimp only [labelSiteC]
  omega

theorem labelSiteA_mem_leftHalf (hL : 1 ≤ L) {j : ℕ} (hj : j < L) :
    labelSiteA L j ∈ leftHalf L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hj' : (j : ℤ) < L := by exact_mod_cast hj
  rw [mem_leftHalf_iff, mem_box_iff]
  dsimp only [labelSiteA]
  omega

theorem labelSiteC_mem_upperRightQuarter (hL : 1 ≤ L) {j : ℕ} (hj : j < L) :
    labelSiteC L j ∈ upperRightQuarter L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hj' : (j : ℤ) < L := by exact_mod_cast hj
  rw [mem_upperRightQuarter_iff, mem_box_iff]
  dsimp only [labelSiteC]
  omega

theorem labelSiteA_notMem_lowerRightQuarter (j : ℕ) : labelSiteA L j ∉ lowerRightQuarter L := by
  rw [mem_lowerRightQuarter_iff]
  dsimp only [labelSiteA]
  omega

theorem labelSiteA_notMem_upperRightQuarter (j : ℕ) : labelSiteA L j ∉ upperRightQuarter L := by
  rw [mem_upperRightQuarter_iff]
  dsimp only [labelSiteA]
  omega

theorem labelSiteC_notMem_leftHalf (j : ℕ) : labelSiteC L j ∉ leftHalf L := by
  rw [mem_leftHalf_iff]
  dsimp only [labelSiteC]
  omega

theorem labelSiteC_notMem_lowerRightQuarter (j : ℕ) : labelSiteC L j ∉ lowerRightQuarter L := by
  rw [mem_lowerRightQuarter_iff]
  dsimp only [labelSiteC]
  omega

theorem labelSiteC_ne_leftEdgeNeighbour (j : ℕ) : labelSiteC L j ≠ leftEdgeNeighbour L := by
  rw [leftEdgeNeighbour_eq]
  intro h
  have := congrArg Prod.snd h
  dsimp only [labelSiteC] at this
  omega

theorem labelSiteA_ne_labelSiteC (j j' : ℕ) : labelSiteA L j ≠ labelSiteC L j' := by
  intro h
  have := congrArg Prod.fst h
  dsimp only [labelSiteA, labelSiteC] at this
  omega

theorem labelSiteA_inj {j j' : ℕ} : labelSiteA L j = labelSiteA L j' ↔ j = j' := by
  constructor
  · intro h
    have := congrArg Prod.fst h
    dsimp only [labelSiteA] at this
    omega
  · rintro rfl
    rfl

theorem labelSiteC_inj {j j' : ℕ} : labelSiteC L j = labelSiteC L j' ↔ j = j' := by
  constructor
  · intro h
    have := congrArg Prod.fst h
    dsimp only [labelSiteC] at this
    omega
  · rintro rfl
    rfl

theorem blockRepresentative_of_row {y : Site} (h1 : y.2 ≠ 55 * (L : ℤ))
    (h2 : y.2 ≠ 45 * (L : ℤ) - 1) (h3 : y.2 ≠ 50 * (L : ℤ)) (h4 : y.2 ≠ 50 * (L : ℤ) - 1)
    (i : ℕ) : blockRepresentative L N y i = (y, i) := by
  unfold blockRepresentative
  split_ifs with ha hb hc hd
  · exact absurd ha.2.1 h1
  · exact absurd hb.2.1 h2
  · exact absurd hc.2 h3
  · rcases hd.1 with h | h
    · exact absurd h.2 h4
    · exact absurd h.2 h3
  · rfl

theorem not_isBondQubit_of_row {x : Qubit (2 * N) (box L)} (h1 : x.1.1.2 ≠ 55 * (L : ℤ) - 1)
    (h2 : x.1.1.2 ≠ 45 * (L : ℤ)) : ¬ IsBondQubit L N x := by
  rintro ⟨-, h | h⟩
  · exact h1 h.1
  · exact h2 h.1

theorem not_isSiteQubit_of_row {x : Qubit (2 * N) (box L)} (h : x.1.1.2 ≠ 50 * (L : ℤ)) :
    ¬ IsSiteQubit L N x := fun hd => h (congrArg Prod.snd hd.1)

theorem blockMap_of_row {x : Qubit (2 * N) (box L)} (h1 : x.1.1.2 ≠ 55 * (L : ℤ))
    (h2 : x.1.1.2 ≠ 45 * (L : ℤ) - 1) (h3 : x.1.1.2 ≠ 50 * (L : ℤ))
    (h4 : x.1.1.2 ≠ 50 * (L : ℤ) - 1) : blockMap L N x = x := by
  rw [blockMap_eq_iff]
  exact blockRepresentative_of_row h1 h2 h3 h4 _

theorem evalAt_congr {c c' : Configuration (2 * N) (box L)} {y : Site} {i : ℕ}
    (h : ∀ q : Qubit (2 * N) (box L), q.1.1 = y → c q = c' q) : evalAt c y i = evalAt c' y i := by
  unfold evalAt
  split_ifs with hy
  · exact h _ rfl
  · rfl

def evalSites {M : ℕ} (r : Fin M → Site) (c : Configuration (2 * N) (box L)) : Fin M → Fin 2 :=
  fun j => evalAt c (r j) 0

theorem evalSites_congr_of_mem {M : ℕ} {r : Fin M → Site} {X : Finset Site} (hX : ∀ j, r j ∈ X)
    (c c' : Configuration (2 * N) (box L))
    (h : ∀ q, q ∈ qubitsOn (2 * N) (box L) X → c q = c' q) : evalSites r c = evalSites r c' := by
  funext j
  exact evalAt_congr fun q hq => h q (mem_qubitsOn_iff.2 (hq ▸ hX j))

theorem evalSites_congr_of_notMem {M : ℕ} {r : Fin M → Site} {X : Finset Site}
    (hX : ∀ j, r j ∉ X) (c c' : Configuration (2 * N) (box L))
    (h : ∀ q, q ∉ qubitsOn (2 * N) (box L) X → c q = c' q) : evalSites r c = evalSites r c' := by
  funext j
  exact evalAt_congr fun q hq => h q fun hm => hX j (hq ▸ mem_qubitsOn_iff.1 hm)

def labelPattern (L N j : ℕ) (q : Qubit (2 * N) (box L)) : Fin 2 :=
  if (q.2 : ℕ) = 0 ∧ (q.1.1 = labelSiteA L j ∨ q.1.1 = labelSiteC L j) then 1 else 0

theorem latticeVector_ne_zero_basis {bond : Site → Prop} [DecidablePred bond]
    {p : Qubit (2 * N) (box L) → Fin 2} {F : (Fin 6 → Fin 2) → ℂ}
    {c : Configuration (2 * N) (box L)} (h : latticeVector L N bond p F c ≠ 0)
    {x : Qubit (2 * N) (box L)} (hb : ¬ IsBondQubit L N x) (hd : ¬ IsSiteQubit L N x)
    (hx : blockMap L N x = x) : c x = p x := by
  have hf : latticeFactor L N bond p F x c ≠ 0 :=
    Finset.prod_ne_zero_iff.1 h x (Finset.mem_univ x)
  have hb' : ¬ (IsBondQubit L N x ∧ bond x.1.1) := fun h' => hb h'.1
  unfold latticeFactor at hf
  rw [dite_eq_right hb', dite_eq_right hd] at hf
  by_contra hc
  exact hf (ite_eq_right fun H => hc (H x hx))

theorem evalAt_labelSite_of_ne_zero {bond : Site → Prop} [DecidablePred bond]
    {p : Qubit (2 * N) (box L) → Fin 2} {F : (Fin 6 → Fin 2) → ℂ}
    {c : Configuration (2 * N) (box L)} (h : latticeVector L N bond p F c ≠ 0) (hN : 1 ≤ N)
    {y : Site} (hy : y ∈ box L) (hrow : y.2 = 50 * (L : ℤ) + 1) :
    evalAt c y 0 = p (⟨y, hy⟩, ⟨0, by omega⟩) := by
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast one_le_of_mem_box hy
  rw [evalAt_eq c hy (by omega)]
  refine latticeVector_ne_zero_basis h ?_ ?_ ?_
  · exact not_isBondQubit_of_row (by dsimp only; omega) (by dsimp only; omega)
  · exact not_isSiteQubit_of_row (by dsimp only; omega)
  · exact blockMap_of_row (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)

theorem evalSites_labelSiteA_pattern {bond : Site → Prop} [DecidablePred bond]
    {F : (Fin 6 → Fin 2) → ℂ} {M : ℕ} (hM : M ≤ L) (hN : 1 ≤ N) (j : Fin M)
    {c : Configuration (2 * N) (box L)} (h : latticeVector L N bond (labelPattern L N j) F c ≠ 0) :
    evalSites (fun j' : Fin M => labelSiteA L j') c = Pi.single j 1 := by
  have hL : 1 ≤ L := by have := j.2; omega
  funext j'
  have hj' : (j' : ℕ) < L := by have := j'.2; omega
  simp only [evalSites]
  rw [evalAt_labelSite_of_ne_zero h hN (labelSiteA_mem_box hL hj') rfl, labelPattern,
    Pi.single_apply]
  by_cases hjj : j' = j
  · subst hjj
    rw [ite_eq_left ⟨rfl, Or.inl rfl⟩, ite_eq_left rfl]
  · rw [ite_eq_right, ite_eq_right hjj]
    rintro ⟨-, h' | h'⟩
    · exact hjj (Fin.ext (labelSiteA_inj.1 h'))
    · exact labelSiteA_ne_labelSiteC _ _ h'

theorem evalSites_labelSiteC_pattern {bond : Site → Prop} [DecidablePred bond]
    {F : (Fin 6 → Fin 2) → ℂ} {M : ℕ} (hM : M ≤ L) (hN : 1 ≤ N) (j : Fin M)
    {c : Configuration (2 * N) (box L)} (h : latticeVector L N bond (labelPattern L N j) F c ≠ 0) :
    evalSites (fun j' : Fin M => labelSiteC L j') c = Pi.single j 1 := by
  have hL : 1 ≤ L := by have := j.2; omega
  funext j'
  have hj' : (j' : ℕ) < L := by have := j'.2; omega
  simp only [evalSites]
  rw [evalAt_labelSite_of_ne_zero h hN (labelSiteC_mem_box hL hj') rfl, labelPattern,
    Pi.single_apply]
  by_cases hjj : j' = j
  · subst hjj
    rw [ite_eq_left ⟨rfl, Or.inr rfl⟩, ite_eq_left rfl]
  · rw [ite_eq_right, ite_eq_right hjj]
    rintro ⟨-, h' | h'⟩
    · exact labelSiteA_ne_labelSiteC _ _ h'.symm
    · exact hjj (Fin.ext (labelSiteC_inj.1 h'))

theorem evalSites_labelSite_zero {bond : Site → Prop} [DecidablePred bond]
    {F : (Fin 6 → Fin 2) → ℂ} {M : ℕ} (hM : M ≤ L) (hN : 1 ≤ N) (r : ℕ → Site)
    (hr : ∀ j < L, r j ∈ box L ∧ (r j).2 = 50 * (L : ℤ) + 1)
    {c : Configuration (2 * N) (box L)} (h : latticeVector L N bond (fun _ => 0) F c ≠ 0) :
    evalSites (fun j' : Fin M => r j') c = 0 := by
  funext j'
  have hj' : (j' : ℕ) < L := by have := j'.2; omega
  simp only [evalSites, Pi.zero_apply]
  exact evalAt_labelSite_of_ne_zero h hN (hr j' hj').1 (hr j' hj').2

end B0122
