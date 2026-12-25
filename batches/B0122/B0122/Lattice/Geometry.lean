module

public import B0122.Statements.Main

@[expose] public section

namespace B0122

open B0077

theorem mem_box_iff {L : ℕ} {x : Site} :
    x ∈ box L ↔ 0 ≤ x.1 ∧ x.1 < 100 * (L : ℤ) ∧ 0 ≤ x.2 ∧ x.2 < 100 * (L : ℤ) := by
  simp [box, Finset.mem_product, and_assoc]

theorem one_le_of_mem_box {L : ℕ} {x : Site} (hx : x ∈ box L) : 1 ≤ L := by
  rw [mem_box_iff] at hx
  have : (0 : ℤ) < L := by omega
  exact_mod_cast this

theorem mem_leftHalf_iff {L : ℕ} {x : Site} :
    x ∈ leftHalf L ↔ x ∈ box L ∧ 45 * (L : ℤ) ≤ x.1 ∧ x.1 < 50 * L ∧ 45 * (L : ℤ) ≤ x.2 ∧
      x.2 < 55 * L := by
  simp only [leftHalf, centralSquare, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩
    exact ⟨h0, h1, h5, h3, h4⟩
  · rintro ⟨h0, h1, h5, h3, h4⟩
    exact ⟨⟨h0, h1, by omega, h3, h4⟩, h5⟩

theorem mem_lowerRightQuarter_iff {L : ℕ} {x : Site} :
    x ∈ lowerRightQuarter L ↔ x ∈ box L ∧ 50 * (L : ℤ) ≤ x.1 ∧ x.1 < 55 * L ∧
      45 * (L : ℤ) ≤ x.2 ∧ x.2 < 50 * L := by
  simp only [lowerRightQuarter, centralSquare, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, h5, h6⟩
    exact ⟨h0, h5, h2, h3, h6⟩
  · rintro ⟨h0, h5, h2, h3, h6⟩
    exact ⟨⟨h0, by omega, h2, h3, by omega⟩, h5, h6⟩

theorem mem_upperRightQuarter_iff {L : ℕ} {x : Site} :
    x ∈ upperRightQuarter L ↔ x ∈ box L ∧ 50 * (L : ℤ) ≤ x.1 ∧ x.1 < 55 * L ∧
      50 * (L : ℤ) ≤ x.2 ∧ x.2 < 55 * L := by
  simp only [upperRightQuarter, centralSquare, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, h5, h6⟩
    exact ⟨h0, h5, h2, h6, h4⟩
  · rintro ⟨h0, h5, h2, h6, h4⟩
    exact ⟨⟨h0, by omega, h2, by omega, h4⟩, h5, h6⟩

theorem leftEdgeNeighbour_eq (L : ℕ) : leftEdgeNeighbour L = (45 * (L : ℤ) - 1, 50 * (L : ℤ)) :=
  rfl

def IsTopOuter (L : ℕ) (y : Site) : Prop :=
  y.2 = 55 * (L : ℤ) ∧ ((45 * (L : ℤ) ≤ y.1 ∧ y.1 < 46 * L) ∨ (50 * (L : ℤ) ≤ y.1 ∧ y.1 < 51 * L))

def IsBottomOuter (L : ℕ) (y : Site) : Prop :=
  y.2 = 45 * (L : ℤ) - 1 ∧ 50 * (L : ℤ) ≤ y.1 ∧ y.1 < 51 * L

def IsSiteAC (L : ℕ) (y : Site) : Prop :=
  (y.1 = 45 * (L : ℤ) ∨ y.1 = 50 * (L : ℤ)) ∧ y.2 = 50 * (L : ℤ)

def IsSiteBP (L : ℕ) (y : Site) : Prop :=
  (y.1 = 50 * (L : ℤ) ∧ y.2 = 50 * (L : ℤ) - 1) ∨ (y.1 = 45 * (L : ℤ) - 1 ∧ y.2 = 50 * (L : ℤ))

instance (L : ℕ) : DecidablePred (IsTopOuter L) := fun _ => by
  unfold IsTopOuter
  infer_instance

instance (L : ℕ) : DecidablePred (IsBottomOuter L) := fun _ => by
  unfold IsBottomOuter
  infer_instance

instance (L : ℕ) : DecidablePred (IsSiteAC L) := fun _ => by
  unfold IsSiteAC
  infer_instance

instance (L : ℕ) : DecidablePred (IsSiteBP L) := fun _ => by
  unfold IsSiteBP
  infer_instance

def blockRepresentative (L N : ℕ) (y : Site) (i : ℕ) : Site × ℕ :=
  if i = 0 ∧ IsTopOuter L y then ((y.1, y.2 - 1), 0)
  else if i = 0 ∧ IsBottomOuter L y then ((y.1, y.2 + 1), 0)
  else if IsSiteAC L y then ((45 * (L : ℤ), 50 * (L : ℤ)), 2 * (i / 2))
  else if IsSiteBP L y ∧ i < N then ((45 * (L : ℤ), 50 * (L : ℤ)), 2 * i)
  else (y, i)

theorem blockRepresentative_spec (L N : ℕ) (y : Site) (i : ℕ) :
    (i = 0 ∧ IsTopOuter L y ∧ blockRepresentative L N y i = ((y.1, y.2 - 1), 0)) ∨
    (i = 0 ∧ ¬ IsTopOuter L y ∧ IsBottomOuter L y ∧
      blockRepresentative L N y i = ((y.1, y.2 + 1), 0)) ∨
    (¬ (i = 0 ∧ IsTopOuter L y) ∧ ¬ (i = 0 ∧ IsBottomOuter L y) ∧ IsSiteAC L y ∧
      blockRepresentative L N y i = ((45 * (L : ℤ), 50 * (L : ℤ)), 2 * (i / 2))) ∨
    (¬ (i = 0 ∧ IsTopOuter L y) ∧ ¬ (i = 0 ∧ IsBottomOuter L y) ∧ ¬ IsSiteAC L y ∧
      IsSiteBP L y ∧ i < N ∧
      blockRepresentative L N y i = ((45 * (L : ℤ), 50 * (L : ℤ)), 2 * i)) ∨
    (¬ (i = 0 ∧ IsTopOuter L y) ∧ ¬ (i = 0 ∧ IsBottomOuter L y) ∧ ¬ IsSiteAC L y ∧
      ¬ (IsSiteBP L y ∧ i < N) ∧ blockRepresentative L N y i = (y, i)) := by
  unfold blockRepresentative
  by_cases h1 : i = 0 ∧ IsTopOuter L y
  · exact Or.inl ⟨h1.1, h1.2, ite_eq_left h1⟩
  rw [ite_eq_right h1]
  by_cases h2 : i = 0 ∧ IsBottomOuter L y
  · exact Or.inr (Or.inl ⟨h2.1, fun h => h1 ⟨h2.1, h⟩, h2.2, ite_eq_left h2⟩)
  rw [ite_eq_right h2]
  by_cases h3 : IsSiteAC L y
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, ite_eq_left h3⟩))
  rw [ite_eq_right h3]
  by_cases h4 : IsSiteBP L y ∧ i < N
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4.1, h4.2, ite_eq_left h4⟩)))
  rw [ite_eq_right h4]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, rfl⟩)))

theorem blockRepresentative_mem {L N : ℕ} {y : Site} (hy : y ∈ box L) (i : ℕ) :
    (blockRepresentative L N y i).1 ∈ box L := by
  have hL := one_le_of_mem_box hy
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  rw [mem_box_iff] at hy ⊢
  rcases blockRepresentative_spec L N y i with
    ⟨-, h, e⟩ | ⟨-, -, h, e⟩ | ⟨-, -, h, e⟩ | ⟨-, -, -, h, -, e⟩ | ⟨-, -, -, -, e⟩ <;>
    rw [e] <;>
    (simp only [IsTopOuter, IsBottomOuter, IsSiteAC, IsSiteBP] at *) <;> omega

theorem blockRepresentative_lt {L N : ℕ} (y : Site) {i : ℕ} (hi : i < 2 * N) :
    (blockRepresentative L N y i).2 < 2 * N := by
  rcases blockRepresentative_spec L N y i with
    ⟨-, h, e⟩ | ⟨-, -, h, e⟩ | ⟨-, -, h, e⟩ | ⟨-, -, -, h, h', e⟩ | ⟨-, -, -, -, e⟩ <;>
    rw [e] <;> omega

theorem blockRepresentative_site {L : ℕ} (N : ℕ) (hL : 1 ≤ L) (n : ℕ) :
    blockRepresentative L N (45 * (L : ℤ), 50 * (L : ℤ)) (2 * n) =
      ((45 * (L : ℤ), 50 * (L : ℤ)), 2 * n) := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have h1 : ¬ (2 * n = 0 ∧ IsTopOuter L (45 * (L : ℤ), 50 * (L : ℤ))) := by
    rintro ⟨-, h, -⟩
    change 50 * (L : ℤ) = 55 * L at h
    omega
  have h2 : ¬ (2 * n = 0 ∧ IsBottomOuter L (45 * (L : ℤ), 50 * (L : ℤ))) := by
    rintro ⟨-, h, -⟩
    change 50 * (L : ℤ) = 45 * L - 1 at h
    omega
  have h3 : IsSiteAC L (45 * (L : ℤ), 50 * (L : ℤ)) := ⟨Or.inl rfl, rfl⟩
  unfold blockRepresentative
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  congr 1
  omega

theorem blockRepresentative_idem {L N : ℕ} (hL : 1 ≤ L) (y : Site) (i : ℕ) :
    blockRepresentative L N (blockRepresentative L N y i).1 (blockRepresentative L N y i).2 =
      blockRepresentative L N y i := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  rcases blockRepresentative_spec L N y i with
    ⟨-, h, e⟩ | ⟨-, -, h, e⟩ | ⟨-, -, h, e⟩ | ⟨-, -, -, h, h', e⟩ | ⟨-, -, -, -, e⟩ <;>
    rw [e]
  · rcases blockRepresentative_spec L N (y.1, y.2 - 1) 0 with
      ⟨-, h₁, -⟩ | ⟨-, -, h₁, -⟩ | ⟨-, -, h₁, -⟩ | ⟨-, -, -, h₁, -, -⟩ | ⟨-, -, -, -, e'⟩
    all_goals simp only [IsTopOuter, IsBottomOuter, IsSiteAC, IsSiteBP] at *
    all_goals omega
  · rcases blockRepresentative_spec L N (y.1, y.2 + 1) 0 with
      ⟨-, h₁, -⟩ | ⟨-, -, h₁, -⟩ | ⟨-, -, h₁, -⟩ | ⟨-, -, -, h₁, -, -⟩ | ⟨-, -, -, -, e'⟩
    all_goals simp only [IsTopOuter, IsBottomOuter, IsSiteAC, IsSiteBP] at *
    all_goals omega
  · exact blockRepresentative_site N hL (i / 2)
  · exact blockRepresentative_site N hL i
  · exact e

end B0122
