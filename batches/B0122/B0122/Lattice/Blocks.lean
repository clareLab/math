module

public import B0122.Lattice.Geometry

@[expose] public section

namespace B0122

open B0077

def IsTopInner (L : ℕ) (y : Site) : Prop :=
  y.2 = 55 * (L : ℤ) - 1 ∧
    ((45 * (L : ℤ) ≤ y.1 ∧ y.1 < 46 * L) ∨ (50 * (L : ℤ) ≤ y.1 ∧ y.1 < 51 * L))

def IsBottomInner (L : ℕ) (y : Site) : Prop :=
  y.2 = 45 * (L : ℤ) ∧ 50 * (L : ℤ) ≤ y.1 ∧ y.1 < 51 * L

instance (L : ℕ) : DecidablePred (IsTopInner L) := fun _ => by
  unfold IsTopInner
  infer_instance

instance (L : ℕ) : DecidablePred (IsBottomInner L) := fun _ => by
  unfold IsBottomInner
  infer_instance

theorem blockRepresentative_eq_topInner {L N : ℕ} (hL : 1 ≤ L) {y : Site} (hy : IsTopInner L y)
    (z : Site) (i : ℕ) :
    blockRepresentative L N z i = (y, 0) ↔ z.1 = y.1 ∧ (z.2 = y.2 ∨ z.2 = y.2 + 1) ∧ i = 0 := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  unfold IsTopInner at hy
  rcases blockRepresentative_spec L N z i with
    ⟨h0, h, e⟩ | ⟨h0, h', h, e⟩ | ⟨h1, h2, h, e⟩ | ⟨h1, h2, h3, h, h', e⟩ | ⟨h1, h2, h3, h4, e⟩ <;>
    rw [e] <;>
    simp only [Prod.ext_iff, IsTopOuter, IsBottomOuter, IsSiteAC, IsSiteBP,
      and_true] at * <;>
    constructor <;> intro hh <;> omega

theorem blockRepresentative_eq_bottomInner {L N : ℕ} (hL : 1 ≤ L) {y : Site}
    (hy : IsBottomInner L y) (z : Site) (i : ℕ) :
    blockRepresentative L N z i = (y, 0) ↔ z.1 = y.1 ∧ (z.2 = y.2 ∨ z.2 = y.2 - 1) ∧ i = 0 := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  unfold IsBottomInner at hy
  rcases blockRepresentative_spec L N z i with
    ⟨h0, h, e⟩ | ⟨h0, h', h, e⟩ | ⟨h1, h2, h, e⟩ | ⟨h1, h2, h3, h, h', e⟩ | ⟨h1, h2, h3, h4, e⟩ <;>
    rw [e] <;>
    simp only [Prod.ext_iff, IsTopOuter, IsBottomOuter, IsSiteAC, IsSiteBP,
      and_true] at * <;>
    constructor <;> intro hh <;> omega

theorem blockRepresentative_eq_site {L N : ℕ} (hL : 1 ≤ L) {n : ℕ} (hn : n < N) (z : Site)
    (i : ℕ) :
    blockRepresentative L N z i = ((45 * (L : ℤ), 50 * (L : ℤ)), 2 * n) ↔
      ((z.1 = 45 * (L : ℤ) ∨ z.1 = 50 * (L : ℤ)) ∧ z.2 = 50 * (L : ℤ) ∧
          (i = 2 * n ∨ i = 2 * n + 1)) ∨
        (((z.1 = 50 * (L : ℤ) ∧ z.2 = 50 * (L : ℤ) - 1) ∨
          (z.1 = 45 * (L : ℤ) - 1 ∧ z.2 = 50 * (L : ℤ))) ∧ i = n) := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  rcases blockRepresentative_spec L N z i with
    ⟨h0, h, e⟩ | ⟨h0, h', h, e⟩ | ⟨h1, h2, h, e⟩ | ⟨h1, h2, h3, h, h', e⟩ | ⟨h1, h2, h3, h4, e⟩ <;>
    rw [e] <;>
    simp only [Prod.ext_iff, IsTopOuter, IsBottomOuter, IsSiteAC, IsSiteBP,
      true_and] at * <;>
    constructor <;> intro hh <;> omega

theorem blockRepresentative_eq_self {L N : ℕ} (hL : 1 ≤ L) {y : Site} {j : ℕ}
    (hself : blockRepresentative L N y j = (y, j)) (htop : ¬ (j = 0 ∧ IsTopInner L y))
    (hbot : ¬ (j = 0 ∧ IsBottomInner L y))
    (hsite : ¬ (y.1 = 45 * (L : ℤ) ∧ y.2 = 50 * (L : ℤ) ∧ j % 2 = 0)) (z : Site) (i : ℕ) :
    blockRepresentative L N z i = (y, j) ↔ z.1 = y.1 ∧ z.2 = y.2 ∧ i = j := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  constructor
  · intro hz
    unfold IsTopInner at htop
    unfold IsBottomInner at hbot
    rcases blockRepresentative_spec L N z i with
      ⟨h0, h, e⟩ | ⟨h0, h', h, e⟩ | ⟨h1, h2, h, e⟩ | ⟨h1, h2, h3, h, h', e⟩ |
        ⟨h1, h2, h3, h4, e⟩ <;>
      rw [e] at hz <;>
      simp only [Prod.ext_iff, IsTopOuter, IsBottomOuter, IsSiteAC, IsSiteBP] at * <;>
      omega
  · rintro ⟨h1, h2, rfl⟩
    have : z = y := Prod.ext h1 h2
    rw [this, hself]

end B0122
