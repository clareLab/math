module

public import B0122.Lattice.Blocks

@[expose] public section

namespace B0122

open B0077

variable {L N : ℕ}

def blockMap (L N : ℕ) (q : Qubit (2 * N) (box L)) : Qubit (2 * N) (box L) :=
  (⟨(blockRepresentative L N q.1.1 q.2).1, blockRepresentative_mem q.1.2 _⟩,
    ⟨(blockRepresentative L N q.1.1 q.2).2, blockRepresentative_lt _ q.2.2⟩)

theorem blockMap_eq_iff {q x : Qubit (2 * N) (box L)} :
    blockMap L N q = x ↔ blockRepresentative L N q.1.1 q.2 = (x.1.1, (x.2 : ℕ)) := by
  constructor
  · rintro rfl
    rfl
  · intro h
    refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

def evalAt (c : Configuration (2 * N) (box L)) (y : Site) (i : ℕ) : Fin 2 :=
  if h : y ∈ box L ∧ i < 2 * N then c (⟨y, h.1⟩, ⟨i, h.2⟩) else 0

theorem evalAt_eq (c : Configuration (2 * N) (box L)) {y : Site} {i : ℕ} (hy : y ∈ box L)
    (hi : i < 2 * N) : evalAt c y i = c (⟨y, hy⟩, ⟨i, hi⟩) := by
  unfold evalAt
  rw [dite_eq_left ⟨hy, hi⟩]

def pairedSite (L : ℕ) (y : Site) : Site :=
  if IsTopInner L y then (y.1, y.2 + 1) else (y.1, y.2 - 1)

def IsBondQubit (L N : ℕ) (x : Qubit (2 * N) (box L)) : Prop :=
  (x.2 : ℕ) = 0 ∧ (IsTopInner L x.1.1 ∨ IsBottomInner L x.1.1)

instance : DecidablePred (IsBondQubit L N) := fun _ => by
  unfold IsBondQubit
  infer_instance

def IsSiteQubit (L N : ℕ) (x : Qubit (2 * N) (box L)) : Prop :=
  x.1.1 = (45 * (L : ℤ), 50 * (L : ℤ)) ∧ (x.2 : ℕ) % 2 = 0

instance : DecidablePred (IsSiteQubit L N) := fun _ => by
  unfold IsSiteQubit
  infer_instance

theorem pairedSite_mem {x : Qubit (2 * N) (box L)} (hx : IsBondQubit L N x) :
    pairedSite L x.1.1 ∈ box L := by
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast one_le_of_mem_box x.1.2
  have hm := mem_box_iff.mp x.1.2
  rw [mem_box_iff]
  unfold pairedSite
  rcases hx.2 with h | h
  · rw [ite_eq_left h]
    unfold IsTopInner at h
    dsimp only
    omega
  · have h' : ¬ IsTopInner L x.1.1 := by
      unfold IsTopInner IsBottomInner at *
      omega
    rw [ite_eq_right h']
    unfold IsBottomInner at h
    dsimp only
    omega

def pairedQubit (x : Qubit (2 * N) (box L)) (hx : IsBondQubit L N x) : Qubit (2 * N) (box L) :=
  (⟨pairedSite L x.1.1, pairedSite_mem hx⟩, x.2)

theorem blockMap_eq_bond_iff {x : Qubit (2 * N) (box L)} (hx : IsBondQubit L N x)
    (q : Qubit (2 * N) (box L)) : blockMap L N q = x ↔ q = x ∨ q = pairedQubit x hx := by
  have hL := one_le_of_mem_box x.1.2
  have hqx : q = x ↔ q.1.1 = x.1.1 ∧ (q.2 : ℕ) = 0 := by
    rw [← hx.1]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  have hqp : q = pairedQubit x hx ↔ q.1.1 = pairedSite L x.1.1 ∧ (q.2 : ℕ) = 0 := by
    rw [← hx.1]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  have key : blockRepresentative L N q.1.1 q.2 = (x.1.1, (x.2 : ℕ)) ↔
      q.1.1.1 = x.1.1.1 ∧ (q.1.1.2 = x.1.1.2 ∨ q.1.1.2 = (pairedSite L x.1.1).2) ∧
        (q.2 : ℕ) = 0 := by
    rw [hx.1]
    rcases hx.2 with h | h
    · rw [pairedSite, ite_eq_left h]
      exact blockRepresentative_eq_topInner hL h _ _
    · have h' : ¬ IsTopInner L x.1.1 := by
        unfold IsTopInner IsBottomInner at *
        omega
      rw [pairedSite, ite_eq_right h']
      exact blockRepresentative_eq_bottomInner hL h _ _
  have hps : (pairedSite L x.1.1).1 = x.1.1.1 := by
    unfold pairedSite
    split_ifs <;> rfl
  rw [blockMap_eq_iff, key, hqx, hqp]
  simp only [Prod.ext_iff, hps]
  tauto

theorem pairedQubit_ne {x : Qubit (2 * N) (box L)} (hx : IsBondQubit L N x) :
    pairedQubit x hx ≠ x := by
  intro h
  have h1 := congrArg (fun q : Qubit (2 * N) (box L) => q.1.1.2) h
  simp only [pairedQubit, pairedSite] at h1
  split_ifs at h1 <;> omega

def copySite (L : ℕ) : Fin 6 → Site :=
  ![(45 * (L : ℤ), 50 * (L : ℤ)), (50 * (L : ℤ), 50 * (L : ℤ)), (45 * (L : ℤ), 50 * (L : ℤ)),
    (50 * (L : ℤ), 50 * (L : ℤ) - 1), (50 * (L : ℤ), 50 * (L : ℤ)),
    (45 * (L : ℤ) - 1, 50 * (L : ℤ))]

def copyIndex (n : ℕ) : Fin 6 → ℕ := ![2 * n, 2 * n, 2 * n + 1, n, 2 * n + 1, n]

theorem copySite_mem (hL : 1 ≤ L) (m : Fin 6) : copySite L m ∈ box L := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  rw [mem_box_iff]
  fin_cases m <;> simp [copySite] <;> omega

theorem copyIndex_lt {n : ℕ} (hn : n < N) (m : Fin 6) : copyIndex n m < 2 * N := by
  fin_cases m <;> simp [copyIndex] <;> omega

def copyQubit (hL : 1 ≤ L) {n : ℕ} (hn : n < N) (m : Fin 6) : Qubit (2 * N) (box L) :=
  (⟨copySite L m, copySite_mem hL m⟩, ⟨copyIndex n m, copyIndex_lt hn m⟩)

theorem copyQubit_injective (hL : 1 ≤ L) {n : ℕ} (hn : n < N) :
    Function.Injective (copyQubit (N := N) hL hn) := by
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  intro m m' h
  have h1 := congrArg (fun q : Qubit (2 * N) (box L) => q.1.1) h
  have h2 := congrArg (fun q : Qubit (2 * N) (box L) => (q.2 : ℕ)) h
  simp only [copyQubit] at h1 h2
  fin_cases m <;> fin_cases m' <;>
    simp [copySite, copyIndex, Prod.ext_iff] at h1 h2 ⊢ <;> omega

theorem blockMap_eq_site_iff {x : Qubit (2 * N) (box L)} (hx : IsSiteQubit L N x)
    (q : Qubit (2 * N) (box L)) :
    blockMap L N q = x ↔
      ∃ m, copyQubit (one_le_of_mem_box x.1.2)
        (show (x.2 : ℕ) / 2 < N by have := x.2.2; omega) m = q := by
  have hL := one_le_of_mem_box x.1.2
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hn : (x.2 : ℕ) / 2 < N := by have := x.2.2; omega
  have hx2 : (x.2 : ℕ) = 2 * ((x.2 : ℕ) / 2) := by have := hx.2; omega
  have key : blockRepresentative L N q.1.1 q.2 = (x.1.1, (x.2 : ℕ)) ↔
      ((q.1.1.1 = 45 * (L : ℤ) ∨ q.1.1.1 = 50 * (L : ℤ)) ∧ q.1.1.2 = 50 * (L : ℤ) ∧
          ((q.2 : ℕ) = 2 * ((x.2 : ℕ) / 2) ∨ (q.2 : ℕ) = 2 * ((x.2 : ℕ) / 2) + 1)) ∨
        (((q.1.1.1 = 50 * (L : ℤ) ∧ q.1.1.2 = 50 * (L : ℤ) - 1) ∨
          (q.1.1.1 = 45 * (L : ℤ) - 1 ∧ q.1.1.2 = 50 * (L : ℤ))) ∧
          (q.2 : ℕ) = (x.2 : ℕ) / 2) := by
    rw [hx.1]
    conv_lhs => rw [hx2]
    exact blockRepresentative_eq_site hL hn q.1.1 q.2
  rw [blockMap_eq_iff, key]
  obtain ⟨⟨⟨y₁, y₂⟩, hy⟩, i⟩ := q
  dsimp only
  have hq : ∀ m, copyQubit hL hn m = ((⟨(y₁, y₂), hy⟩, i) : Qubit (2 * N) (box L)) ↔
      copySite L m = (y₁, y₂) ∧ copyIndex ((x.2 : ℕ) / 2) m = i := by
    intro m
    constructor
    · intro h
      exact ⟨congrArg (fun q : Qubit (2 * N) (box L) => q.1.1) h,
        congrArg (fun q : Qubit (2 * N) (box L) => (q.2 : ℕ)) h⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  simp only [hq]
  constructor
  · rintro (⟨h1 | h1, h2, h3 | h3⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩) <;> subst h1 h2
    · exact ⟨0, by simp [copySite, copyIndex, h3]⟩
    · exact ⟨2, by simp [copySite, copyIndex, h3]⟩
    · exact ⟨1, by simp [copySite, copyIndex, h3]⟩
    · exact ⟨4, by simp [copySite, copyIndex, h3]⟩
    · exact ⟨3, by simp [copySite, copyIndex, h3]⟩
    · exact ⟨5, by simp [copySite, copyIndex, h3]⟩
  · rintro ⟨m, hm1, hm2⟩
    fin_cases m <;> simp [copySite, copyIndex, Prod.ext_iff] at hm1 hm2 <;> omega

theorem blockMap_eq_self_iff {x : Qubit (2 * N) (box L)} (hx : blockMap L N x = x)
    (hb : ¬ IsBondQubit L N x) (hd : ¬ IsSiteQubit L N x) (q : Qubit (2 * N) (box L)) :
    blockMap L N q = x ↔ q = x := by
  have hL := one_le_of_mem_box x.1.2
  rw [blockMap_eq_iff] at hx ⊢
  have key := blockRepresentative_eq_self hL hx
    (fun h => hb ⟨h.1, Or.inl h.2⟩) (fun h => hb ⟨h.1, Or.inr h.2⟩)
    (fun h => hd ⟨Prod.ext h.1 h.2.1, h.2.2⟩) q.1.1 q.2
  rw [key]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact Prod.ext (Subtype.ext (Prod.ext h1 h2)) (Fin.ext h3)
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

theorem blockMap_idem (q : Qubit (2 * N) (box L)) :
    blockMap L N (blockMap L N q) = blockMap L N q := by
  rw [blockMap_eq_iff]
  exact blockRepresentative_idem (one_le_of_mem_box q.1.2) q.1.1 q.2

end B0122
