module

public import B0180.Algorithm.Projection

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {α : Type*} [LinearOrder α] {d n : ℕ}

def BestIndex (hit : ℕ → Prop) (key : ℕ → α) (m : ℕ) (u : ℤ) : Prop :=
  (u = 0 ∧ ∀ j < m, ¬hit j) ∨ ∃ j < m, u = ((j + 1 : ℕ) : ℤ) ∧ hit j ∧
    ∀ k < m, hit k → key k ≤ key j

variable {hit : ℕ → Prop} {key : ℕ → α} {m : ℕ} {u : ℤ}

theorem BestIndex.miss (h : BestIndex hit key m u) (hn : ¬hit m) :
    BestIndex hit key (m + 1) u := by
  rcases h with ⟨he, h⟩ | ⟨j, hj, he, hj', h⟩
  · refine Or.inl ⟨he, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact h k hk
    · exact hn
  · refine Or.inr ⟨j, by omega, he, hj', fun k hk hh => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact h k hk hh
    · exact absurd hh hn

theorem BestIndex.replace (h : BestIndex hit key m u) (hm : hit m)
    (hu : ∀ j < m, u = ((j + 1 : ℕ) : ℤ) → key j ≤ key m) :
    BestIndex hit key (m + 1) ((m + 1 : ℕ) : ℤ) := by
  refine Or.inr ⟨m, Nat.lt_succ_self m, rfl, hm, fun k hk hh => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rcases h with ⟨-, h⟩ | ⟨j, hj, he, -, h⟩
    · exact absurd hh (h k hk)
    · exact (h k hk hh).trans (hu j hj he)
  · exact le_rfl

theorem BestIndex.keep (h : BestIndex hit key m u) {j : ℕ} (he : u = ((j + 1 : ℕ) : ℤ))
    (hle : key m ≤ key j) : BestIndex hit key (m + 1) u := by
  rcases h with ⟨h, -⟩ | ⟨k, hk, he', hh, h⟩
  · omega
  have e : j = k := by omega
  subst k
  refine Or.inr ⟨j, by omega, he, hh, fun k hk' hhit => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
  · exact h k hk' hhit
  · exact hle

def FiberTable (ok : ℕ → Prop) (point : ℕ → Fin n) (key : ℕ → α) (m : ℕ) (σ : State) : Prop :=
  ∀ p : Fin n, BestIndex (fun j => ok j ∧ point j = p) key m (σ.arrays 26 p.1)

theorem FiberTable.miss {ok : ℕ → Prop} {point : ℕ → Fin n} {σ : State}
    (h : FiberTable ok point key m σ) (hn : ¬ok m) : FiberTable ok point key (m + 1) σ :=
  fun p => (h p).miss fun hh => hn hh.1

theorem FiberTable.replace {ok : ℕ → Prop} {point : ℕ → Fin n} {σ : State}
    (h : FiberTable ok point key m σ) (hm : ok m)
    (hu : ∀ j < m, σ.arrays 26 (point m).1 = ((j + 1 : ℕ) : ℤ) → key j ≤ key m) :
    FiberTable ok point key (m + 1) (σ.write 26 (point m).1 ((m + 1 : ℕ) : ℤ)) := by
  intro p
  rw [State.write_arrays]
  by_cases he : point m = p
  · subst p
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact (h _).replace ⟨hm, rfl⟩ hu
  · rw [ite_eq_right (fun hs => he (Fin.ext hs.2.symm))]
    exact (h p).miss fun hh => he hh.2

theorem FiberTable.keep {ok : ℕ → Prop} {point : ℕ → Fin n} {σ : State}
    (h : FiberTable ok point key m σ) {j : ℕ}
    (he : σ.arrays 26 (point m).1 = ((j + 1 : ℕ) : ℤ)) (hle : key m ≤ key j) :
    FiberTable ok point key (m + 1) σ := by
  intro p
  by_cases hp : point m = p
  · subst p
    exact (h _).keep he hle
  · exact (h p).miss fun hh => hp hh.2

variable [NeZero d] (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r : ℕ)

def regionVec (d r j : ℕ) : Fin d → ℤ := boxVec (c0B d * r) j

def RegionHit (j : ℕ) : Prop := regionVec d r j ∈ QC s x r

noncomputable def regionPoint (j : ℕ) := orbitMap s x (regionVec d r j)

noncomputable def regionKey (j : ℕ) := piC s x r (regionVec d r j)

def RegionTable (σ : State) : Prop :=
  FiberTable (RegionHit s x r) (regionPoint s x r) (regionKey s x r)
    ((2 * (c0B d * r) + 1) ^ d) σ

variable {s x r}

theorem RegionTable.spec {σ : State} (h : RegionTable s x r σ) (hx : DefectFree s x (aB d * r))
    (hr : 1 ≤ r) (p : Fin n) :
    (σ.arrays 26 p.1 = 0 ∧ p ∉ EC s x r) ∨
    (p ∈ EC s x r ∧ ∃ j < (2 * (c0B d * r) + 1) ^ d, σ.arrays 26 p.1 = ((j + 1 : ℕ) : ℤ) ∧
      regionVec d r j ∈ QS s x r ∧ orbitMap s x (regionVec d r j) = p) := by
  classical
  rcases h p with ⟨he, hn⟩ | ⟨j, hj, he, ⟨hh, hp⟩, hm⟩
  · refine Or.inl ⟨he, fun hmem => ?_⟩
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 hmem
    obtain ⟨k, hk, rfl⟩ := exists_boxVec (mem_box.2 (nrm_le_of_mem_QC hz))
    exact hn k hk ⟨hz, hz'⟩
  · refine Or.inr ⟨Finset.mem_image.2 ⟨_, hh, hp⟩, j, hj, he,
      mem_QS_of_maximum hx hr hh ?_, hp⟩
    intro w hw he'
    obtain ⟨k, hk, rfl⟩ := exists_boxVec (mem_box.2 (nrm_le_of_mem_QC hw))
    exact hm k hk ⟨hw, he'.trans hp⟩

end B0180.Ram
