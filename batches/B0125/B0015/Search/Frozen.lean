module

public import B0015.Search.Frontier

@[expose] public section

namespace B0015.Search

open B0015.Statements Finset

variable {n d N b r : ℕ} {F : Formula (Fin n)} {guess : CNF → Assignment}

def FrozenOutside (f : CNF) (N b : ℕ) : Prop :=
  ∃ E : Finset ℕ, E ⊆ range N ∧ E.card ≤ b ∧
    ∀ x y, eval f x = true → eval f y = true → ∀ i ∈ range N, i ∉ E → x i = y i

def FrozenWithinRadius (guess : CNF → Assignment) (N b r : ℕ) : Prop :=
  ∀ f : CNF, Exact f → (f.flatten.map Prod.fst).toFinset = range N →
    Satisfiable f → FrozenOutside f N b →
      ∃ y, eval f y = true ∧ ((range N).filter fun i => guess f i ≠ y i).card ≤ r

theorem frozenOutside_number {A : Type} (e : (Fin n ⊕ A) ≃ Fin N)
    (G : Formula (Fin n ⊕ A)) (small : n ≤ b) (row : A → Bool)
    (fixed : ∀ y, accepts G y = true → ∀ j,
        y (.inr j) = row j) : FrozenOutside (number e G) N b := by
  let E := univ.image (fun i : Fin n => (e (.inl i)).val)
  have size : E.card ≤ n := card_image_le.trans_eq (by simp)
  refine ⟨E, ?_, size.trans small, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (e (.inl i)).isLt
  intro x y hx hy j hj outside
  rw [eval_number] at hx hy
  obtain ⟨i, hi⟩ := e.surjective ⟨j,mem_range.mp hj⟩
  have eq := congrArg Fin.val hi
  change (e i).val = j at eq
  cases i with
  | inl i => exact (outside (mem_image.mpr ⟨i,mem_univ _,eq⟩)).elim
  | inr i =>
    rw [← eq]
    exact (fixed _ hx i).trans (fixed _ hy i).symm

theorem keeps_iff {drop : Pruner n d} :
    KeepsLive F drop ↔ ∀ T k t, Live F k (T t) → (∀ u, Live F k (T u) → u = t) →
      t ≠ drop T k := by
  constructor
  · intro safe T k t live only
    obtain ⟨u, ne, good⟩ := safe T k ⟨t,live⟩
    exact (only u good) ▸ ne
  · intro avoid T k live
    obtain ⟨t, good⟩ := live
    by_contra no
    have sole (u : Tag d) (hu : Live F k (T u)) : u = drop T k :=
      by_contra fun ne => no ⟨u,ne,hu⟩
    exact avoid T k t good (fun u hu => (sole u hu).trans (sole t good).symm) (sole t good)

end B0015.Search
