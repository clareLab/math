module

public import B0025.Thresholds

@[expose] public section

namespace B0025
open Finset B0023 B0023.Statements B0025.Statements

variable {M N : ℕ}

def SeparatedAt (p : Ex M N × Ex M N) (j : Fin M) : Prop :=
  p.1.2 = false → p.2.2 = true → (p.1.1 j : ℕ) < p.2.1 j

def pairs (s : Sample Unit (Ex M N)) : Sample Unit (Ex M N × Ex M N) := fun i => s i ×ˢ s i

def negatives (S : Finset (Ex M N)) : Finset (Ex M N) := S.filter fun z => z.2 = false

def height (j : Fin M) (z : Ex M N) : ℕ := (z.1 j : ℕ) + 1

def negSup (j : Fin M) (S : Finset (Ex M N)) : ℕ := (negatives S).sup (height j)

theorem negSup_le (j : Fin M) (S : Finset (Ex M N)) : negSup j S ≤ N :=
  Finset.sup_le fun z _ => (z.1 j).isLt

noncomputable def maxNeg (j : Fin M) (S : Finset (Ex M N)) : Finset (Ex M N) :=
  if h : (negatives S).Nonempty then {(exists_mem_eq_sup (negatives S) h (height j)).choose} else ∅

theorem maxNeg_subset (j : Fin M) (S : Finset (Ex M N)) : maxNeg j S ⊆ S := by
  intro z hz
  unfold maxNeg at hz
  split at hz
  · rename_i h
    rw [mem_singleton.mp hz]
    exact filter_subset _ _ (exists_mem_eq_sup (negatives S) h (height j)).choose_spec.1
  · simp at hz

theorem maxNeg_card (j : Fin M) (S : Finset (Ex M N)) : (maxNeg j S).card ≤ 1 := by
  unfold maxNeg
  split <;> simp

theorem negSup_congr {j : Fin M} {S U : Finset (Ex M N)} (kept : maxNeg j S ⊆ U) (sub : U ⊆ S) :
    negSup j U = negSup j S := by
  unfold negSup
  apply le_antisymm (sup_mono (filter_subset_filter _ sub))
  change (negatives S).sup (height j) ≤ (negatives U).sup (height j)
  by_cases h : (negatives S).Nonempty
  · have spec := (exists_mem_eq_sup (negatives S) h (height j)).choose_spec
    have mem : (exists_mem_eq_sup (negatives S) h (height j)).choose ∈ U :=
      kept (by simp [maxNeg, h])
    rw [spec.2]
    exact le_sup (mem_filter.mpr ⟨mem, (mem_filter.mp spec.1).2⟩)
  · rw [not_nonempty_iff_eq_empty.mp h, sup_empty]
    exact Nat.zero_le _

theorem negSup_fits {j : Fin M} {S : Finset (Ex M N)}
    (sep : ∀ a ∈ S, ∀ b ∈ S, SeparatedAt (a, b) j) :
    ∀ z ∈ S, cut j (negSup j S) z.1 = z.2 := by
  intro z hz
  cases hz2 : z.2 with
  | false =>
    have : height j z ≤ negSup j S := le_sup (mem_filter.mpr ⟨hz, hz2⟩)
    rw [cut_false]
    unfold height at this
    omega
  | true =>
    have : negSup j S ≤ z.1 j := Finset.sup_le fun a ha => by
      obtain ⟨ha, ha2⟩ := mem_filter.mp ha
      have : (a.1 j : ℕ) < z.1 j := sep a ha z hz ha2 hz2
      unfold height
      omega
    exact cut_true.mpr this

theorem exists_separatedAt {s : Sample Unit (Ex M N)} (h : ∃ f, Agrees fits s f) :
    ∃ c, Agrees SeparatedAt (pairs s) c := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨j, t, -, e⟩ := (f ()).2
  refine ⟨fun _ => j, fun i p hp na pb => ?_⟩
  cases i
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  have fa : cut j t p.1.1 = p.1.2 := by rw [← e]; exact hf () p.1 ha
  have fb : cut j t p.2.1 = p.2.2 := by rw [← e]; exact hf () p.2 hb
  rw [na, cut_false] at fa
  rw [pb, cut_true] at fb
  show (p.1.1 j : ℕ) < p.2.1 j
  omega

theorem upper (hM : 0 < M) :
    Nonempty (Compression Unit (fits (M := M) (N := N)) (2 * (M / 2) + 1)) := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨B⟩ := (single_iff M (M / 2)).mpr le_rfl
  obtain ⟨C⟩ := of_scheme B (SeparatedAt (M := M) (N := N))
  let pick (s : Sample Unit (Ex M N)) : Fin M := C.out (pairs s) ()
  let keepSet (s : Sample Unit (Ex M N)) (i : Unit) : Finset (Ex M N) :=
    (C.keep (pairs s) i).biUnion (fun p => {p.1, p.2}) ∪ maxNeg (pick s) (s i)
  refine ⟨⟨keepSet, fun s _ => Thresholds.of (pick s) (negSup (pick s) (s ())) (negSup_le _ _),
    ?_, ?_, ?_, ?_⟩⟩
  · intro s h i z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨p, hp, hz⟩ := mem_biUnion.mp hz
      have := mem_product.mp (C.subset _ (exists_separatedAt h) i hp)
      rcases mem_insert.mp hz with rfl | hz
      · exact this.1
      · rw [mem_singleton.mp hz]
        exact this.2
    · exact maxNeg_subset _ _ hz
  · intro s h i z hz
    cases i
    have sep : ∀ a ∈ s (), ∀ b ∈ s (), SeparatedAt (a, b) (pick s) := fun a ha b hb =>
      C.correct _ (exists_separatedAt h) () (a, b) (mem_product.mpr ⟨ha, hb⟩)
    exact fits_of.mpr (negSup_fits sep z hz)
  · intro s t h kept sub
    have same : pick s = pick t := by
      have e := C.stays (pairs s) (pairs t) (exists_separatedAt h) ?_
        (fun i => product_subset_product (sub i) (sub i))
      · exact congrFun e ()
      intro i p hp
      have h1 : p.1 ∈ keepSet s i :=
        mem_union_left _ (mem_biUnion.mpr ⟨p, hp, mem_insert_self _ _⟩)
      have h2 : p.2 ∈ keepSet s i :=
        mem_union_left _ (mem_biUnion.mpr ⟨p, hp, mem_insert_of_mem (mem_singleton_self _)⟩)
      exact mem_product.mpr ⟨kept i h1, kept i h2⟩
    have thr : negSup (pick t) (t ()) = negSup (pick s) (s ()) := by
      rw [← same]
      exact negSup_congr (fun z hz => kept () (mem_union_right _ hz)) (sub ())
    funext i
    apply Thresholds.ext
    simp only [Thresholds.of_val]
    rw [thr, same]
  · intro s h
    have hc := C.bound _ (exists_separatedAt h)
    rw [Fintype.sum_unique] at hc ⊢
    calc (keepSet s default).card
        ≤ ((C.keep (pairs s) default).biUnion fun p => {p.1, p.2}).card
          + (maxNeg (pick s) (s default)).card := card_union_le _ _
      _ ≤ (C.keep (pairs s) default).card * 2 + 1 :=
          Nat.add_le_add (card_biUnion_le_card_mul _ _ _ fun p _ =>
            (card_insert_le _ _).trans (by simp)) (maxNeg_card _ _)
      _ ≤ 2 * (M / 2) + 1 := by omega

end B0025
