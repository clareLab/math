module

public import B0025.Thresholds

@[expose] public section

namespace B0032
open Finset B0023.Statements B0025.Statements B0025

variable {M N N' : ℕ}

def widen (le : N ≤ N') : Ex M N ↪ Ex M N' where
  toFun z := (fun i => Fin.castLE le (z.1 i), z.2)
  inj' := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, rfl⟩ := h
    congr 1
    funext i
    have h := congrArg Fin.val (congrFun hx i)
    exact Fin.ext h

@[simp] theorem widen_apply (le : N ≤ N') (z : Ex M N) :
    widen le z = (fun i => Fin.castLE le (z.1 i), z.2) := rfl

def shrink (le : N ≤ N') (h : Thresholds M N') : Thresholds M N :=
  (⟨fun x => h.1 (fun i => Fin.castLE le (x i)), by
    obtain ⟨j, t, -, e⟩ := h.2
    refine ⟨j, min t N, min_le_right _ _, ?_⟩
    funext x
    rw [e]
    have := (x j).isLt
    simp only [cut, Fin.val_castLE, decide_eq_decide]
    constructor <;> intro <;> omega⟩ :
    {f : (Fin M → Fin N) → Bool // ∃ j t, t ≤ N ∧ f = cut j t})

theorem scheme_restrict (le : N ≤ N') {k : ℕ} (C : HasScheme M N' k) : HasScheme M N k := by
  obtain ⟨C⟩ := C
  let img (s : Sample Unit (Ex M N)) : Sample Unit (Ex M N') := fun i => (s i).map (widen le)
  have real {s : Sample Unit (Ex M N)} (h : ∃ f, Agrees fits s f) :
      ∃ f, Agrees fits (img s) f := by
    obtain ⟨f, hf⟩ := h
    obtain ⟨j, t, ht, e⟩ := (f ()).2
    refine ⟨fun _ => Thresholds.of j t (ht.trans le), fun i z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    cases i
    have fy : (f ()).1 y.1 = y.2 := hf () y hy
    rw [e] at fy
    exact fy
  refine ⟨⟨fun s i => (s i).filter fun z => widen le z ∈ C.keep (img s) i,
    fun s i => shrink le (C.out (img s) i), fun s _ i => filter_subset _ _,
    fun s h i z hz => C.correct (img s) (real h) i (widen le z) (mem_map_of_mem _ hz),
    fun s t h kept sub => ?_, fun s h => ?_⟩⟩
  · have e : C.out (img s) = C.out (img t) := by
      refine C.stays _ _ (real h) (fun i w hw => ?_) (fun i => map_subset_map.mpr (sub i))
      obtain ⟨z, hz, rfl⟩ := mem_map.mp (C.subset _ (real h) i hw)
      exact mem_map_of_mem _ (kept i (mem_filter.mpr ⟨hz, hw⟩))
    show (fun i => shrink le (C.out (img s) i)) = (fun i => shrink le (C.out (img t) i))
    rw [e]
  · refine le_trans (sum_le_sum fun i _ => ?_) (C.bound _ (real h))
    calc ((s i).filter fun z => widen le z ∈ C.keep (img s) i).card
        = (((s i).filter fun z => widen le z ∈ C.keep (img s) i).map (widen le)).card :=
          (card_map _).symm
      _ ≤ (C.keep (img s) i).card := card_le_card fun w hw => by
          obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
          exact (mem_filter.mp hz).2

end B0032
