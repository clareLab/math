module

public import B0151.Reduction.LinearCode
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace B0151

open B0040

theorem primrec_listFilter {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α → β → Prop} [∀ a b, Decidable (p a b)] (hf : Primrec f) (hp : PrimrecRel p) :
    Primrec fun a => (f a).filter fun b => decide (p a b) := by
  refine (Primrec.listFilterMap (g := fun a b => if p a b then some b else none) hf
    (Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq ?_
  intro a
  rw [← List.filterMap_eq_filter]
  apply List.filterMap_congr
  intro b _
  simp [Option.guard]

def dedupStep (x : ℕ) (l : List ℕ) : List ℕ := if x ∈ l then l else x :: l

theorem dedup_eq_foldr (l : List ℕ) : l.dedup = l.foldr dedupStep [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, ← ih, dedupStep]
    by_cases h : x ∈ l
    · rw [List.dedup_cons_of_mem h]
      simp [List.mem_dedup, h]
    · rw [List.dedup_cons_of_notMem h]
      simp [List.mem_dedup, h]

theorem primrec_dedup : Primrec (List.dedup : List ℕ → List ℕ) := by
  have hm : PrimrecRel fun (x : ℕ) (l : List ℕ) => x ∈ l := by
    refine Primrec₂.primrecRel ((Primrec.list_any (f := fun p : ℕ × List ℕ => p.2)
      (p := fun p y => p.1 == y) Primrec.snd
        (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq ?_)
    rintro ⟨x, l⟩
    show (l.any fun y => x == y) = decide (x ∈ l)
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, decide_eq_true_eq]
    simp only [beq_iff_eq]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  refine (Primrec.list_foldr (f := id) (g := fun _ => ([] : List ℕ))
    (h := fun _ p => dedupStep p.1 p.2) Primrec.id (Primrec.const [])
    (Primrec.ite (hm.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)))).of_eq fun l => (dedup_eq_foldr l).symm

def entrySum (q : ℕ) (l : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((l.filter fun x => x.1 = v).map Prod.snd).sum % q

def normRowCode (q : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((l.map Prod.fst).dedup.map fun v => (v, entrySum q l v)).filter fun x => x.2 ≠ 0

theorem primrec_entrySum (q : ℕ) : Primrec₂ (entrySum q) := by
  have hf : Primrec fun p : List (ℕ × ℕ) × ℕ => p.1.filter fun x => decide (x.1 = p.2) :=
    primrec_listFilter (p := fun (a : List (ℕ × ℕ) × ℕ) (x : ℕ × ℕ) => x.1 = a.2) Primrec.fst
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  exact Primrec.nat_mod.comp (Primrec.list_sum (Primrec.list_map hf
    (Primrec.snd.comp Primrec.snd))) (Primrec.const q)

theorem primrec_normRowCode (q : ℕ) : Primrec (normRowCode q) := by
  have hd : Primrec fun l : List (ℕ × ℕ) => (l.map Prod.fst).dedup :=
    primrec_dedup.comp (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd))
  have hm : Primrec fun l : List (ℕ × ℕ) => (l.map Prod.fst).dedup.map fun v =>
      (v, entrySum q l v) :=
    Primrec.list_map hd (Primrec.pair Primrec.snd
      ((primrec_entrySum q).comp Primrec.fst Primrec.snd))
  exact primrec_listFilter (p := fun (_ : List (ℕ × ℕ)) (x : ℕ × ℕ) => x.2 ≠ 0) hm
    (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)).not

variable {q : ℕ} [NeZero q]

theorem sum_map_val (l : List (ZMod q)) : (l.map ZMod.val).sum % q = l.sum.val := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ZMod.val_add,
      Nat.add_mod, ih, Nat.mod_eq_of_lt (ZMod.val_lt a)]

theorem normRowCode_map {V : Type} [DecidableEq V] (κ : V → ℕ) (hκ : Function.Injective κ)
    (l : List (V × ZMod q)) :
    normRowCode q (l.map fun y => (κ y.1, y.2.val)) =
      (normRow l).map fun y => (κ y.1, y.2.val) := by
  have h1 : (l.map fun y => (κ y.1, y.2.val)).map Prod.fst = (l.map Prod.fst).map κ := by
    simp [List.map_map, Function.comp_def]
  have h3 : ∀ v, entrySum q (l.map fun y => (κ y.1, y.2.val)) (κ v) =
      (((l.filter fun x => x.1 = v).map Prod.snd).sum).val := by
    intro v
    rw [entrySum, List.filter_map, List.map_map, ← sum_map_val, List.map_map]
    have hf : List.filter ((fun x : ℕ × ℕ => decide (x.1 = κ v)) ∘
        fun y : V × ZMod q => (κ y.1, y.2.val)) l = List.filter (fun x => decide (x.1 = v)) l :=
      List.filter_congr fun y _ => by simp [hκ.eq_iff]
    rw [hf]
    rfl
  unfold normRowCode normRow
  rw [h1, List.dedup_map_of_injective hκ, List.map_map, List.filter_map, List.filter_map]
  have hp : ∀ v ∈ (l.map Prod.fst).dedup,
      ((fun x : ℕ × ℕ => decide (x.2 ≠ 0)) ∘ (fun v => (v, entrySum q
        (l.map fun y => (κ y.1, y.2.val)) v)) ∘ κ) v =
      ((fun x : V × ZMod q => decide (x.2 ≠ 0)) ∘ fun v =>
        (v, ((l.filter fun x => x.1 = v).map Prod.snd).sum)) v := by
    intro v _
    simp only [Function.comp_apply, h3, ne_eq, ZMod.val_eq_zero]
  rw [List.filter_congr hp, List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply, h3]

def normRowsCode (q : ℕ) (rows : List (ℕ × List (ℕ × ℕ) × ℕ)) :
    List (ℕ × List (ℕ × ℕ) × ℕ) :=
  rows.map fun x => (x.1, normRowCode q x.2.1, x.2.2)

theorem primrec_normRowsCode (q : ℕ) : Primrec (normRowsCode q) :=
  Primrec.list_map Primrec.id (Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.pair ((primrec_normRowCode q).comp (Primrec.fst.comp (Primrec.snd.comp
      Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

def representsOfRaw (V R : Type) [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (raw : R → List (V × ZMod q)) (rhs : R → ZMod q) (κV : V → ℕ) (hV : Function.Injective κV)
    (κR : R → ℕ) (hR : Function.Injective κR) (lV : List ℕ) (hlV : ∀ x, x ∈ lV ↔ ∃ v, κV v = x)
    (lR : List (ℕ × List (ℕ × ℕ) × ℕ))
    (hlR : ∀ x, x ∈ lR ↔ ∃ r, (κR r, (raw r).map (fun y => (κV y.1, y.2.val)), (rhs r).val) = x) :
    SystemCode.Represents (lV, normRowsCode q lR) (LinSys.ofRaw V R raw rhs) where
  ev := κV
  ev_injective := hV
  mem_vars := hlV
  er := κR
  er_injective := hR
  mem_rows x := by
    show x ∈ normRowsCode q lR ↔ ∃ r, (κR r, (normRow (raw r)).map _, (rhs r).val) = x
    simp only [normRowsCode, List.mem_map, hlR]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r, by rw [normRowCode_map κV hV]; rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨_, ⟨r, rfl⟩, by rw [normRowCode_map κV hV]; rfl⟩

end B0151
