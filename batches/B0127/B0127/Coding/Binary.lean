module

public import B0060.Statements.Main
public import B0127.Coding.Isomorphism
public import B0127.Statements.Main
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace B0127

open B0060.Statements Primrec

universe u

section Dedup

variable {α : Type} [DecidableEq α]

def dedupList (L : List α) : List α :=
  L.foldr (fun a acc => if acc.idxOf a < acc.length then acc else a :: acc) []

theorem dedupList_cons (a : α) (L : List α) :
    dedupList (a :: L) =
      if (dedupList L).idxOf a < (dedupList L).length then dedupList L
        else a :: dedupList L := rfl

theorem mem_dedupList {L : List α} {x : α} : x ∈ dedupList L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons a L ih =>
    rw [dedupList_cons]
    split_ifs with h
    · rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact ih.mp (List.idxOf_lt_length_iff.mp h)
        · exact hx
    · rw [List.mem_cons, List.mem_cons, ih]

theorem nodup_dedupList (L : List α) : (dedupList L).Nodup := by
  induction L with
  | nil => simp [dedupList]
  | cons a L ih =>
    rw [dedupList_cons]
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun hm => h (List.idxOf_lt_length_iff.mpr hm), ih⟩

variable [Primcodable α]

theorem primrec_dedupList : Primrec (dedupList : List α → List α) := by
  have h : Primrec₂ fun (_ : List α) (p : α × List α) =>
      if p.2.idxOf p.1 < p.2.length then p.2 else p.1 :: p.2 :=
    Primrec.ite (PrimrecRel.comp Primrec.nat_lt
      (list_idxOf.comp (fst.comp snd) (snd.comp snd)) (list_length.comp (snd.comp snd)))
      (snd.comp snd) (list_cons.comp (fst.comp snd) (snd.comp snd))
  exact (list_foldr Primrec.id (const []) h).of_eq fun L => rfl

end Dedup

section Code

variable {α : Type} [DecidableEq α]

def idxPairs (M : List α) (R : List (α × α)) : List (List ℕ) :=
  R.map fun q => [M.idxOf q.1, M.idxOf q.2]

def binaryCode (L : List α) (R₀ R₁ R₂ R₃ R₄ : List (α × α)) : Statements.StructCode :=
  ⟨(dedupList L).length, [(2, idxPairs (dedupList L) R₀), (2, idxPairs (dedupList L) R₁),
    (2, idxPairs (dedupList L) R₂), (2, idxPairs (dedupList L) R₃),
    (2, idxPairs (dedupList L) R₄)]⟩

theorem binaryCode_isBinaryFive (L : List α) (R₀ R₁ R₂ R₃ R₄ : List (α × α)) :
    (binaryCode L R₀ R₁ R₂ R₃ R₄).IsBinaryFive := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [binaryCode, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem binaryCode_arityAtMostTwo (L : List α) (R₀ R₁ R₂ R₃ R₄ : List (α × α)) :
    (binaryCode L R₀ R₁ R₂ R₃ R₄).ArityAtMostTwo := fun r hr =>
  ((binaryCode_isBinaryFive L R₀ R₁ R₂ R₃ R₄).2 r hr).le

theorem mem_idxPairs {M : List α} {R : List (α × α)} {a b : α} (ha : a ∈ M)
    (hb : b ∈ M) : [M.idxOf a, M.idxOf b] ∈ idxPairs M R ↔ (a, b) ∈ R := by
  simp only [idxPairs, List.mem_map, List.cons.injEq, and_true]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    have hq1 : q.1 ∈ M := List.idxOf_lt_length_iff.mp (h1 ▸ List.idxOf_lt_length_iff.mpr ha)
    have hq2 : q.2 ∈ M := List.idxOf_lt_length_iff.mp (h2 ▸ List.idxOf_lt_length_iff.mpr hb)
    have e1 : q.1 = a := (List.idxOf_inj hq1).mp h1
    have e2 : q.2 = b := (List.idxOf_inj hq2).mp h2
    rw [← e1, ← e2]
    exact hq
  · intro h
    exact ⟨(a, b), h, rfl, rfl⟩

section Enumeration

variable {β : Type*} (enc : β → α)

noncomputable def listEquiv (henc : Function.Injective enc) (L : List α)
    (hL : ∀ x, x ∈ L ↔ ∃ a, enc a = x) : β ≃ Fin (dedupList L).length :=
  Equiv.ofBijective
    (fun a => ⟨(dedupList L).idxOf (enc a),
      List.idxOf_lt_length_iff.mpr (mem_dedupList.mpr ((hL _).mpr ⟨a, rfl⟩))⟩)
    (by
      refine ⟨fun a b h => henc ?_, fun i => ?_⟩
      · have h1 := congrArg Fin.val h
        exact (List.idxOf_inj (mem_dedupList.mpr ((hL _).mpr ⟨a, rfl⟩))).mp h1
      · obtain ⟨a, ha⟩ := (hL _).mp (mem_dedupList.mp (List.getElem_mem i.isLt))
        refine ⟨a, Fin.ext ?_⟩
        simp only [ha]
        exact (nodup_dedupList L).idxOf_getElem _ _)

theorem listEquiv_val (henc : Function.Injective enc) (L : List α)
    (hL : ∀ x, x ∈ L ↔ ∃ a, enc a = x) (a : β) :
    (listEquiv enc henc L hL a : ℕ) = (dedupList L).idxOf (enc a) := rfl

theorem enc_listEquiv_symm (henc : Function.Injective enc) (L : List α)
    (hL : ∀ x, x ∈ L ↔ ∃ a, enc a = x) (i : Fin (dedupList L).length) :
    enc ((listEquiv enc henc L hL).symm i) = (dedupList L)[(i : ℕ)]'i.isLt := by
  set a := (listEquiv enc henc L hL).symm i
  have h1 : listEquiv enc henc L hL a = i := Equiv.apply_symm_apply _ _
  have h2 : (dedupList L).idxOf (enc a) = i := congrArg Fin.val h1
  have hm : enc a ∈ dedupList L := mem_dedupList.mpr ((hL _).mpr ⟨a, rfl⟩)
  exact (List.idxOf_inj hm).mp (h2.trans ((nodup_dedupList L).idxOf_getElem _ _).symm)

end Enumeration

variable (A : Struct B0060.Statements.BI.σ₀) (enc : A.Dom → α)

theorem hasGadgetCode_binaryCode_iff (henc : Function.Injective enc) (L : List α)
    (hL : ∀ x, x ∈ L ↔ ∃ a, enc a = x) (R₀ R₁ R₂ R₃ R₄ : List (α × α))
    (h₀ : ∀ a b, (enc a, enc b) ∈ R₀ ↔ ![a, b] ∈ A.rel 0)
    (h₁ : ∀ a b, (enc a, enc b) ∈ R₁ ↔ ![a, b] ∈ A.rel 1)
    (h₂ : ∀ a b, (enc a, enc b) ∈ R₂ ↔ ![a, b] ∈ A.rel 2)
    (h₃ : ∀ a b, (enc a, enc b) ∈ R₃ ↔ ![a, b] ∈ A.rel 3)
    (h₄ : ∀ a b, (enc a, enc b) ∈ R₄ ↔ ![a, b] ∈ A.rel 4)
    (Q : Model.{u}) (orac : Bool) :
    Statements.HasGadgetCode Q orac (binaryCode L R₀ R₁ R₂ R₃ R₄) ↔ HasGadget Q orac A := by
  have hR : ∀ (j : Fin 5) (a b : A.Dom),
      (enc a, enc b) ∈ (![R₀, R₁, R₂, R₃, R₄] : Fin 5 → List (α × α)) j ↔ ![a, b] ∈ A.rel j := by
    intro j a b
    fin_cases j
    exacts [h₀ a b, h₁ a b, h₂ a b, h₃ a b, h₄ a b]
  have hmem : ∀ a, enc a ∈ dedupList L := fun a => mem_dedupList.mpr ((hL _).mpr ⟨a, rfl⟩)
  have key : ∀ (j : Fin 5) (s : Fin 2 → A.Dom),
      s ∈ A.rel j ↔ [(dedupList L).idxOf (enc (s 0)), (dedupList L).idxOf (enc (s 1))] ∈
        idxPairs (dedupList L) ((![R₀, R₁, R₂, R₃, R₄] : Fin 5 → List (α × α)) j) := by
    intro j s
    rw [mem_idxPairs (hmem _) (hmem _), hR]
    have hs : ![s 0, s 1] = s := by
      ext i
      fin_cases i <;> rfl
    rw [hs]
  unfold Statements.HasGadgetCode
  symm
  refine hasGadget_congr_arity (S := Fin 5) (ar := fun _ => 2)
    (ar' := fun R => ((binaryCode L R₀ R₁ R₂ R₃ R₄).rels.get R).1)
    (funext fun R => by fin_cases R <;> rfl) (listEquiv enc henc L hL) fun R s => ?_
  rw [key R s]
  fin_cases R <;> rfl

variable [Primcodable α]

theorem primrec_idxPairs : Primrec₂ (idxPairs : List α → List (α × α) → List (List ℕ)) :=
  (list_map snd (list_cons.comp (list_idxOf.comp (fst.comp snd) (fst.comp fst))
    (list_cons.comp (list_idxOf.comp (snd.comp snd) (fst.comp fst)) (const []))).to₂).of_eq
    fun _ => rfl

theorem primrec_binaryCode {β : Type} [Primcodable β] {L : β → List α}
    {R₀ R₁ R₂ R₃ R₄ : β → List (α × α)} (hL : Primrec L) (h₀ : Primrec R₀) (h₁ : Primrec R₁)
    (h₂ : Primrec R₂) (h₃ : Primrec R₃) (h₄ : Primrec R₄) :
    Primrec fun b => binaryCode (L b) (R₀ b) (R₁ b) (R₂ b) (R₃ b) (R₄ b) := by
  have hM := primrec_dedupList.comp hL
  have hp : ∀ {R : β → List (α × α)}, Primrec R →
      Primrec fun b => (2, idxPairs (dedupList (L b)) (R b)) := fun hR =>
    Primrec.pair (const 2) (primrec_idxPairs.comp hM hR)
  refine (Primrec.of_equiv_symm (e := Statements.StructCode.equivProd)).comp
    (Primrec.pair (list_length.comp hM) (list_cons.comp (hp h₀) (list_cons.comp (hp h₁)
      (list_cons.comp (hp h₂) (list_cons.comp (hp h₃) (list_cons.comp (hp h₄)
        (const []))))))) |>.of_eq fun b => rfl

end Code

end B0127
