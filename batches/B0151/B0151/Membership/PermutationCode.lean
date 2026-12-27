module

public import B0151.Membership.FiniteSolution
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace B0151

def permCodeApply (k : ℕ) (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0 % k

def isPermCode (k : ℕ) (l : List ℕ) : Bool :=
  (List.range k).all fun i => (List.range k).all fun i' =>
    decide (permCodeApply k l i = permCodeApply k l i' → i = i')

def powCheck (k : ℕ) (l : List ℕ) (n : ℕ) : Bool :=
  (List.range k).all fun i => decide ((permCodeApply k l)^[n] i = i)

def commCheck (k : ℕ) (l l' : List ℕ) : Bool :=
  (List.range k).all fun i =>
    decide (permCodeApply k l (permCodeApply k l' i) = permCodeApply k l' (permCodeApply k l i))

def productCheck (k : ℕ) (lx ly lz lj : List ℕ) (c : ℕ) : Bool :=
  (List.range k).all fun i => decide
    (permCodeApply k lx (permCodeApply k ly (permCodeApply k lz i)) = (permCodeApply k lj)^[c] i)

theorem isPermCode_iff {k : ℕ} {l : List ℕ} : isPermCode k l = true ↔
    ∀ i < k, ∀ i' < k, permCodeApply k l i = permCodeApply k l i' → i = i' := by
  simp only [isPermCode, List.all_eq_true, List.mem_range, decide_eq_true_eq]

theorem permCodeApply_lt {k : ℕ} (l : List ℕ) {i : ℕ} (hi : i < k) : permCodeApply k l i < k :=
  Nat.mod_lt _ (by omega)

noncomputable def permOfCode (k : ℕ) (l : List ℕ) (hl : isPermCode k l = true) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun i => ⟨permCodeApply k l i, permCodeApply_lt l i.2⟩)
    (Finite.injective_iff_bijective.mp fun i i' h =>
      Fin.ext (isPermCode_iff.mp hl i i.2 i' i'.2 (congrArg Fin.val h)))

variable {k : ℕ}

theorem val_permOfCode {l : List ℕ} (hl : isPermCode k l = true) (i : Fin k) :
    (permOfCode k l hl i : ℕ) = permCodeApply k l i := rfl

theorem val_pow_permOfCode {l : List ℕ} (hl : isPermCode k l = true) (n : ℕ) :
    ∀ i : Fin k, ((permOfCode k l hl ^ n) i : ℕ) = (permCodeApply k l)^[n] i := by
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro i
    rw [pow_succ, Equiv.Perm.mul_apply, Function.iterate_succ_apply, ih, val_permOfCode]

theorem perm_eq_iff {σ τ : Equiv.Perm (Fin k)} : σ = τ ↔ ∀ i : Fin k, (σ i : ℕ) = τ i :=
  ⟨fun h _ => h ▸ rfl, fun h => Equiv.ext fun i => Fin.ext (h i)⟩

theorem powCheck_iff {l : List ℕ} (hl : isPermCode k l = true) (n : ℕ) :
    powCheck k l n = true ↔ permOfCode k l hl ^ n = 1 := by
  rw [perm_eq_iff]
  simp only [powCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    val_pow_permOfCode, Equiv.Perm.one_apply]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

theorem commCheck_iff {l l' : List ℕ} (hl : isPermCode k l = true)
    (hl' : isPermCode k l' = true) :
    commCheck k l l' = true ↔ Commute (permOfCode k l hl) (permOfCode k l' hl') := by
  rw [commute_iff_eq, perm_eq_iff]
  simp only [commCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Equiv.Perm.mul_apply, val_permOfCode]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

theorem productCheck_iff {lx ly lz lj : List ℕ} (hx : isPermCode k lx = true)
    (hy : isPermCode k ly = true) (hz : isPermCode k lz = true) (hj : isPermCode k lj = true)
    (c : ℕ) : productCheck k lx ly lz lj c = true ↔
      permOfCode k lx hx * permOfCode k ly hy * permOfCode k lz hz = permOfCode k lj hj ^ c := by
  rw [perm_eq_iff]
  simp only [productCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Equiv.Perm.mul_apply, val_permOfCode, val_pow_permOfCode]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

def codeOfPerm (σ : Equiv.Perm (Fin k)) : List ℕ :=
  (List.range k).map fun i => if h : i < k then (σ ⟨i, h⟩ : ℕ) else 0

theorem permCodeApply_codeOfPerm (σ : Equiv.Perm (Fin k)) {i : ℕ} (hi : i < k) :
    permCodeApply k (codeOfPerm σ) i = σ ⟨i, hi⟩ := by
  have e : (codeOfPerm σ).getD i 0 = σ ⟨i, hi⟩ := by
    simp [codeOfPerm, List.getD_eq_getElem?_getD, hi]
  rw [permCodeApply, e, Nat.mod_eq_of_lt (σ ⟨i, hi⟩).2]

theorem isPermCode_codeOfPerm (σ : Equiv.Perm (Fin k)) : isPermCode k (codeOfPerm σ) = true :=
  isPermCode_iff.mpr fun i hi i' hi' h => by
    rw [permCodeApply_codeOfPerm σ hi, permCodeApply_codeOfPerm σ hi'] at h
    exact congrArg Fin.val (σ.injective (Fin.ext h))

theorem permOfCode_codeOfPerm (σ : Equiv.Perm (Fin k)) {h : isPermCode k (codeOfPerm σ) = true} :
    permOfCode k (codeOfPerm σ) h = σ := by
  rw [perm_eq_iff]
  intro i
  rw [val_permOfCode, permCodeApply_codeOfPerm σ i.2]

theorem primrec_permCodeApply {α : Type} [Primcodable α] {k : α → ℕ} {l : α → List ℕ}
    {i : α → ℕ} (hk : Primrec k) (hl : Primrec l) (hi : Primrec i) :
    Primrec fun a => permCodeApply (k a) (l a) (i a) :=
  Primrec.nat_mod.comp ((Primrec.list_getD 0).comp hl hi) hk

theorem primrec_isPermCode {α : Type} [Primcodable α] {k : α → ℕ} {l : α → List ℕ}
    (hk : Primrec k) (hl : Primrec l) : Primrec fun a => isPermCode (k a) (l a) := by
  have k2 : Primrec fun r : (α × ℕ) × ℕ => k r.1.1 := hk.comp (Primrec.fst.comp Primrec.fst)
  have l2 : Primrec fun r : (α × ℕ) × ℕ => l r.1.1 := hl.comp (Primrec.fst.comp Primrec.fst)
  have hp : PrimrecPred fun r : (α × ℕ) × ℕ =>
      permCodeApply (k r.1.1) (l r.1.1) r.1.2 = permCodeApply (k r.1.1) (l r.1.1) r.2 →
        r.1.2 = r.2 :=
    ((Primrec.eq.comp (primrec_permCodeApply k2 l2 (Primrec.snd.comp Primrec.fst))
      (primrec_permCodeApply k2 l2 Primrec.snd)).not.or
      (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).of_eq
      fun _ => imp_iff_not_or.symm
  exact Primrec.list_all (Primrec.list_range.comp hk)
    (Primrec.list_all (Primrec.list_range.comp (hk.comp Primrec.fst)) hp.decide)

theorem primrec_powCheck {α : Type} [Primcodable α] {k : α → ℕ} {l : α → List ℕ}
    {n : α → ℕ} (hk : Primrec k) (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a => powCheck (k a) (l a) (n a) :=
  Primrec.list_all (Primrec.list_range.comp hk)
    (Primrec.eq.comp (Primrec.nat_iterate (f := fun q : α × ℕ => n q.1) (g := fun q => q.2)
      (h := fun q i => permCodeApply (k q.1) (l q.1) i) (hn.comp Primrec.fst) Primrec.snd
      (primrec_permCodeApply (hk.comp (Primrec.fst.comp Primrec.fst))
        (hl.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)) Primrec.snd).decide

theorem primrec_commCheck {α : Type} [Primcodable α] {k : α → ℕ} {l l' : α → List ℕ}
    (hk : Primrec k) (hl : Primrec l) (hl' : Primrec l') :
    Primrec fun a => commCheck (k a) (l a) (l' a) := by
  have k1 : Primrec fun q : α × ℕ => k q.1 := hk.comp Primrec.fst
  have a1 : Primrec fun q : α × ℕ => l q.1 := hl.comp Primrec.fst
  have b1 : Primrec fun q : α × ℕ => l' q.1 := hl'.comp Primrec.fst
  exact Primrec.list_all (Primrec.list_range.comp hk)
    (Primrec.eq.comp (primrec_permCodeApply k1 a1 (primrec_permCodeApply k1 b1 Primrec.snd))
      (primrec_permCodeApply k1 b1 (primrec_permCodeApply k1 a1 Primrec.snd))).decide

theorem primrec_productCheck {α : Type} [Primcodable α] {k : α → ℕ}
    {lx ly lz lj : α → List ℕ} {c : α → ℕ} (hk : Primrec k) (hx : Primrec lx)
    (hy : Primrec ly) (hz : Primrec lz) (hj : Primrec lj) (hc : Primrec c) :
    Primrec fun a => productCheck (k a) (lx a) (ly a) (lz a) (lj a) (c a) := by
  have k1 : Primrec fun q : α × ℕ => k q.1 := hk.comp Primrec.fst
  have x1 : Primrec fun q : α × ℕ => lx q.1 := hx.comp Primrec.fst
  have y1 : Primrec fun q : α × ℕ => ly q.1 := hy.comp Primrec.fst
  have z1 : Primrec fun q : α × ℕ => lz q.1 := hz.comp Primrec.fst
  exact Primrec.list_all (Primrec.list_range.comp hk)
    (Primrec.eq.comp (primrec_permCodeApply k1 x1 (primrec_permCodeApply k1 y1
      (primrec_permCodeApply k1 z1 Primrec.snd)))
      (Primrec.nat_iterate (f := fun q : α × ℕ => c q.1) (g := fun q => q.2)
        (h := fun q i => permCodeApply (k q.1) (lj q.1) i) (hc.comp Primrec.fst) Primrec.snd
        (primrec_permCodeApply (hk.comp (Primrec.fst.comp Primrec.fst))
          (hj.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))).decide

end B0151
