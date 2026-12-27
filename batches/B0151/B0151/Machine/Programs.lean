module

public import B0151.Machine.RegisterProgram
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0151

namespace RegisterProgram

open Function

theorem exec_iff_of {p : RegisterProgram} {σ τ₀ : ℕ → ℕ} (h : Exec p σ τ₀) (τ : ℕ → ℕ) :
    Exec p σ τ ↔ τ = τ₀ :=
  ⟨fun h' => h'.determ h, fun e => e ▸ h⟩

def skip (r : ℕ) : RegisterProgram := seq (increment r) (decrement r)

theorem exec_skip (r : ℕ) (σ : ℕ → ℕ) : Exec (skip r) σ σ := by
  refine Exec.seq (Exec.increment r σ) ?_
  have := Exec.decrement r (update σ r (σ r + 1))
  simpa using this

theorem exec_while_of_sequence {r : ℕ} {p : RegisterProgram} (G : ℕ → ℕ → ℕ) (N : ℕ)
    {σ τ : ℕ → ℕ} (h0 : G 0 = σ) (hN : G N = τ) (hz : G N r = 0) (hnz : ∀ j < N, G j r ≠ 0)
    (hstep : ∀ j < N, Exec p (G j) (G (j + 1))) : Exec (whileNonzero r p) σ τ := by
  have key : ∀ i, i ≤ N → Exec (whileNonzero r p) (G (N - i)) (G N) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact Exec.whileZero hz
    | succ i ih =>
      intro hi
      have h1 : N - (i + 1) < N := by omega
      have e : N - (i + 1) + 1 = N - i := by omega
      exact Exec.whileStep (hnz _ h1) (e ▸ hstep _ h1) (ih (by omega))
  have := key N le_rfl
  rwa [Nat.sub_self, h0, hN] at this

def clear (r : ℕ) : RegisterProgram := whileNonzero r (decrement r)

theorem exec_clear (r : ℕ) (σ : ℕ → ℕ) : Exec (clear r) σ (update σ r 0) :=
  exec_while_of_sequence (fun j => update σ r (σ r - j)) (σ r) (by simp) (by simp) (by simp)
    (fun j hj => by simp only [update_self]; omega)
    (fun j _ => by simp only [exec_decrement, update_self, update_idem, Nat.sub_sub])

def transfer (s d : ℕ) : RegisterProgram := whileNonzero s (seq (decrement s) (increment d))

theorem exec_transfer {s d : ℕ} (h : s ≠ d) (σ : ℕ → ℕ) :
    Exec (transfer s d) σ (update (update σ d (σ d + σ s)) s 0) :=
  exec_while_of_sequence (fun j => update (update σ d (σ d + j)) s (σ s - j)) (σ s)
    (by simp) (by simp) (by simp) (fun j hj => by simp only [update_self]; omega)
    (fun j _ => by
      refine Exec.seq (Exec.decrement s _) ?_
      convert Exec.increment d _ using 1
      funext t
      simp only [update_apply]
      split_ifs <;> subst_vars <;> omega)

def copy (s d t : ℕ) : RegisterProgram :=
  seq (whileNonzero s (seq (decrement s) (seq (increment d) (increment t)))) (transfer t s)

theorem exec_copy {s d t : ℕ} (hsd : s ≠ d) (hst : s ≠ t) (hdt : d ≠ t) (σ : ℕ → ℕ)
    (ht : σ t = 0) : Exec (copy s d t) σ (update σ d (σ d + σ s)) := by
  unfold copy
  have h1 : Exec (whileNonzero s (seq (decrement s) (seq (increment d) (increment t)))) σ
      (update (update (update σ d (σ d + σ s)) t (σ s)) s 0) :=
    exec_while_of_sequence (fun j => update (update (update σ d (σ d + j)) t j) s (σ s - j))
      (σ s) (by
        funext u
        simp only [update_apply]
        split_ifs <;> subst_vars <;> omega) (by simp) (by simp)
      (fun j hj => by simp only [update_self]; omega)
      (fun j _ => by
        refine Exec.seq (Exec.decrement s _) (Exec.seq (Exec.increment d _) ?_)
        convert Exec.increment t _ using 1
        funext u
        simp only [update_apply]
        split_ifs <;> subst_vars <;> omega)
  have h2 := exec_transfer (Ne.symm hst) (update (update (update σ d (σ d + σ s)) t (σ s)) s 0)
  convert Exec.seq h1 h2 using 1
  funext u
  simp only [update_apply]
  split_ifs <;> subst_vars <;> omega

def seqUpTo (r : ℕ) (P : ℕ → RegisterProgram) : ℕ → RegisterProgram
  | 0 => skip r
  | j + 1 => seq (seqUpTo r P j) (P j)

theorem exec_seqUpTo {r : ℕ} {P : ℕ → RegisterProgram} (G : ℕ → ℕ → ℕ) :
    ∀ N, (∀ j < N, Exec (P j) (G j) (G (j + 1))) → Exec (seqUpTo r P N) (G 0) (G N)
  | 0, _ => exec_skip r (G 0)
  | N + 1, h => Exec.seq (exec_seqUpTo G N fun j hj => h j (by omega)) (h N (by omega))

def TotalComputes {n : ℕ} (f : List.Vector ℕ n → ℕ)
    (build : (Fin n → ℕ) → ℕ → ℕ → RegisterProgram) (s : ℕ) : Prop :=
  ∀ (ι : Fin n → ℕ) (o b : ℕ), (∀ i, ι i < b) → o < b → (∀ i, ι i ≠ o) →
    ∀ σ : ℕ → ℕ, σ o = 0 → (∀ r, b ≤ r → r < b + s → σ r = 0) →
      Exec (build ι o b) σ (update σ o (f (List.Vector.ofFn fun i => σ (ι i))))

theorem TotalComputes.mono {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {build : (Fin n → ℕ) → ℕ → ℕ → RegisterProgram} {s s' : ℕ} (h : TotalComputes f build s)
    (hs : s ≤ s') : TotalComputes f build s' :=
  fun ι o b h1 h2 h3 σ h4 h5 => h ι o b h1 h2 h3 σ h4 fun r hr hr' => h5 r hr (by omega)

theorem totalComputes_zero :
    TotalComputes (fun _ : List.Vector ℕ 0 => 0) (fun _ o _ => skip o) 0 := by
  intro ι o b _ _ _ σ ho _
  show Exec (skip o) σ (update σ o 0)
  rw [update_eq_self_iff.mpr ho.symm]
  exact exec_skip o σ

theorem totalComputes_succ :
    TotalComputes (fun v : List.Vector ℕ 1 => Nat.succ v.head)
      (fun ι o b => seq (copy (ι 0) o b) (increment o)) 1 := by
  intro ι o b hι ho hιo σ hσo hs
  show Exec (seq (copy (ι 0) o b) (increment o)) σ
    (update σ o (Nat.succ (List.Vector.ofFn fun i => σ (ι i)).head))
  have hb : σ b = 0 := hs b le_rfl (by omega)
  have h0 := hι 0
  refine Exec.seq (exec_copy (hιo 0) (by omega) (by omega) σ hb) ?_
  convert Exec.increment o _ using 1
  simp [hσo, List.Vector.head_ofFn]

theorem totalComputes_get {n : ℕ} (i : Fin n) :
    TotalComputes (fun v : List.Vector ℕ n => v.get i) (fun ι o b => copy (ι i) o b) 1 := by
  intro ι o b hι ho hιo σ hσo hs
  have hb : σ b = 0 := hs b le_rfl (by omega)
  have h0 := hι i
  show Exec (copy (ι i) o b) σ (update σ o ((List.Vector.ofFn fun i => σ (ι i)).get i))
  convert exec_copy (hιo i) (by omega) (by omega) σ hb using 1
  simp [hσo, List.Vector.get_ofFn]

def compProgram {m n : ℕ} (bf : (Fin n → ℕ) → ℕ → ℕ → RegisterProgram)
    (bg : Fin n → (Fin m → ℕ) → ℕ → ℕ → RegisterProgram) (ι : Fin m → ℕ) (o b : ℕ) :
    RegisterProgram :=
  seq (seq (seqUpTo o (fun j => if h : j < n then bg ⟨j, h⟩ ι (b + j) (b + n) else skip o) n)
      (bf (fun j => b + j) o (b + n)))
    (seqUpTo o (fun j => clear (b + j)) n)

theorem totalComputes_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ}
    {bf : (Fin n → ℕ) → ℕ → ℕ → RegisterProgram}
    {bg : Fin n → (Fin m → ℕ) → ℕ → ℕ → RegisterProgram} {sf s : ℕ}
    (hf : TotalComputes f bf sf) (hg : ∀ i, TotalComputes (g i) (bg i) s) :
    TotalComputes (fun a => f (List.Vector.ofFn fun i => g i a)) (compProgram bf bg)
      (n + max sf s) := by
  intro ι o b hι ho hιo σ hσo hs
  let v := List.Vector.ofFn fun i => σ (ι i)
  let gv : ℕ → ℕ := fun j => if h : j < n then g ⟨j, h⟩ v else 0
  let H : ℕ → ℕ → ℕ := fun j r => if b ≤ r ∧ r < b + j then gv (r - b) else σ r
  have hHout : ∀ j r, ¬ (b ≤ r ∧ r < b + j) → H j r = σ r := fun j r h => ite_eq_right h
  have hHin : ∀ j r, b ≤ r → r < b + j → H j r = gv (r - b) := fun j r h1 h2 => ite_eq_left ⟨h1, h2⟩
  have hH0 : H 0 = σ := funext fun r => hHout 0 r (by omega)
  have hvj : ∀ j, (List.Vector.ofFn fun i => H j (ι i)) = v := fun j => by
    congr 1
    funext i
    exact hHout j _ (by have := hι i; omega)
  have step1 : ∀ j < n, Exec (if h : j < n then bg ⟨j, h⟩ ι (b + j) (b + n) else skip o)
      (H j) (H (j + 1)) := by
    intro j hj
    rw [dite_eq_left hj]
    have hrun := hg ⟨j, hj⟩ ι (b + j) (b + n) (fun i => by have := hι i; omega) (by omega)
      (fun i => by have := hι i; omega) (H j)
      ((hHout j _ (by omega)).trans (hs _ (by omega) (by omega)))
      (fun r hr hr' => (hHout j r (by omega)).trans (hs r (by omega) (by omega)))
    have e : H (j + 1) =
        update (H j) (b + j) (g ⟨j, hj⟩ (List.Vector.ofFn fun i => H j (ι i))) := by
      rw [hvj]
      funext r
      by_cases hr : r = b + j
      · subst hr
        rw [update_self, hHin _ _ (by omega) (by omega), Nat.add_sub_cancel_left]
        exact dite_eq_left hj
      · rw [update_of_ne hr]
        by_cases hr' : b ≤ r ∧ r < b + j
        · rw [hHin _ _ hr'.1 (by omega), hHin _ _ hr'.1 hr'.2]
        · rw [hHout _ _ (by omega), hHout _ _ hr']
    rw [e]
    exact hrun
  have hA := exec_seqUpTo (r := o) (P := fun j => if h : j < n then bg ⟨j, h⟩ ι (b + j) (b + n)
    else skip o) H n step1
  rw [hH0] at hA
  let y := f (List.Vector.ofFn fun i => g i v)
  have hB : Exec (bf (fun j => b + j) o (b + n)) (H n) (update (H n) o y) := by
    have hrun := hf (fun j => b + j) o (b + n)
      (fun j => show b + (j : ℕ) < b + n by have := j.isLt; omega) (by omega)
      (fun j => show b + (j : ℕ) ≠ o by omega) (H n) ((hHout n o (by omega)).trans hσo)
      (fun r hr hr' => (hHout n r (by omega)).trans (hs r (by omega) (by omega)))
    have e : (List.Vector.ofFn fun j : Fin n => H n (b + j)) =
        List.Vector.ofFn fun i => g i v := by
      congr 1
      funext j
      rw [hHin _ _ (by omega) (by have := j.isLt; omega), Nat.add_sub_cancel_left]
      exact dite_eq_left j.isLt
    rw [e] at hrun
    exact hrun
  let C : ℕ → ℕ → ℕ := fun j r =>
    if r = o then y else if b + j ≤ r ∧ r < b + n then gv (r - b) else σ r
  have step2 : ∀ j < n, Exec (clear (b + j)) (C j) (C (j + 1)) := by
    intro j hj
    have e : C (j + 1) = update (C j) (b + j) 0 := by
      funext r
      by_cases hr : r = b + j
      · subst hr
        rw [update_self]
        show (if b + j = o then y else if b + (j + 1) ≤ b + j ∧ b + j < b + n then gv (b + j - b)
          else σ (b + j)) = 0
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hs _ (by omega) (by omega)
      · rw [update_of_ne hr]
        show (if r = o then y else if b + (j + 1) ≤ r ∧ r < b + n then gv (r - b) else σ r) =
          (if r = o then y else if b + j ≤ r ∧ r < b + n then gv (r - b) else σ r)
        split_ifs <;> first | rfl | omega
    rw [e]
    exact exec_clear _ _
  have hC := exec_seqUpTo (r := o) (P := fun j => clear (b + j)) C n step2
  have hC0 : C 0 = update (H n) o y := by
    funext r
    show (if r = o then y else if b + 0 ≤ r ∧ r < b + n then gv (r - b) else σ r) =
      update (H n) o y r
    rw [update_apply]
    by_cases h1 : r = o
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : b ≤ r ∧ r < b + n
      · rw [ite_eq_left (by omega), hHin n r h2.1 h2.2]
      · rw [ite_eq_right (by omega), hHout n r h2]
  have hCn : C n = update σ o y := by
    funext r
    show (if r = o then y else if b + n ≤ r ∧ r < b + n then gv (r - b) else σ r) =
      update σ o y r
    rw [update_apply]
    split_ifs <;> first | rfl | omega
  rw [hC0, hCn] at hC
  exact Exec.seq (Exec.seq hA hB) hC

def precProgram {n : ℕ} (bf : (Fin n → ℕ) → ℕ → ℕ → RegisterProgram)
    (bg : (Fin (n + 2) → ℕ) → ℕ → ℕ → RegisterProgram) (ι : Fin (n + 1) → ℕ) (o b : ℕ) :
    RegisterProgram :=
  seq (seq (seq (copy (ι 0) b (b + 4)) (bf (fun i => ι i.succ) (b + 1) (b + 4)))
    (whileNonzero b (seq (seq (seq (bg (Fin.cons (b + 2) (Fin.cons (b + 1) fun i => ι i.succ))
      (b + 3) (b + 4)) (clear (b + 1))) (transfer (b + 3) (b + 1)))
      (seq (increment (b + 2)) (decrement b)))))
    (seq (transfer (b + 1) o) (clear (b + 2)))

theorem totalComputes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    {bf : (Fin n → ℕ) → ℕ → ℕ → RegisterProgram}
    {bg : (Fin (n + 2) → ℕ) → ℕ → ℕ → RegisterProgram} {sf sg : ℕ}
    (hf : TotalComputes f bf sf) (hg : TotalComputes g bg sg) :
    TotalComputes (fun v : List.Vector ℕ (n + 1) =>
        v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail))
      (precProgram bf bg) (5 + max sf sg) := by
  intro ι o b hι ho hιo σ hσo hs
  let w := List.Vector.ofFn fun i : Fin n => σ (ι i.succ)
  let y := σ (ι 0)
  let R : ℕ → ℕ := fun j =>
    Nat.rec (motive := fun _ => ℕ) (f w) (fun k IH => g (k ::ᵥ IH ::ᵥ w)) j
  have hR : ∀ j, R (j + 1) = g (j ::ᵥ R j ::ᵥ w) := fun j => rfl
  have hz : ∀ r, b ≤ r → r < b + 5 → σ r = 0 := fun r h1 h2 => hs r h1 (by omega)
  have hb0 : σ b = 0 := hz b le_rfl (by omega)
  have hb1 : σ (b + 1) = 0 := hz _ (by omega) (by omega)
  have hb2 : σ (b + 2) = 0 := hz _ (by omega) (by omega)
  have hb3 : σ (b + 3) = 0 := hz _ (by omega) (by omega)
  have h1 : Exec (copy (ι 0) b (b + 4)) σ (update σ b y) := by
    have := exec_copy (s := ι 0) (d := b) (t := b + 4) (by have := hι 0; omega)
      (by have := hι 0; omega) (by omega) σ (hz _ (by omega) (by omega))
    rwa [hz b le_rfl (by omega), zero_add] at this
  have h2 : Exec (bf (fun i => ι i.succ) (b + 1) (b + 4)) (update σ b y)
      (update (update σ b y) (b + 1) (R 0)) := by
    have hrun := hf (fun i => ι i.succ) (b + 1) (b + 4)
      (fun i => show ι i.succ < b + 4 by have := hι i.succ; omega) (by omega)
      (fun i => show ι i.succ ≠ b + 1 by have := hι i.succ; omega) (update σ b y)
      (by rw [update_of_ne (by omega)]; exact hz _ (by omega) (by omega))
      (fun r hr hr' => by rw [update_of_ne (by omega)]; exact hs r (by omega) (by omega))
    have e : (List.Vector.ofFn fun i : Fin n => update σ b y (ι i.succ)) = w := by
      congr 1
      funext i
      exact update_of_ne (by have := hι i.succ; omega) _ _
    rw [e] at hrun
    exact hrun
  let W : ℕ → ℕ → ℕ := fun j r =>
    if r = b then y - j else if r = b + 1 then R j else if r = b + 2 then j else σ r
  have hWb : ∀ j, W j b = y - j := fun j => ite_eq_left rfl
  have hW0 : update (update σ b y) (b + 1) (R 0) = W 0 := by
    funext r
    simp only [W, update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; omega)
  have hWι : ∀ j (i : Fin n), W j (ι i.succ) = σ (ι i.succ) := fun j i => by
    have := hι i.succ
    simp only [W]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hstep : ∀ j < y, Exec (seq (seq (seq
      (bg (Fin.cons (b + 2) (Fin.cons (b + 1) fun i => ι i.succ)) (b + 3) (b + 4))
      (clear (b + 1))) (transfer (b + 3) (b + 1)))
      (seq (increment (b + 2)) (decrement b))) (W j) (W (j + 1)) := by
    intro j _
    let ι' : Fin (n + 2) → ℕ := Fin.cons (b + 2) (Fin.cons (b + 1) fun i => ι i.succ)
    have hι' : ∀ i, ι' i < b + 3 := fun i => by
      refine Fin.cases (by simp [ι']) (fun i => Fin.cases (by simp [ι']) (fun i => ?_) i) i
      simp only [ι', Fin.cons_succ]
      have := hι i.succ
      omega
    have hv : (List.Vector.ofFn fun i => W j (ι' i)) = j ::ᵥ R j ::ᵥ w := by
      refine List.Vector.ext fun i => ?_
      rw [List.Vector.get_ofFn]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp [ι', W]
      · rw [List.Vector.get_cons_succ, List.Vector.get_cons_zero]
        simp [ι', W]
      · simp only [ι', Fin.cons_succ, List.Vector.get_cons_succ, hWι, w, List.Vector.get_ofFn]
    have e1 := hg ι' (b + 3) (b + 4) (fun i => by have := hι' i; omega) (by omega)
      (fun i => by have := hι' i; omega) (W j)
      (by
        simp only [W]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hz _ (by omega) (by omega))
      (fun r hr hr' => by
        simp only [W]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hs r (by omega) (by omega))
    rw [hv, ← hR] at e1
    have e2 := exec_clear (b + 1) (update (W j) (b + 3) (R (j + 1)))
    have e3 := exec_transfer (s := b + 3) (d := b + 1) (by omega)
      (update (update (W j) (b + 3) (R (j + 1))) (b + 1) 0)
    have e := Exec.seq (Exec.seq (Exec.seq e1 e2) e3)
      (Exec.seq (Exec.increment (b + 2) _) (Exec.decrement b _))
    convert e using 1
    funext r
    simp only [W, update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; omega)
  have hloop := exec_while_of_sequence W y hW0.symm rfl (by rw [hWb]; omega)
    (fun j hj => by rw [hWb]; omega) hstep
  have h3 := exec_transfer (s := b + 1) (d := o) (by omega) (W y)
  have h4 := exec_clear (b + 2) (update (update (W y) o (W y o + W y (b + 1))) (b + 1) 0)
  have hfin : update (update (update (W y) o (W y o + W y (b + 1))) (b + 1) 0) (b + 2) 0 =
      update σ o (R y) := by
    funext r
    simp only [W, update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; omega)
  rw [hfin] at h4
  have hval : (List.Vector.ofFn fun i => σ (ι i)).head.rec
      (f (List.Vector.ofFn fun i => σ (ι i)).tail)
      (fun y IH => g (y ::ᵥ IH ::ᵥ (List.Vector.ofFn fun i => σ (ι i)).tail)) = R y := by
    rw [List.Vector.head_ofFn, List.Vector.tail_ofFn]
  show Exec _ σ (update σ o ((List.Vector.ofFn fun i => σ (ι i)).head.rec
      (f (List.Vector.ofFn fun i => σ (ι i)).tail)
      (fun y IH => g (y ::ᵥ IH ::ᵥ (List.Vector.ofFn fun i => σ (ι i)).tail))))
  rw [hval]
  exact Exec.seq (Exec.seq (Exec.seq h1 h2) hloop) (Exec.seq h3 h4)

theorem exists_totalComputes {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∃ build s, TotalComputes f build s := by
  induction hf with
  | zero => exact ⟨_, _, totalComputes_zero⟩
  | succ => exact ⟨_, _, totalComputes_succ⟩
  | get i => exact ⟨_, _, totalComputes_get i⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨bf, sf, hf⟩ := ihf
    choose bg sg hg using ihg
    exact ⟨_, _, totalComputes_comp hf fun i =>
      (hg i).mono (Finset.le_sup (f := sg) (Finset.mem_univ i))⟩
  | prec _ _ ihf ihg =>
    obtain ⟨bf, sf, hf⟩ := ihf
    obtain ⟨bg, sg, hg⟩ := ihg
    exact ⟨_, _, totalComputes_prec hf hg⟩

def searchProgram (bG bF : (Fin 2 → ℕ) → ℕ → ℕ → RegisterProgram) (i o b : ℕ) :
    RegisterProgram :=
  seq (seq (bG ![b, i] (b + 1) (b + 2))
      (whileNonzero (b + 1) (seq (seq (increment b) (clear (b + 1)))
        (bG ![b, i] (b + 1) (b + 2)))))
    (seq (bF ![b, i] o (b + 2)) (clear b))

theorem ofFn_pair (ζ : ℕ → ℕ) (b i : ℕ) :
    (List.Vector.ofFn fun j : Fin 2 => ζ (![b, i] j)) = ζ b ::ᵥ ζ i ::ᵥ List.Vector.nil := by
  refine List.Vector.ext fun j => ?_
  rw [List.Vector.get_ofFn]
  fin_cases j <;> rfl

theorem exec_searchProgram {G F : List.Vector ℕ 2 → ℕ}
    {bG bF : (Fin 2 → ℕ) → ℕ → ℕ → RegisterProgram} {sG sF : ℕ}
    (hG : TotalComputes G bG sG) (hF : TotalComputes F bF sF) {i o b : ℕ} (hi : i < b)
    (ho : o < b) (hio : i ≠ o) {σ : ℕ → ℕ} (hσo : σ o = 0)
    (hs : ∀ r, b ≤ r → r < b + 2 + max sG sF → σ r = 0) (τ : ℕ → ℕ) :
    Exec (searchProgram bG bF i o b) σ τ ↔
      ∃ k, G (k ::ᵥ σ i ::ᵥ List.Vector.nil) = 0 ∧
        (∀ j < k, G (j ::ᵥ σ i ::ᵥ List.Vector.nil) ≠ 0) ∧
        τ = update σ o (F (k ::ᵥ σ i ::ᵥ List.Vector.nil)) := by
  let n := σ i
  let Gv : ℕ → ℕ := fun j => G (j ::ᵥ n ::ᵥ List.Vector.nil)
  let Z : ℕ → ℕ → ℕ := fun j => update (update σ b j) (b + 1) (Gv j)
  have hpair : ∀ j : Fin 2, ![b, i] j < b + 1 := fun j => by fin_cases j <;> simp; omega
  have hZ1 : ∀ j, Z j (b + 1) = Gv j := fun j => update_self _ _ _
  have hZi : ∀ j, Z j i = n := fun j => by
    simp only [Z, update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hZb : ∀ j, Z j b = j := fun j => by
    show update (update σ b j) (b + 1) (Gv j) b = j
    rw [update_of_ne (by omega), update_self]
  have hZo : ∀ j, Z j o = 0 := fun j => by
    simp only [Z, update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hσo
  have hZs : ∀ j r, b + 2 ≤ r → Z j r = σ r := fun j r hr => by
    simp only [Z, update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have first : Exec (bG ![b, i] (b + 1) (b + 2)) σ (Z 0) := by
    have hrun := hG ![b, i] (b + 1) (b + 2) (fun j => by have := hpair j; omega) (by omega)
      (fun j => by fin_cases j <;> simp; omega) σ
      (hs _ (by omega) (by omega)) (fun r hr hr' => hs r (by omega) (by omega))
    rw [ofFn_pair, hs b le_rfl (by omega)] at hrun
    have e : Z 0 = update σ (b + 1) (G (0 ::ᵥ σ i ::ᵥ List.Vector.nil)) := by
      have hσb : update σ b 0 = σ := update_eq_self_iff.mpr (hs b le_rfl (by omega)).symm
      show update (update σ b 0) (b + 1) _ = _
      rw [hσb]
    rw [e]
    exact hrun
  have body : ∀ j, Exec (seq (seq (increment b) (clear (b + 1))) (bG ![b, i] (b + 1) (b + 2)))
      (Z j) (Z (j + 1)) := by
    intro j
    let S := update (update (Z j) b (j + 1)) (b + 1) 0
    have hSb : S b = j + 1 := by
      show update (update (Z j) b (j + 1)) (b + 1) 0 b = j + 1
      rw [update_of_ne (by omega), update_self]
    have hSi : S i = n := by
      simp only [S, update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hZi]
    have e1 : Exec (seq (increment b) (clear (b + 1))) (Z j) S := by
      have := Exec.seq (Exec.increment b (Z j)) (exec_clear (b + 1) _)
      rwa [hZb] at this
    have hrun := hG ![b, i] (b + 1) (b + 2) (fun j => by have := hpair j; omega) (by omega)
      (fun j => by fin_cases j <;> simp; omega) S (update_self _ _ _)
      (fun r hr hr' => by
        simp only [S]
        rw [update_of_ne (by omega), update_of_ne (by omega), hZs j r hr]
        exact hs r (by omega) (by omega))
    rw [ofFn_pair, hSb, hSi] at hrun
    have e : update S (b + 1) (Gv (j + 1)) = Z (j + 1) := by
      funext r
      simp only [S, Z, update_apply]
      split_ifs <;> rfl
    rw [← e]
    exact Exec.seq e1 hrun
  have loop : ∀ j τ', Exec (whileNonzero (b + 1)
      (seq (seq (increment b) (clear (b + 1))) (bG ![b, i] (b + 1) (b + 2)))) (Z j) τ' →
      ∃ k, j ≤ k ∧ Gv k = 0 ∧ (∀ l, j ≤ l → l < k → Gv l ≠ 0) ∧ τ' = Z k := by
    intro j τ' h
    generalize hp : whileNonzero (b + 1)
      (seq (seq (increment b) (clear (b + 1))) (bG ![b, i] (b + 1) (b + 2))) = q at h
    generalize hz : Z j = ζ at h
    induction h generalizing j with
    | increment => cases hp
    | decrement => cases hp
    | seq => cases hp
    | whileZero h0 =>
      cases hp
      subst hz
      rw [hZ1] at h0
      exact ⟨j, le_rfl, h0, fun l h1 h2 => absurd h2 (by omega), rfl⟩
    | whileStep h0 hb _ _ ih2 =>
      cases hp
      subst hz
      rw [hZ1] at h0
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ih2 (j + 1) rfl ((body j).determ hb)
      refine ⟨k, by omega, hk2, fun l h1 h2 => ?_, hk4⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact h0
      · exact hk3 l (by omega) h2
  have last : ∀ k, Gv k = 0 → Exec (seq (bF ![b, i] o (b + 2)) (clear b)) (Z k)
      (update σ o (F (k ::ᵥ n ::ᵥ List.Vector.nil))) := by
    intro k hk
    have hb0 : σ b = 0 := hs b le_rfl (by omega)
    have hGk : Gv k = σ (b + 1) := hk.trans (hs _ (by omega) (by omega)).symm
    have hrun := hF ![b, i] o (b + 2) (fun j => by have := hpair j; omega) (by omega)
      (fun j => by fin_cases j <;> simp <;> omega) (Z k) (hZo k)
      (fun r hr hr' => (hZs k r hr).trans (hs r (by omega) (by omega)))
    rw [ofFn_pair, hZb, hZi] at hrun
    have e := Exec.seq hrun (exec_clear b _)
    convert e using 1
    funext r
    simp only [Z, hGk, update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; rfl) | (subst_vars; omega)
  constructor
  · intro h
    obtain ⟨τ1, h1, h2⟩ := exec_seq.mp h
    obtain ⟨τ0, h0, hl⟩ := exec_seq.mp h1
    rw [h0.determ first] at hl
    obtain ⟨k, -, hk, hmin, rfl⟩ := loop 0 τ1 hl
    exact ⟨k, hk, fun j hj => hmin j (Nat.zero_le j) hj, ((last k hk).determ h2).symm⟩
  · rintro ⟨k, hk, hmin, rfl⟩
    refine Exec.seq (Exec.seq first ?_) (last k hk)
    exact exec_while_of_sequence Z k rfl rfl ((hZ1 k).trans hk)
      (fun j hj => (hZ1 j).trans_ne (hmin j hj)) fun j _ => body j

end RegisterProgram

end B0151
