module

public import B0032.Table
import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace B0032.Rup

def val (σ : ℕ → Bool) (l : ℕ) : Bool := if l % 2 = 0 then σ (l / 2) else !σ (l / 2)

def Holds (σ : ℕ → Bool) (c : List ℕ) : Prop := ∃ l ∈ c, val σ l = true

def flip (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem val_flip (σ : ℕ → Bool) (l : ℕ) : val σ (flip l) = !val σ l := by
  unfold val flip
  by_cases h : l % 2 = 0
  · have h1 : ¬ (l + 1) % 2 = 0 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    rw [ite_eq_left h, ite_eq_right h1, h2, ite_eq_left h]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    rw [ite_eq_right h, ite_eq_left h1, h2, ite_eq_right h, Bool.not_not]

def Agree (σ : ℕ → Bool) (τ : ℕ) : Prop := ∀ l, τ.testBit l = true → val σ l = false

def live (τ : ℕ) (d : List ℕ) : List ℕ := d.filter fun l => !τ.testBit l

def run : ℕ → List (List ℕ) → Bool
  | _, [] => false
  | τ, d :: ds =>
    match live τ d with
    | [] => true
    | [u] => run (τ ||| 2 ^ flip u) ds
    | _ :: _ :: _ => false

theorem agree_set {σ : ℕ → Bool} {τ u : ℕ} (h : Agree σ τ) (hu : val σ u = true) :
    Agree σ (τ ||| 2 ^ flip u) := by
  intro l hl
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
  rcases hl with hl | rfl
  · exact h l hl
  · rw [val_flip, hu, Bool.not_true]

theorem run_sound (σ : ℕ → Bool) :
    ∀ (ds : List (List ℕ)) (τ : ℕ), run τ ds = true → Agree σ τ → (∀ d ∈ ds, Holds σ d) →
      False := by
  intro ds
  induction ds with
  | nil => intro τ h; simp [run] at h
  | cons d ds ih =>
    intro τ h agree sat
    obtain ⟨l, ld, hl⟩ := sat d (List.mem_cons_self ..)
    have off : τ.testBit l = false := by
      cases ht : τ.testBit l
      · rfl
      · rw [agree l ht] at hl
        exact absurd hl (by decide)
    have mem : l ∈ live τ d := List.mem_filter.mpr ⟨ld, by rw [off]; rfl⟩
    unfold run at h
    split at h
    · rename_i e
      rw [e] at mem
      exact absurd mem List.not_mem_nil
    · rename_i u e
      rw [e, List.mem_singleton] at mem
      subst mem
      exact ih _ h (agree_set agree hl) fun d' hd' => sat d' (List.mem_cons_of_mem _ hd')
    · exact absurd h (by decide)

def init (c : List ℕ) : ℕ := c.foldr (fun l τ => τ ||| 2 ^ l) 0

theorem agree_init {σ : ℕ → Bool} {c : List ℕ} (h : ∀ l ∈ c, val σ l = false) :
    Agree σ (init c) := by
  induction c with
  | nil => intro l hl; simp [init] at hl
  | cons a c ih =>
    intro l hl
    simp only [init, List.foldr_cons] at hl
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
    rcases hl with hl | rfl
    · exact ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')) l hl
    · exact h _ (List.mem_cons_self ..)

def rup (c : List ℕ) (ds : List (List ℕ)) : Bool := run (init c) ds

theorem rup_sound {σ : ℕ → Bool} {c : List ℕ} {ds : List (List ℕ)} (h : rup c ds = true)
    (sat : ∀ d ∈ ds, Holds σ d) : Holds σ c := by
  by_contra no
  refine run_sound σ ds _ h (agree_init fun l hl => ?_) sat
  cases hv : val σ l
  · rfl
  · exact absurd ⟨l, hl, hv⟩ no

def resolve (cl orig : ℕ → List ℕ) (h : ℕ) : List ℕ :=
  if h % 2 = 0 then cl (h / 2) else orig (h / 2)

def hintOK (ok : ℕ → Bool) (k h : ℕ) : Bool :=
  if h % 2 = 0 then decide (h / 2 < k) else ok (h / 2)

def stepOK (cl orig : ℕ → List ℕ) (hs : ℕ → List ℕ) (ok : ℕ → Bool) (k : ℕ) : Bool :=
  (hs k).all (hintOK ok k) && rup (cl k) ((hs k).map (resolve cl orig))

theorem cert_sound {σ : ℕ → Bool} {cl orig : ℕ → List ℕ} {hs : ℕ → List ℕ} {ok : ℕ → Bool}
    {n : ℕ} (steps : ∀ k < n, stepOK cl orig hs ok k = true)
    (base : ∀ c, ok c = true → Holds σ (orig c)) : ∀ k < n, Holds σ (cl k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have h := steps k hk
  rw [stepOK, Bool.and_eq_true, List.all_eq_true] at h
  refine rup_sound h.2 fun d hd => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have v := h.1 x hx
  unfold hintOK at v
  unfold resolve
  split
  · rename_i e
    rw [ite_eq_left e, decide_eq_true_eq] at v
    exact ih _ v (Nat.lt_trans v hk)
  · rename_i e
    rw [ite_eq_right e] at v
    exact base _ v

theorem cert_unsat {σ : ℕ → Bool} {cl orig : ℕ → List ℕ} {hs : ℕ → List ℕ} {ok : ℕ → Bool}
    {n : ℕ} (steps : ∀ k < n, stepOK cl orig hs ok k = true) (pos : 0 < n)
    (last : cl (n - 1) = []) (base : ∀ c, ok c = true → Holds σ (orig c)) : False := by
  obtain ⟨l, hl, -⟩ := cert_sound steps base (n - 1) (by omega)
  rw [last] at hl
  exact List.not_mem_nil hl

end B0032.Rup
