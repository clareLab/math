module

public import B0032.Table
import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace B0032.UnitPropagation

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

def openLiterals (τ : ℕ) (d : List ℕ) : List ℕ := d.filter fun l => !τ.testBit l

def propagate : ℕ → List (List ℕ) → Bool
  | _, [] => false
  | τ, d :: ds =>
    match openLiterals τ d with
    | [] => true
    | [u] => propagate (τ ||| 2 ^ flip u) ds
    | _ :: _ :: _ => false

theorem agree_set {σ : ℕ → Bool} {τ u : ℕ} (h : Agree σ τ) (hu : val σ u = true) :
    Agree σ (τ ||| 2 ^ flip u) := by
  intro l hl
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
  rcases hl with hl | rfl
  · exact h l hl
  · rw [val_flip, hu, Bool.not_true]

theorem propagate_sound (σ : ℕ → Bool) :
    ∀ (ds : List (List ℕ)) (τ : ℕ), propagate τ ds = true → Agree σ τ → (∀ d ∈ ds, Holds σ d) →
      False := by
  intro ds
  induction ds with
  | nil => intro τ h; simp [propagate] at h
  | cons d ds ih =>
    intro τ h agree sat
    obtain ⟨l, ld, hl⟩ := sat d (List.mem_cons_self ..)
    have off : τ.testBit l = false := by
      cases ht : τ.testBit l
      · rfl
      · rw [agree l ht] at hl
        exact absurd hl (by decide)
    have mem : l ∈ openLiterals τ d := List.mem_filter.mpr ⟨ld, by rw [off]; rfl⟩
    unfold propagate at h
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

def unitRefutes (c : List ℕ) (ds : List (List ℕ)) : Bool := propagate (init c) ds

theorem unitRefutes_sound {σ : ℕ → Bool} {c : List ℕ} {ds : List (List ℕ)}
    (h : unitRefutes c ds = true) (sat : ∀ d ∈ ds, Holds σ d) : Holds σ c := by
  by_contra no
  refine propagate_sound σ ds _ h (agree_init fun l hl => ?_) sat
  cases hv : val σ l
  · rfl
  · exact absurd ⟨l, hl, hv⟩ no

def resolve (cl base : ℕ → List ℕ) (h : ℕ) : List ℕ :=
  if h % 2 = 0 then cl (h / 2) else base (h / 2)

def antecedentOK (ok : ℕ → Bool) (k h : ℕ) : Bool :=
  if h % 2 = 0 then decide (h / 2 < k) else ok (h / 2)

def stepValid (cl base : ℕ → List ℕ) (ante : ℕ → List ℕ) (ok : ℕ → Bool) (k : ℕ) : Bool :=
  (ante k).all (antecedentOK ok k) && unitRefutes (cl k) ((ante k).map (resolve cl base))

theorem derivation_sound {σ : ℕ → Bool} {cl base : ℕ → List ℕ} {ante : ℕ → List ℕ} {ok : ℕ → Bool}
    {n : ℕ} (steps : ∀ k < n, stepValid cl base ante ok k = true)
    (hbase : ∀ c, ok c = true → Holds σ (base c)) : ∀ k < n, Holds σ (cl k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have h := steps k hk
  rw [stepValid, Bool.and_eq_true, List.all_eq_true] at h
  refine unitRefutes_sound h.2 fun d hd => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have v := h.1 x hx
  unfold antecedentOK at v
  unfold resolve
  split
  · rename_i e
    rw [ite_eq_left e, decide_eq_true_eq] at v
    exact ih _ v (Nat.lt_trans v hk)
  · rename_i e
    rw [ite_eq_right e] at v
    exact hbase _ v

theorem derivation_contradiction {σ : ℕ → Bool} {cl base : ℕ → List ℕ} {ante : ℕ → List ℕ}
    {ok : ℕ → Bool} {n : ℕ} (steps : ∀ k < n, stepValid cl base ante ok k = true) (pos : 0 < n)
    (last : cl (n - 1) = []) (hbase : ∀ c, ok c = true → Holds σ (base c)) : False := by
  obtain ⟨l, hl, -⟩ := derivation_sound steps hbase (n - 1) (by omega)
  rw [last] at hl
  exact List.not_mem_nil hl

end B0032.UnitPropagation
