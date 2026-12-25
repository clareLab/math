module

public import B0060.Basic.Defs
public import MIPRE.Foundations.Games
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0127

open B0060 B0060.Statements

variable {n k : ℕ} (G : MIPRE.SynchronousGame (Fin n) (Fin k))

def IsForbidden (q : Fin n × Fin n × Fin k × Fin k) : Prop :=
  (q.1 = q.2.1 ∧ q.2.2.1 ≠ q.2.2.2) ∨
    (0 < G.μ q.1 q.2.1 ∧ G.D q.1 q.2.1 q.2.2.1 q.2.2.2 = false)

abbrev GameCon : Type := Fin n ⊕ {q : Fin n × Fin n × Fin k × Fin k // IsForbidden G q}

def gameArity : GameCon G → ℕ
  | .inl _ => k
  | .inr _ => 2

def gameScope : (γ : GameCon G) → Fin (gameArity G γ) → Fin n × Fin k
  | .inl x => fun a : Fin k => (x, a)
  | .inr q => (![(q.1.1, q.1.2.2.1), (q.1.2.1, q.1.2.2.2)] : Fin 2 → Fin n × Fin k)

def gameAllowed : (γ : GameCon G) → Finset (Fin (gameArity G γ) → Bool)
  | .inl _ => Finset.univ.filter fun t : Fin k → Bool => (List.ofFn t).any id = true
  | .inr _ => Finset.univ.filter fun t : Fin 2 → Bool => (!(t 0 && t 1)) = true

open Classical in
noncomputable def gameSystem : ConstraintSystem where
  V := Fin n × Fin k
  D := fun _ => Bool
  Con := GameCon G
  arity := gameArity G
  scope := gameScope G
  allowed := gameAllowed G

theorem mem_gameAllowed_inl {x : Fin n} {t : Fin k → Bool} :
    t ∈ gameAllowed G (.inl x) ↔ ∃ a, t a = true := by
  have e : t ∈ gameAllowed G (.inl x) ↔ (List.ofFn t).any id = true :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  rw [e, List.any_eq_true]
  constructor
  · rintro ⟨b, hb, hb1⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨a, hb1⟩
  · rintro ⟨a, ha⟩
    exact ⟨t a, List.mem_ofFn.mpr ⟨a, rfl⟩, ha⟩

theorem mem_gameAllowed_inr {q : {q : Fin n × Fin n × Fin k × Fin k // IsForbidden G q}}
    {t : Fin 2 → Bool} : t ∈ gameAllowed G (.inr q) ↔ ¬ (t 0 = true ∧ t 1 = true) := by
  have e : t ∈ gameAllowed G (.inr q) ↔ (!(t 0 && t 1)) = true :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  rw [e]
  cases t 0 <;> cases t 1 <;> simp

theorem prod_ofFn_one_sub {R : Type*} [Ring R] : ∀ {k : ℕ} (e : Fin k → R),
    (∀ i j, i ≠ j → e i * e j = 0) → (List.ofFn fun i => 1 - e i).prod = 1 - ∑ i, e i
  | 0, e, _ => by simp
  | k + 1, e, he => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_one_sub (fun i => e i.succ)
      (fun i j hij => he _ _ fun h => hij (Fin.succ_injective _ h)), Fin.sum_univ_succ]
    have h0 : e 0 * ∑ i : Fin k, e i.succ = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => he _ _ (Fin.succ_ne_zero i).symm
    have e1 : (1 - e 0) * (1 - ∑ i : Fin k, e i.succ) =
        1 - (e 0 + ∑ i : Fin k, e i.succ) + e 0 * ∑ i : Fin k, e i.succ := by noncomm_ring
    rw [e1, h0, add_zero]

variable {G}

section Solution

variable {R : Type*} [Ring R] [StarRing R] {p : Fin n × Fin k → Bool → R}

theorem _root_.B0060.Statements.IsSolution.game_false
    (hp : IsSolution (gameSystem G) p) (v : Fin n × Fin k) : p v false = 1 - p v true := by
  have h : ∑ b : Bool, p v b = 1 := hp.2.1 v
  rw [Fintype.sum_bool] at h
  rw [← h, add_sub_cancel_left]

theorem _root_.B0060.Statements.IsSolution.game_forbidden
    (hp : IsSolution (gameSystem G) p) {q : Fin n × Fin n × Fin k × Fin k} (hq : IsForbidden G q) :
    p (q.1, q.2.2.1) true * p (q.2.1, q.2.2.2) true = 0 := by
  have h := hp.2.2.2 (.inr ⟨q, hq⟩) (fun _ => true)
    (fun hm => (mem_gameAllowed_inr (G := G)).mp hm ⟨rfl, rfl⟩)
  change (List.ofFn fun i : Fin 2 =>
    p ((![(q.1, q.2.2.1), (q.2.1, q.2.2.2)] : Fin 2 → Fin n × Fin k) i) true).prod = 0 at h
  simpa [List.ofFn_succ] using h

theorem _root_.B0060.Statements.IsSolution.game_sum
    (hp : IsSolution (gameSystem G) p) (x : Fin n) : ∑ a, p (x, a) true = 1 := by
  have h := hp.2.2.2 (.inl x) (fun _ => false) fun hm => by
    obtain ⟨a, ha⟩ := (mem_gameAllowed_inl (G := G)).mp hm
    exact Bool.false_ne_true ha
  change (List.ofFn fun a : Fin k => p (x, a) false).prod = 0 at h
  simp_rw [hp.game_false] at h
  rw [prod_ofFn_one_sub (fun a => p (x, a) true) fun a b hab =>
    hp.game_forbidden (q := (x, x, a, b)) (Or.inl ⟨rfl, hab⟩)] at h
  exact (sub_eq_zero.mp h).symm

theorem _root_.B0060.Statements.IsSolution.game_proj
    (hp : IsSolution (gameSystem G) p) (v : Fin n × Fin k) : IsStarProjection (p v true) :=
  hp.1 v true

end Solution

section Measurement

variable {𝒜 : Type*} [CStarAlgebra 𝒜] (M : Fin n → Fin k → 𝒜)

noncomputable def gameAssignment (v : Fin n × Fin k) (b : Bool) : 𝒜 :=
  if b then M v.1 v.2 else 1 - M v.1 v.2

variable {M}

theorem commute_gameAssignment {v w : Fin n × Fin k} (h : Commute (M v.1 v.2) (M w.1 w.2))
    (a b : Bool) : Commute (gameAssignment M v a) (gameAssignment M w b) := by
  cases a <;> cases b
  · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)
  · exact (Commute.one_left _).sub_left h
  · exact (Commute.one_right _).sub_right h
  · exact h

theorem isSolution_gameSystem (hM : ∀ x a, IsStarProjection (M x a)) (hs : ∀ x, ∑ a, M x a = 1)
    (hF : ∀ x y a b, 0 < G.μ x y → G.D x y a b = false → M x a * M y b = 0) :
    IsSolution (gameSystem G) (gameAssignment M) := by
  have horth : ∀ x a b, a ≠ b → M x a * M x b = 0 := fun x a b hab =>
    mul_eq_zero_of_sum_eq_one (hM x) (hs x) hab
  have hsa : ∀ x a, star (M x a) = M x a := fun x a => (hM x a).isSelfAdjoint.star_eq
  have hzero : ∀ q : Fin n × Fin n × Fin k × Fin k, IsForbidden G q →
      M q.1 q.2.2.1 * M q.2.1 q.2.2.2 = 0 := by
    rintro ⟨x, y, a, b⟩ (⟨hxy, hab⟩ | ⟨hμ, hD⟩)
    · dsimp only at hxy hab ⊢
      subst hxy
      exact horth _ a b hab
    · exact hF x y a b hμ hD
  have hcomm : ∀ q : Fin n × Fin n × Fin k × Fin k, IsForbidden G q →
      Commute (M q.1 q.2.2.1) (M q.2.1 q.2.2.2) := fun q hq => by
    have h1 := hzero q hq
    have h2 : M q.2.1 q.2.2.2 * M q.1 q.2.2.1 = 0 := by
      rw [← hsa q.2.1, ← hsa q.1, ← star_mul, h1, star_zero]
    exact h1.trans h2.symm
  have hself : ∀ x a b, Commute (M x a) (M x b) := fun x a b => by
    by_cases hab : a = b
    · rw [hab]
    · exact (horth x a b hab).trans (horth x b a (Ne.symm hab)).symm
  refine ⟨fun v b => ?_, fun v => ?_, fun γ i j a b => ?_, fun γ t ht => ?_⟩
  · cases b
    · exact (hM v.1 v.2).one_sub
    · exact hM v.1 v.2
  · show ∑ b : Bool, gameAssignment M v b = 1
    rw [Fintype.sum_bool]
    simp [gameAssignment]
  · rcases γ with x | ⟨q, hq⟩
    · exact commute_gameAssignment (v := (x, i)) (w := (x, j)) (hself x i j) a b
    · have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      have hc : Commute (M q.2.1 q.2.2.2) (M q.1 q.2.2.1) := (hcomm q hq).symm
      rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl
      · exact commute_gameAssignment (v := (q.1, q.2.2.1)) (w := (q.1, q.2.2.1))
          (Commute.refl _) a b
      · exact commute_gameAssignment (v := (q.1, q.2.2.1)) (w := (q.2.1, q.2.2.2))
          (hcomm q hq) a b
      · exact commute_gameAssignment (v := (q.2.1, q.2.2.2)) (w := (q.1, q.2.2.1)) hc a b
      · exact commute_gameAssignment (v := (q.2.1, q.2.2.2)) (w := (q.2.1, q.2.2.2))
          (Commute.refl _) a b
  · rcases γ with x | ⟨q, hq⟩
    · revert t
      intro (t : Fin k → Bool) ht
      have ht' : ∀ a : Fin k, t a = false := by
        intro a
        by_contra hne
        exact ht ((mem_gameAllowed_inl (G := G)).mpr ⟨a, by simpa using hne⟩)
      change (List.ofFn fun a : Fin k => gameAssignment M (x, a) (t a)).prod = 0
      simp only [ht', gameAssignment, Bool.false_eq_true, ↓reduceIte]
      rw [prod_ofFn_one_sub (M x) (horth x), hs x, sub_self]
    · revert t
      intro (t : Fin 2 → Bool) ht
      have ht' : t 0 = true ∧ t 1 = true := by
        by_contra hne
        exact ht ((mem_gameAllowed_inr (G := G)).mpr hne)
      change (List.ofFn fun i : Fin 2 => gameAssignment M
        ((![(q.1, q.2.2.1), (q.2.1, q.2.2.2)] : Fin 2 → Fin n × Fin k) i) (t i)).prod = 0
      simp [List.ofFn_succ, ht'.1, ht'.2, gameAssignment, hzero q hq]

end Measurement

end B0127
