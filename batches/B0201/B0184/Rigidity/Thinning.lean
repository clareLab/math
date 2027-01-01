module

public import B0184.Rigidity.Mixture

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Restriction

variable {V : Type} {m : ℕ}

def rest (k : Fin (m + 1)) (w : Fin (m + 1) → V) : {i // i ≠ k} → V := fun i => w i.1

def restTwo (k j : Fin (m + 1)) (w : Fin (m + 1) → V) : {i // i ≠ k ∧ i ≠ j} → V :=
  fun i => w i.1

theorem ignores_rest (k : Fin (m + 1)) : Ignores k (rest (V := V) k) := fun _ _ =>
  funext fun i => Function.update_of_ne i.2 _ _

theorem ignores_restTwo (k j : Fin (m + 1)) : Ignores j (restTwo (V := V) k j) := fun _ _ =>
  funext fun i => Function.update_of_ne i.2.2 _ _

theorem eq_iff_rest (k : Fin (m + 1)) (w w' : Fin (m + 1) → V) :
    w = w' ↔ (w k, rest k w) = (w' k, rest k w') := by
  rw [Prod.mk.injEq]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i = k
    · subst hi
      exact h1
    · exact congrFun h2 ⟨i, hi⟩

theorem rest_iff_restTwo {k j : Fin (m + 1)} (hjk : j ≠ k) (w w' : Fin (m + 1) → V) :
    rest k w = rest k w' ↔ (w j, restTwo k j w) = (w' j, restTwo k j w') := by
  rw [Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨congrFun h ⟨j, hjk⟩, funext fun i => congrFun h ⟨i.1, i.2.1⟩⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i.1 = j
    · simp only [rest, hi]
      exact h1
    · exact congrFun h2 ⟨i.1, i.2, hi⟩

end Restriction

section Determines

variable {Ω α β : Type} {k : ℕ} {v : Fin k → Ω → ℕ} {s : Finset (Fin k)}

theorem determines_of_iff {f : Ω → α} {g : Ω → β} (hf : Determines v s f)
    (h : ∀ ω ω', g ω = g ω' ↔ f ω = f ω') : Determines v s g :=
  fun ω ω' => (h ω ω').trans (hf ω ω')

end Determines

theorem prod_pos_factor {ι : Type} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : 0 < ∏ i, f i) (j : ι) : 0 < f j := by
  rcases (hf j).eq_or_lt with h0 | h0
  · rw [prod_eq_zero (mem_univ j) h0.symm] at h
    exact absurd h (lt_irrefl 0)
  · exact h0

variable {A B V S : Type} [Fintype A] [Fintype B] [Fintype V] [Fintype S] {P : Table A B}
variable {m : ℕ} (r : Extension (power P (m + 1))) (proj : A × B → S) (C : r.Ω → ℕ)

theorem source_pos (hP : IsLaw P) {ω : r.Ω} (hω : 0 < r.μ ω) (j : Fin (m + 1)) :
    0 < P (source r ω j) := by
  have h := law_pos r.isLaw.1 (source r) hω
  rw [law_source_power r] at h
  exact prod_pos_factor (fun i => hP.1 _) h j

def sideOf (ω : r.Ω) : Fin (m + 1) → S := fun i => proj (source r ω i)

def blockInfo (κ : Fin (m + 1) → A × B → V → ℝ) : ℝ :=
  condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2) (fun ω => C ω.1)
    (fun ω => sideOf r proj ω.1)

def coordInfo (κ : Fin (m + 1) → A × B → V → ℝ) (k : Fin (m + 1)) : ℝ :=
  condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 k) (fun ω => (C ω.1, rest k ω.2))
    (fun ω => sideOf r proj ω.1)

def localInfo (κ : Fin (m + 1) → A × B → V → ℝ) (k : Fin (m + 1)) : ℝ :=
  condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 k) (fun ω => (C ω.1, rest k ω.2))
    (fun ω => proj (source r ω.1 k))

variable {κ : Fin (m + 1) → A × B → V → ℝ}

omit [Fintype A] [Fintype B] in
theorem isLaw_update (hκ : ∀ i a, IsLaw (κ i a)) {j : Fin (m + 1)} {K : A × B → V → ℝ}
    (hK : ∀ a, IsLaw (K a)) : ∀ i a, IsLaw (Function.update κ j K i a) := by
  intro i a
  rcases eq_or_ne i j with rfl | h
  · rw [Function.update_self]
    exact hK a
  · rw [Function.update_of_ne h]
    exact hκ i a

theorem attach_coord_zero (hP : IsLaw P) (hκ : ∀ i a, IsLaw (κ i a)) (k : Fin (m + 1))
    (b₀ : (A × B) × V) {σ η σ₂ η₂ : Type} [Fintype σ] [Fintype η] [Fintype σ₂] [Fintype η₂]
    (a : (A × B) × V → σ) (b : (A × B) × V → η) (Φ₁ : (Fin (m + 1) → (A × B) × V) → σ₂)
    (Φ₂ : (Fin (m + 1) → (A × B) × V) → η₂) (h1 : Ignores k Φ₁) (h2 : Ignores k Φ₂) :
    condMutualInfo (attach r.μ (source r) κ) (fun ω => a (zipped (source r) ω k))
      (fun ω => Φ₁ (zipped (source r) ω))
      (fun ω => (b (zipped (source r) ω k), Φ₂ (zipped (source r) ω))) = 0 := by
  rw [condMutualInfo_attach_zipped hP (law_source_power r) hκ r.isLaw.1 (fun x => a (x k)) Φ₁
    (fun x => (b (x k), Φ₂ x))]
  exact condMutualInfo_eq_zero_of_indep (channelProduct_nonneg hP hκ) _ _ _ _
    (indepPair_productLaw (fun i => isLaw_channelWeight hP (hκ i)) k b₀ (fun y => (a y, b y))
      (fun x => (Φ₁ x, Φ₂ x)) fun x c => by simp only [h1 x c, h2 x c])

theorem rest_side_zero (hP : IsLaw P) (hκ : ∀ i a, IsLaw (κ i a)) (k : Fin (m + 1))
    (b₀ : (A × B) × V) :
    condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 k) (fun ω => rest k ω.2)
      (fun ω => sideOf r proj ω.1) = 0 := by
  have h := attach_coord_zero r hP hκ k b₀ (fun y => y.2) (fun y => proj y.1)
    (fun x => rest k fun i => (x i).2) (fun x => rest k fun i => proj (x i).1)
    (fun x c => funext fun i => by simp [rest, Function.update_of_ne i.2])
    (fun x c => funext fun i => by simp [rest, Function.update_of_ne i.2])
  rw [← h]
  refine condMutualInfo_congr (isLaw_attach r.isLaw hκ) _ _ fun ω ω' _ _ => ?_
  exact eq_iff_rest k _ _

theorem local_side_zero (hP : IsLaw P) (hκ : ∀ i a, IsLaw (κ i a)) (k : Fin (m + 1))
    (b₀ : (A × B) × V) :
    condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 k)
      (fun ω => rest k (sideOf r proj ω.1)) (fun ω => proj (source r ω.1 k)) = 0 := by
  have h := attach_coord_zero r hP hκ k b₀ (fun y => y.2) (fun y => proj y.1)
    (fun x => rest k fun i => proj (x i).1) (fun _ => ())
    (fun x c => funext fun i => by simp [rest, Function.update_of_ne i.2]) (fun _ _ => rfl)
  rw [← h]
  refine condMutualInfo_congr (isLaw_attach r.isLaw hκ) _ _ fun ω ω' _ _ => ?_
  simp only [Prod.mk.injEq, and_true]
  exact Iff.rfl

omit [Fintype A] [Fintype B] in
theorem blockInfo_split (hκ : ∀ i a, IsLaw (κ i a)) (k : Fin (m + 1)) :
    blockInfo r proj C κ =
      condMutualInfo (attach r.μ (source r) κ) (fun ω => rest k ω.2) (fun ω => C ω.1)
        (fun ω => sideOf r proj ω.1) +
      condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 k) (fun ω => C ω.1)
        (fun ω => (sideOf r proj ω.1, rest k ω.2)) := by
  have hL := isLaw_attach (G := source r) r.isLaw hκ
  let v : Fin 4 → r.Ω × (Fin (m + 1) → V) → ℕ :=
    ![fun ω => code (ω.2 k), fun ω => code (rest k ω.2), fun ω => C ω.1,
      fun ω => code (sideOf r proj ω.1)]
  have d0 : Determines v {0} (fun ω => ω.2 k) := determines_code fun _ => rfl
  have d1 : Determines v {1} (fun ω => rest k ω.2) := determines_code fun _ => rfl
  have d2 : Determines v {2} (fun ω => C ω.1) := determines_eq fun _ => rfl
  have d3 : Determines v {3} (fun ω => sideOf r proj ω.1) := determines_code fun _ => rfl
  have d01 : Determines v {0, 1} (fun ω => ω.2) :=
    determines_of_iff (determines_congr (determines_pair d0 d1) (by decide))
      fun ω ω' => eq_iff_rest k _ _
  have d31 : Determines v {1, 3} (fun ω => (sideOf r proj ω.1, rest k ω.2)) :=
    determines_congr (determines_pair d3 d1) (by decide)
  unfold blockInfo
  rw [cmi_sets hL.1 d01 d2 d3 {0, 1, 3} {2, 3} {0, 1, 2, 3},
    cmi_sets hL.1 d1 d2 d3 {1, 3} {2, 3} {1, 2, 3},
    cmi_sets hL.1 d0 d2 d31 {0, 1, 3} {1, 2, 3} {0, 1, 2, 3}]
  ring

theorem coordInfo_eq (hP : IsLaw P) (hκ : ∀ i a, IsLaw (κ i a)) (k : Fin (m + 1))
    (b₀ : (A × B) × V) :
    coordInfo r proj C κ k =
      condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 k) (fun ω => C ω.1)
        (fun ω => (sideOf r proj ω.1, rest k ω.2)) := by
  have hL := isLaw_attach (G := source r) r.isLaw hκ
  have hz := rest_side_zero r proj hP hκ k b₀
  let v : Fin 4 → r.Ω × (Fin (m + 1) → V) → ℕ :=
    ![fun ω => code (ω.2 k), fun ω => code (rest k ω.2), fun ω => C ω.1,
      fun ω => code (sideOf r proj ω.1)]
  have d0 : Determines v {0} (fun ω => ω.2 k) := determines_code fun _ => rfl
  have d1 : Determines v {1} (fun ω => rest k ω.2) := determines_code fun _ => rfl
  have d2 : Determines v {2} (fun ω => C ω.1) := determines_eq fun _ => rfl
  have d3 : Determines v {3} (fun ω => sideOf r proj ω.1) := determines_code fun _ => rfl
  have d21 : Determines v {1, 2} (fun ω => (C ω.1, rest k ω.2)) :=
    determines_congr (determines_pair d2 d1) (by decide)
  have d31 : Determines v {1, 3} (fun ω => (sideOf r proj ω.1, rest k ω.2)) :=
    determines_congr (determines_pair d3 d1) (by decide)
  rw [cmi_sets hL.1 d0 d1 d3 {0, 3} {1, 3} {0, 1, 3}] at hz
  unfold coordInfo
  rw [cmi_sets hL.1 d0 d21 d3 {0, 3} {1, 2, 3} {0, 1, 2, 3},
    cmi_sets hL.1 d0 d2 d31 {0, 1, 3} {1, 2, 3} {0, 1, 2, 3}]
  linarith

theorem localInfo_le (hP : IsLaw P) (hκ : ∀ i a, IsLaw (κ i a)) (k : Fin (m + 1))
    (b₀ : (A × B) × V) : localInfo r proj C κ k ≤ coordInfo r proj C κ k := by
  have hL := isLaw_attach (G := source r) r.isLaw hκ
  have hz := local_side_zero r proj hP hκ k b₀
  let v : Fin 5 → r.Ω × (Fin (m + 1) → V) → ℕ :=
    ![fun ω => code (ω.2 k), fun ω => code (rest k ω.2), fun ω => C ω.1,
      fun ω => code (proj (source r ω.1 k)), fun ω => code (rest k (sideOf r proj ω.1))]
  have d0 : Determines v {0} (fun ω => ω.2 k) := determines_code fun _ => rfl
  have d1 : Determines v {1} (fun ω => rest k ω.2) := determines_code fun _ => rfl
  have d2 : Determines v {2} (fun ω => C ω.1) := determines_eq fun _ => rfl
  have d3 : Determines v {3} (fun ω => proj (source r ω.1 k)) := determines_code fun _ => rfl
  have d4 : Determines v {4} (fun ω => rest k (sideOf r proj ω.1)) := determines_code fun _ => rfl
  have d21 : Determines v {1, 2} (fun ω => (C ω.1, rest k ω.2)) :=
    determines_congr (determines_pair d2 d1) (by decide)
  have d34 : Determines v {3, 4} (fun ω => sideOf r proj ω.1) :=
    determines_of_iff (determines_congr (determines_pair d3 d4) (by decide))
      fun ω ω' => eq_iff_rest k _ _
  have hn := cmi_sets_nonneg hL v {0} {4} {1, 2, 3} {0, 1, 2, 3} {1, 2, 3, 4} {0, 1, 2, 3, 4}
  rw [cmi_sets hL.1 d0 d4 d3 {0, 3} {3, 4} {0, 3, 4}] at hz
  unfold localInfo coordInfo
  rw [cmi_sets hL.1 d0 d21 d3 {0, 3} {1, 2, 3} {0, 1, 2, 3},
    cmi_sets hL.1 d0 d21 d34 {0, 3, 4} {1, 2, 3, 4} {0, 1, 2, 3, 4}]
  linarith

end B0184
