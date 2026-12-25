module

public import B0113.Statements.Main

@[expose] public section

namespace B0113

open Finset

variable {Ω : Type} [DecidableEq Ω]

theorem override_of_mem {G : Finset Ω} (w : G → Bool) (x : Word Ω) {i : Ω} (hi : i ∈ G) :
    override G w x i = w ⟨i, hi⟩ := by
  simp [override, hi]

theorem override_of_notMem {G : Finset Ω} (w : G → Bool) (x : Word Ω) {i : Ω} (hi : i ∉ G) :
    override G w x i = x i := by
  simp [override, hi]

theorem override_override (G : Finset Ω) (w : G → Bool) (x : Word Ω) :
    override G w (override G w x) = override G w x := by
  funext i
  by_cases hi : i ∈ G
  · simp [override_of_mem _ _ hi]
  · simp [override_of_notMem _ _ hi]

theorem override_eq_self {G : Finset Ω} {w : G → Bool} {x : Word Ω}
    (hx : ∀ i (hi : i ∈ G), x i = w ⟨i, hi⟩) : override G w x = x := by
  funext i
  by_cases hi : i ∈ G
  · rw [override_of_mem _ _ hi, hx i hi]
  · rw [override_of_notMem _ _ hi]

theorem distOff_le_card [Fintype Ω] {S T : Finset Ω} {x z : Word Ω}
    (h : ∀ i, i ∉ S → x i ≠ z i → i ∈ T) : distOff S x z ≤ T.card := by
  unfold distOff
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi
  exact h i hi.1 hi.2

theorem distOff_le_distOff [Fintype Ω] {S S' : Finset Ω} {x z x' z' : Word Ω}
    (h : ∀ i, i ∉ S → x i ≠ z i → i ∉ S' ∧ x' i ≠ z' i) : distOff S x z ≤ distOff S' x' z' := by
  unfold distOff
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact h i hi.1 hi.2

def TreeComputable (f : Word Ω → Bool) (P : Finset Ω) (y : Word Ω) (m : ℕ) : Prop :=
  ∃ t : DTree Ω, ∀ x, (∀ i ∈ P, x i = y i) → t.eval x = f x ∧ t.cost x ≤ m

omit [DecidableEq Ω] in
theorem TreeComputable.mono {f : Word Ω → Bool} {P : Finset Ω} {y : Word Ω} {m m' : ℕ}
    (h : TreeComputable f P y m) (hm : m ≤ m') : TreeComputable f P y m' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun x hx => ⟨(ht x hx).1, (ht x hx).2.trans hm⟩⟩

theorem treeComputable_read (f : Word Ω → Bool) (m : ℕ) (A : Finset Ω) :
    ∀ (U : Finset Ω) (y : Word Ω), (∀ y', TreeComputable f (U ∪ A) y' m) →
      TreeComputable f U y (A.card + m) := by
  induction A using Finset.induction_on with
  | empty =>
    intro U y h
    simpa using h y
  | @insert a A ha ih =>
    intro U y h
    have h' : ∀ b : Bool, TreeComputable f (insert a U) (Function.update y a b) (A.card + m) := by
      intro b
      apply ih
      intro y'
      have e : insert a U ∪ A = U ∪ insert a A := by
        ext i
        simp only [mem_union, mem_insert]
        tauto
      rw [e]
      exact h y'
    choose t ht using h'
    refine ⟨.query a t, fun x hx => ?_⟩
    have hx' : ∀ i ∈ insert a U, x i = Function.update y a (x a) i := by
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp
      · rw [Function.update_of_ne hia]
        exact hx i ((mem_insert.mp hi).resolve_left hia)
    obtain ⟨h1, h2⟩ := ht (x a) x hx'
    refine ⟨by simpa [DTree.eval] using h1, ?_⟩
    simp only [DTree.cost, card_insert_of_notMem ha]
    omega

theorem treeComputable_of_dependsOn {f : Word Ω → Bool} {U : Finset Ω} (hf : DependsOn f U)
    (y : Word Ω) : TreeComputable f ∅ y U.card := by
  have := treeComputable_read f 0 U ∅ y (fun y' =>
    ⟨.leaf (f y'), fun x hx => ⟨hf y' x (fun i hi => (hx i (by simpa using hi)).symm),
      by simp [DTree.cost]⟩⟩)
  simpa using this

theorem treeComputable_of_residuals {f : Word Ω → Bool} {G : Finset Ω} {m : ℕ}
    (h : ∀ w : G → Bool, ∀ y, TreeComputable (fun x => f (override G w x)) ∅ y m) (y : Word Ω) :
    TreeComputable f G y m := by
  obtain ⟨t, ht⟩ := h (fun i => y i) y
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := ht x (by simp)
  refine ⟨?_, h2⟩
  rw [h1]
  exact congrArg f (override_eq_self fun i hi => hx i hi)

theorem treeComputable_of_batched {k q : ℕ} {f : Word Ω → Bool} (hf : Batched k q f)
    (y : Word Ω) : TreeComputable f ∅ y q := by
  induction k generalizing q f y with
  | zero =>
    obtain ⟨U, hU, hd⟩ := hf
    exact (treeComputable_of_dependsOn hd y).mono hU
  | succ k ih =>
    obtain ⟨G, hG, hres⟩ := hf
    have h1 : ∀ y', TreeComputable f (∅ ∪ G) y' (q - G.card) := by
      intro y'
      rw [empty_union]
      exact treeComputable_of_residuals (fun w y'' => ih (hres w) y'') y'
    have := treeComputable_read f (q - G.card) G ∅ y h1
    exact this.mono (by omega)

theorem exists_tree_of_batched {k q : ℕ} {f : Word Ω → Bool} (hf : Batched k q f) :
    ∃ t : DTree Ω, (∀ x, t.cost x ≤ q) ∧ t.eval = f := by
  obtain ⟨t, ht⟩ := treeComputable_of_batched hf (fun _ => false)
  exact ⟨t, fun x => (ht x (by simp)).2, funext fun x => (ht x (by simp)).1⟩

theorem robust_override [Fintype Ω] {f : Word Ω → Bool} {h r : ℕ} (hrob : Robust f h r)
    {G : Finset Ω} (hG : G.card ≤ h) (w : G → Bool) :
    Robust (fun x => f (override G w x)) (h - G.card) r := by
  intro S hS b
  obtain ⟨z, hz⟩ := hrob (G ∪ S) ((card_union_le _ _).trans (by omega)) b
  refine ⟨z, fun x hx => hz _ (le_trans (distOff_le_distOff fun i hi hne => ?_) hx)⟩
  have hiG : i ∉ G := fun h' => hi (mem_union_left _ h')
  refine ⟨fun h' => hi (mem_union_right _ h'), ?_⟩
  rwa [override_of_notMem _ _ hiG] at hne

theorem robust_mono [Fintype Ω] {f : Word Ω → Bool} {h r h' : ℕ} (hrob : Robust f h r)
    (hh : h' ≤ h) : Robust f h' r := fun S hS => hrob S (hS.trans hh)

theorem card_le_of_dependsOn [Fintype Ω] {f : Word Ω → Bool} {U : Finset Ω} {h r : ℕ}
    (hf : DependsOn f U) (hrob : Robust f h r) : 2 * (h + r) + 1 ≤ U.card := by
  by_contra! hlt
  obtain ⟨X, hXU, hX⟩ := exists_subset_card_eq (min_le_right h U.card)
  have hUX : (U \ X).card = U.card - X.card := card_sdiff_of_subset hXU
  obtain ⟨Y, hYU, hY⟩ := exists_subset_card_eq (min_le_right h (U \ X).card)
  obtain ⟨W, hW⟩ : ∃ W, W = (U \ X) \ Y := ⟨_, rfl⟩
  have hWc : W.card = U.card - X.card - Y.card := by
    rw [hW, card_sdiff_of_subset hYU, hUX]
  obtain ⟨W1, hW1, hW1c⟩ := exists_subset_card_eq (min_le_right r W.card)
  have hW0c : (W \ W1).card = W.card - W1.card := card_sdiff_of_subset hW1
  obtain ⟨z0, hz0⟩ := hrob X (by omega) false
  obtain ⟨z1, hz1⟩ := hrob Y (by omega) true
  let x : Word Ω := fun i => if i ∈ X ∪ W1 then z1 i else z0 i
  let x' : Word Ω := fun i => if i ∈ U then x i else z1 i
  have hx : f x = false := hz0 x (le_trans (distOff_le_card (T := W1) fun i hi hne => by
    by_contra hiW
    exact hne (by simp [x, hi, hiW])) (by omega))
  have hxx : f x' = f x := hf x' x (fun i hi => by simp [x', hi])
  have hx' : f x' = true := hz1 x' (le_trans (distOff_le_card (T := W \ W1) fun i hi hne => by
    have hiU : i ∈ U := by
      by_contra hiU
      exact hne (by simp [x', hiU])
    have hiX : i ∉ X := fun hiX => hne (by simp [x', x, hiU, hiX])
    have hiW1 : i ∉ W1 := fun hiW1 => hne (by simp [x', x, hiU, hiW1])
    simp only [hW, mem_sdiff]
    exact ⟨⟨⟨hiU, hiX⟩, hi⟩, hiW1⟩) (by omega))
  rw [hxx, hx] at hx'
  exact Bool.false_ne_true hx'

def majority (V : Finset Ω) (k : ℕ) (x : Word Ω) : Bool :=
  decide (k < (V.filter fun i => x i = true).card)

omit [DecidableEq Ω] in
theorem majority_eq {V : Finset Ω} {k : ℕ} (hV : V.card = 2 * k + 1) {x : Word Ω} {b : Bool}
    (hx : (V.filter fun i => x i ≠ b).card ≤ k) : majority V k x = b := by
  have hsplit := card_filter_add_card_filter_not (s := V) (fun i => x i = true)
  cases b with
  | false =>
    simp only [ne_eq, Bool.not_eq_false] at hx
    simp [majority, hx]
  | true =>
    simp only [ne_eq, Bool.not_eq_true] at hx hsplit
    simp only [majority, decide_eq_true_eq]
    omega

omit [DecidableEq Ω] in
theorem majority_dependsOn (V : Finset Ω) (k : ℕ) : DependsOn (majority V k) V := by
  intro x y hxy
  have e : V.filter (fun i => x i = true) = V.filter (fun i => y i = true) :=
    filter_congr fun i hi => by rw [hxy i hi]
  simp only [majority, e]

end B0113
