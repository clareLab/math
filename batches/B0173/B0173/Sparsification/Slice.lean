module

public import B0173.Sparsification.Block

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n v : ℕ}

abbrev outsideConfigurations (f : Fin v → Fin n) : Type :=
  {c : Fin n → Fin 2 // ∀ a, c (f a) = 0}

def configurationSplit {f : Fin v → Fin n} (hf : Function.Injective f) :
    (Fin n → Fin 2) ≃ outsideConfigurations f × (Fin v → Fin 2) where
  toFun c := (⟨fun x => if ∃ a, f a = x then 0 else c x, fun a => by simp⟩, c ∘ f)
  invFun p := Function.extend f p.2 p.1.1
  left_inv c := by
    funext x
    dsimp only
    by_cases hx : ∃ a, f a = x
    · obtain ⟨a, rfl⟩ := hx
      simp [hf.extend_apply]
    · rw [Function.extend_apply' _ _ _ hx]
      simp [hx]
  right_inv p := by
    obtain ⟨⟨c₀, hc₀⟩, d⟩ := p
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext x
      by_cases hx : ∃ a, f a = x
      · obtain ⟨a, rfl⟩ := hx
        simp [hc₀ a]
      · simp only [hx, ite_false]
        rw [Function.extend_apply' _ _ _ hx]
    · funext a
      simp [hf.extend_apply]

theorem sum_configurations {f : Fin v → Fin n} (hf : Function.Injective f)
    (F : (Fin n → Fin 2) → ℝ) :
    ∑ c, F c = ∑ c₀ : outsideConfigurations f, ∑ d, F (Function.extend f d c₀.1) := by
  have h := Fintype.sum_equiv (configurationSplit hf).symm
    (fun p => F (Function.extend f p.2 p.1.1)) F fun p => rfl
  rw [← h, Fintype.sum_prod_type]

theorem extend_comp_swap {f : Fin v → Fin n} (hf : Function.Injective f) (d : Fin v → Fin 2)
    (c₀ : Fin n → Fin 2) (a b : Fin v) :
    Function.extend f d c₀ ∘ Equiv.swap (f a) (f b) =
      Function.extend f (d ∘ Equiv.swap a b) c₀ := by
  funext x
  by_cases hx : ∃ c, f c = x
  · obtain ⟨c, rfl⟩ := hx
    simp only [Function.comp_apply]
    rw [hf.swap_apply, hf.extend_apply, hf.extend_apply, Function.comp_apply]
  · have ha : x ≠ f a := fun h => hx ⟨a, h.symm⟩
    have hb : x ≠ f b := fun h => hx ⟨b, h.symm⟩
    simp only [Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb, Function.extend_apply' _ _ _ hx,
      Function.extend_apply' _ _ _ hx]

def sliceState (f : Fin v → Fin n) (ψ : (Fin n → Fin 2) → ℂ) (c₀ : outsideConfigurations f) :
    (Fin v → Fin 2) → ℂ :=
  fun d => ψ (Function.extend f d c₀.1)

theorem biasedEnergy_comp {f : Fin v → Fin n} (hf : Function.Injective f) (s : Fin n → ℝ)
    (ψ : (Fin n → Fin 2) → ℂ) (a b : Fin v) :
    biasedEnergy s ψ (f a) (f b) =
      ∑ c₀ : outsideConfigurations f, biasedEnergy (s ∘ f) (sliceState f ψ c₀) a b := by
  unfold biasedEnergy
  rw [sum_configurations hf]
  refine sum_congr rfl fun c₀ _ => sum_congr rfl fun d _ => ?_
  rw [hf.extend_apply, hf.extend_apply, extend_comp_swap hf]
  rfl

theorem sum_sum_comp {f : Fin v → Fin n} (hf : Function.Injective f)
    (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j ≠ 0 → (∃ a, f a = i) ∧ ∃ b, f b = j) :
    ∑ i, ∑ j, F i j = ∑ a, ∑ b, F (f a) (f b) := by
  have h1 : ∀ i, ∑ j, F i j = ∑ b, F i (f b) := by
    intro i
    rw [← sum_image (fun b _ b' _ h => hf h)]
    refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
    by_contra h
    exact hj (mem_image.2 ⟨(hF i j h).2.choose, mem_univ _, (hF i j h).2.choose_spec⟩)
  simp only [h1]
  rw [← sum_image (f := fun i => ∑ b, F i (f b)) (fun a _ a' _ h => hf h)]
  refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
  refine sum_eq_zero fun b _ => ?_
  by_contra h
  exact hi (mem_image.2 ⟨(hF i (f b) h).1.choose, mem_univ _, (hF i (f b) h).1.choose_spec⟩)

def pushWeight (f : Fin v → Fin n) (x : Matrix (Fin v) (Fin v) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ a, ∑ b, if f a = i ∧ f b = j then x a b else 0

def pullWeight (f : Fin v → Fin n) (w : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin v) (Fin v) ℝ :=
  fun a b => w (f a) (f b)

theorem pushWeight_apply {f : Fin v → Fin n} (hf : Function.Injective f)
    (x : Matrix (Fin v) (Fin v) ℝ) (a b : Fin v) : pushWeight f x (f a) (f b) = x a b := by
  unfold pushWeight
  rw [sum_eq_single a, sum_eq_single b]
  · simp
  · intro b' _ hb
    rw [ite_eq_right]
    exact fun h => hb (hf h.2)
  · simp
  · intro a' _ ha
    refine sum_eq_zero fun b' _ => ?_
    rw [ite_eq_right]
    exact fun h => ha (hf h.1)
  · simp

theorem mem_range_of_pushWeight_ne_zero {f : Fin v → Fin n} {x : Matrix (Fin v) (Fin v) ℝ}
    {i j : Fin n} (h : pushWeight f x i j ≠ 0) : (∃ a, f a = i) ∧ ∃ b, f b = j := by
  unfold pushWeight at h
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
  by_contra hc
  rw [ite_eq_right fun h' => hc ⟨⟨a, h'.1⟩, ⟨b, h'.2⟩⟩] at hb
  exact hb rfl

theorem pushWeight_pullWeight {f : Fin v → Fin n} (hf : Function.Injective f)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, w i j ≠ 0 → (∃ a, f a = i) ∧ ∃ b, f b = j) :
    pushWeight f (pullWeight f w) = w := by
  funext i j
  by_cases hij : (∃ a, f a = i) ∧ ∃ b, f b = j
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hij
    rw [pushWeight_apply hf]
    rfl
  · have h1 : pushWeight f (pullWeight f w) i j = 0 := by
      by_contra h
      exact hij (mem_range_of_pushWeight_ne_zero h)
    rw [h1]
    by_contra h
    exact hij (hw i j (Ne.symm h))

theorem bipartiteEnergy_pushWeight {f : Fin v → Fin n} (hf : Function.Injective f)
    (s : Fin n → ℝ) (x : Matrix (Fin v) (Fin v) ℝ) (ψ : (Fin n → Fin 2) → ℂ) :
    bipartiteEnergy s (pushWeight f x) ψ =
      ∑ c₀ : outsideConfigurations f, bipartiteEnergy (s ∘ f) x (sliceState f ψ c₀) := by
  unfold bipartiteEnergy
  rw [sum_sum_comp hf (fun i j => pushWeight f x i j * biasedEnergy s ψ i j) fun i j h =>
    mem_range_of_pushWeight_ne_zero (left_ne_zero_of_mul (b := biasedEnergy s ψ i j) h)]
  simp only [pushWeight_apply hf, biasedEnergy_comp hf, Finset.mul_sum]
  exact (sum_congr rfl fun a _ => sum_comm).trans sum_comm

theorem supportCount_pushWeight {f : Fin v → Fin n} (hf : Function.Injective f)
    (x : Matrix (Fin v) (Fin v) ℝ) : supportCount (pushWeight f x) = supportCount x := by
  unfold supportCount
  have e : (univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ pushWeight f x e.1 e.2 ≠ 0) =
      (univ.filter fun e : Fin v × Fin v => e.1 ≠ e.2 ∧ x e.1 e.2 ≠ 0).map
        ⟨Prod.map f f, hf.prodMap hf⟩ := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      Prod.exists, Prod.map_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, h⟩
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := mem_range_of_pushWeight_ne_zero h
      rw [pushWeight_apply hf] at h
      exact ⟨a, b, ⟨fun hab => hij (congrArg f hab), h⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨hab, h⟩, rfl, rfl⟩
      rw [pushWeight_apply hf]
      exact ⟨fun h' => hab (hf h'), h⟩
  rw [e, card_map]

def HasGapOn (V : Finset (Fin n)) (w : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : Prop :=
  ∀ g : Fin n → ℝ, γ * ∑ x ∈ V, (g x - (∑ y ∈ V, g y) / V.card) ^ 2 ≤
    ∑ i, ∑ j, if w i j ≠ 0 then (g i - g j) ^ 2 else 0

theorem hasGraphGap_pullWeight {V : Finset (Fin n)} {w : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (hgap : HasGapOn V w γ) (hwV : ∀ i j, w i j ≠ 0 → i ∈ V ∧ j ∈ V) :
    HasGraphGap (pullWeight (V.orderEmbOfFin rfl) w) γ := by
  set f := V.orderEmbOfFin rfl with hfdef
  have hf : Function.Injective f := f.injective
  have hrange : ∀ x, x ∈ V ↔ ∃ a, f a = x := fun x => by
    rw [← Set.mem_range, hfdef, Finset.range_orderEmbOfFin]
    rfl
  intro g
  set G : Fin n → ℝ := Function.extend f g 0
  have hG : ∀ a, G (f a) = g a := fun a => hf.extend_apply _ _ _
  have hsum : ∀ F : Fin n → ℝ, ∑ x ∈ V, F x = ∑ a, F (f a) := by
    intro F
    have h := Finset.map_orderEmbOfFin_univ V rfl
    have e : ∑ x ∈ univ.map (V.orderEmbOfFin rfl).toEmbedding, F x = ∑ a, F (f a) := by
      rw [sum_map]
      rfl
    rw [h] at e
    exact e
  have h1 := hgap G
  rw [hsum, hsum] at h1
  simp only [hG] at h1
  rw [sum_sum_comp hf (fun i j => if w i j ≠ 0 then (G i - G j) ^ 2 else 0) fun i j h => by
    have hw : w i j ≠ 0 := by
      by_contra h'
      exact h (ite_eq_right (not_not.2 h'))
    exact ⟨(hrange i).1 (hwV i j hw).1, (hrange j).1 (hwV i j hw).2⟩] at h1
  simp only [hG] at h1
  exact h1

theorem mem_iff_exists_orderEmbOfFin (V : Finset (Fin n)) (x : Fin n) :
    x ∈ V ↔ ∃ a, V.orderEmbOfFin rfl a = x := by
  rw [← Set.mem_range, Finset.range_orderEmbOfFin]
  rfl

theorem exists_block_sparsifier_on {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (α β : Fin m → ℝ)
    (hαβ : ∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) {L V : Finset (Fin n)}
    {w : Matrix (Fin n) (Fin n) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hwL : ∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) (hwV : ∀ i j, w i j ≠ 0 → i ∈ V ∧ j ∈ V)
    {θ : ℝ} (hθ : 0 < θ) (hw : ∀ i j, w i j = 0 ∨ θ ≤ w i j ∧ w i j ≤ 2 * θ) {γ : ℝ}
    (hγ : 0 < γ) (hgap : HasGapOn V w γ) {Λ : ℕ} (hΛ1 : 1 ≤ Λ) (hv : V.card + 1 ≤ 2 ^ Λ)
    (hΛ : 2 * m * Λ ≤ 2 ^ Λ) (hΛγ : 8 * K ^ 2 * supportCount w < 2 ^ Λ * γ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      (supportCount w' : ℝ) ≤ blockConstant K * Λ ^ 2 * supportCount w / (γ * ε ^ 2) + 1 ∧
      ∀ ν ψ, (1 - ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ ≤
          bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ∧
        bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ≤
          (1 + ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ := by
  set f := V.orderEmbOfFin rfl with hfdef
  have hf : Function.Injective f := f.injective
  have hwr : ∀ i j, w i j ≠ 0 → (∃ a, f a = i) ∧ ∃ b, f b = j := fun i j h =>
    ⟨(mem_iff_exists_orderEmbOfFin V i).1 (hwV i j h).1,
      (mem_iff_exists_orderEmbOfFin V j).1 (hwV i j h).2⟩
  have hpush := pushWeight_pullWeight hf hwr
  have hcount : supportCount (pullWeight f w) = supportCount w := by
    rw [← supportCount_pushWeight hf, hpush]
  set L' : Finset (Fin V.card) := univ.filter fun a => f a ∈ L with hL'
  have hside : ∀ ν, sideField L (α ν) (β ν) ∘ f = sideField L' (α ν) (β ν) := fun ν => by
    funext a
    simp [sideField, hL']
  obtain ⟨x', hx'0, hx'z, hx'N, hx'b⟩ := exists_block_sparsifier hK α β hαβ (L := L')
    (w := pullWeight f w) (fun a b => hw0 _ _) (fun a b h => by
      simp only [hL', mem_filter, mem_univ, true_and]
      exact hwL _ _ h) hθ (fun a b => hw _ _) hγ (hasGraphGap_pullWeight hgap hwV) hΛ1 hv hΛ
    (by rwa [hcount]) hε hε1
  refine ⟨pushWeight f x', fun i j => ?_, fun i j h => ?_, ?_, fun ν ψ => ?_⟩
  · exact sum_nonneg fun a _ => sum_nonneg fun b _ => by
      split_ifs
      · exact hx'0 a b
      · exact le_rfl
  · by_contra hne
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := mem_range_of_pushWeight_ne_zero hne
    rw [pushWeight_apply hf] at hne
    exact hne (hx'z a b h)
  · rw [supportCount_pushWeight hf, ← hcount]
    exact hx'N
  · rw [← hpush, bipartiteEnergy_pushWeight hf, bipartiteEnergy_pushWeight hf, hside ν, mul_sum,
      mul_sum]
    exact ⟨sum_le_sum fun c₀ _ => (hx'b ν (sliceState f ψ c₀)).1,
      sum_le_sum fun c₀ _ => (hx'b ν (sliceState f ψ c₀)).2⟩

end

end B0173
