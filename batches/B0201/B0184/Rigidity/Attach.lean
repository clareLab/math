module

public import B0184.Rigidity.Product

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Coordinate

variable {β γ δ : Type} [Fintype β]

def Ignores {n : ℕ} (k : Fin n) (Φ : (Fin n → β) → δ) : Prop :=
  ∀ x b, Φ (Function.update x k b) = Φ x

theorem law_productLaw_coord {m : ℕ} {q : Fin (m + 1) → β → ℝ} (hq : ∀ i, IsLaw (q i))
    (k : Fin (m + 1)) (f : β → γ) (c : γ) :
    law (productLaw q) (fun x => f (x k)) c = law (q k) f c := by
  have h := law_productLaw_split q k f (fun _ => ()) c ()
  have h1 : law (productLaw fun j => q (k.succAbove j)) (fun _ => ()) () = 1 := by
    rw [law_def]
    simp [(isLaw_productLaw fun j => hq (k.succAbove j)).2]
  rw [h1, mul_one] at h
  rw [← h]
  exact law_eq_of_iff _ fun x => by simp

theorem indepPair_productLaw {m : ℕ} {q : Fin (m + 1) → β → ℝ} (hq : ∀ i, IsLaw (q i))
    (k : Fin (m + 1)) (b₀ : β) (f : β → γ) (Φ : (Fin (m + 1) → β) → δ) (hΦ : Ignores k Φ) :
    IndepPair (productLaw q) (fun x => f (x k)) Φ := by
  intro c d
  rw [law_productLaw_ignore q k b₀ f Φ hΦ c d, law_productLaw_coord hq k f c,
    law_productLaw_ignore_single k (hq k) b₀ Φ hΦ d]

end Coordinate

section Attach

variable {Ω α V γ δ η : Type} [Fintype Ω] [Fintype V] {n : ℕ}

def attach (μ : Ω → ℝ) (G : Ω → Fin n → α) (κ : Fin n → α → V → ℝ)
    (ω : Ω × (Fin n → V)) : ℝ :=
  μ ω.1 * productLaw (fun i => κ i (G ω.1 i)) ω.2

variable {μ : Ω → ℝ} {G : Ω → Fin n → α} {κ : Fin n → α → V → ℝ}

theorem law_attach (μ : Ω → ℝ) (G : Ω → Fin n → α) (κ : Fin n → α → V → ℝ) (F : Ω → γ)
    (Φ : (Fin n → V) → δ) (c : γ) (d : δ) :
    law (attach μ G κ) (fun ω => (F ω.1, Φ ω.2)) (c, d) =
      ∑ ω ∈ univ.filter (fun ω => F ω = c),
        μ ω * law (productLaw fun i => κ i (G ω i)) Φ d := by
  rw [law_def, sum_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hc : F ω = c
  · simp only [hc, ite_true, law_def, sum_filter, mul_sum, attach, Prod.mk.injEq,
      true_and]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  · simp [hc]

theorem isLaw_attach (hμ : IsLaw μ) (hκ : ∀ i a, IsLaw (κ i a)) : IsLaw (attach μ G κ) := by
  refine ⟨fun ω => mul_nonneg (hμ.1 _) (productLaw_nonneg (fun i b => (hκ i _).1 b) _), ?_⟩
  have h1 : ∀ ω, ∑ w, productLaw (fun i => κ i (G ω i)) w = 1 :=
    fun ω => (isLaw_productLaw fun i => hκ i (G ω i)).2
  rw [Fintype.sum_prod_type]
  simp only [attach, ← mul_sum, h1, mul_one]
  exact hμ.2

theorem law_attach_fst (hκ : ∀ i a, IsLaw (κ i a)) (F : Ω → γ) (c : γ) :
    law (attach μ G κ) (fun ω => F ω.1) c = law μ F c := by
  rw [law_eq_of_iff (attach μ G κ) (f := fun ω => F ω.1) (g := fun ω => (F ω.1, ()))
    (a := c) (b := (c, ())) (fun ω => by simp), law_attach μ G κ F (fun _ => ()) c (),
    law_def]
  refine sum_congr rfl fun ω _ => ?_
  have h1 : law (productLaw fun i => κ i (G ω i)) (fun _ => ()) () = 1 := by
    rw [law_def]
    simp [(isLaw_productLaw fun i => hκ i (G ω i)).2]
  rw [h1, mul_one]

omit [Fintype Ω] [Fintype V] in
theorem attach_update_mix (hμ : ∀ ω, 0 ≤ μ ω) {k : Fin n} {κ₁ κ₂ κ₃ : α → V → ℝ} {p : ℝ}
    (h : ∀ ω, 0 < μ ω → ∀ w, κ₁ (G ω k) w = p * κ₂ (G ω k) w + (1 - p) * κ₃ (G ω k) w)
    (ω : Ω × (Fin n → V)) :
    attach μ G (Function.update κ k κ₁) ω =
      p * attach μ G (Function.update κ k κ₂) ω +
        (1 - p) * attach μ G (Function.update κ k κ₃) ω := by
  have e : ∀ κ' : α → V → ℝ,
      productLaw (fun i => Function.update κ k κ' i (G ω.1 i)) ω.2 =
        κ' (G ω.1 k) (ω.2 k) * ∏ i ∈ univ.erase k, κ i (G ω.1 i) (ω.2 i) := by
    intro κ'
    unfold productLaw
    rw [← mul_prod_erase univ _ (mem_univ k)]
    dsimp only
    rw [Function.update_self]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  unfold attach
  rw [e, e, e]
  rcases (hμ ω.1).eq_or_lt with h0 | h0
  · rw [← h0]
    ring
  · rw [h ω.1 h0]
    ring

theorem law_attach_update {m : ℕ} {G : Ω → Fin (m + 1) → α} {κ : Fin (m + 1) → α → V → ℝ}
    (k : Fin (m + 1)) {κ₁ κ₂ : α → V → ℝ} (h₁ : ∀ a, IsLaw (κ₁ a)) (h₂ : ∀ a, IsLaw (κ₂ a))
    (v₀ : V) (F : Ω → γ) (Φ : (Fin (m + 1) → V) → δ) (hΦ : Ignores k Φ) (x : γ × δ) :
    law (attach μ G (Function.update κ k κ₁)) (fun ω => (F ω.1, Φ ω.2)) x =
      law (attach μ G (Function.update κ k κ₂)) (fun ω => (F ω.1, Φ ω.2)) x := by
  obtain ⟨c, d⟩ := x
  rw [law_attach μ G _ F Φ c d, law_attach μ G _ F Φ c d]
  refine sum_congr rfl fun ω _ => ?_
  rw [law_productLaw_ignore_single k (by simpa using h₁ (G ω k)) v₀ Φ hΦ d,
    law_productLaw_ignore_single k (by simpa using h₂ (G ω k)) v₀ Φ hΦ d]
  simp only [ne_eq, Fin.succAbove_ne, not_false_eq_true, Function.update_of_ne]

theorem attach_markov {m : ℕ} {G : Ω → Fin (m + 1) → α} {κ : Fin (m + 1) → α → V → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hκ : ∀ i a, IsLaw (κ i a)) (k : Fin (m + 1)) (v₀ : V) (H : Ω → η)
    (θ : η → V → ℝ) (hθ : ∀ ω, 0 < μ ω → κ k (G ω k) = θ (H ω)) (F : Ω → γ)
    (Φ : (Fin (m + 1) → V) → δ) (hΦ : Ignores k Φ) :
    condMutualInfo (attach μ G κ) (fun ω => ω.2 k) (fun ω => (F ω.1, Φ ω.2))
      (fun ω => H ω.1) = 0 := by
  have ha : ∀ ω, 0 ≤ attach μ G κ ω :=
    fun ω => mul_nonneg (hμ _) (productLaw_nonneg (fun i b => (hκ i _).1 b) _)
  refine condMutualInfo_eq_zero_of_factor ha _ _ _ θ ?_ ?_
  · intro v t h
    obtain ⟨f, d⟩ := t
    have e1 : law (attach μ G κ) (fun ω => (ω.2 k, (F ω.1, Φ ω.2), H ω.1)) (v, (f, d), h) =
        law (attach μ G κ) (fun ω => ((F ω.1, H ω.1), (ω.2 k, Φ ω.2))) ((f, h), (v, d)) :=
      law_eq_of_iff _ fun ω => by simp only [Prod.mk.injEq]; tauto
    have e2 : law (attach μ G κ) (fun ω => ((F ω.1, Φ ω.2), H ω.1)) ((f, d), h) =
        law (attach μ G κ) (fun ω => ((F ω.1, H ω.1), Φ ω.2)) ((f, h), d) :=
      law_eq_of_iff _ fun ω => by simp only [Prod.mk.injEq]; tauto
    change law (attach μ G κ) (fun ω => (ω.2 k, (F ω.1, Φ ω.2), H ω.1)) (v, (f, d), h) =
      law (attach μ G κ) (fun ω => ((F ω.1, Φ ω.2), H ω.1)) ((f, d), h) * θ h v
    rw [e1, e2, law_attach μ G κ (fun ω => (F ω, H ω)) (fun x => (x k, Φ x)) (f, h) (v, d),
      law_attach μ G κ (fun ω => (F ω, H ω)) Φ (f, h) d, sum_mul]
    refine sum_congr rfl fun ω hω => ?_
    erw [law_productLaw_ignore _ k v₀ id Φ hΦ v d,
      law_productLaw_ignore_single k (hκ k (G ω k)) v₀ Φ hΦ d, law_id]
    rcases (hμ ω).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω
      rw [hθ ω h0, hω.2]
      ring
  · intro v h
    have e1 : law (attach μ G κ) (fun ω => (ω.2 k, H ω.1)) (v, h) =
        law (attach μ G κ) (fun ω => (H ω.1, (fun x : Fin (m + 1) → V => x k) ω.2)) (h, v) :=
      law_eq_of_iff _ fun ω => by simp only [Prod.mk.injEq]; tauto
    rw [e1, law_attach μ G κ H (fun x => x k) h v, law_attach_fst hκ, law_def, sum_mul]
    refine sum_congr rfl fun ω hω => ?_
    erw [law_productLaw_coord (fun i => hκ i (G ω i)) k id v, law_id]
    rcases (hμ ω).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · simp only [mem_filter, mem_univ, true_and] at hω
      rw [hθ ω h0, hω]

theorem attach_block_markov (hμ : ∀ ω, 0 ≤ μ ω) (hκ : ∀ i a, IsLaw (κ i a)) (F : Ω → γ) :
    condMutualInfo (attach μ G κ) (fun ω => ω.2) (fun ω => F ω.1) (fun ω => G ω.1) = 0 := by
  have ha : ∀ ω, 0 ≤ attach μ G κ ω :=
    fun ω => mul_nonneg (hμ _) (productLaw_nonneg (fun i b => (hκ i _).1 b) _)
  refine condMutualInfo_eq_zero_of_factor ha _ _ _
    (fun g w => productLaw (fun i => κ i (g i)) w) ?_ ?_
  · intro w f g
    have e1 : law (attach μ G κ) (fun ω => (ω.2, F ω.1, G ω.1)) (w, f, g) =
        law (attach μ G κ) (fun ω => ((F ω.1, G ω.1), id ω.2)) ((f, g), w) :=
      law_eq_of_iff _ fun ω => by simp only [Prod.mk.injEq, id]; tauto
    rw [e1, law_attach μ G κ (fun ω => (F ω, G ω)) id (f, g) w,
      law_attach_fst hκ (fun ω => (F ω, G ω)), law_def, sum_mul]
    refine sum_congr rfl fun ω hω => ?_
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω
    rw [law_id, hω.2]
  · intro w g
    have e1 : law (attach μ G κ) (fun ω => (ω.2, G ω.1)) (w, g) =
        law (attach μ G κ) (fun ω => (G ω.1, id ω.2)) (g, w) :=
      law_eq_of_iff _ fun ω => by simp only [Prod.mk.injEq, id]; tauto
    rw [e1, law_attach μ G κ G id g w, law_attach_fst hκ, law_def, sum_mul]
    refine sum_congr rfl fun ω hω => ?_
    simp only [mem_filter, mem_univ, true_and] at hω
    rw [law_id, hω]

end Attach

section Source

variable {Ω A B V γ : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype V] {n : ℕ}
variable {μ : Ω → ℝ} {G : Ω → Fin n → A × B} {κ : Fin n → A × B → V → ℝ} {P : Table A B}

def zipped (G : Ω → Fin n → A × B) (ω : Ω × (Fin n → V)) : Fin n → (A × B) × V :=
  fun i => (G ω.1 i, ω.2 i)

omit [Fintype A] [Fintype B] in
theorem law_attach_zipped (hsrc : ∀ g, law μ G g = ∏ i, P (g i)) (x : Fin n → (A × B) × V) :
    law (attach μ G κ) (zipped G) x = productLaw (fun i => channelWeight P (κ i)) x := by
  have e1 : law (attach μ G κ) (zipped G) x =
      law (attach μ G κ) (fun ω => (G ω.1, id ω.2)) (fun i => (x i).1, fun i => (x i).2) :=
    law_eq_of_iff _ fun ω => by
      simp only [zipped, funext_iff, id, Prod.ext_iff, forall_and]
  rw [e1, law_attach μ G κ G id]
  refine (sum_congr rfl fun ω hω => (?_ : _ =
    μ ω * productLaw (fun i => κ i (x i).1) (fun i => (x i).2))).trans ?_
  · simp only [mem_filter, mem_univ, true_and] at hω
    rw [law_id, hω]
  · rw [← sum_mul]
    have h := hsrc (fun i => (x i).1)
    rw [law_def] at h
    rw [show productLaw (fun i => channelWeight P (κ i)) x =
        (∏ i, P (x i).1) * productLaw (fun i => κ i (x i).1) (fun i => (x i).2) by
      simp only [productLaw, channelWeight, prod_mul_distrib]]
    congr 1

omit [Fintype Ω] [Fintype A] [Fintype B] in
theorem attach_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (hκ : ∀ i a, IsLaw (κ i a))
    (ω : Ω × (Fin n → V)) : 0 ≤ attach μ G κ ω :=
  mul_nonneg (hμ _) (productLaw_nonneg (fun i b => (hκ i _).1 b) _)

theorem channelProduct_nonneg (hP : IsLaw P) (hκ : ∀ i a, IsLaw (κ i a))
    (x : Fin n → (A × B) × V) : 0 ≤ productLaw (fun i => channelWeight P (κ i)) x :=
  productLaw_nonneg (fun i _ => mul_nonneg (hP.1 _) ((hκ i _).1 _)) x

theorem law_attach_zipped_comp (hP : IsLaw P) (hsrc : ∀ g, law μ G g = ∏ i, P (g i))
    (hκ : ∀ i a, IsLaw (κ i a)) (hμ : ∀ ω, 0 ≤ μ ω) (Ψ : (Fin n → (A × B) × V) → γ) (d : γ) :
    law (attach μ G κ) (fun ω => Ψ (zipped G ω)) d =
      law (productLaw fun i => channelWeight P (κ i)) Ψ d :=
  law_comp_eq (attach_nonneg hμ hκ) (channelProduct_nonneg hP hκ)
    (f := zipped G) (g := id) (fun x => by rw [law_attach_zipped hsrc, law_id]) Ψ d

theorem condMutualInfo_attach_zipped {σ τ η : Type} (hP : IsLaw P)
    (hsrc : ∀ g, law μ G g = ∏ i, P (g i)) (hκ : ∀ i a, IsLaw (κ i a)) (hμ : ∀ ω, 0 ≤ μ ω)
    (S : (Fin n → (A × B) × V) → σ) (T : (Fin n → (A × B) × V) → τ)
    (H : (Fin n → (A × B) × V) → η) :
    condMutualInfo (attach μ G κ) (fun ω => S (zipped G ω)) (fun ω => T (zipped G ω))
        (fun ω => H (zipped G ω)) =
      condMutualInfo (productLaw fun i => channelWeight P (κ i)) S T H :=
  condMutualInfo_eq_of_law (attach_nonneg hμ hκ) (channelProduct_nonneg hP hκ) fun x =>
    law_attach_zipped_comp hP hsrc hκ hμ (fun y => (S y, T y, H y)) x

theorem entropy_attach_zipped (hP : IsLaw P) (hsrc : ∀ g, law μ G g = ∏ i, P (g i))
    (hκ : ∀ i a, IsLaw (κ i a)) (hμ : ∀ ω, 0 ≤ μ ω) (S : (Fin n → (A × B) × V) → γ) :
    entropy (attach μ G κ) (fun ω => S (zipped G ω)) =
      entropy (productLaw fun i => channelWeight P (κ i)) S :=
  entropy_eq_of_law_eq (attach_nonneg hμ hκ) (channelProduct_nonneg hP hκ) _ _ fun x =>
    law_attach_zipped_comp hP hsrc hκ hμ S x

end Source

end B0184
