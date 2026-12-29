module

public import B0184.Rigidity.Optimal
public import B0184.Extraction.Estimate

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Shannon

variable {Ω Ω' σ τ τ' η α β : Type} [Fintype Ω] [Fintype Ω'] {μ : Ω → ℝ}

theorem law_id (μ : Ω → ℝ) (x : Ω) : law μ id x = μ x := by
  rw [law_def, sum_filter, sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem condMutualInfo_eq_zero_of_factor (hμ : ∀ ω, 0 ≤ μ ω) (S : Ω → σ) (T : Ω → τ)
    (H : Ω → η) (β : η → σ → ℝ)
    (h1 : ∀ s t h, law μ (fun ω => (S ω, T ω, H ω)) (s, t, h) =
      law μ (fun ω => (T ω, H ω)) (t, h) * β h s)
    (h2 : ∀ s h, law μ (fun ω => (S ω, H ω)) (s, h) = law μ H h * β h s) :
    condMutualInfo μ S T H = 0 := by
  rw [condMutualInfo_eq hμ]
  refine sum_eq_zero fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  have ha := (law_pos hμ (fun ω => (T ω, H ω)) h0).ne'
  have hb := (law_pos hμ (fun ω => (S ω, H ω)) h0).ne'
  rw [h2] at hb
  rw [h1, h2]
  rw [show law μ (fun ω => (T ω, H ω)) (T ω, H ω) * β (H ω) (S ω) * law μ H (H ω) =
      law μ H (H ω) * β (H ω) (S ω) * law μ (fun ω => (T ω, H ω)) (T ω, H ω) by ring,
    div_self (mul_ne_zero hb ha), log_one, mul_zero]

theorem condMutualInfo_eq_zero_of_indep {σ₂ η₂ : Type} [Fintype σ] [Fintype η] [Fintype σ₂]
    [Fintype η₂] (hμ : ∀ ω, 0 ≤ μ ω) (S : Ω → σ) (H : Ω → η) (S₂ : Ω → σ₂) (H₂ : Ω → η₂)
    (h : IndepPair μ (fun ω => (S ω, H ω)) (fun ω => (S₂ ω, H₂ ω))) :
    condMutualInfo μ S S₂ (fun ω => (H ω, H₂ ω)) = 0 := by
  have hH : ∀ a b, law μ (fun ω => (H ω, (S₂ ω, H₂ ω))) (a, b) =
      law μ H a * law μ (fun ω => (S₂ ω, H₂ ω)) b := fun a b => indepPair_comp h Prod.snd id a b
  have hH2 : ∀ a b, law μ (fun ω => ((S ω, H ω), H₂ ω)) (a, b) =
      law μ (fun ω => (S ω, H ω)) a * law μ H₂ b := fun a b => indepPair_comp h id Prod.snd a b
  have hHH : ∀ a b, law μ (fun ω => (H ω, H₂ ω)) (a, b) = law μ H a * law μ H₂ b :=
    fun a b => indepPair_comp h Prod.snd Prod.snd a b
  have hz : ∀ s a, law μ H a = 0 → law μ (fun ω => (S ω, H ω)) (s, a) = 0 := fun s a h0 =>
    le_antisymm (h0 ▸ law_le_law hμ fun ω e => (Prod.mk.inj e).2) (law_nonneg hμ _ _)
  refine condMutualInfo_eq_zero_of_factor hμ S S₂ _
    (fun hh s => law μ (fun ω => (S ω, H ω)) (s, hh.1) / law μ H hh.1) ?_ ?_
  · intro s t hh
    obtain ⟨a, b⟩ := hh
    have e1 : law μ (fun ω => (S ω, S₂ ω, (H ω, H₂ ω))) (s, t, (a, b)) =
        law μ (fun ω => ((S ω, H ω), (S₂ ω, H₂ ω))) ((s, a), (t, b)) :=
      law_eq_of_iff μ fun ω => by simp only [Prod.mk.injEq]; tauto
    have e2 : law μ (fun ω => (S₂ ω, (H ω, H₂ ω))) (t, (a, b)) =
        law μ (fun ω => (H ω, (S₂ ω, H₂ ω))) (a, (t, b)) :=
      law_eq_of_iff μ fun ω => by simp only [Prod.mk.injEq]; tauto
    change law μ (fun ω => (S ω, S₂ ω, (H ω, H₂ ω))) (s, t, (a, b)) =
      law μ (fun ω => (S₂ ω, (H ω, H₂ ω))) (t, (a, b)) *
        (law μ (fun ω => (S ω, H ω)) (s, a) / law μ H a)
    rw [e1, e2, h, hH]
    rcases (law_nonneg hμ H a).eq_or_lt with h0 | h0
    · rw [hz s a h0.symm, ← h0]
      simp
    · field_simp
  · intro s hh
    obtain ⟨a, b⟩ := hh
    have e1 : law μ (fun ω => (S ω, (H ω, H₂ ω))) (s, (a, b)) =
        law μ (fun ω => ((S ω, H ω), H₂ ω)) ((s, a), b) :=
      law_eq_of_iff μ fun ω => by simp only [Prod.mk.injEq]; tauto
    change law μ (fun ω => (S ω, (H ω, H₂ ω))) (s, (a, b)) =
      law μ (fun ω => (H ω, H₂ ω)) (a, b) * (law μ (fun ω => (S ω, H ω)) (s, a) / law μ H a)
    rw [e1, hH2, hHH]
    rcases (law_nonneg hμ H a).eq_or_lt with h0 | h0
    · rw [hz s a h0.symm, ← h0]
      simp
    · field_simp

theorem condMutualInfo_chain (hμ : IsLaw μ) (S : Ω → σ) (T : Ω → τ) (T' : Ω → τ')
    (H : Ω → η) :
    condMutualInfo μ S (fun ω => (T ω, T' ω)) H =
      condMutualInfo μ S T H + condMutualInfo μ S T' (fun ω => (T ω, H ω)) := by
  have e1 : entropy μ (fun ω => ((T ω, T' ω), H ω)) = entropy μ (fun ω => (T' ω, T ω, H ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy μ (fun ω => (S ω, (T ω, T' ω), H ω)) =
      entropy μ (fun ω => (S ω, T' ω, T ω, H ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  unfold condMutualInfo
  dsimp only
  rw [e1, e2]
  ring

theorem condMutualInfo_le_of_isFnOf (hμ : IsLaw μ) (S : Ω → σ) {T : Ω → τ} {T' : Ω → τ'}
    (h : IsFnOf μ T' T) (H : Ω → η) :
    condMutualInfo μ S T' H ≤ condMutualInfo μ S T H := by
  have hc := condMutualInfo_chain hμ S T' T H
  have e : condMutualInfo μ S (fun ω => (T' ω, T ω)) H = condMutualInfo μ S T H := by
    have e1 : entropy μ (fun ω => ((T' ω, T ω), H ω)) = entropy μ (fun ω => (T ω, H ω)) :=
      entropy_congr hμ.1 fun i k hi hk => by
        simp only [Prod.mk.injEq]
        exact ⟨fun e => ⟨e.1.2, e.2⟩, fun e => ⟨⟨h i k hi hk e.1, e.1⟩, e.2⟩⟩
    have e2 : entropy μ (fun ω => (S ω, (T' ω, T ω), H ω)) =
        entropy μ (fun ω => (S ω, T ω, H ω)) :=
      entropy_congr hμ.1 fun i k hi hk => by
        simp only [Prod.mk.injEq]
        exact ⟨fun e => ⟨e.1, e.2.1.2, e.2.2⟩,
          fun e => ⟨e.1, ⟨h i k hi hk e.2.1, e.2.1⟩, e.2.2⟩⟩
    unfold condMutualInfo
    rw [e1, e2]
  linarith [condMutualInfo_nonneg hμ S T (fun ω => (T' ω, H ω))]

theorem law_comp_support (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α) (φ : α → β) (b : β) :
    law μ (fun ω => φ (f ω)) b =
      ∑ a ∈ (supportImage μ f).filter (fun a => φ a = b), law μ f a := by
  rw [law_comp]
  symm
  apply sum_subset
  · intro a ha
    simp only [mem_filter] at ha ⊢
    obtain ⟨ω, -, rfl⟩ := mem_supportImage.1 ha.1
    exact ⟨mem_image_of_mem f (mem_univ ω), ha.2⟩
  · intro a ha ha'
    simp only [mem_filter] at ha ha'
    exact law_eq_zero_of_notMem hμ fun h => ha' ⟨h, ha.2⟩

theorem law_comp_eq {ν : Ω' → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω) {f : Ω → α}
    {g : Ω' → α} (h : ∀ a, law μ f a = law ν g a) (φ : α → β) (b : β) :
    law μ (fun ω => φ (f ω)) b = law ν (fun ω => φ (g ω)) b := by
  have e : supportImage μ f = supportImage ν g := by
    ext x
    rw [mem_supportImage_iff hμ, mem_supportImage_iff hν, h]
  rw [law_comp_support hμ, law_comp_support hν, e]
  exact sum_congr rfl fun a _ => h a

theorem condMutualInfo_eq_of_law {ν : Ω' → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    {S : Ω → σ} {T : Ω → τ} {H : Ω → η} {S' : Ω' → σ} {T' : Ω' → τ} {H' : Ω' → η}
    (h : ∀ x, law μ (fun ω => (S ω, T ω, H ω)) x = law ν (fun ω => (S' ω, T' ω, H' ω)) x) :
    condMutualInfo μ S T H = condMutualInfo ν S' T' H' := by
  have e : ∀ {γ : Type} (φ : σ × τ × η → γ),
      entropy μ (fun ω => φ (S ω, T ω, H ω)) = entropy ν (fun ω => φ (S' ω, T' ω, H' ω)) :=
    fun φ => entropy_eq_of_law_eq hμ hν _ _ fun x => law_comp_eq hμ hν h φ x
  have e1 : entropy μ (fun ω => (S ω, H ω)) = entropy ν (fun ω => (S' ω, H' ω)) :=
    e (fun x => (x.1, x.2.2))
  have e2 : entropy μ (fun ω => (T ω, H ω)) = entropy ν (fun ω => (T' ω, H' ω)) :=
    e (fun x => (x.2.1, x.2.2))
  have e3 : entropy μ H = entropy ν H' := e (fun x => x.2.2)
  have e4 : entropy μ (fun ω => (S ω, T ω, H ω)) = entropy ν (fun ω => (S' ω, T' ω, H' ω)) :=
    e id
  unfold condMutualInfo
  rw [e1, e2, e3, e4]

end Shannon

section Product

variable {β γ δ : Type} [Fintype β]

def productLaw {n : ℕ} (q : Fin n → β → ℝ) (x : Fin n → β) : ℝ := ∏ i, q i (x i)

omit [Fintype β] in
theorem productLaw_nonneg {n : ℕ} {q : Fin n → β → ℝ} (hq : ∀ i b, 0 ≤ q i b)
    (x : Fin n → β) : 0 ≤ productLaw q x :=
  prod_nonneg fun i _ => hq i (x i)

theorem isLaw_productLaw {n : ℕ} {q : Fin n → β → ℝ} (hq : ∀ i, IsLaw (q i)) :
    IsLaw (productLaw q) := by
  refine ⟨productLaw_nonneg fun i => (hq i).1, ?_⟩
  have h := Fintype.prod_sum (fun (i : Fin n) (b : β) => q i b)
  unfold productLaw
  rw [← h]
  simp [(hq _).2]

theorem law_productLaw_map {n : ℕ} (q : Fin n → β → ℝ) (φ : β → γ) (c : Fin n → γ) :
    law (productLaw q) (fun x i => φ (x i)) c = ∏ i, law (q i) φ (c i) := by
  simp only [law_def, productLaw]
  rw [prod_univ_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp [Fintype.mem_piFinset, funext_iff]

theorem entropy_productLaw_const [Fintype γ] {r : γ → ℝ} (hr : IsLaw r) :
    ∀ n : ℕ, entropy (productLaw fun _ : Fin n => r) id = n * entropy r id
  | 0 => by
    rw [entropy_subsingleton (isLaw_productLaw fun _ => hr), Nat.cast_zero, zero_mul]
  | n + 1 => by
    have he : (productLaw fun _ : Fin (n + 1) => r) =
        fun x => prodWeight r (productLaw fun _ : Fin n => r) (consEquiv n γ x) := by
      funext x
      simp only [productLaw, prodWeight, consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
        Fin.tail]
    have hw := isLaw_prodWeight hr (isLaw_productLaw (n := n) fun _ => hr)
    rw [he, entropy_equiv hw.1 (consEquiv n γ)]
    change entropy (prodWeight r (productLaw fun _ : Fin n => r))
      (fun w => (consEquiv n γ).symm (id w)) = _
    rw [entropy_comp_injective hw.1 id (consEquiv n γ).symm.injective]
    have hh : entropy (prodWeight r (productLaw fun _ : Fin n => r)) id =
        entropy r id + entropy (productLaw fun _ : Fin n => r) id :=
      entropy_prodWeight_pair hr (isLaw_productLaw fun _ => hr) id id
    rw [hh, entropy_productLaw_const hr n, Nat.cast_succ]
    ring

theorem entropy_productLaw_map [Fintype γ] {r : β → ℝ} (hr : IsLaw r) (n : ℕ) (φ : β → γ) :
    entropy (productLaw fun _ : Fin n => r) (fun x i => φ (x i)) = n * entropy r φ := by
  rw [Alphabet.H_law, Alphabet.H_law r φ]
  have e : law (productLaw fun _ : Fin n => r) (fun x i => φ (x i)) =
      productLaw fun _ : Fin n => law r φ := by
    funext c
    rw [law_productLaw_map]
    rfl
  rw [e, Alphabet.H_id, Alphabet.H_id (law r φ), entropy_productLaw_const (isLaw_law hr φ)]

omit [Fintype β] in
theorem productLaw_insertNth {m : ℕ} (q : Fin (m + 1) → β → ℝ) (k : Fin (m + 1)) (b : β)
    (u : Fin m → β) :
    productLaw q (k.insertNth b u) = q k b * productLaw (fun j => q (k.succAbove j)) u := by
  simp only [productLaw]
  rw [Fin.prod_univ_succAbove _ k]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem law_productLaw_split {m : ℕ} (q : Fin (m + 1) → β → ℝ) (k : Fin (m + 1)) (f : β → γ)
    (g : (Fin m → β) → δ) (c : γ) (d : δ) :
    law (productLaw q) (fun x => (f (x k), g (k.removeNth x))) (c, d) =
      law (q k) f c * law (productLaw fun j => q (k.succAbove j)) g d := by
  simp only [law_def, sum_filter]
  rw [← (Fin.insertNthEquiv (fun _ => β) k).sum_comp, Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ?_
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
    productLaw_insertNth, Prod.mk.injEq]
  by_cases h1 : f b = c <;> by_cases h2 : g u = d <;> simp [h1, h2]

theorem law_productLaw_ignore {m : ℕ} (q : Fin (m + 1) → β → ℝ) (k : Fin (m + 1)) (b₀ : β)
    (f : β → γ) (Φ : (Fin (m + 1) → β) → δ) (hΦ : ∀ x b, Φ (Function.update x k b) = Φ x)
    (c : γ) (d : δ) :
    law (productLaw q) (fun x => (f (x k), Φ x)) (c, d) =
      law (q k) f c * law (productLaw fun j => q (k.succAbove j))
        (fun u => Φ (k.insertNth b₀ u)) d := by
  rw [← law_productLaw_split q k f (fun u => Φ (k.insertNth b₀ u)) c d]
  refine law_eq_of_iff _ fun x => ?_
  rw [Fin.insertNth_removeNth, hΦ]

theorem law_productLaw_ignore_single {m : ℕ} {q : Fin (m + 1) → β → ℝ} (k : Fin (m + 1))
    (hq : IsLaw (q k)) (b₀ : β) (Φ : (Fin (m + 1) → β) → δ)
    (hΦ : ∀ x b, Φ (Function.update x k b) = Φ x) (d : δ) :
    law (productLaw q) Φ d =
      law (productLaw fun j => q (k.succAbove j)) (fun u => Φ (k.insertNth b₀ u)) d := by
  have h := law_productLaw_ignore q k b₀ (fun _ => ()) Φ hΦ () d
  have h1 : law (q k) (fun _ => ()) () = 1 := by
    rw [law_def]
    simp [hq.2]
  rw [h1, one_mul] at h
  rw [← h]
  exact law_eq_of_iff _ fun x => by simp

end Product

end B0184
