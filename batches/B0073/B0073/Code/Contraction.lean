module

public import B0073.Code.Scalars

@[expose] public section

namespace B0073

namespace Network

variable {N N' : Network} {F J : Type*}

def contractTransmission (φ : N.E → Option N'.E) (t : N.Transmission F J) :
    List (N'.Transmission F J) :=
  match φ t.edge with
  | some e' => [⟨e', t.forward, t.codingVector⟩]
  | none => []

theorem mem_contractTransmission {φ : N.E → Option N'.E} {t : N.Transmission F J}
    {t' : N'.Transmission F J} (h : t' ∈ contractTransmission φ t) :
    φ t.edge = some t'.edge ∧ t'.forward = t.forward ∧ t'.codingVector = t.codingVector := by
  unfold contractTransmission at h
  cases hφ : φ t.edge with
  | none => simp [hφ] at h
  | some e' =>
    simp only [hφ, List.mem_singleton] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩

variable {φ : N.E → Option N'.E} {ψ : N.V → N'.V}

theorem receiver_contract
    (h1 : ∀ e e', φ e = some e' → N'.ends e' = (ψ (N.ends e).1, ψ (N.ends e).2))
    {t : N.Transmission F J} {t' : N'.Transmission F J} (h : t' ∈ contractTransmission φ t) :
    N'.receiver t' = ψ (N.receiver t) ∧ N'.sender t' = ψ (N.sender t) := by
  obtain ⟨he, hf, -⟩ := mem_contractTransmission h
  have hends := h1 _ _ he
  unfold receiver sender
  rw [hf, hends]
  cases t.forward <;> simp

theorem sender_eq_receiver_contract (h2 : ∀ e, φ e = none → ψ (N.ends e).1 = ψ (N.ends e).2)
    {t : N.Transmission F J} (h : φ t.edge = none) : ψ (N.sender t) = ψ (N.receiver t) := by
  have := h2 _ h
  unfold receiver sender
  cases t.forward <;> simp [this]

variable [Field F] [DecidableEq J] {owner : J → N.S} {owner' : J → N'.S}

theorem knowledge_le_contract
    (h1 : ∀ e e', φ e = some e' → N'.ends e' = (ψ (N.ends e).1, ψ (N.ends e).2))
    (h2 : ∀ e, φ e = none → ψ (N.ends e).1 = ψ (N.ends e).2)
    (h3 : ∀ j, N'.src (owner' j) = ψ (N.src (owner j))) {C : List (N.Transmission F J)}
    (hC : ∀ l₁ t l₂, C = l₁ ++ t :: l₂ → t.codingVector ∈ N.knowledge owner l₁ (N.sender t)) :
    ∀ (n : ℕ) (l₁ l₂ : List (N.Transmission F J)), l₁.length = n → C = l₁ ++ l₂ → ∀ w,
      N.knowledge owner l₁ w ≤
        N'.knowledge owner' (l₁.flatMap (contractTransmission φ)) (ψ w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l₁ l₂ hlen hC₁ w
  refine Submodule.span_le.mpr ?_
  rintro x (⟨j, hj, rfl⟩ | ⟨t, ht, hr, rfl⟩)
  · exact Submodule.subset_span (Or.inl ⟨j, by rw [h3, hj], rfl⟩)
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
    cases hφ : φ t.edge with
    | some e' =>
      have hm : (⟨e', t.forward, t.codingVector⟩ : N'.Transmission F J) ∈
          contractTransmission φ t := by
        simp [contractTransmission, hφ]
      apply Submodule.subset_span
      refine Or.inr ⟨⟨e', t.forward, t.codingVector⟩, ?_, ?_, rfl⟩
      · rw [List.flatMap_append, List.flatMap_cons]
        exact List.mem_append_right _ (List.mem_append_left _ hm)
      · rw [(receiver_contract h1 hm).1, hr]
    | none =>
      have hcaus := hC a t (b ++ l₂) (by rw [hC₁]; simp)
      have hlen' : a.length < n := by
        rw [← hlen]
        simp
      have hih := ih a.length hlen' a (t :: (b ++ l₂)) rfl (by rw [hC₁]; simp) (N.sender t)
      rw [sender_eq_receiver_contract h2 hφ, hr] at hih
      refine N'.knowledge_mono owner' (fun t' ht' => ?_) _ (hih hcaus)
      rw [List.flatMap_append]
      exact List.mem_append_left _ ht'

theorem isLinearCode_contract
    (h1 : ∀ e e', φ e = some e' → N'.ends e' = (ψ (N.ends e).1, ψ (N.ends e).2))
    (h2 : ∀ e, φ e = none → ψ (N.ends e).1 = ψ (N.ends e).2)
    (h3 : ∀ j, N'.src (owner' j) = ψ (N.src (owner j)))
    (h4 : ∀ j, N'.snk (owner' j) = ψ (N.snk (owner j))) {C : List (N.Transmission F J)}
    (hC : N.IsLinearCode owner C) :
    N'.IsLinearCode owner' (C.flatMap (contractTransmission φ)) := by
  have key := knowledge_le_contract (owner' := owner') h1 h2 h3 hC.1
  refine ⟨fun m₁ t' m₂ h => ?_, fun j => ?_⟩
  · obtain ⟨a₁, a, a₂, u₁, u₂, hC', hg, hm⟩ := exists_of_flatMap_eq_append_cons _ C m₁ m₂ t' h
    have hmem : t' ∈ contractTransmission φ a := by
      rw [hg]
      simp
    have hu : u₁ = [] := by
      unfold contractTransmission at hg
      cases hφ : φ a.edge with
      | none => simp [hφ] at hg
      | some e' =>
        rw [hφ] at hg
        cases u₁ with
        | nil => rfl
        | cons x xs => simp at hg
    rw [hm, hu, List.append_nil, (receiver_contract h1 hmem).2,
      (mem_contractTransmission hmem).2.2]
    exact key _ a₁ (a :: a₂) rfl hC' _ (hC.1 a₁ a a₂ hC')
  · rw [h4]
    exact key _ C [] rfl (by simp) _ (hC.2 j)

omit [Field F] [DecidableEq J] in
theorem load_contract (ι : N'.E → N.E) (hι : ∀ e e', φ e = some e' ↔ e = ι e')
    (C : List (N.Transmission F J)) (e' : N'.E) :
    N'.load (C.flatMap (contractTransmission φ)) e' = N.load C (ι e') := by
  induction C with
  | nil => simp [load]
  | cons t C ih =>
    rw [List.flatMap_cons, load_append, ih, load_cons, add_comm (N.load C (ι e'))]
    congr 1
    unfold contractTransmission
    cases hφ : φ t.edge with
    | none =>
      have : t.edge ≠ ι e' := fun h => by
        have := (hι _ e').mpr h
        rw [hφ] at this
        exact absurd this (by simp)
      simp [load, this]
    | some e'' =>
      have h := (hι _ e'').mp hφ
      by_cases he : e'' = e'
      · subst he
        simp [load, h]
      · have : t.edge ≠ ι e' := fun h' => he (Option.some_injective _
          (hφ.symm.trans ((hι _ e').mpr h')))
        simp [load, he, this]

end Network

end B0073
