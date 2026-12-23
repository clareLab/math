module

public import B0073.Code.LeafCut
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0073

theorem exists_of_flatMap_eq_append_cons {α β : Type*} (g : α → List β) :
    ∀ (L : List α) (l₁ l₂ : List β) (x : β), L.flatMap g = l₁ ++ x :: l₂ →
      ∃ a₁ a a₂ u₁ u₂, L = a₁ ++ a :: a₂ ∧ g a = u₁ ++ x :: u₂ ∧ l₁ = a₁.flatMap g ++ u₁
  | [], l₁, l₂, x, h => by simp at h
  | a :: L, l₁, l₂, x, h => by
    rw [List.flatMap_cons, List.append_eq_append_iff] at h
    rcases h with ⟨as, h₁, h₂⟩ | ⟨bs, h₁, h₂⟩
    · obtain ⟨a₁, a', a₂, u₁, u₂, rfl, hg, rfl⟩ :=
        exists_of_flatMap_eq_append_cons g L as l₂ x h₂
      exact ⟨a :: a₁, a', a₂, u₁, u₂, rfl, hg, by rw [h₁]; simp⟩
    · cases bs with
      | nil =>
        simp only [List.append_nil, List.nil_append] at h₁ h₂
        obtain ⟨a₁, a', a₂, u₁, u₂, rfl, hg, h3⟩ :=
          exists_of_flatMap_eq_append_cons g L [] l₂ x h₂.symm
        refine ⟨a :: a₁, a', a₂, u₁, u₂, rfl, hg, ?_⟩
        rw [← h₁, List.flatMap_cons, List.append_assoc, ← h3, List.append_nil]
      | cons y bs =>
        simp only [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, rfl⟩ := h₂
        exact ⟨[], a, L, l₁, bs, rfl, h₁, by simp⟩

namespace Network

variable (N : Network)

theorem knowledge_mono {F J : Type*} [Field F] [DecidableEq J] (owner : J → N.S)
    {l l' : List (N.Transmission F J)} (h : ∀ t ∈ l, t ∈ l') (v : N.V) :
    N.knowledge owner l v ≤ N.knowledge owner l' v := by
  apply Submodule.span_mono
  rintro x (hx | ⟨t, ht, hr, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨t, h t ht, hr, rfl⟩

def expand {F F' J J' : Type*} {m : ℕ} (Φ : Fin m → (J → F) → J' → F')
    (t : N.Transmission F J) : List (N.Transmission F' J') :=
  (List.finRange m).map fun α => ⟨t.edge, t.forward, Φ α t.codingVector⟩

theorem load_cons {F J : Type*} (t : N.Transmission F J) (C : List (N.Transmission F J))
    (e : N.E) : N.load (t :: C) e = N.load C e + if t.edge = e then 1 else 0 := by
  simp [load, List.countP_cons]

theorem load_append {F J : Type*} (C C' : List (N.Transmission F J)) (e : N.E) :
    N.load (C ++ C') e = N.load C e + N.load C' e := by
  simp [load, List.countP_append]

theorem load_flatMap_expand {F F' J J' : Type*} {m : ℕ} (Φ : Fin m → (J → F) → J' → F')
    (C : List (N.Transmission F J)) (e : N.E) :
    N.load (C.flatMap (N.expand Φ)) e = N.load C e * m := by
  induction C with
  | nil => simp [load]
  | cons t C ih =>
    have hc : N.load (N.expand Φ t) e = if t.edge = e then m else 0 := by
      unfold expand load
      rw [List.countP_map]
      split_ifs with h <;> simp [Function.comp_def, h]
    rw [List.flatMap_cons, load_append, hc, ih, load_cons]
    split_ifs <;> ring

variable {F F' : Type*} [Field F] [Field F'] {k k' m : ℕ}

theorem knowledge_expand (Φ : Fin m → (N.S × Fin k → F) → N.S × Fin k' → F')
    (hadd : ∀ α x y, Φ α (x + y) = Φ α x + Φ α y) (hzero : ∀ α, Φ α 0 = 0)
    (hsmul : ∀ α (c : F) x, Φ α (c • x) ∈ Submodule.span F' (Set.range fun β => Φ β x))
    (hsingle : ∀ α i a, Φ α (Pi.single (i, a) 1) ∈
      Submodule.span F' (Set.range fun a' : Fin k' => (Pi.single (i, a') 1 : N.S × Fin k' → F')))
    (l : List (N.Transmission F (N.S × Fin k))) (v : N.V) {x : N.S × Fin k → F}
    (hx : x ∈ N.knowledge Prod.fst l v) (α : Fin m) :
    Φ α x ∈ N.knowledge Prod.fst (l.flatMap (N.expand Φ)) v := by
  unfold knowledge at hx
  induction hx using Submodule.span_induction generalizing α with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩ | ⟨t, ht, hr, rfl⟩
    · refine Submodule.span_le.mpr ?_ (hsingle α j.1 j.2)
      rintro _ ⟨a', rfl⟩
      exact Submodule.subset_span (Or.inl ⟨(j.1, a'), hj, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨⟨t.edge, t.forward, Φ α t.codingVector⟩,
        List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨α, List.mem_finRange α, rfl⟩⟩, hr, rfl⟩)
  | zero =>
    rw [hzero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [hadd]
    exact add_mem (hx α) (hy α)
  | smul c x _ hx =>
    refine Submodule.span_le.mpr ?_ (hsmul α c x)
    rintro _ ⟨β, rfl⟩
    exact hx β

theorem achievesRate_of_expand {n : ℕ} (Φ : Fin m → (N.S × Fin k → F) → N.S × Fin k' → F')
    (hadd : ∀ α x y, Φ α (x + y) = Φ α x + Φ α y) (hzero : ∀ α, Φ α 0 = 0)
    (hsmul : ∀ α (c : F) x, Φ α (c • x) ∈ Submodule.span F' (Set.range fun β => Φ β x))
    (hsingle : ∀ α i a, Φ α (Pi.single (i, a) 1) ∈
      Submodule.span F' (Set.range fun a' : Fin k' => (Pi.single (i, a') 1 : N.S × Fin k' → F')))
    (hdec : ∀ i a', (Pi.single (i, a') 1 : N.S × Fin k' → F') ∈
      Submodule.span F' (Set.range fun p : Fin k × Fin m => Φ p.2 (Pi.single (i, p.1) 1)))
    (h : N.AchievesRate F k n) : N.AchievesRate F' k' (n * m) := by
  obtain ⟨C, ⟨hcaus, hdec₀⟩, hload⟩ := h
  refine ⟨C.flatMap (N.expand Φ), ⟨fun l₁ t' l₂ hC => ?_, fun j => ?_⟩, fun e => ?_⟩
  · obtain ⟨a₁, t, a₂, u₁, u₂, rfl, hg, rfl⟩ :=
      exists_of_flatMap_eq_append_cons _ C l₁ l₂ t' hC
    have ht' : t' ∈ N.expand Φ t := by
      rw [hg]
      simp
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp ht'
    have := N.knowledge_expand Φ hadd hzero hsmul hsingle a₁ _ (hcaus a₁ t a₂ rfl) α
    exact N.knowledge_mono _ (fun x hx => List.mem_append_left _ hx) _ this
  · have hsub : Submodule.span F' (Set.range fun p : Fin k × Fin m =>
        Φ p.2 (Pi.single (j.1, p.1) 1)) ≤
        N.knowledge Prod.fst (C.flatMap (N.expand Φ)) (N.snk j.1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact N.knowledge_expand Φ hadd hzero hsmul hsingle C _ (hdec₀ (j.1, p.1)) p.2
    exact hsub (hdec j.1 j.2)
  · rw [load_flatMap_expand, mul_comm n m, ← mul_assoc, mul_comm (N.cap e) m, mul_assoc,
      mul_comm (N.load C e) m]
    exact Nat.mul_le_mul_left m (hload e)

theorem achievesRate_map {n : ℕ} (σ : F →+* F') (h : N.AchievesRate F k n) :
    N.AchievesRate F' k n := by
  classical
  have hs : ∀ (i : N.S) (a : Fin k), (fun j => σ ((Pi.single (i, a) 1 : N.S × Fin k → F) j)) =
      (Pi.single (i, a) 1 : N.S × Fin k → F') := by
    intro i a
    funext j
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have := N.achievesRate_of_expand (m := 1) (k' := k) (fun _ x j => σ (x j))
    (fun _ x y => by funext j; simp) (fun _ => by funext j; simp)
    (fun _ c x => by
      have : (fun j => σ ((c • x) j)) = σ c • fun j => σ (x j) := by funext j; simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (fun _ i a => by
      rw [hs]
      exact Submodule.subset_span ⟨a, rfl⟩)
    (fun i a' => by
      rw [← hs]
      exact Submodule.subset_span ⟨(a', 0), rfl⟩) h
  rwa [mul_one] at this

section Restriction

variable [Algebra F' F]

theorem repr_mul_apply (b : Module.Basis (Fin m) F' F) (c y : F) (α : Fin m) :
    b.repr (c * y) α = ∑ β, b.repr y β * b.repr (c * b β) α := by
  conv_lhs => rw [← b.sum_repr y]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]

variable (k)

noncomputable def restrictScalarsVector (b : Module.Basis (Fin m) F' F) (α : Fin m)
    (c : N.S × Fin k → F) : N.S × Fin (k * m) → F' :=
  fun p => b.repr (c (p.1, (finProdFinEquiv.symm p.2).1) * b (finProdFinEquiv.symm p.2).2) α

theorem restrictScalarsVector_single (b : Module.Basis (Fin m) F' F) (α : Fin m) (i : N.S)
    (a : Fin k) : N.restrictScalarsVector k b α (Pi.single (i, a) 1) =
      Pi.single (i, finProdFinEquiv (a, α)) 1 := by
  funext p
  obtain ⟨i', q⟩ := p
  obtain ⟨⟨a', β⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [restrictScalarsVector, Equiv.symm_apply_apply]
  by_cases h : i' = i ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := h
    rw [Pi.single_eq_same, one_mul, b.repr_self, Finsupp.single_apply]
    by_cases hβ : β = α
    · subst hβ
      rw [Pi.single_eq_same, ite_eq_left rfl]
    · rw [ite_eq_right hβ, Pi.single_eq_of_ne]
      intro he
      exact hβ (congrArg Prod.snd (finProdFinEquiv.injective (Prod.ext_iff.mp he).2))
  · have h1 : (i', a') ≠ (i, a) := fun he => h (Prod.ext_iff.mp he)
    have h2 : (i', finProdFinEquiv (a', β)) ≠ (i, finProdFinEquiv (a, α)) := by
      intro he
      exact h ⟨(Prod.ext_iff.mp he).1,
        congrArg Prod.fst (finProdFinEquiv.injective (Prod.ext_iff.mp he).2)⟩
    rw [Pi.single_eq_of_ne h1, zero_mul, map_zero, Finsupp.zero_apply, Pi.single_eq_of_ne h2]

theorem achievesRate_restrictScalars (b : Module.Basis (Fin m) F' F) {n : ℕ}
    (h : N.AchievesRate F k n) : N.AchievesRate F' (k * m) (n * m) := by
  refine N.achievesRate_of_expand (N.restrictScalarsVector k b) (fun α x y => ?_)
    (fun α => ?_) (fun α c x => ?_) (fun α i a => ?_) (fun i q => ?_) h
  · funext p
    simp [restrictScalarsVector, add_mul]
  · funext p
    simp [restrictScalarsVector]
  · have : N.restrictScalarsVector k b α (c • x) =
        ∑ β, b.repr (c * b β) α • N.restrictScalarsVector k b β x := by
      funext p
      simp only [restrictScalarsVector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [mul_assoc, repr_mul_apply]
      exact Finset.sum_congr rfl fun β _ => mul_comm _ _
    rw [this]
    exact Submodule.sum_mem _ fun β _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  · rw [restrictScalarsVector_single]
    exact Submodule.subset_span ⟨_, rfl⟩
  · refine Submodule.subset_span ⟨finProdFinEquiv.symm q, ?_⟩
    simp only
    rw [restrictScalarsVector_single, Prod.mk.eta, Equiv.apply_symm_apply]

end Restriction

theorem achievesRate_of_basis {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (b : Module.Basis (Fin m) (ZMod p) F) (h : N.AchievesRate F 1 1) (K : Type*) [Field K]
    [CharP K p] : N.AchievesRate K m m := by
  have h1 := N.achievesRate_restrictScalars 1 b h
  rw [one_mul] at h1
  exact N.achievesRate_map (ZMod.castHom (dvd_refl p) K) h1

end Network

end B0073
