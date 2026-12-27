module

public import B0082.Statements.Main
public import B0073.Code.Duality
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace B0082

open B0073 B0073.Network

open Finset Matrix

theorem divergence_apply {A V J K : Type*} [Fintype A] [DecidableEq V] [Ring K]
    (ends : A → V × V) (M : A → Matrix J J K) (v : V) (i j : J) :
    divergence ends M v i j = ∑ a, ((if (ends a).2 = v then 1 else 0) -
      (if (ends a).1 = v then 1 else 0)) * M a i j := by
  simp only [divergence, Matrix.sub_apply, Matrix.sum_apply, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem dual_apply_eq_sum {K Ω : Type*} [Field K] [Fintype Ω] [DecidableEq Ω]
    (μ : Module.Dual K (Ω → K)) (w : Ω → K) :
    μ w = ∑ ω, w ω * μ (Pi.single ω 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ μ w]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext t
  rw [Pi.single_apply]
  by_cases h : ω = t
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem sum_single_mul {J R : Type*} [Fintype J] [DecidableEq J] [Semiring R] (j : J)
    (g : J → R) : ∑ j', (Pi.single j (1 : R) : J → R) j' * g j' = g j := by
  simp [Pi.single_apply]

theorem exists_sum_of_mem_iSup {ι R M : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    [AddCommMonoid M] [Module R M] (p : ι → Submodule R M) {x : M} (hx : x ∈ ⨆ i, p i) :
    ∃ μ : ι → M, (∀ i, μ i ∈ p i) ∧ ∑ i, μ i = x := by
  refine Submodule.iSup_induction p (motive := fun x => ∃ μ : ι → M, (∀ i, μ i ∈ p i) ∧
    ∑ i, μ i = x) hx (fun i y hy => ?_) ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
    (fun y z hy hz => ?_)
  · refine ⟨Pi.single i y, fun i' => ?_, by simp⟩
    by_cases h : i' = i
    · subst h
      simpa using hy
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · obtain ⟨μ, hμ, rfl⟩ := hy
    obtain ⟨μ', hμ', rfl⟩ := hz
    exact ⟨μ + μ', fun i => Submodule.add_mem _ (hμ i) (hμ' i), by
      simp [Finset.sum_add_distrib]⟩

theorem sum_mul_neg_sum_ite {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (f : κ → R) (edge : ι → κ) (a : ι → R) :
    ∑ e, f e * -(∑ t, if edge t = e then a t else 0) = -∑ t, f (edge t) * a t := by
  simp_rw [mul_neg, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp

namespace Network

variable (N : Network)

instance instFintypeSlot (n : ℕ) : Fintype (N.Slot n) :=
  inferInstanceAs (Fintype (Σ e : N.E, Fin (N.cap e * n)))

instance instDecidableEqSlot (n : ℕ) : DecidableEq (N.Slot n) :=
  inferInstanceAs (DecidableEq (Σ e : N.E, Fin (N.cap e * n)))

abbrev Coordinate (k n : ℕ) : Type :=
  N.Slot n ⊕ ((N.S × Fin k) ⊕ (N.S × Fin k))

def viewIndex {k n : ℕ} (v : N.V) : N.View k n v → N.Coordinate k n
  | .inl s => .inl s.1
  | .inr (.inl j) => .inr (.inl j.1)
  | .inr (.inr j) => .inr (.inr j.1)

theorem view_eq {F : Type*} {k n : ℕ} (v : N.V) (x : N.Slot n → F) (a c : N.S × Fin k → F) :
    N.view v x a c = Sum.elim x (Sum.elim a c) ∘ N.viewIndex v := by
  funext t
  rcases t with s | j | j <;> rfl

noncomputable def slot (n : ℕ) : Fin (Fintype.card (N.Slot n)) → N.Slot n :=
  (Fintype.equivFin (N.Slot n)).symm

theorem card_slot_edge (n : ℕ) (e : N.E) :
    (univ.filter fun t => (N.slot n t).1 = e).card = N.cap e * n := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold slot
  rw [Equiv.sum_comp (Fintype.equivFin (N.Slot n)).symm
    (fun s : N.Slot n => if s.1 = e then 1 else 0)]
  change ∑ s : (Σ e : N.E, Fin (N.cap e * n)), (if s.1 = e then 1 else 0) = _
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e]
  · simp
  · intro b hb
    simp [hb]

theorem card_filter_fst {k : ℕ} (s : N.S) :
    (univ.filter fun j : N.S × Fin k => j.1 = s).card = k := by
  rw [show (univ.filter fun j : N.S × Fin k => j.1 = s) = ({s} : Finset N.S) ×ˢ univ by
    ext ⟨a, b⟩
    simp [eq_comm], Finset.card_product]
  simp

variable {N}
variable {K : Type*} [Field K] {k n : ℕ}

def LinearCertificate.localSpace (C : N.LinearCertificate K k n) (v : N.V) :
    Submodule K (N.Coordinate k n → K) :=
  (C.check v).comap (LinearMap.funLeft K K (N.viewIndex v))

theorem LinearCertificate.single_mem_localSpace (C : N.LinearCertificate K k n) (v : N.V)
    (ω : N.Coordinate k n) (h : ∀ t, N.viewIndex v t ≠ ω) :
    (Pi.single ω 1 : N.Coordinate k n → K) ∈ C.localSpace v := by
  have h0 : LinearMap.funLeft K K (N.viewIndex v) (Pi.single ω (1 : K)) = 0 := by
    funext t
    simp [LinearMap.funLeft_apply, h t]
  rw [localSpace, Submodule.mem_comap, h0]
  exact Submodule.zero_mem _

theorem LinearCertificate.exists_decomposition (C : N.LinearCertificate K k n)
    (j : N.S × Fin k) :
    ∃ μ : N.V → Module.Dual K (N.Coordinate k n → K),
      (∀ v, μ v ∈ (C.localSpace v).dualAnnihilator) ∧
      ∀ w, ∑ v, μ v w = w (.inr (.inr j)) - w (.inr (.inl j)) := by
  have hδ : (LinearMap.proj (.inr (.inr j)) - LinearMap.proj (.inr (.inl j)) :
      Module.Dual K (N.Coordinate k n → K)) ∈ (⨅ v, C.localSpace v).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have hw' : ∀ v, N.view v (fun s => w (.inl s)) (fun j => w (.inr (.inl j)))
        (fun j => w (.inr (.inr j))) ∈ C.check v := by
      intro v
      have h := (Submodule.mem_iInf _).1 hw v
      rw [localSpace, Submodule.mem_comap] at h
      convert h using 1
      funext t
      rcases t with s | j | j <;> rfl
    have hca := congrFun (C.sound _ _ _ hw') j
    simp only [LinearMap.sub_apply, LinearMap.proj_apply]
    rw [hca, sub_self]
  rw [Subspace.dualAnnihilator_iInf_eq] at hδ
  obtain ⟨μ, hμ, hsum⟩ := exists_sum_of_mem_iSup _ hδ
  refine ⟨μ, hμ, fun w => ?_⟩
  have h := LinearMap.congr_fun hsum w
  rw [LinearMap.sum_apply] at h
  rw [h]
  rfl

theorem LinearCertificate.slot_coefficient (C : N.LinearCertificate K k n) (j : N.S × Fin k)
    {μ : N.V → Module.Dual K (N.Coordinate k n → K)}
    (hμ : ∀ v, μ v ∈ (C.localSpace v).dualAnnihilator)
    (hsum : ∀ w, ∑ v, μ v w = w (.inr (.inr j)) - w (.inr (.inl j))) (s : N.Slot n)
    (v : N.V) :
    μ v (Pi.single (.inl s) 1) = ((if (N.ends (s.1)).1 = v then 1 else 0) -
      (if (N.ends (s.1)).2 = v then 1 else 0)) *
        μ (N.ends (s.1)).1 (Pi.single (.inl s) 1) := by
  have hz : ∀ v', v' ≠ (N.ends (s.1)).1 → v' ≠ (N.ends (s.1)).2 →
      μ v' (Pi.single (.inl s) 1) = 0 := by
    intro v' h1 h2
    refine (Submodule.mem_dualAnnihilator _).1 (hμ v') _ (C.single_mem_localSpace v' _ ?_)
    intro t ht
    rcases t with t | t | t
    · simp only [viewIndex, Sum.inl.injEq] at ht
      subst ht
      rcases t.2 with h | h
      · exact h1 h.symm
      · exact h2 h.symm
    · simp [viewIndex] at ht
    · simp [viewIndex] at ht
  have hs := hsum (Pi.single (.inl s) 1)
  simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, sub_self] at hs
  by_cases huw : (N.ends (s.1)).1 = (N.ends (s.1)).2
  · rw [Fintype.sum_eq_single (N.ends (s.1)).1
      (fun v' hv' => hz v' hv' (huw ▸ hv'))] at hs
    have hv0 : μ v (Pi.single (.inl s) 1) = 0 := by
      by_cases hv : v = (N.ends (s.1)).1
      · rw [hv]
        exact hs
      · exact hz v hv (huw ▸ hv)
    rw [hv0, hs, mul_zero]
  · rw [Fintype.sum_eq_add _ _ huw (fun v' hv' => hz v' hv'.1 hv'.2)] at hs
    by_cases h1 : v = (N.ends (s.1)).1
    · subst h1
      simp [Ne.symm huw]
    · by_cases h2 : v = (N.ends (s.1)).2
      · subst h2
        simp only [huw, ↓reduceIte, zero_sub, neg_one_mul]
        linear_combination hs
      · rw [hz v h1 h2]
        simp [Ne.symm h1, Ne.symm h2]

theorem LinearCertificate.apply_source (C : N.LinearCertificate K k n) (j : N.S × Fin k)
    {μ : N.V → Module.Dual K (N.Coordinate k n → K)}
    (hμ : ∀ v, μ v ∈ (C.localSpace v).dualAnnihilator)
    (hsum : ∀ w, ∑ v, μ v w = w (.inr (.inr j)) - w (.inr (.inl j))) (j' : N.S × Fin k)
    (v : N.V) :
    μ v (Pi.single (.inr (.inl j')) 1) = -(if N.src j'.1 = v ∧ j' = j then 1 else 0) := by
  have hz : ∀ v', v' ≠ N.src j'.1 → μ v' (Pi.single (.inr (.inl j')) 1) = 0 := by
    intro v' h1
    refine (Submodule.mem_dualAnnihilator _).1 (hμ v') _ (C.single_mem_localSpace v' _ ?_)
    intro t ht
    rcases t with t | t | t
    · simp [viewIndex] at ht
    · simp only [viewIndex, Sum.inr.injEq, Sum.inl.injEq] at ht
      subst ht
      exact h1 t.2.symm
    · simp [viewIndex] at ht
  have hs := hsum (Pi.single (.inr (.inl j')) 1)
  rw [Fintype.sum_eq_single (N.src j'.1) hz] at hs
  by_cases hv : N.src j'.1 = v
  · subst hv
    rw [hs]
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · rw [hz v (Ne.symm hv)]
    simp [hv]

theorem LinearCertificate.apply_sink (C : N.LinearCertificate K k n) (j : N.S × Fin k)
    {μ : N.V → Module.Dual K (N.Coordinate k n → K)}
    (hμ : ∀ v, μ v ∈ (C.localSpace v).dualAnnihilator)
    (hsum : ∀ w, ∑ v, μ v w = w (.inr (.inr j)) - w (.inr (.inl j))) (j' : N.S × Fin k)
    (v : N.V) :
    μ v (Pi.single (.inr (.inr j')) 1) = if N.snk j'.1 = v ∧ j' = j then 1 else 0 := by
  have hz : ∀ v', v' ≠ N.snk j'.1 → μ v' (Pi.single (.inr (.inr j')) 1) = 0 := by
    intro v' h1
    refine (Submodule.mem_dualAnnihilator _).1 (hμ v') _ (C.single_mem_localSpace v' _ ?_)
    intro t ht
    rcases t with t | t | t
    · simp [viewIndex] at ht
    · simp [viewIndex] at ht
    · simp only [viewIndex, Sum.inr.injEq] at ht
      subst ht
      exact h1 t.2.symm
  have hs := hsum (Pi.single (.inr (.inr j')) 1)
  rw [Fintype.sum_eq_single (N.snk j'.1) hz] at hs
  by_cases hv : N.snk j'.1 = v
  · subst hv
    rw [hs]
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · rw [hz v (Ne.symm hv)]
    simp [hv]

theorem divergence_augmented {J : Type*} (M : N.E ⊕ N.S → Matrix J J K) (v : N.V)
    (i j : J) :
    divergence N.augmentedEnds M v i j =
      ∑ e, ((if (N.ends e).2 = v then 1 else 0) - (if (N.ends e).1 = v then 1 else 0)) *
        M (.inl e) i j +
      ∑ s, ((if N.snk s = v then 1 else 0) - (if N.src s = v then 1 else 0)) * M (.inr s) i j := by
  rw [divergence_apply, Fintype.sum_sum_type]
  rfl

theorem flowFamily_inl_apply {J : Type*} [Fintype J] [DecidableEq J] (sessionOf : J → N.S) {T : ℕ}
    (edge : Fin T → N.E) (Y X : Matrix (Fin T) J K) (e : N.E) (j j' : J) :
    N.flowFamily sessionOf edge (orientationSign K fun _ => true) Y X (.inl e) j j' =
      -∑ t, if edge t = e then Y t j * X t j' else 0 := by
  simp only [flowFamily, Matrix.neg_apply]
  rw [Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.mul_diagonal, transpose_apply]
  split_ifs <;> simp [orientationSign]

theorem sum_session {J : Type*} [Fintype J] [DecidableEq J] (sessionOf : J → N.S) (f : N.S → K)
    (j j' : J) :
    ∑ i, f i * (if j = j' then (if sessionOf j = i then 1 else 0) else 0) =
      if j = j' then f (sessionOf j) else 0 := by
  split_ifs with h
  · simp
  · simp

theorem flowFamily_inr_apply {J : Type*} [Fintype J] [DecidableEq J] (sessionOf : J → N.S) {T : ℕ}
    (edge : Fin T → N.E) (σ : Fin T → K) (Y X : Matrix (Fin T) J K) (s : N.S) (j j' : J) :
    N.flowFamily sessionOf edge σ Y X (.inr s) j j' =
      if j = j' then (if sessionOf j = s then 1 else 0) else 0 := by
  simp only [flowFamily, diagonal_apply]

theorem LinearCertificate.exists_circulation (C : N.LinearCertificate K k n) :
    ∃ Y X : Matrix (Fin (Fintype.card (N.Slot n))) (N.S × Fin k) K,
      IsCirculation N.augmentedEnds (N.flowFamily Prod.fst (fun t => (N.slot n t).1)
        (orientationSign K fun _ => true) Y X) := by
  choose μ hμ hsum using C.exists_decomposition
  choose x hx using fun j' : N.S × Fin k => C.complete (Pi.single j' 1)
  refine ⟨Matrix.of fun t j =>
      μ j (N.ends ((N.slot n t).1)).1 (Pi.single (.inl (N.slot n t)) 1),
    Matrix.of fun t j' => x j' (N.slot n t), fun v => ?_⟩
  ext j j'
  rw [divergence_augmented]
  simp only [flowFamily_inl_apply, flowFamily_inr_apply, Matrix.of_apply,
    Matrix.zero_apply]
  rw [sum_mul_neg_sum_ite, sum_session Prod.fst]
  have hslot : ∀ s : N.Slot n,
      ((if (N.ends (s.1)).2 = v then (1 : K) else 0) -
        (if (N.ends (s.1)).1 = v then 1 else 0)) *
        (μ j (N.ends (s.1)).1 (Pi.single (.inl s) 1) * x j' s) =
      -(x j' s * μ j v (Pi.single (.inl s) 1)) := by
    intro s
    rw [C.slot_coefficient j (hμ j) (hsum j) s v]
    ring
  simp only [hslot, Finset.sum_neg_distrib, neg_neg]
  rw [show ∑ t, x j' (N.slot n t) * μ j v (Pi.single (.inl (N.slot n t)) 1) =
      ∑ s, x j' s * μ j v (Pi.single (.inl s) 1) from
      Equiv.sum_comp (Fintype.equivFin (N.Slot n)).symm fun s =>
        x j' s * μ j v (Pi.single (.inl s) 1)]
  have hw : Sum.elim (x j') (Sum.elim (Pi.single j' 1) (Pi.single j' 1)) ∈ C.localSpace v := by
    rw [localSpace, Submodule.mem_comap]
    have h := hx j' v
    rw [N.view_eq] at h
    exact h
  have h0 := (Submodule.mem_dualAnnihilator _).1 (hμ j v) _ hw
  rw [dual_apply_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
  simp only [Sum.elim_inl, Sum.elim_inr] at h0
  rw [sum_single_mul, sum_single_mul, C.apply_source j (hμ j) (hsum j),
    C.apply_sink j (hμ j) (hsum j)] at h0
  by_cases hj : j = j'
  · subst hj
    simp only [and_true, ↓reduceIte] at h0 ⊢
    linear_combination h0
  · simp only [Ne.symm hj, hj, and_false, ↓reduceIte, neg_zero, add_zero] at h0 ⊢
    exact h0

end Network

end B0082
