module

public import B0079.Join.Difference
public import B0079.Rank.Partition
public import B0079.Rank.Girth
public import B0079.Network.FlowBound

@[expose] public section

namespace B0079

open B0073 Module Finset

noncomputable section

namespace Gluing

variable {n : ℕ} {N : Fin n → Network} (W : Gluing N) {M : Type*} [AddCommGroup M]

theorem demand_eq {m : W.join.E ⊕ W.join.S → M} (hm : IsCirculation W.join.augmentedEnds m)
    (u : W.L) : m (.inr u) = -∑ t, W.entryValue m (u, t) := by
  have h := sum_divergence_eq_zero hm (fun v => v = .inl (u, 0) ∨ v = .inl (u, 1))
  rw [sum_join] at h
  simp only [join, Network.augmentedEnds, joinEnds, Sum.inl.injEq, Prod.mk.injEq,
    reduceCtorEq, Fin.reduceEq, and_false, and_true, or_false, false_or, or_self,
    ite_false, sub_self, add_zero, Finset.sum_const_zero, zero_add, zero_sub] at h
  simp only [Finset.sum_neg_distrib, sum_prod_fst_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h
  have h' : m (.inr u) + ∑ t, W.entryValue m (u, t) = 0 := by
    rw [← neg_eq_zero, ← h]
    simp only [entryValue]
    abel
  exact eq_neg_of_add_eq_zero_left h'

def copyFamily (m : W.join.E ⊕ W.join.S → M) (t : Fin n) (κ : W.R t) :
    (N t).E ⊕ (N t).S → M :=
  Sum.elim (fun e => m (.inl (.inr (.inl ⟨t, κ, e⟩))))
    (fun j => -W.entryValue m ((W.equiv t).symm (κ, j), t))

theorem inr_ne_of_forall_ne {t t' : Fin n} {κ : W.R t} {x : (N t).V} {u : W.L}
    (hp : ∀ j, ((W.equiv t).symm (κ, j), t) ≠ (u, t')) (y : (N t').V) :
    (Sum.inr ⟨t', (W.equiv t' u).1, y⟩ : W.Vertex) ≠ Sum.inr ⟨t, κ, x⟩ := by
  intro hy
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hy)
  have hk := (Prod.mk.inj (eq_of_heq h2)).1
  refine hp (W.equiv t' u).2 ?_
  simp only [← hk, Prod.mk.eta, Equiv.symm_apply_apply]

theorem isCirculation_copyFamily {m : W.join.E ⊕ W.join.S → M}
    (hm : IsCirculation W.join.augmentedEnds m)
    (hPQ : ∀ p, W.entryValue m p = W.exitValue m p) (t : Fin n) (κ : W.R t) :
    IsCirculation (N t).augmentedEnds (W.copyFamily m t κ) := by
  intro x
  have h := hm (.inr ⟨t, κ, x⟩)
  rw [divergence_eq_sum_ite] at h ⊢
  refine Eq.trans ?_ h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hgadget : ∑ a : W.L × Bool, ((if (W.join.augmentedEnds (.inl (.inl a))).2 =
      .inr ⟨t, κ, x⟩ then m (.inl (.inl a)) else 0) -
      (if (W.join.augmentedEnds (.inl (.inl a))).1 = .inr ⟨t, κ, x⟩ then
        m (.inl (.inl a)) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨u, _ | _⟩ := a <;> simp [join, Network.augmentedEnds, joinEnds]
  have hsession : ∑ u : W.L, ((if (W.join.augmentedEnds (.inr u)).2 =
      .inr ⟨t, κ, x⟩ then m (.inr u) else 0) -
      (if (W.join.augmentedEnds (.inr u)).1 = .inr ⟨t, κ, x⟩ then m (.inr u) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [join, Network.augmentedEnds]
  have hinner : ∑ e : (N t).E, ((if ((N t).augmentedEnds (.inl e)).2 = x then
      W.copyFamily m t κ (.inl e) else 0) - (if ((N t).augmentedEnds (.inl e)).1 = x then
      W.copyFamily m t κ (.inl e) else 0)) =
      ∑ s : Σ t, W.R t × (N t).E, ((if (W.join.augmentedEnds (.inl (.inr (.inl s)))).2 =
        .inr ⟨t, κ, x⟩ then m (.inl (.inr (.inl s))) else 0) -
        (if (W.join.augmentedEnds (.inl (.inr (.inl s)))).1 = .inr ⟨t, κ, x⟩ then
          m (.inl (.inr (.inl s))) else 0)) := by
    refine Fintype.sum_of_injective (fun e => (⟨t, κ, e⟩ : Σ t, W.R t × (N t).E))
      (fun e e' he => ?_) _ _ ?_ fun e => ?_
    · have := eq_of_heq (Sigma.mk.inj_iff.mp he).2
      exact (Prod.mk.inj this).2
    · rintro ⟨t', κ', e'⟩ hs
      have key : ∀ y : (N t').V, (Sum.inr ⟨t', κ', y⟩ : W.Vertex) ≠ Sum.inr ⟨t, κ, x⟩ := by
        intro y hy
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hy)
        obtain ⟨rfl, -⟩ := Prod.mk.inj (eq_of_heq h2)
        exact hs ⟨e', rfl⟩
      simp [join, Network.augmentedEnds, joinEnds, key]
    · by_cases h1 : ((N t).ends e).2 = x <;> by_cases h2 : ((N t).ends e).1 = x <;>
        simp [h1, h2, copyFamily, join, Network.augmentedEnds, joinEnds]
  have hports : ∑ j : (N t).S, ((if ((N t).augmentedEnds (.inr j)).2 = x then
      W.copyFamily m t κ (.inr j) else 0) - (if ((N t).augmentedEnds (.inr j)).1 = x then
      W.copyFamily m t κ (.inr j) else 0)) =
      ∑ q : W.L × Fin n × Bool, ((if (W.join.augmentedEnds (.inl (.inr (.inr q)))).2 =
        .inr ⟨t, κ, x⟩ then m (.inl (.inr (.inr q))) else 0) -
        (if (W.join.augmentedEnds (.inl (.inr (.inr q)))).1 = .inr ⟨t, κ, x⟩ then
          m (.inl (.inr (.inr q))) else 0)) := by
    rw [← (Equiv.prodAssoc W.L (Fin n) Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Equiv.prodAssoc_apply]
    refine Fintype.sum_of_injective (fun j => ((W.equiv t).symm (κ, j), t))
      (fun j j' hj => ?_) _ _ ?_ fun j => ?_
    · have := (W.equiv t).symm.injective (Prod.mk.inj hj).1
      exact (Prod.mk.inj this).2
    · rintro ⟨u, t'⟩ hp
      have hne : ∀ j, ((W.equiv t).symm (κ, j), t) ≠ (u, t') := fun j hj => hp ⟨j, hj⟩
      simp [Network.augmentedEnds, joinEnds, W.inr_ne_of_forall_ne hne]
    · have he := hPQ ((W.equiv t).symm (κ, j), t)
      simp only [entryValue, exitValue] at he
      by_cases h1 : (N t).src j = x <;> by_cases h2 : (N t).snk j = x <;>
        simp [h1, h2, he, copyFamily, entryValue, join, Network.augmentedEnds, joinEnds]
  rw [hgadget, hsession, hinner, hports]
  abel

theorem flowBound_join {g : ℕ} (hg : 2 ≤ g)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → W.L × Fin n) (v : Fin (m + 1) → W.L ⊕ Σ t, W.R t),
      IsCycle W.gluingEnds c v → g ≤ m + 1)
    {ρ : ℝ} (hN : ∀ t, FlowBound (N t) ρ) :
    FlowBound W.join (n * ρ + 2 * n / (g - 1)) := by
  intro X Y _ _ _ _ _ _ b m hm hb
  have hS := W.isCirculation_difference hm
  have hSr : ∀ p, finrank ℂ (LinearMap.range (W.difference m p)) ≤ 2 * b := by
    intro p
    have h1 := hb (.inl (.inr (.inr (p.1, p.2, true))))
    have h2 := hb (.inl (.inr (.inr (p.1, p.2, false))))
    show finrank ℂ (LinearMap.range (W.entryValue m p - W.exitValue m p)) ≤ 2 * b
    refine (finrank_range_sub_le _ _).trans ?_
    exact (Nat.add_le_add h1 h2).trans (by omega)
  have hgir := girth_rank_inequality hcyc (W.difference m) hS
  obtain ⟨U, hU⟩ := exists_ncRank_eq (W.difference m)
  set V := imageSum (W.difference m) U with hV
  set mb : W.join.E ⊕ W.join.S → (U →ₗ[ℂ] Y ⧸ V) := fun a => compHom V.mkQ U.subtype (m a)
    with hmbdef
  have hmb : IsCirculation W.join.augmentedEnds mb := hm.map (compHom V.mkQ U.subtype)
  have hPQ : ∀ p, W.entryValue mb p = W.exitValue mb p := by
    intro p
    ext x
    have hx : W.difference m p x ∈ V := apply_mem_imageSum (W.difference m) p x.2
    simp only [difference, LinearMap.sub_apply] at hx
    simp only [entryValue, exitValue, hmbdef, compHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply]
    exact (Submodule.Quotient.eq V).mpr hx
  have hmbr : ∀ a, finrank ℂ (LinearMap.range (mb a)) ≤ b := fun a =>
    (finrank_range_comp_le _ _ _).trans (hb a)
  have h1 := ncRank_le_comp_add (fun u => m (.inr u)) U.subtype U.injective_subtype V.mkQ
    V.mkQ_surjective
  rw [Submodule.ker_mkQ] at h1
  have h2 : ncRank (fun u => mb (.inr u)) ≤ ncRank (W.entryValue mb) :=
    ncRank_le_of_eq_neg_sum (fun u t => (u, t)) fun u => W.demand_eq hmb u
  have h3 := ncRank_le_sum_fiber (W.entryValue mb)
    (fun p : W.L × Fin n => (⟨p.2, (W.equiv p.2 p.1).1⟩ : Σ t, W.R t))
  have h4 : ∀ c : Σ t, W.R t, (ncRank (fun p : {p : W.L × Fin n //
      (⟨p.2, (W.equiv p.2 p.1).1⟩ : Σ t, W.R t) = c} => W.entryValue mb p) : ℝ) ≤
      ρ * b * Fintype.card (N c.1).S := by
    rintro ⟨t, κ⟩
    refine le_trans ?_ (hN t U (Y ⧸ V) b (W.copyFamily mb t κ)
      (W.isCirculation_copyFamily hmb hPQ t κ) ?_)
    · refine Nat.cast_le.mpr (ncRank_le_of_members _ _ fun p => ?_)
      obtain ⟨⟨u, t'⟩, hp⟩ := p
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp hp
      have hk : (W.equiv t' u).1 = κ := eq_of_heq h2
      refine ⟨(W.equiv t' u).2, Or.inr ?_⟩
      simp only [copyFamily, Sum.elim_inr, neg_neg, ← hk, Prod.mk.eta, Equiv.symm_apply_apply]
    · rintro (e | j)
      · exact hmbr _
      · show finrank ℂ (LinearMap.range (-W.entryValue mb ((W.equiv t).symm (κ, j), t))) ≤ b
        rw [LinearMap.range_neg]
        exact hmbr (.inl (.inr (.inr ((W.equiv t).symm (κ, j), t, true))))
  have hcard : ∀ t, Fintype.card (W.R t) * Fintype.card (N t).S = Fintype.card W.L := fun t =>
    (Fintype.card_prod _ _).symm.trans (Fintype.card_congr (W.equiv t)).symm
  have hsum : (∑ c : Σ t, W.R t, ρ * b * (Fintype.card (N c.1).S : ℝ)) =
      ρ * b * (n * Fintype.card W.L) := by
    have ht : ∀ t : Fin n, ∑ _κ : W.R t, ρ * b * (Fintype.card (N t).S : ℝ) =
        ρ * b * Fintype.card W.L := by
      intro t
      have hc : (Fintype.card (W.R t) : ℝ) * Fintype.card (N t).S = Fintype.card W.L := by
        exact_mod_cast hcard t
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc]
      ring
    rw [Fintype.sum_sigma, Finset.sum_congr rfl fun t _ => ht t, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hrk : (∑ p, finrank ℂ (LinearMap.range (W.difference m p))) ≤
      2 * b * (n * Fintype.card W.L) :=
    (Finset.sum_le_sum fun p _ => hSr p).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      apply le_of_eq
      ring)
  have hG1 : (0 : ℝ) < g - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hgir' : (ncRank (W.difference m) : ℝ) * (g - 1) ≤ 2 * b * (n * Fintype.card W.L) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (hgir.trans hrk)
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at h
    linarith [mul_comm (ncRank (W.difference m) : ℝ) ((g : ℝ) - 1)]
  have hνS : (ncRank (W.difference m) : ℝ) ≤ 2 * b * (n * Fintype.card W.L) / (g - 1) :=
    (le_div_iff₀ hG1).mpr hgir'
  have hdem : (ncRank (fun u => m (.inr u)) : ℝ) ≤
      ncRank (fun u => mb (.inr u)) + ncRank (W.difference m) := by
    have h1' : ncRank (fun u => m (.inr u)) ≤ ncRank (fun u => mb (.inr u)) +
        (finrank ℂ X - finrank ℂ U) + finrank ℂ V := h1
    exact_mod_cast (by omega : ncRank (fun u => m (.inr u)) ≤
      ncRank (fun u => mb (.inr u)) + ncRank (W.difference m))
  have hfib : (ncRank (fun u => mb (.inr u)) : ℝ) ≤ ρ * b * (n * Fintype.card W.L) := by
    rw [← hsum]
    have h5 : (ncRank (fun u => mb (.inr u)) : ℝ) ≤ ∑ c : Σ t, W.R t,
        (ncRank (fun p : {p : W.L × Fin n // (⟨p.2, (W.equiv p.2 p.1).1⟩ : Σ t, W.R t) = c} =>
          W.entryValue mb p) : ℝ) := by
      exact_mod_cast h2.trans h3
    exact h5.trans (Finset.sum_le_sum fun c _ => h4 c)
  change (ncRank (fun i => m (.inr i)) : ℝ) ≤ (n * ρ + 2 * n / (g - 1)) * b * Fintype.card W.L
  have e : (n * ρ + 2 * n / (g - 1)) * b * Fintype.card W.L =
      ρ * b * (n * Fintype.card W.L) + 2 * b * (n * Fintype.card W.L) / (g - 1) := by
    ring
  rw [e]
  linarith

end Gluing

end

end B0079
