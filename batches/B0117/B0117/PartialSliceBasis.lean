module

public import B0117.OrbitCorrection
public import B0117.PartialCocycle
public import B0117.PartialSliceSymmetrisation

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem exists_perm_fix_pair {S : Finset (Fin d)} {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j)
    (ha : a ∈ S) (hb : b ∈ S) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) ∧ g a = i ∧ g b = j := by
  have inj : ∀ {x y : Fin d}, x ≠ y → Injective ![x, y] := by
    intro x y hxy p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [eq_comm]
  have mem : ∀ {x y : Fin d}, x ∈ S → y ∈ S → ∀ p, ![x, y] p ∈ S := by
    intro x y hx hy p
    fin_cases p <;> simpa
  obtain ⟨g, hfix, hg⟩ := exists_perm_fix_comp_eq (inj hab) (inj hij) (mem ha hb) (mem hi hj)
  exact ⟨g, hfix, hg 0, hg 1⟩

theorem map_eq_self_of_fix {S : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (hg : ∀ x, x ∉ S → g x = x) : S.map g.toEmbedding = S :=
  map_eq_of_forall_mem rfl fun _ hi => perm_mem_of_fix hg hi

theorem inter_map_of_fix {S I : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (hg : ∀ x, x ∉ S → g x = x) : (I ∩ S).map g.toEmbedding = I.map g.toEmbedding ∩ S := by
  rw [map_inter, map_eq_self_of_fix hg]

def IsPartiallySymmetricUpToRank (S I : Finset (Fin d)) (u : (Fin d → V) → K) (N : ℕ) :
    Prop :=
  ∃ s : (Fin d → V) → K, IsMultilinearOn I s ∧ IsSymmetricOn (I ∩ S) s ∧
    DecompOn Set.univ I (fun x => u x - s x) N

namespace IsPartiallySymmetricUpToRank

variable {S I : Finset (Fin d)} {u v : (Fin d → V) → K} {N M : ℕ}

theorem of_symmetric (hm : IsMultilinearOn I u) (hs : IsSymmetricOn (I ∩ S) u) :
    IsPartiallySymmetricUpToRank S I u 0 :=
  ⟨u, hm, hs, (DecompOn.zero.congr fun x _ => (sub_self (u x)).symm)⟩

theorem of_decompOn (hu : DecompOn Set.univ I u N) : IsPartiallySymmetricUpToRank S I u N :=
  ⟨fun _ => 0, IsMultilinearOn.zero, fun _ _ _ => rfl, hu.congr fun _ _ => (sub_zero _).symm⟩

theorem mono (hu : IsPartiallySymmetricUpToRank S I u N) (hNM : N ≤ M) :
    IsPartiallySymmetricUpToRank S I u M := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  exact ⟨s, hm, hs, hd.mono hNM⟩

theorem congr (hu : IsPartiallySymmetricUpToRank S I u N) (huv : ∀ x, u x = v x) :
    IsPartiallySymmetricUpToRank S I v N := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  exact ⟨s, hm, hs, hd.congr fun x _ => by rw [huv]⟩

theorem add (hu : IsPartiallySymmetricUpToRank S I u N)
    (hv : IsPartiallySymmetricUpToRank S I v M) :
    IsPartiallySymmetricUpToRank S I (fun x => u x + v x) (N + M) := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  obtain ⟨s', hm', hs', hd'⟩ := hv
  exact ⟨fun x => s x + s' x, hm.add hm', hs.add hs',
    (hd.add hd').congr fun x _ => by ring⟩

theorem const_mul (hu : IsPartiallySymmetricUpToRank S I u N) (r : K) :
    IsPartiallySymmetricUpToRank S I (fun x => r * u x) N := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  exact ⟨fun x => r * s x, hm.const_mul r, hs.const_mul r,
    (hd.const_mul r).congr fun x _ => by ring⟩

theorem neg (hu : IsPartiallySymmetricUpToRank S I u N) :
    IsPartiallySymmetricUpToRank S I (fun x => -u x) N :=
  (hu.const_mul (-1)).congr fun x => by ring

theorem sub (hu : IsPartiallySymmetricUpToRank S I u N)
    (hv : IsPartiallySymmetricUpToRank S I v M) :
    IsPartiallySymmetricUpToRank S I (fun x => u x - v x) (N + M) :=
  (hu.add hv.neg).congr fun x => by ring

theorem zero : IsPartiallySymmetricUpToRank S I (fun _ : Fin d → V => (0 : K)) 0 :=
  of_symmetric IsMultilinearOn.zero fun _ _ _ => rfl

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → V) → K}
    (hF : ∀ x ∈ s, IsPartiallySymmetricUpToRank S I (F x) N) :
    IsPartiallySymmetricUpToRank S I (fun h => ∑ x ∈ s, F x h) (s.card * N) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (zero : IsPartiallySymmetricUpToRank S I (fun _ : Fin d → V => (0 : K)) 0)
  | insert x s hx ih =>
    have h1 := (hF x (mem_insert_self x s)).add (ih fun y hy => hF y (mem_insert_of_mem hy))
    refine (h1.congr fun h => by rw [sum_insert hx]).mono ?_
    rw [card_insert_of_notMem hx]; ring_nf; omega

theorem perm (hu : IsPartiallySymmetricUpToRank S I u N) {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ x, x ∉ S → σ x = x) :
    IsPartiallySymmetricUpToRank S (I.map σ.toEmbedding) (fun x => u (x ∘ σ)) N := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  refine ⟨fun x => s (x ∘ σ), hm.comp_perm σ, ?_, hd.perm σ⟩
  have := hs.comp_perm σ
  rwa [inter_map_of_fix hσ] at this

theorem perm_of_map (hu : IsPartiallySymmetricUpToRank S I u N) {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ x, x ∉ S → σ x = x) (hI : I.map σ.toEmbedding = I) :
    IsPartiallySymmetricUpToRank S I (fun x => u (x ∘ σ)) N := by
  have := hu.perm hσ
  rwa [hI] at this

end IsPartiallySymmetricUpToRank

theorem partiallySymmetricUpToRank_slice (S : Finset (Fin d)) {T : (Fin d → V) → K} {w s : ℕ}
    {ι : Type} [Fintype ι] {t : ι → Term K V d} (ht : IsExpansion Set.univ T w t)
    (hsym : ∀ J : Finset (Fin d), s < J.card → HasPartiallySymmetricFactor S t J)
    {I : Finset (Fin d)} (hI : I.card = s) (hIne : I.Nonempty) (y : Fin d → V) :
    IsPartiallySymmetricUpToRank S I (fun x => T (I.piecewise x y) -
      ∑ μ ∈ univ.filter (fun μ => I ∈ (t μ).P), (t μ).cofactor I y * (t μ).f I x)
      (Fintype.card ι) := by
  obtain ⟨hval, hsum⟩ := ht
  let gs := univ.filter fun μ => I ∈ (t μ).P
  let s1 := univ.filter fun μ => I ∉ (t μ).P ∧ ∃ J ∈ (t μ).P, I ⊆ J
  let s2 := univ.filter fun μ => ∀ J ∈ (t μ).P, ¬I ⊆ J
  have hf1 : (univ.filter fun a => I ∉ (t a).P).filter (fun a => ∃ J ∈ (t a).P, I ⊆ J) = s1 := by
    rw [filter_filter]
  have hf2 : (univ.filter fun a => I ∉ (t a).P).filter (fun a => ¬∃ J ∈ (t a).P, I ⊆ J) = s2 := by
    rw [filter_filter]
    ext a
    simp only [mem_filter, mem_univ, true_and, s2]
    constructor
    · rintro ⟨-, h⟩ J hJ hIJ; exact h ⟨J, hJ, hIJ⟩
    · intro h
      exact ⟨fun hI' => h I hI' subset_rfl, fun ⟨J, hJ, hIJ⟩ => h J hJ hIJ⟩
  have hsplit : ∀ x, ∑ a, (t a).eval x =
      ∑ a ∈ gs, (t a).eval x + (∑ a ∈ s1, (t a).eval x + ∑ a ∈ s2, (t a).eval x) := by
    intro x
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun a => I ∈ (t a).P)]
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun a => I ∉ (t a).P)
      (fun a => ∃ J ∈ (t a).P, I ⊆ J), hf1, hf2]
  have h1 : IsPartiallySymmetricUpToRank S I
      (fun x => ∑ a ∈ s1, (t a).eval (I.piecewise x y)) 0 := by
    have := IsPartiallySymmetricUpToRank.sum (S := S) s1 (N := 0) fun a ha => by
      obtain ⟨hIa, J, hJ, hIJ⟩ := (mem_filter.1 ha).2
      have hne : I ≠ J := fun h => hIa (h ▸ hJ)
      have hJc : s < J.card := by rw [← hI]; exact card_lt_card (ssubset_of_subset_of_ne hIJ hne)
      have hJs := hsym J hJc a hJ
      have e := Term.eval_piecewise_of_subset (hval a).1 hJ hIJ
      have hs := hJs.slice I y
      rw [← inter_assoc, inter_eq_left.2 hIJ] at hs
      refine IsPartiallySymmetricUpToRank.of_symmetric ?_
        ((hs.const_mul _).congr fun x => (e x y).symm)
      refine ((hval a).1.slice (subset_univ I) y).isMultilinearOn.congr fun x => ?_
      exact Term.eval_slice (hval a).1 I y x
    simpa using this
  have h2 : IsPartiallySymmetricUpToRank S I
      (fun x => ∑ a ∈ s2, (t a).eval (I.piecewise x y)) s2.card := by
    have := IsPartiallySymmetricUpToRank.sum (S := S) s2 (N := 1) fun a ha => by
      refine IsPartiallySymmetricUpToRank.of_decompOn ((decompOn_single ((hval a).1.slice
        (subset_univ I) y) (Term.two_le_card_slice (hval a).1 (subset_univ I) hIne
          (mem_filter.1 ha).2 y)).congr fun x _ => ?_)
      exact Term.eval_slice (hval a).1 I y x
    simpa using this
  refine ((h1.add h2).congr fun x => ?_).mono ?_
  · rw [hsum _ fun _ => Set.mem_univ _, hsplit]
    have e : ∑ a ∈ gs, (t a).eval (I.piecewise x y) =
        ∑ μ ∈ univ.filter (fun μ => I ∈ (t μ).P), (t μ).cofactor I y * (t μ).f I x :=
      Finset.sum_congr rfl fun a ha =>
        Term.eval_piecewise_eq_cofactor (hval a).1 (mem_filter.1 ha).2 x y
    rw [e]; ring
  · simpa using card_le_univ s2

theorem partiallySymmetricUpToRank_comp_fix_sub {S : Finset (Fin d)} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    {T : (Fin d → V) → K} (hTm : IsMultilinearOn univ T) (hT : IsPartialCocycleForm S a b c T)
    {I : Finset (Fin d)} (haI : a ∈ I) (hbI : b ∉ I) {g : Equiv.Perm (Fin d)}
    (hgS : ∀ x, x ∉ S → g x = x) (hg : ∀ i ∈ I, g i = i) (y : Fin d → V) :
    IsPartiallySymmetricUpToRank S I
      (fun x => T (I.piecewise x (y ∘ g)) - T (I.piecewise x y)) 0 := by
  have hpw : ∀ x, I.piecewise x (y ∘ g) = I.piecewise x y ∘ g := fun x =>
    piecewise_comp_of_fix hg x y
  have hgbI : g b ∉ I := fun h => hbI (by
    have := hg _ h
    rw [g.injective this] at h
    exact h)
  by_cases hgb : g b = b
  · refine IsPartiallySymmetricUpToRank.zero.congr fun x => ?_
    rw [hpw, hT.1 g hgS (hg a haI) hgb, sub_self]
  · obtain ⟨g', hg'S, hg'a, hg'b⟩ := exists_perm_fix_pair hab (Ne.symm hgb) haS hbS hbS
      (perm_mem_of_fix hgS hbS)
    have hne : g' b ≠ (1 : Equiv.Perm (Fin d)) a := by
      rw [hg'b]; exact fun h => hgbI (by rw [h]; exact haI)
    have key : ∀ z : Fin d → V, T z + T (z ∘ g') = T (z ∘ g) := fun z =>
      hT.comp_add_comp hab hac hbc haS hbS hcS (g₁ := 1) (g₂ := g') (g₃ := g)
        (fun _ _ => rfl) hg'S hgS (by simp [hg a haI]) (by simp [hg'a]) hg'b hne z
    have hinv : g'⁻¹ b = a := by rw [← hg'a, perm_inv_apply]
    have hinv' : g'⁻¹ (g b) = b := by rw [← hg'b, perm_inv_apply]
    refine (IsPartiallySymmetricUpToRank.of_symmetric (u := fun x => T (I.piecewise x y ∘ g'))
      ?_ ?_).congr fun x => ?_
    · have h1 := (hTm.comp_perm g').slice I y
      rw [map_univ_perm, inter_univ] at h1
      exact h1
    · intro v hv x
      have hvS : ∀ i, i ∉ S → v i = i := fun i hi => hv i fun h => hi (mem_inter.1 h).2
      have hvI : ∀ i, i ∉ I → v i = i := fun i hi => hv i fun h => hi (mem_inter.1 h).1
      show T (I.piecewise (x ∘ v) y ∘ g') = T (I.piecewise x y ∘ g')
      rw [piecewise_comp_perm v hvI x y]
      have e : (I.piecewise x y ∘ v) ∘ g' = (I.piecewise x y ∘ g') ∘ ⇑(g'⁻¹ * v * g') :=
        comp_conj _ _ _
      rw [e, hT.1 _ (fix_mul (fix_mul (fix_inv hg'S) hvS) hg'S)
        (by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg'a, hvI b hbI, hinv])
        (by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg'b, hvI _ hgbI, hinv'])]
    · rw [hpw, ← key]; ring

theorem exists_partial_slice_coordinates {S : Finset (Fin d)} {a b c : Fin d} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    {T : (Fin d → V) → K} (hTm : IsMultilinearOn univ T) (hT : IsPartialCocycleForm S a b c T)
    {w s : ℕ} {ι : Type} [Fintype ι] {t : ι → Term K V d} (ht : IsExpansion Set.univ T w t)
    (hsym : ∀ J : Finset (Fin d), s < J.card → HasPartiallySymmetricFactor S t J)
    {I : Finset (Fin d)} (hI : I.card = s) (haI : a ∈ I) (hbI : b ∉ I) :
    ∃ (q : ℕ) (ys : Fin q → Fin d → V) (bl : Fin q → (Fin d → V) → K),
      q ≤ Fintype.card ι ∧ (∀ l, IsMultilinearOn Iᶜ (bl l)) ∧
      (∀ l (g : Equiv.Perm (Fin d)), (∀ x, x ∉ S → g x = x) → (∀ i ∈ I, g i = i) →
        ∀ y, bl l (y ∘ g) = bl l y) ∧
      (∀ y, IsPartiallySymmetricUpToRank S I (fun x => T (I.piecewise x y) -
        ∑ l, bl l y * T (I.piecewise x (ys l)))
          (3 * Fintype.card ι * Fintype.card ι + Fintype.card ι)) ∧
      ∃ (κ : Type) (_ : Fintype κ) (r : κ → Term K V d),
        Fintype.card κ ≤ q * Fintype.card ι * Fintype.card ι ∧
        (∀ k, (r k).IsValid univ ∧ 2 ≤ (r k).P.card ∧ weight (r k).P ≤ w) ∧
        (∀ J : Finset (Fin d), s ≤ J.card → J ≠ I → HasPartiallySymmetricFactor S t J →
          HasPartiallySymmetricFactor S r J) ∧
        (∀ k J, J ∈ (r k).P → J ⊆ I ∨ ∃ μ, J ∈ (t μ).P) ∧
        ∀ x, ∑ l, T (I.piecewise x (ys l)) * bl l x = ∑ k, (r k).eval x := by
  obtain ⟨hval, hsum⟩ := ht
  have hIne : I.Nonempty := ⟨a, haI⟩
  set R := Fintype.card ι with hR
  let gs := univ.filter fun μ => I ∈ (t μ).P
  have hgs : ∀ μ ∈ gs, I ∈ (t μ).P := fun μ hμ => (mem_filter.1 hμ).2
  have hgsc : Fintype.card gs ≤ R := by rw [Fintype.card_coe]; exact card_le_univ _
  let A : gs → (Fin d → V) → K := fun μ => (t μ.1).f I
  let Φ : (Fin d → V) → (Fin d → V) → K := fun y => ∑ μ : gs, (t μ.1).cofactor I y • A μ
  have hΦx : ∀ y x, Φ y x = ∑ μ ∈ gs, (t μ).cofactor I y * (t μ).f I x := by
    intro y x
    simp only [Φ, A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_coe_sort gs (fun μ => (t μ).cofactor I y * (t μ).f I x)
  have hΦA : ∀ y, Φ y ∈ Submodule.span K (Set.range A) := fun y =>
    Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  have hslice : ∀ y, IsPartiallySymmetricUpToRank S I (fun x => T (I.piecewise x y) - Φ y x) R :=
    fun y => (partiallySymmetricUpToRank_slice S ⟨hval, hsum⟩ hsym hI hIne y).congr fun x => by
      rw [hΦx]
  let G := (Fin d → V) ×
    {g : Equiv.Perm (Fin d) // (∀ x, x ∉ S → g x = x) ∧ ∀ i ∈ I, g i = i}
  let gen : G → (Fin d → V) → K := fun p => Φ (p.1 ∘ p.2.1) - Φ p.1
  have hgen : ∀ p, IsPartiallySymmetricUpToRank S I (gen p) (2 * R) := by
    intro p
    have h1 := partiallySymmetricUpToRank_comp_fix_sub hab hac hbc haS hbS hcS hTm hT haI hbI
      p.2.2.1 p.2.2.2 p.1
    have h2 := hslice (p.1 ∘ p.2.1)
    have h3 := hslice p.1
    refine (((h1.sub h2).add h3).congr fun x => ?_).mono (by omega)
    simp only [gen, Pi.sub_apply]; ring
  have hgenA : ∀ p, gen p ∈ Submodule.span K (Set.range A) := fun p =>
    Submodule.sub_mem _ (hΦA _) (hΦA _)
  obtain ⟨q', ps, φ', hq', hrep'⟩ := exists_span_reps gen A hgenA
  let N := Submodule.span K (Set.range gen)
  have hN : ∀ n ∈ N, IsPartiallySymmetricUpToRank S I n (q' * (2 * R)) := by
    intro n hn
    have hle : N ≤ Submodule.span K (Set.range fun l => gen (ps l)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      rw [hrep' p]
      exact Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hle hn)
    have := IsPartiallySymmetricUpToRank.sum univ fun l _ => (hgen (ps l)).const_mul (α l)
    rw [card_univ, Fintype.card_fin] at this
    refine this.congr fun x => ?_
    rw [← hα]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let Ψ : (Fin d → V) → ((Fin d → V) → K) ⧸ N := fun y => N.mkQ (Φ y)
  have hΨA : ∀ y, Ψ y ∈ Submodule.span K (Set.range fun μ : gs => N.mkQ (A μ)) := by
    intro y
    have : Ψ y = ∑ μ : gs, (t μ.1).cofactor I y • N.mkQ (A μ) := by
      simp only [Ψ, Φ, map_sum, map_smul]
    rw [this]
    exact Submodule.sum_mem _ fun μ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  obtain ⟨q, ys, φ, hq, hrep⟩ := exists_span_reps Ψ (fun μ : gs => N.mkQ (A μ)) hΨA
  have hqR : q ≤ R := hq.trans hgsc
  have hq'R : q' ≤ R := hq'.trans hgsc
  let bl : Fin q → (Fin d → V) → K := fun l y => φ l (Ψ y)
  have hbl : ∀ l y, bl l y = ∑ μ ∈ gs, (t μ).cofactor I y * φ l (N.mkQ ((t μ).f I)) := by
    intro l y
    simp only [bl, Ψ, Φ, A, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_coe_sort gs (fun μ => (t μ).cofactor I y * φ l (N.mkQ ((t μ).f I)))
  have hblm : ∀ l, IsMultilinearOn Iᶜ (bl l) := by
    intro l
    refine (IsMultilinearOn.sum gs fun μ hμ =>
      ((Term.cofactor_isMultilinearOn (hval μ).1 (hgs μ hμ)).const_mul
        (φ l (N.mkQ ((t μ).f I))))).congr fun y => ?_
    rw [hbl]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have hblg : ∀ l (g : Equiv.Perm (Fin d)), (∀ x, x ∉ S → g x = x) → (∀ i ∈ I, g i = i) →
      ∀ y, bl l (y ∘ g) = bl l y := by
    intro l g hgS hg y
    have : Ψ (y ∘ g) = Ψ y := by
      simp only [Ψ, Submodule.mkQ_apply]
      exact (Submodule.Quotient.eq N).2 (Submodule.subset_span ⟨(y, ⟨g, hgS, hg⟩), rfl⟩)
    simp only [bl, this]
  have hmemN : ∀ y, Φ y - ∑ l, bl l y • Φ (ys l) ∈ N := by
    intro y
    have h1 : N.mkQ (Φ y - ∑ l, bl l y • Φ (ys l)) = Ψ y - ∑ l, bl l y • Ψ (ys l) := by
      simp only [map_sub, map_sum, map_smul, Ψ]
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, h1, sub_eq_zero]
    exact hrep y
  refine ⟨q, ys, bl, hqR, hblm, hblg, fun y => ?_, ?_⟩
  · have hA := hslice y
    have hB := IsPartiallySymmetricUpToRank.sum univ fun l _ =>
      (hslice (ys l)).const_mul (bl l y)
    have hC := hN _ (hmemN y)
    rw [card_univ, Fintype.card_fin] at hB
    refine (((hA.sub hB).add hC).congr fun x => ?_).mono ?_
    · simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have : ∀ l, bl l y * (T (I.piecewise x (ys l)) - Φ (ys l) x) =
          bl l y * T (I.piecewise x (ys l)) - bl l y * Φ (ys l) x := fun l => by ring
      simp only [this, Finset.sum_sub_distrib]
      ring
    · have e1 : q * R ≤ R * R := Nat.mul_le_mul_right _ hqR
      have e2 : q' * (2 * R) ≤ R * (2 * R) := Nat.mul_le_mul_right _ hq'R
      nlinarith
  · let r : Fin q × ι × gs → Term K V d := fun p =>
      (t p.2.2.1).replace I (((t p.2.1).slice I (ys p.1)).withCoeff
        (φ p.1 (N.mkQ ((t p.2.2.1).f I)) * ((t p.2.1).slice I (ys p.1)).c))
    have hrv : ∀ p : Fin q × ι × gs, (((t p.2.1).slice I (ys p.1)).withCoeff
        (φ p.1 (N.mkQ ((t p.2.2.1).f I)) * ((t p.2.1).slice I (ys p.1)).c)).IsValid I :=
      fun p => ((hval p.2.1).1.slice (subset_univ I) _).withCoeff _
    have hev : ∀ (p : Fin q × ι × gs) x, (r p).eval x = (t p.2.2.1).cofactor I x *
        φ p.1 (N.mkQ ((t p.2.2.1).f I)) * (t p.2.1).eval (I.piecewise x (ys p.1)) := by
      intro p x
      simp only [r]
      rw [Term.eval_replace_eq (hval p.2.2.1).1 (hgs _ p.2.2.2) (hrv p), Term.eval_withCoeff,
        ← Term.eval_slice (hval p.2.1).1 I (ys p.1) x, Term.eval, Term.cofactor]
      ring
    refine ⟨Fin q × ι × gs, inferInstance, r, ?_, fun p => ⟨?_, ?_, ?_⟩,
      fun J hJ hJI hJt p hp => ?_, fun k J hJ => ?_, fun x => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_fin]
      rw [← hR, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgsc)
    · exact (hval p.2.2.1).1.replace (hgs _ p.2.2.2) (hrv p)
    · exact Term.card_replace_ge_of_one (hval p.2.2.1).1 (hgs _ p.2.2.2) (hrv p)
        (hval p.2.2.1).2.1 (Term.one_le_card_of_isValid (hrv p) hIne)
    · exact (Term.weight_replace_le (hval p.2.2.1).1 (hgs _ p.2.2.2) (hrv p)).trans
        (hval p.2.2.1).2.2
    · simp only [r, Term.replace] at hp ⊢
      rcases mem_union.1 hp with hp' | hp'
      · simp only [hp', ↓reduceIte]
        exact hJt p.2.2.1 (mem_of_mem_erase hp')
      · exact absurd (eq_of_subset_of_card_le ((hrv p).part.subset hp') (by omega)) hJI
    · simp only [r, Term.replace] at hJ
      rcases mem_union.1 hJ with h | h
      · exact Or.inr ⟨k.2.2.1, mem_of_mem_erase h⟩
      · exact Or.inl ((hrv k).part.subset h)
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_prod_type, hsum _ fun _ => Set.mem_univ _, hbl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_coe_sort gs]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hev]; ring

end B0117
