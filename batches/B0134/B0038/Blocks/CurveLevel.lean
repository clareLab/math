module

public import B0038.Blocks.CurveAlg

@[expose] public section

namespace B0038

open Module Polynomial

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem blocks_linearIndependent [FiniteDimensional k V] {T U : Module.End k V} {P : k[X][X]}
    {J L : ℕ} (s : ℕ) (v : ℕ → V) (lay : ℕ → ℕ) (hlay : ∀ l < s, 1 ≤ lay l ∧ lay l ≤ J)
    (hgood : ∀ l < s, v l ∈ genSubspace T U P J L (lay l)) (htop : TopIndep T U P L s v lay) :
    LinearIndependent k fun x : (Σ l : Fin s, Fin L × Fin P.natDegree × Fin (lay l)) =>
      (T ^ (x.2.1 : ℕ) * U ^ (x.2.2.1 : ℕ) * ev2 T U P ^ (x.2.2.2 : ℕ)) (v x.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hvanish : ∀ h, 1 ≤ h → h ≤ J →
      (∀ x : (Σ l : Fin s, Fin L × Fin P.natDegree × Fin (lay l)),
        h < lay x.1 - x.2.2.2 → g x = 0) →
      ∀ x : (Σ l : Fin s, Fin L × Fin P.natDegree × Fin (lay l)),
        lay x.1 - x.2.2.2 = h → g x = 0 := by
    intro h h1 hJ hgt
    have inner : ∀ (l : Fin s) (a : Fin L) (b : Fin P.natDegree),
        ∑ c : Fin (lay l), g ⟨l, (a, b, c)⟩ • (ev2 T U P ^ (h - 1))
          ((T ^ (a : ℕ) * U ^ (b : ℕ) * ev2 T U P ^ (c : ℕ)) (v l)) =
        (if h ≤ lay l then g ⟨l, (a, b, ⟨lay l - h, by
            have := (hlay l l.2).1
            omega⟩)⟩ else 0) •
          (T ^ (a : ℕ) * U ^ (b : ℕ) * ev2 T U P ^ (lay l - 1)) (v l) := by
      intro l a b
      have hl := hlay l l.2
      have hv := hgood l l.2
      have hterm : ∀ c : Fin (lay l), (ev2 T U P ^ (h - 1))
          ((T ^ (a : ℕ) * U ^ (b : ℕ) * ev2 T U P ^ (c : ℕ)) (v l)) =
          (T ^ (a : ℕ)) ((U ^ (b : ℕ)) ((ev2 T U P ^ ((c : ℕ) + (h - 1))) (v l))) := by
        intro c
        simp only [mul_apply_eq_comp]
        exact gen_ev2_pow_shift hv (by omega) a.2 b.2 (by have := c.2; omega)
      have hzero : ∀ c : Fin (lay l), lay l ≤ (c : ℕ) + (h - 1) →
          (T ^ (a : ℕ)) ((U ^ (b : ℕ)) ((ev2 T U P ^ ((c : ℕ) + (h - 1))) (v l))) = 0 := by
        intro c hc
        rw [gen_ev2_pow_eq_zero hv hc, map_zero, map_zero]
      simp only [hterm]
      by_cases hhl : h ≤ lay l
      · rw [ite_eq_left hhl, Finset.sum_eq_single ⟨lay l - h, by omega⟩]
        · have hexp : ((⟨lay l - h, by omega⟩ : Fin (lay l)) : ℕ) + (h - 1) = lay l - 1 := by
            dsimp only
            omega
          rw [hexp]
          simp only [mul_apply_eq_comp]
        · intro c _ hc
          by_cases hlt : (c : ℕ) < lay l - h
          · rw [hgt ⟨l, (a, b, c)⟩ (by simp only; omega), zero_smul]
          · have hc' : lay l - h ≠ (c : ℕ) := fun h' => hc (Fin.ext h'.symm)
            rw [hzero c (by omega), smul_zero]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      · rw [ite_eq_right hhl, zero_smul]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hzero c (by omega), smul_zero]
    have key : ∑ z : Fin s × (Fin L × Fin P.natDegree),
        (if h ≤ lay z.1 then g ⟨z.1, (z.2.1, z.2.2, ⟨lay z.1 - h, by
            have := (hlay z.1 z.1.2).1
            omega⟩)⟩ else 0) •
          (T ^ (z.2.1 : ℕ) * U ^ (z.2.2 : ℕ) * ev2 T U P ^ (lay z.1 - 1)) (v z.1) = 0 := by
      have h0 := congrArg (ev2 T U P ^ (h - 1)) hg
      rw [map_sum, map_zero] at h0
      simp only [map_smul] at h0
      rw [← h0]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      exact (inner l a b).symm
    have hz := Fintype.linearIndependent_iff.1 htop _ key
    intro x hx
    obtain ⟨l, a, b, c⟩ := x
    have h2 := hz (l, (a, b))
    have hhl : h ≤ lay l := by simp only at hx; omega
    rw [ite_eq_left hhl] at h2
    have hc : (⟨lay l - h, by have := (hlay l l.2).1; omega⟩ : Fin (lay l)) = c :=
      Fin.ext (by simp only at hx ⊢; have := c.2; omega)
    rw [hc] at h2
    exact h2
  have all : ∀ n, ∀ x : (Σ l : Fin s, Fin L × Fin P.natDegree × Fin (lay l)),
      J + 1 - (lay x.1 - x.2.2.2) ≤ n → g x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exfalso
      have := (hlay x.1 x.1.2).2
      omega
    | succ n ih =>
      intro x hx
      by_cases hxn : J + 1 - (lay x.1 - x.2.2.2) ≤ n
      · exact ih x hxn
      · have hlx := (hlay x.1 x.1.2).2
        have hc := x.2.2.2.2
        refine hvanish (J - n) (by omega) (by omega) (fun y hy => ih y (by omega)) x (by omega)
  intro x
  exact all (J + 1) x (by omega)

theorem card_filter_le_add (L H : ℕ) :
    (Finset.univ.filter fun a : Fin L => L ≤ (a : ℕ) + H).card ≤ H := by
  have := Finset.card_le_card_of_injOn (fun a : Fin L => L - 1 - (a : ℕ))
    (s := Finset.univ.filter fun a : Fin L => L ≤ (a : ℕ) + H) (t := Finset.range H)
    (fun a ha => by
      have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
      show L - 1 - (a : ℕ) < H
      have := a.isLt
      omega)
    (fun a _ a' _ h => by
      simp only at h
      have := a.isLt
      have := a'.isLt
      exact Fin.ext (by omega))
  simpa using this

theorem sum_card_filter_le_eq (s J : ℕ) (lay : ℕ → ℕ) (hlay : ∀ l < s, lay l ≤ J) :
    ∑ j ∈ Finset.Icc 1 J, ((Finset.range s).filter fun l => j ≤ lay l).card =
      ∑ l ∈ Finset.range s, lay l := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [← Finset.card_filter]
  have : (Finset.Icc 1 J).filter (fun j => j ≤ lay l) = Finset.Icc 1 (lay l) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := hlay l hl
    omega
  rw [this, Nat.card_Icc]
  omega

theorem mul_pi_single {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ l, CommRing (R l)]
    (t : ∀ l, R l) (l : ι) (z : R l) : t * Pi.single l z = Pi.single l (t l * z) := by
  rw [mul_comm, ← Pi.single_mul_left, mul_comm]

theorem curve_one_level [FiniteDimensional k V] (T U : Module.End k V) (P : k[X][X])
    (hP : P.Monic) (hd : 0 < P.natDegree) (H : ℕ) (hH : ∀ b, (P.coeff b).natDegree ≤ H)
    (J : ℕ) (G : k[X]) (hG : G.Monic) (hHL : H + 1 ≤ G.natDegree) (κ : ℕ)
    (hK : ∀ f : k[X][X], f ≠ 0 → f.natDegree < P.natDegree →
      (∀ b, (f.coeff b).natDegree < G.natDegree) →
      finrank k ↥(LinearMap.ker (ev2 T U f) ⊓ LinearMap.ker (ev2 T U P)) ≤ κ) :
    ∃ (B : Submodule k V) (T' U' : Module.End k B), T' * U' = U' * T' ∧
      rk (T ∘ₗ B.subtype - B.subtype ∘ₗ T') * G.natDegree ≤ finrank k B ∧
      rk (U ∘ₗ B.subtype - B.subtype ∘ₗ U') * (G.natDegree * P.natDegree) ≤ H * finrank k B ∧
      finrank k V ≤ finrank k B + rk (ev2 T U P ^ J) +
        J * (genBound J G.natDegree P.natDegree (H + P.natDegree) * rk (comm T U) + κ +
          G.natDegree * P.natDegree) ∧
      ∀ r : k[X][X], (∀ j, 1 ≤ j → j ≤ J →
          IsUnit (AdjoinRoot.mk ((P.map (AdjoinRoot.mk G)) ^ j) (r.map (AdjoinRoot.mk G)))) →
        IsUnit (ev2 T' U' r) := by
  classical
  have hG0 : 0 < G.natDegree := by omega
  have hN : BoxLE (H + P.natDegree) P := ⟨by omega, fun b => (hH b).trans (by omega)⟩
  obtain ⟨s, v, lay, hlay, hgood, htop, hcount⟩ :=
    exists_genFamily (T := T) (U := U) hN J G.natDegree hd hG0 κ hK
  have hblk := blocks_linearIndependent s v lay hlay hgood htop
  choose b hb using fun l : Fin s => exists_adjoinRootPow_basis G hG hG0 P hP hd (lay l)
  obtain ⟨Φ, hΦb⟩ : ∃ Φ : (∀ l : Fin s, AdjoinRootPow G P (lay l)) →ₗ[k] V,
      ∀ x, Φ (Pi.basis b x) = (T ^ (x.2.1 : ℕ) * U ^ (x.2.2.1 : ℕ) *
        ev2 T U P ^ (x.2.2.2 : ℕ)) (v x.1) :=
    ⟨(Pi.basis b).constr k _, fun x => (Pi.basis b).constr_basis k _ x⟩
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, ← (Pi.basis b).sum_repr x, map_sum] at hx
    simp only [map_smul, hΦb] at hx
    have h2 := Fintype.linearIndependent_iff.1 hblk _ hx
    rw [Submodule.mem_bot, ← (Pi.basis b).sum_repr x]
    simp [h2]
  have hΦbasis : ∀ (l : Fin s) (i : Fin G.natDegree × (Fin P.natDegree × Fin (lay l))),
      Φ (Pi.single l (b l i)) =
        (T ^ (i.1 : ℕ) * U ^ (i.2.1 : ℕ) * ev2 T U P ^ (i.2.2 : ℕ)) (v l) := by
    intro l i
    have := hΦb ⟨l, i⟩
    rwa [Pi.basis_apply] at this
  have hmono : ∀ (l : Fin s) (a c' : ℕ) (b' : ℕ), a < G.natDegree → b' < P.natDegree →
      c' < lay l → Φ (Pi.single l (algebraMap (AdjoinRoot G) (AdjoinRootPow G P (lay l))
        (AdjoinRoot.root G) ^ a * AdjoinRoot.root _ ^ b' *
          AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^ c')) =
        (T ^ a * U ^ b' * ev2 T U P ^ c') (v l) := by
    intro l a c' b' ha hb' hc'
    have := hΦbasis l (⟨a, ha⟩, ⟨b', hb'⟩, ⟨c', hc'⟩)
    rw [hb, map_pow] at this
    exact this
  have hPj : ∀ l : Fin s, (AdjoinRoot.mk ((P.map (AdjoinRoot.mk G)) ^ lay l)
      (P.map (AdjoinRoot.mk G))) ^ lay l = 0 := by
    intro l
    rw [← map_pow, AdjoinRoot.mk_self]
  set e := LinearEquiv.ofInjective Φ hΦinj with he
  set φ : (∀ l : Fin s, AdjoinRootPow G P (lay l)) →ₐ[k] Module.End k (LinearMap.range Φ) :=
    (e.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k _) with hφ
  set tv : ∀ l : Fin s, AdjoinRootPow G P (lay l) := fun l =>
    algebraMap (AdjoinRoot G) (AdjoinRootPow G P (lay l)) (AdjoinRoot.root G) with htv
  set uv : ∀ l : Fin s, AdjoinRootPow G P (lay l) := fun l => AdjoinRoot.root _ with huv
  have hφapply : ∀ (z x : ∀ l : Fin s, AdjoinRootPow G P (lay l)),
      ((φ z) (e x) : V) = Φ (z * x) := by
    intro z x
    simp only [hφ, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
      he, LinearEquiv.ofInjective_apply]
  set bB := (Pi.basis b).map e with hbB
  have hbBc : ∀ x, (bB x : V) = (T ^ (x.2.1 : ℕ) * U ^ (x.2.2.1 : ℕ) *
      ev2 T U P ^ (x.2.2.2 : ℕ)) (v x.1) := by
    intro x
    rw [hbB, Basis.map_apply, he, LinearEquiv.ofInjective_apply, hΦb]
  refine ⟨LinearMap.range Φ, φ tv, φ uv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, mul_comm]
  · have hrk := rk_le_card_of_basis bB
      (T ∘ₗ (LinearMap.range Φ).subtype - (LinearMap.range Φ).subtype ∘ₗ φ tv)
      (Finset.univ.sigma fun l : Fin s =>
        ({⟨G.natDegree - 1, Nat.sub_lt hG0 Nat.one_pos⟩} ×ˢ Finset.univ :
        Finset (Fin G.natDegree × (Fin P.natDegree × Fin (lay l))))) fun x hx => by
        obtain ⟨l, a, b', c⟩ := x
        have ha' : a ≠ ⟨G.natDegree - 1, Nat.sub_lt hG0 Nat.one_pos⟩ := fun h =>
          hx (by subst h; simp)
        have ha : (a : ℕ) + 1 < G.natDegree := by
          have h1 := a.isLt
          have h2 : (a : ℕ) ≠ G.natDegree - 1 := fun h => ha' (Fin.ext h)
          omega
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply]
        rw [hbBc, hbB, Basis.map_apply, hφapply, Pi.basis_apply, mul_pi_single]
        have h2 : tv l * b l (a, b', c) = algebraMap (AdjoinRoot G) (AdjoinRootPow G P (lay l))
            (AdjoinRoot.root G) ^ ((a : ℕ) + 1) * AdjoinRoot.root _ ^ (b' : ℕ) *
              AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^ (c : ℕ) := by
          rw [hb, htv, map_pow, pow_succ']
          ring
        rw [h2, hmono l _ _ _ ha b'.2 c.2]
        simp only [pow_succ', mul_assoc, mul_apply_eq_comp, sub_self]
    have hcard : (Finset.univ.sigma fun l : Fin s =>
        ({⟨G.natDegree - 1, Nat.sub_lt hG0 Nat.one_pos⟩} ×ˢ
        Finset.univ : Finset (Fin G.natDegree × (Fin P.natDegree × Fin (lay l))))).card =
        ∑ l : Fin s, P.natDegree * lay l := by
      rw [Finset.card_sigma]
      simp
    have hdimB : finrank k (LinearMap.range Φ) =
        ∑ l : Fin s, G.natDegree * (P.natDegree * lay l) := by
      rw [finrank_eq_card_basis bB, Fintype.card_sigma]
      simp
    rw [hcard] at hrk
    calc _ ≤ (∑ l : Fin s, P.natDegree * lay l) * G.natDegree := Nat.mul_le_mul_right _ hrk
      _ = finrank k (LinearMap.range Φ) := by
        rw [hdimB, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
  · have hrk := rk_le_card_of_basis bB
      (U ∘ₗ (LinearMap.range Φ).subtype - (LinearMap.range Φ).subtype ∘ₗ φ uv)
      (Finset.univ.sigma fun l : Fin s =>
        ((Finset.univ.filter fun a : Fin G.natDegree => G.natDegree ≤ (a : ℕ) + H) ×ˢ
          ({⟨P.natDegree - 1, Nat.sub_lt hd Nat.one_pos⟩} ×ˢ Finset.univ) :
            Finset (Fin G.natDegree × (Fin P.natDegree × Fin (lay l))))) fun x hx => by
        obtain ⟨l, a, b', c⟩ := x
        have hv := hgood l l.2
        have hlJ := (hlay l l.2).2
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply]
        rw [hbBc, hbB, Basis.map_apply, hφapply, Pi.basis_apply, mul_pi_single]
        have hshift := gen_u_shift (c := (c : ℕ)) hv a.2 b'.2 (by have := c.2; omega)
        by_cases hb1 : (b' : ℕ) + 1 < P.natDegree
        · have h2 : uv l * b l (a, b', c) = algebraMap (AdjoinRoot G) (AdjoinRootPow G P (lay l))
              (AdjoinRoot.root G) ^ (a : ℕ) * AdjoinRoot.root _ ^ ((b' : ℕ) + 1) *
                AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^ (c : ℕ) := by
            rw [hb, huv, map_pow, pow_succ']
            ring
          rw [h2, hmono l _ _ _ a.2 hb1 c.2]
          simp only [mul_apply_eq_comp]
          rw [hshift, sub_self]
        · have hb2 : (b' : ℕ) = P.natDegree - 1 := by have := b'.2; omega
          have haH : (a : ℕ) + H < G.natDegree := by
            by_contra hcon
            apply hx
            have hb3 : b' = ⟨P.natDegree - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext hb2
            subst hb3
            simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
              Finset.mem_filter, Finset.mem_singleton, and_true]
            omega
          have h2 : uv l * b l (a, b', c) = algebraMap (AdjoinRoot G) (AdjoinRootPow G P (lay l))
              (AdjoinRoot.root G) ^ (a : ℕ) * AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^
                ((c : ℕ) + 1) - ∑ b'' ∈ Finset.range P.natDegree, ∑ e ∈ Finset.range (H + 1),
                  (P.coeff b'').coeff e • (algebraMap (AdjoinRoot G) (AdjoinRootPow G P (lay l))
                    (AdjoinRoot.root G) ^ ((a : ℕ) + e) * AdjoinRoot.root _ ^ b'' *
                      AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^ (c : ℕ)) := by
            rw [hb, huv, map_pow, hb2]
            exact root_mul_root_pow_natDegree_sub_one G hG hG0 P hP hd H hH (lay l) a c
          have hfirst : Φ (Pi.single l (algebraMap (AdjoinRoot G) (AdjoinRootPow G P (lay l))
              (AdjoinRoot.root G) ^ (a : ℕ) * AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^
                ((c : ℕ) + 1))) = (T ^ (a : ℕ) * ev2 T U P ^ ((c : ℕ) + 1)) (v l) := by
            by_cases hc1 : (c : ℕ) + 1 < lay l
            · have := hmono l a ((c : ℕ) + 1) 0 a.2 hd hc1
              rw [pow_zero, mul_one, pow_zero, mul_one] at this
              exact this
            · have hc2 : (c : ℕ) + 1 = lay l := by have := c.2; omega
              rw [hc2, hPj, mul_zero, Pi.single_zero, map_zero, mul_apply_eq_comp,
                gen_ev2_pow_eq_zero hv le_rfl, map_zero]
          have hrest : ∀ b'' ∈ Finset.range P.natDegree, ∀ e ∈ Finset.range (H + 1),
              (P.coeff b'').coeff e • Φ (Pi.single l (algebraMap (AdjoinRoot G)
                (AdjoinRootPow G P (lay l)) (AdjoinRoot.root G) ^ ((a : ℕ) + e) *
                  AdjoinRoot.root _ ^ b'' * AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^
                    (c : ℕ))) =
                (P.coeff b'').coeff e • (T ^ ((a : ℕ) + e) * U ^ b'' * ev2 T U P ^ (c : ℕ))
                  (v l) := by
            intro b'' hb'' e he
            rw [Finset.mem_range] at hb'' he
            rw [hmono l _ _ _ (by omega) hb'' c.2]
          obtain ⟨Φl, hΦl⟩ :
              ∃ Φl : AdjoinRootPow G P (lay l) →ₗ[k] V, ∀ X, Φl X = Φ (Pi.single l X) :=
            ⟨Φ ∘ₗ LinearMap.single k (fun l : Fin s => AdjoinRootPow G P (lay l)) l,
              fun X => by simp⟩
          rw [h2, ← hΦl, map_sub, map_sum]
          simp only [map_sum, map_smul]
          simp only [hΦl]
          rw [hfirst, Finset.sum_congr rfl fun b'' hb'' => Finset.sum_congr rfl fun e he =>
            hrest b'' hb'' e he]
          have hop := pow_natDegree_mul_ev2_pow T U P hP H hH a c
          have hd1 : (b' : ℕ) + 1 = P.natDegree := by omega
          simp only [mul_apply_eq_comp] at hshift ⊢
          rw [hshift, hd1]
          have := LinearMap.congr_fun hop (v l)
          simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.sum_apply,
            LinearMap.smul_apply] at this
          rw [this, sub_self]
    have hcard : (Finset.univ.sigma fun l : Fin s =>
        ((Finset.univ.filter fun a : Fin G.natDegree => G.natDegree ≤ (a : ℕ) + H) ×ˢ
          ({⟨P.natDegree - 1, Nat.sub_lt hd Nat.one_pos⟩} ×ˢ Finset.univ) :
            Finset (Fin G.natDegree × (Fin P.natDegree × Fin (lay l))))).card ≤
        ∑ l : Fin s, H * lay l := by
      rw [Finset.card_sigma]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_univ,
        Fintype.card_fin, one_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le_add G.natDegree H)
    have hdimB : finrank k (LinearMap.range Φ) =
        ∑ l : Fin s, G.natDegree * (P.natDegree * lay l) := by
      rw [finrank_eq_card_basis bB, Fintype.card_sigma]
      simp
    calc _ ≤ (∑ l : Fin s, H * lay l) * (G.natDegree * P.natDegree) :=
          Nat.mul_le_mul_right _ (hrk.trans hcard)
      _ = H * finrank k (LinearMap.range Φ) := by
        rw [hdimB, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
  · have h1 := rk_add_finrank_ker (ev2 T U P ^ J)
    have h2 := sum_finrank_layer (ev2 T U P) J
    have h3 : ∑ j ∈ Finset.Icc 1 J, finrank k (layer (ev2 T U P) j) ≤
        ∑ j ∈ Finset.Icc 1 J, (G.natDegree * P.natDegree *
          ((Finset.range s).filter fun l => j ≤ lay l).card +
          (genBound J G.natDegree P.natDegree (H + P.natDegree) * rk (comm T U) + κ +
            G.natDegree * P.natDegree)) :=
      Finset.sum_le_sum fun j hj => by
        rw [Finset.mem_Icc] at hj
        have := hcount j hj.1 hj.2
        omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_card_filter_le_eq s J lay (fun l hl => (hlay l hl).2), Finset.sum_const, Nat.card_Icc,
      smul_eq_mul] at h3
    have hdimB : finrank k (LinearMap.range Φ) =
        G.natDegree * P.natDegree * ∑ l ∈ Finset.range s, lay l := by
      rw [finrank_eq_card_basis bB, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range,
        Finset.mul_sum]
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hJ1 : J + 1 - 1 = J := by omega
    rw [hJ1, ← hdimB] at h3
    omega
  · intro r hr
    rw [ev2_map_algHom φ tv uv r]
    refine IsUnit.map φ ?_
    rw [Pi.isUnit_iff]
    intro l
    rw [pi_eval₂_apply tv uv r l]
    have := adjoinRootPow_eval₂ G P (lay l) r
    rw [htv, huv]
    simp only
    rw [this]
    exact hr (lay l) (hlay l l.2).1 (hlay l l.2).2

end Finite

end

end B0038
