module

public import B0199.Moment.Local.DeltaBoundary

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

section Cyclic

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

omit [Fact p.Prime] in
theorem periodic_shift (w : ℕ → ZMod p) (N : ℕ) (hw : ∀ i, w (i + N) = w i) (j i : ℕ) :
    w (N * j + i) = w i := by
  induction j with
  | zero => simp
  | succ j ih => rw [show N * (j + 1) + i = (N * j + i) + N by ring, hw, ih]

theorem sum_periodic (w : ℕ → ZMod p) (N : ℕ) (hw : ∀ i, w (i + N) = w i) (j : ℕ) :
    ∑ i ∈ range (N * j), w i = j * ∑ i ∈ range N, w i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show N * (j + 1) = N * j + N by ring, sum_range_add, ih]
    simp only [periodic_shift w N hw j]
    push_cast
    ring

theorem cyclic_coboundary (κ : G → ZMod p) (hκ : ∀ g h, κ (g * h) = κ g * κ h) (hκ1 : κ 1 = 1)
    (J : G → G → ZMod p) (hJ : ∀ g h k, κ g * J h k - J (g * h) k + J g (h * k) - J g h = 0)
    (φ : G) (e : G → ℕ) (N : ℕ) (he : ∀ g h, e (g * h) = (e g + e h) % (p * N))
    (hJe : ∀ g h, J g h = J (φ ^ e g) (φ ^ e h)) (hκe : ∀ g, κ g = κ φ ^ e g)
    (hper : ∀ a b, J (φ ^ (a + N)) (φ ^ b) = J (φ ^ a) (φ ^ b)) :
    ∃ F : ℕ → ZMod p, ∀ g h, J g h = F (e g) + κ g * F (e h) - F (e (g * h)) := by
  have hκpow : ∀ a : ℕ, κ (φ ^ a) = κ φ ^ a := by
    intro a
    induction a with
    | zero => rw [pow_zero, pow_zero, hκ1]
    | succ a ih => rw [pow_succ, hκ, ih, pow_succ]
  set W : ℕ → ℕ → ZMod p := fun a b => J (φ ^ a) (φ ^ b) with hW
  let F : ℕ → ZMod p := fun n => Nat.rec (W 0 0) (fun n Fn => Fn - W n 1) n
  have hF0 : F 0 = W 0 0 := rfl
  have hFs : ∀ n, F (n + 1) = F n - W n 1 := fun n => rfl
  have hC1 : ∀ a b, W a b = F a + κ φ ^ a * F b - F (a + b) := by
    intro a b
    induction b with
    | zero =>
      have h := hJ (φ ^ a) 1 1
      rw [mul_one, mul_one, hκpow] at h
      rw [add_zero, hF0]
      simp only [hW, pow_zero] at h ⊢
      linear_combination -h
    | succ b ih =>
      have h := hJ (φ ^ a) (φ ^ b) φ
      rw [← pow_add, ← pow_succ, hκpow] at h
      rw [show a + (b + 1) = a + b + 1 by ring, hFs, hFs]
      simp only [hW, pow_one] at h ih ⊢
      linear_combination h + ih
  have hshift : ∀ n k, F (n + k) = F n - ∑ i ∈ range k, W (n + i) 1 := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hFs, ih, sum_range_succ]
      ring
  have hsum : ∀ n, ∑ i ∈ range (p * N), W (n + i) 1 = 0 := by
    intro n
    rw [show p * N = N * p by ring, sum_periodic (fun i => W (n + i) 1) N (fun i => by
      simp only [hW]
      rw [show n + (i + N) = (n + i) + N by ring, hper]) p]
    simp
  have hC2 : ∀ n j, F (n + p * N * j) = F n := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n + p * N * (j + 1) = (n + p * N * j) + p * N by ring, hshift, hsum, sub_zero, ih]
  refine ⟨F, fun g h => ?_⟩
  rw [hJe g h]
  change W (e g) (e h) = _
  rw [hC1, he g h, ← hκe]
  congr 1
  conv_lhs => rw [← Nat.mod_add_div (e g + e h) (p * N)]
  exact hC2 _ _

end Cyclic

section Delta

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem cyclotomicModP_pow (g : Gal(D.L/D.F)) (a : ℕ) :
    cyclotomicModP D (g ^ a) = cyclotomicModP D g ^ a := by
  induction a with
  | zero => rw [pow_zero, pow_zero, cyclotomicModP_one]
  | succ a ih => rw [pow_succ, cyclotomicModP_mul, ih, pow_succ]

variable (hAC : Main.LevelColumnsP) (hBC : Algebra.BooleanCoefficients)
  (hOC : Algebra.OperatorCoefficients) (hBR : Algebra.BooleanExpansion)
  (hCI : Algebra.CochainIdentity)
include hAC hBC hOC hBR hCI

theorem delta_entry (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    {v : B0198.Arithmetic.Place D.F} (hplace : Cube.IsPlaceOf Q .delta v)
    (htab : Cube.TableHyp Q v .delta) :
    ∃ Cl : decomposition D.L v → Cube.BoolVal D m, Cube.IsNormalisedLocalInterpolant Q v Cl ∧
      IsBoundary (show ((unitsModule D.F D.L).restrict (decomposition D.L v)).Two from
        Cube.JvUnits Q K C v Cl) := by
  obtain ⟨q, rfl, hqE, hqS, hqp, hqi, hqc⟩ := hplace
  obtain ⟨U, e, N, hinv, hchi, hzeta, htw, helc, hN2, helt, hepow, headd, hdec, hφN, hper, Cl,
    hCl, hClS⟩ := delta_data hAC hBC hGL hqE hqS hqp hqi hqc (htab q rfl)
  refine ⟨Cl, hCl, ?_⟩
  set φ := selPhi D q with hφdef
  have hφD := (selPhi_spec D q).2
  set φ' : decomposition D.L (.inl q) := ⟨φ, hφD⟩ with hφ'def
  set S := frobSum Q (C φ) φ with hSdef
  have hperj : ∀ n j, CubeCong d (m + 1) (S (n + N * j)) (S n) := by
    intro n j
    induction j with
    | zero =>
      rw [mul_zero, add_zero]
      exact CubeCong.refl _ _
    | succ j ih =>
      rw [show n + N * (j + 1) = (n + N * j) + N by ring]
      exact (hper _).trans ih
  have hmod : ∀ n, CubeCong d (m + 1) (S n) (S (n % (D.p * N))) := by
    intro n
    have h := hperj (n % (D.p * N)) (D.p * (n / (D.p * N)))
    rwa [← mul_assoc, mul_comm N D.p, Nat.mod_add_div] at h
  have hpow_val : ∀ a : ℕ, (φ' ^ a).1 = φ ^ a := fun a => Subgroup.coe_pow _ φ' a
  have hClpow : ∀ a, Cl (φ' ^ a) = S (a % (D.p * N)) := by
    intro a
    rw [hClS, hpow_val, hepow]
  have hJe : ∀ g h, Cube.JvValue Q K C (.inl q) Cl g h =
      Cube.JvValue Q K C (.inl q) Cl (φ' ^ e g.1) (φ' ^ e h.1) := by
    intro g h
    obtain ⟨u, hu, hgu⟩ := hdec g.1 g.2
    obtain ⟨w, hw, hhw⟩ := hdec h.1 h.2
    have h1 : Cube.JvValue Q K C (.inl q) Cl g h =
        Cube.JvValue Q K C (.inl q) Cl (φ' ^ e g.1) h := by
      refine jv_first (hchi u hu) (htw u hu) hRH (hinv u hu) hGL hCl
        (g := φ' ^ e g.1) (g' := g) (by rw [hpow_val]; exact hgu) ?_ h
      rw [hClS, hClpow, Nat.mod_eq_of_lt (helt _)]
      exact CubeCong.refl _ _
    have h2 : Cube.JvValue Q K C (.inl q) Cl (φ' ^ e g.1) h =
        Cube.JvValue Q K C (.inl q) Cl (φ' ^ e g.1) (φ' ^ e h.1) :=
      jv_second hRH (hinv w hw) (h := φ' ^ e h.1) (h' := h) (by rw [hpow_val]; exact hhw) _
    rw [h1, h2]
  have hperJ : ∀ a b, Cube.JvValue Q K C (.inl q) Cl (φ' ^ (a + N)) (φ' ^ b) =
      Cube.JvValue Q K C (.inl q) Cl (φ' ^ a) (φ' ^ b) := by
    intro a b
    refine jv_first (hchi _ hφN) (htw _ hφN) hRH (hinv _ hφN) hGL hCl (g := φ' ^ a)
      (g' := φ' ^ (a + N)) (by rw [hpow_val, hpow_val, pow_add]) ?_ _
    rw [hClpow, hClpow]
    exact ((hmod _).symm.trans (hper a)).trans (hmod a)
  have hκe : ∀ g : decomposition D.L (.inl q),
      cyclotomicModP D g.1 = cyclotomicModP D φ'.1 ^ e g.1 := by
    intro g
    obtain ⟨u, hu, hgu⟩ := hdec g.1 g.2
    conv_lhs => rw [hgu]
    rw [cyclotomicModP_mul, cyclotomicModP_pow, cyclotomicModP_eq_one D u (hzeta u hu),
      mul_one]
  obtain ⟨F, hF⟩ := cyclic_coboundary (G := decomposition D.L (.inl q))
    (fun g => cyclotomicModP D g.1) (fun g h => cyclotomicModP_mul g.1 h.1) cyclotomicModP_one
    (Cube.JvValue Q K C (.inl q) Cl) (jv_cocycle hBC hOC hBR hCI hGL hRH hCl) φ'
    (fun g => e g.1) N (fun g h => headd g.1 g.2 h.1 h.2) hJe
    (fun g => by rw [hκe g, ← cyclotomicModP_pow]) hperJ
  exact jvUnits_isBoundary (fun g => F (e g.1))
    ((helc.comp_continuous continuous_subtype_val).comp F) hF

end Delta

end B0199.Moment.Local
