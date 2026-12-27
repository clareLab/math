-- Changed for B0159: F has a continuation with any pole order m (it was 0).
module

public import SelbergOrthogonality.TwistPrimitive.Moment

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Selberg.Explicit

variable {a b c : Coeff} {A Ab Ac : Archimedean} {m mb mc : ℕ} {g gb gc : ℂ → ℂ}

theorem xi_mul_invGamma (hb : Continuation b Ab mb gb) (s : ℂ) :
    xi Ab mb gb s * ∏ j, (Complex.Gamma (Ab.weight j * s + Ab.shift j))⁻¹ =
      s ^ mb * (Ab.Q : ℂ) ^ s * gb s := by
  have hQ : (Ab.Q : ℂ) ≠ 0 := by exact_mod_cast Ab.hQ.ne'
  have hP : Differentiable ℂ fun s : ℂ => ∏ j, (Complex.Gamma (Ab.weight j * s + Ab.shift j))⁻¹ := by
    intro z
    refine DifferentiableAt.fun_finsetProd fun j _ => ?_
    exact (Complex.differentiable_one_div_Gamma _).comp z (by fun_prop)
  have hA : AnalyticOnNhd ℂ (fun s => xi Ab mb gb s *
      ∏ j, (Complex.Gamma (Ab.weight j * s + Ab.shift j))⁻¹) univ := fun z _ =>
    ((xi_differentiable hb).mul hP).analyticAt z
  have hB : AnalyticOnNhd ℂ (fun s : ℂ => s ^ mb * (Ab.Q : ℂ) ^ s * gb s) univ := fun z _ =>
    (((differentiable_id.pow mb).mul (differentiable_id.const_cpow (Or.inl hQ))).mul
      hb.entire).analyticAt z
  have hev : (fun s => xi Ab mb gb s * ∏ j, (Complex.Gamma (Ab.weight j * s + Ab.shift j))⁻¹) =ᶠ[𝓝 (1 : ℂ)]
      fun s : ℂ => s ^ mb * (Ab.Q : ℂ) ^ s * gb s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < (1 : ℂ).re by norm_num)] with z hz
    rw [xi_eq_of_re_pos hz, xiR, Archimedean.factor]
    have hne : ∀ j, Complex.Gamma (Ab.weight j * z + Ab.shift j) ≠ 0 := fun j =>
      Complex.Gamma_ne_zero_of_re_pos (gamma_arg_re_pos Ab j hz)
    rw [show z ^ mb * ((Ab.Q : ℂ) ^ z * ∏ j, Complex.Gamma (Ab.weight j * z + Ab.shift j)) * gb z *
        ∏ j, (Complex.Gamma (Ab.weight j * z + Ab.shift j))⁻¹ =
        z ^ mb * (Ab.Q : ℂ) ^ z * gb z * ((∏ j, Complex.Gamma (Ab.weight j * z + Ab.shift j)) *
        ∏ j, (Complex.Gamma (Ab.weight j * z + Ab.shift j))⁻¹) by ring, ← Finset.prod_mul_distrib]
    simp [hne]
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq hA hB hev) s

theorem pole_zero (hb : Continuation b Ab mb gb) (j : Fin Ab.r) (k : ℕ) :
    -(Ab.shift j + k) / Ab.weight j = 0 ∨ gb (-(Ab.shift j + k) / Ab.weight j) = 0 := by
  set s := -(Ab.shift j + k) / Ab.weight j
  have hw : (Ab.weight j : ℂ) ≠ 0 := by exact_mod_cast (Ab.hw j).ne'
  have hs : Ab.weight j * s + Ab.shift j = -(k : ℂ) := by
    simp only [s]
    field_simp
    ring
  have h := xi_mul_invGamma hb s
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hs, Complex.Gamma_neg_nat_eq_zero, inv_zero]),
    mul_zero] at h
  have hQ : (Ab.Q : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h' => Ab.hQ.ne' (by exact_mod_cast h'.1)
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (pow_eq_zero_iff'.1 h2).1
    · exact absurd h2 hQ
  · exact Or.inr h1

def poleSet (A : Archimedean) : Set ℂ := {s | ∃ j k, s = -(A.shift j + (k : ℕ)) / A.weight j}

lemma poleSet_countable (A : Archimedean) : (poleSet A).Countable := by
  have : poleSet A = range fun p : Fin A.r × ℕ => -(A.shift p.1 + (p.2 : ℕ)) / A.weight p.1 := by
    ext s
    simp [poleSet, eq_comm]
  rw [this]
  exact countable_range _

theorem zero_mem_poleSet (hF : Continuation a A m g) (hz : ∀ s, xi A m g s = 0 → s.re = 1 / 2)
    {s : ℂ} (hs : s.re ≤ 0) (hg : g s = 0) : s ∈ poleSet A := by
  have h := xi_mul_invGamma hF s
  rw [hg, mul_zero] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · have := hz s h1
    linarith
  · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h1
    rw [inv_eq_zero, Complex.Gamma_eq_zero_iff] at hj
    obtain ⟨k, hk⟩ := hj
    have hw : (A.weight j : ℂ) ≠ 0 := by exact_mod_cast (A.hw j).ne'
    refine ⟨j, k, ?_⟩
    field_simp
    linear_combination hk

def pairMap (p : ℂ × ℂ) : ℝ × ℂ := (((p.1 - p.2)⁻¹).re, -p.1 * ((p.1 - p.2)⁻¹).re)

def pairSet (A : Archimedean) : Set (ℝ × ℂ) :=
  pairMap '' (insert 0 (poleSet A) ×ˢ insert 0 (poleSet A))

lemma pairSet_countable (A : Archimedean) : (pairSet A).Countable :=
  (((poleSet_countable A).insert 0).prod ((poleSet_countable A).insert 0)).image _

def dataSet (A : Archimedean) : Set (Archimedean × ℕ × ℕ × ℕ) :=
  {D | D.1.Q = 1 ∧ D.1.root = 1 ∧ ∀ j, (D.1.weight j, D.1.shift j) ∈ pairSet A}

def goodPairs (A : Archimedean) : Set (ℝ × ℂ) := pairSet A ∩ {p | 0 < p.1 ∧ 0 ≤ p.2.re}

def dataMk (A : Archimedean) (x : (Σ r : ℕ, Fin r → goodPairs A) × ℕ × ℕ × ℕ) :
    Archimedean × ℕ × ℕ × ℕ :=
  (⟨1, one_pos, x.1.1, fun j => (x.1.2 j).1.1, fun j => (x.1.2 j).1.2,
    fun j => (x.1.2 j).2.2.1, fun j => (x.1.2 j).2.2.2, 1, norm_one⟩, x.2)

lemma dataSet_countable (A : Archimedean) : (dataSet A).Countable := by
  have hc : Countable (goodPairs A) := ((pairSet_countable A).mono inter_subset_left).to_subtype
  refine (countable_range (dataMk A)).mono ?_
  rintro ⟨⟨Q, hQ, r, w, μ, hw, hs, root, hr⟩, n⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  subst h1 h2
  exact ⟨(⟨r, fun j => ⟨(w j, μ j), h3 j, hw j, hs j⟩⟩, n), rfl⟩

theorem data_mem (hF : Continuation a A m g) (hz : ∀ s, xi A m g s = 0 → s.re = 1 / 2)
    (hb : Continuation b Ab mb gb) (hc : Continuation c Ac mc gc) (hbc : a = b * c)
    (o0 o1 : ℕ) : (Ab.normal, mb, o0, o1) ∈ dataSet A := by
  refine ⟨rfl, rfl, fun j => ?_⟩
  have hw : (Ab.weight j : ℂ) ≠ 0 := by exact_mod_cast (Ab.hw j).ne'
  have hmem : ∀ k : ℕ, -(Ab.shift j + k) / Ab.weight j ∈ insert 0 (poleSet A) := by
    intro k
    rcases pole_zero hb j k with h | h
    · exact Or.inl h
    · right
      have hre : (-(Ab.shift j + k) / Ab.weight j).re ≤ 0 := by
        rw [show -(Ab.shift j + k) / (Ab.weight j : ℂ) =
          ((-(Ab.shift j + k)) * ((Ab.weight j)⁻¹ : ℝ)) by push_cast; ring]
        rw [Complex.re_mul_ofReal]
        have := Ab.hs j
        have := Ab.hw j
        simp only [neg_re, add_re, natCast_re]
        have : 0 < (Ab.weight j)⁻¹ := inv_pos.2 (Ab.hw j)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hp := prod_relation hF hb hc hbc (-(Ab.shift j + k) / Ab.weight j)
      rw [h, zero_mul, zero_mul] at hp
      have hne1 : -(Ab.shift j + k) / (Ab.weight j : ℂ) - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      rcases mul_eq_zero.1 hp with h' | h'
      · exact zero_mem_poleSet hF hz hre h'
      · exact absurd h' (pow_ne_zero _ hne1)
  refine ⟨(-(Ab.shift j + (0 : ℕ)) / Ab.weight j, -(Ab.shift j + (1 : ℕ)) / Ab.weight j),
    ⟨hmem 0, hmem 1⟩, ?_⟩
  have e : -(Ab.shift j + ((0 : ℕ) : ℂ)) / (Ab.weight j : ℂ) -
      -(Ab.shift j + ((1 : ℕ) : ℂ)) / Ab.weight j = ((Ab.weight j)⁻¹ : ℝ) := by
    push_cast
    field_simp
    ring
  simp only [pairMap, e, ← Complex.ofReal_inv, inv_inv, Complex.ofReal_re]
  refine Prod.ext rfl ?_
  simp only [Archimedean.normal]
  field_simp
  push_cast
  ring

end Selberg.Explicit
