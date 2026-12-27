module

public import Mathlib
public import SelbergDefinitions.Statement.Main
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.NumberTheory.EulerProduct.Basic

@[expose] public section

noncomputable section
open Real Filter Finset
open scoped Topology
namespace Selberg

theorem entire_identity {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {z : ℂ} (he : f =ᶠ[𝓝 z] g) : f = g :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) he

theorem unit_series (s : ℂ) : LSeriesHasSum (1 : Coeff) s 1 := by
  simpa [LSeriesHasSum] using hasSum_single (f := LSeries.term (1 : Coeff) s) 1 (fun n hn => by
    simp [LSeries.term_def₀,hn])

theorem term_mul {a : Coeff} (ha : a.IsMultiplicative) (s : ℂ)
    {m n : ℕ} (h : Nat.Coprime m n) :
    LSeries.term a s (m*n) = LSeries.term a s m * LSeries.term a s n := by
  simp only [LSeries.term_def₀ (show a 0 = 0 by simp), ha.map_mul_of_coprime h, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  ring

theorem term_one {a : Coeff} (ha : a.IsMultiplicative) (s : ℂ) : LSeries.term a s 1 = 1 := by
  simp [ha.map_one]

theorem hasProd_of_LSeries {a : Coeff} (ha : a.IsMultiplicative)
    {s u : ℂ} (hs : LSeriesHasSum a s u) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, LSeries.term a s (p.val^e)) u := by
  have ht : HasSum (LSeries.term a s) u := hs
  have hh := EulerProduct.eulerProduct_hasProd (term_one ha s) (term_mul ha s)
    ht.summable.norm (LSeries.term_zero a s)
  rw [ht.tsum_eq] at hh
  exact hh

end Selberg
