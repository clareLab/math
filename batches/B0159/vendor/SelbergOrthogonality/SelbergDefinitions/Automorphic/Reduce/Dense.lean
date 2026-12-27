module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import SelbergDefinitions.Statement.Automorphic

@[expose] public section

noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Valued Filter Set
open scoped RestrictedProduct Topology

namespace Selberg.Automorphic.Reduce
open Selberg

def intAdeles : Subring FiniteAdeles where
  carrier := {x | ∀ v : HeightOneSpectrum ℤ, x v ∈ v.adicCompletionIntegers ℚ}
  mul_mem' ha hb v := mul_mem (ha v) (hb v)
  one_mem' _ := one_mem _
  add_mem' ha hb v := add_mem (ha v) (hb v)
  zero_mem' _ := zero_mem _
  neg_mem' ha v := neg_mem (ha v)

end Selberg.Automorphic.Reduce
