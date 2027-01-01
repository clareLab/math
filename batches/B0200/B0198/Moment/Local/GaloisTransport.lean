module

public import B0198.Moment.Local.Conditions
public import B0198.RamifiedCharacters.Arithmetic.AdicEmbedding

@[expose] public section

namespace B0198.Moment.Local

open B0198.RamifiedCharacters

variable (F L : Type) [Field F] [Field L] [Algebra F L] [IsAlgClosure F L]

noncomputable abbrev closureEquiv : L ≃ₐ[F] AlgebraicClosure F :=
  IsAlgClosure.equiv F L (AlgebraicClosure F)

noncomputable def galoisTransport : Gal(AlgebraicClosure F/F) ≃* Gal(L/F) :=
  (closureEquiv F L).symm.autCongr

variable {F L}

theorem galoisTransport_apply (σ : Gal(AlgebraicClosure F/F)) (z : L) :
    closureEquiv F L (galoisTransport F L σ z) = σ (closureEquiv F L z) := by
  change closureEquiv F L ((closureEquiv F L).symm (σ (closureEquiv F L z))) = _
  exact (closureEquiv F L).apply_symm_apply _

variable (F L)

noncomputable def closureUnits : Additive Lˣ →+ Additive (AlgebraicClosure F)ˣ :=
  (Units.map ((closureEquiv F L : L ≃+* AlgebraicClosure F) : L →+* _).toMonoidHom).toAdditive

theorem continuous_galoisTransport : Continuous (galoisTransport F L) :=
  continuous_galois_pullback ((closureEquiv F L : L ≃+* AlgebraicClosure F) : L →+* _)
    (galoisTransport F L).toMonoidHom fun g z => (galoisTransport_apply g z).symm

end B0198.Moment.Local
