module

public import B0027.Transfer
public import B0027.Statements.Main

@[expose] public section

namespace B0027
open B0023 B0023.Statements B0027.Statements

theorem compression_of_strong {Z H I : Type} [Fintype I] {test : Z → H → Prop} {k : ℕ}
    (C : StrongCompression I test k) : Nonempty (Compression I test k) :=
  ⟨C.toCompression⟩

theorem strong_compression_upper (n b k : ℕ) (pos : 0 < n) (le : b * (n - 1) ≤ 2 * k) :
    Nonempty (StrongCompression (Fin b) (point (X := Fin n)) k) := by
  obtain ⟨C⟩ := strong_upper n b k pos le
  exact of_strong_point C

theorem strongProperStableCompression : StrongProperStableCompression := fun n b k pos =>
  ⟨fun ⟨C⟩ => (B0023.properStableCompression n b k pos).mp (compression_of_strong C),
    strong_compression_upper n b k pos⟩

theorem strong_transfer {I Z H : Type} [Fintype I] [Fintype H] [DecidableEq H] [LinearOrder Z]
    {k : ℕ} (C : StrongScheme I H k) (test : Z → H → Prop) :
    Nonempty (StrongCompression I test k) :=
  of_strong C test

end B0027
