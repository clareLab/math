import B0020.Statements.Main
import B0008.Attachment.Main
import B0008.Books.Main
import B0008.Books.NegativeType
import B0008.Books.L1
import B0008.Square.Realize
import B0008.Square.Trees
import OAI.Hierarchy.Flat

namespace B0020

universe u

theorem euclideanSpectral_plane (K : Type) [Field K] : B0008.Statements.EuclideanSpectral K 2 :=
  OAI.Hierarchy.HasSpectralFlat.plane K

theorem notNegativeType : Statements.NotNegativeType :=
  have h := B0008.notNegativeType (B0008.manyPageBooks B0008.attachment)
  ⟨fun K _ hC => h.1 K (euclideanSpectral_plane K) hC, h.2⟩

theorem notL1 : Statements.NotL1.{u} :=
  ⟨fun K _ hC => B0008.notL1.{u}.1 K (euclideanSpectral_plane K) hC, B0008.notL1.{u}.2⟩

theorem notTreeProduct : Statements.NotTreeProduct.{u} :=
  ⟨fun K _ hC => B0008.sevenPoint_realizable K (euclideanSpectral_plane K) hC,
    B0008.not_treeProduct_sevenPoint.{u}⟩

end B0020
