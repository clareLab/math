import B0008.Statements.Basic
import B0008.Statements.Attachment
import B0008.Statements.Books
import B0008.Statements.Square
import B0008.Statements.Rank
import B0008.Common
import B0008.Attachment.Classes
import B0008.Attachment.Sites
import B0008.Attachment.Main
import B0008.Books.GridCharts
import B0008.Books.Limit
import B0008.Books.Main
import B0008.Books.NegativeType
import B0008.Books.L1
import B0008.Square.Width
import B0008.Square.Corner
import B0008.Square.Realize
import B0008.Square.Trees
import B0008.Rank.Main

namespace B0008

universe u

theorem R0025 : B0008.Statements.Attachment :=
  attachment

#print axioms R0025

theorem R0026 : B0008.Statements.ManyPageBooks :=
  manyPageBooks attachment

#print axioms R0026

theorem R0027 : B0008.Statements.NotNegativeType :=
  notNegativeType (manyPageBooks attachment)

#print axioms R0027

theorem R0028 : B0008.Statements.NotL1.{u} :=
  notL1

#print axioms R0028

theorem R0029 : B0008.Statements.NotTreeProduct.{u} :=
  ⟨sevenPoint_realizable, not_treeProduct_sevenPoint⟩

#print axioms R0029

theorem R0030 : B0008.Statements.RankFivePoint :=
  rankFivePoint

#print axioms R0030

end B0008
