module

public import B0196.Planar.Results
public import B0196.Iterated.DiagramGroups
public import B0196.Squier.Results
public import B0196.Statements.Main

public section

namespace B0196

universe u v w

theorem R0536 : Statements.PlanarWreathProducts.{v, w} :=
  planar_wreath_products

theorem R0537 : Statements.IteratedWreathDiagramGroups.{w} :=
  iterated_wreath_diagram_groups

theorem R0538 : Statements.SquierGroupoidComparison.{u, v} :=
  squier_groupoid_comparison

#print axioms R0536
#print axioms R0537
#print axioms R0538

end B0196
