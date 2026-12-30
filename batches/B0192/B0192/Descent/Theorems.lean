module

public import B0192.Descent.FreeEdges
public import B0192.Tree.VirtualIndicability

public section

namespace B0192

universe u

theorem freeEdgeDescent : FreeEdgeDescent.{u} := by
  intro G K _ _ T X hg ht hv hi
  choose i he using hi
  exact TreeAction.FreeOnEdges.hasUniqueLinnell (T := T) ht hg hv X i he


end B0192
