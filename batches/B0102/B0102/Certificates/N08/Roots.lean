module

public import B0102.CayleySumGraphs.EditCost
public import B0102.Certificates.N08.Part0001
public import B0102.Certificates.N08.Part0002

public section

namespace B0102.Certificates.N08

open B0102.BranchAndBound B0102.CayleySumGraphs

theorem extensionsCostAtLeast_part0001 :
    ∀ L ∈ [[(0, 0)]],
      ExtensionsCostAtLeast 8 6 (adjG 8 3) (adjH 8 3) L :=
  extensionsCostAtLeast_of_checkParts8 check_part0001 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0002 :
    ∀ L ∈ [[(0, 2)]],
      ExtensionsCostAtLeast 8 6 (adjG 8 3) (adjH 8 3) L :=
  extensionsCostAtLeast_of_checkParts8 check_part0002 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_roots :
    ∀ y0 ∈ [0, 2],
      ExtensionsCostAtLeast 8 6 (adjG 8 3) (adjH 8 3) [(0, y0)] :=
  List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0001 _ (List.mem_singleton_self _),
    List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0002 _ (List.mem_singleton_self _),
    List.forall_mem_nil _⟩⟩

end B0102.Certificates.N08
