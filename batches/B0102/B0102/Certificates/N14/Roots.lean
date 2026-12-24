module

public import B0102.CayleySumGraphs.EditCost
public import B0102.Certificates.N14.Part0001
public import B0102.Certificates.N14.Part0002
public import B0102.Certificates.N14.Part0003
public import B0102.Certificates.N14.Part0004

public section

namespace B0102.Certificates.N14

open B0102.BranchAndBound B0102.CayleySumGraphs

theorem extensionsCostAtLeast_part0001 :
    ∀ L ∈ [[(0, 0)]],
      ExtensionsCostAtLeast 14 18 (adjG 14 5) (adjH 14 5) L :=
  extensionsCostAtLeast_of_checkParts14 check_part0001 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0002 :
    ∀ L ∈ [[(0, 1)]],
      ExtensionsCostAtLeast 14 18 (adjG 14 5) (adjH 14 5) L :=
  extensionsCostAtLeast_of_checkParts14 check_part0002 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0003 :
    ∀ L ∈ [[(0, 3)]],
      ExtensionsCostAtLeast 14 18 (adjG 14 5) (adjH 14 5) L :=
  extensionsCostAtLeast_of_checkParts14 check_part0003 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0004 :
    ∀ L ∈ [[(0, 4)]],
      ExtensionsCostAtLeast 14 18 (adjG 14 5) (adjH 14 5) L :=
  extensionsCostAtLeast_of_checkParts14 check_part0004 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_roots :
    ∀ y0 ∈ [0, 1, 3, 4],
      ExtensionsCostAtLeast 14 18 (adjG 14 5) (adjH 14 5) [(0, y0)] :=
  List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0001 _ (List.mem_singleton_self _),
    List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0002 _ (List.mem_singleton_self _),
    List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0003 _ (List.mem_singleton_self _),
    List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0004 _ (List.mem_singleton_self _),
    List.forall_mem_nil _⟩⟩⟩⟩

end B0102.Certificates.N14
