module

public import B0102.CayleySumGraphs.EditCost
public import B0102.Certificates.N20.Part0001
public import B0102.Certificates.N20.Part0002
public import B0102.Certificates.N20.Part0003
public import B0102.Certificates.N20.Part0004
public import B0102.Certificates.N20.Part0005
public import B0102.Certificates.N20.Part0006
public import B0102.Certificates.N20.Part0007
public import B0102.Certificates.N20.Part0008
public import B0102.Certificates.N20.Part0009
public import B0102.Certificates.N20.Part0010
public import B0102.Certificates.N20.Part0011
public import B0102.Certificates.N20.Part0012
public import B0102.Certificates.N20.Part0013

public section

namespace B0102.Certificates.N20

open B0102.BranchAndBound B0102.CayleySumGraphs

theorem extensionsCostAtLeast_part0001 :
    ∀ L ∈ [[(1, 1), (0, 0)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0001 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0002 :
    ∀ L ∈ [[(1, 2), (0, 0)], [(1, 3), (0, 0)], [(1, 4), (0, 0)], [(1, 5), (0, 0)], [(1,
        6), (0, 0)], [(1, 7), (0, 0)], [(1, 8), (0, 0)], [(1, 9), (0, 0)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0002 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0003 :
    ∀ L ∈ [[(1, 10), (0, 0)], [(1, 11), (0, 0)], [(1, 12), (0, 0)], [(1, 13), (0, 0)],
        [(1, 14), (0, 0)], [(1, 15), (0, 0)], [(1, 16), (0, 0)], [(1, 17), (0, 0)], [(1, 18),
        (0, 0)], [(1, 19), (0, 0)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0003 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0004 :
    ∀ L ∈ [[(0, 0)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0004 <|
    List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨extensionsCostAtLeast_part0001,
      extensionsCostAtLeast_part0002⟩,
      extensionsCostAtLeast_part0003⟩

theorem extensionsCostAtLeast_part0005 :
    ∀ L ∈ [[(1, 0), (0, 1)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0005 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0006 :
    ∀ L ∈ [[(1, 2), (0, 1)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0006 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0007 :
    ∀ L ∈ [[(1, 3), (0, 1)], [(1, 4), (0, 1)], [(1, 5), (0, 1)], [(1, 6), (0, 1)], [(1,
        7), (0, 1)], [(1, 8), (0, 1)], [(1, 9), (0, 1)], [(1, 10), (0, 1)], [(1, 11), (0, 1)],
        [(1, 12), (0, 1)], [(1, 13), (0, 1)], [(1, 14), (0, 1)], [(1, 15), (0, 1)], [(1, 16),
        (0, 1)], [(1, 17), (0, 1)], [(1, 18), (0, 1)], [(1, 19), (0, 1)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0007 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0008 :
    ∀ L ∈ [[(0, 1)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0008 <|
    List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨extensionsCostAtLeast_part0005,
      extensionsCostAtLeast_part0006⟩,
      extensionsCostAtLeast_part0007⟩

theorem extensionsCostAtLeast_part0009 :
    ∀ L ∈ [[(1, 0), (0, 4)], [(1, 1), (0, 4)], [(1, 2), (0, 4)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0009 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0010 :
    ∀ L ∈ [[(1, 3), (0, 4)], [(1, 5), (0, 4)], [(1, 6), (0, 4)], [(1, 7), (0, 4)], [(1,
        8), (0, 4)], [(1, 9), (0, 4)], [(1, 10), (0, 4)], [(1, 11), (0, 4)], [(1, 12), (0, 4)],
        [(1, 13), (0, 4)], [(1, 14), (0, 4)], [(1, 15), (0, 4)], [(1, 16), (0, 4)], [(1, 17),
        (0, 4)], [(1, 18), (0, 4)], [(1, 19), (0, 4)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0010 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0011 :
    ∀ L ∈ [[(0, 4)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0011 <|
    List.forall_mem_append.2 ⟨extensionsCostAtLeast_part0009, extensionsCostAtLeast_part0010⟩

theorem extensionsCostAtLeast_part0012 :
    ∀ L ∈ [[(0, 5)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0012 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_part0013 :
    ∀ L ∈ [[(0, 6)]],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  extensionsCostAtLeast_of_checkParts20 check_part0013 (List.forall_mem_nil _)

theorem extensionsCostAtLeast_roots :
    ∀ y0 ∈ [0, 1, 4, 5, 6],
      ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) [(0, y0)] :=
  List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0004 _ (List.mem_singleton_self _),
    List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0008 _ (List.mem_singleton_self _),
    List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0011 _ (List.mem_singleton_self _),
    List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0012 _ (List.mem_singleton_self _),
    List.forall_mem_cons.2 ⟨extensionsCostAtLeast_part0013 _ (List.mem_singleton_self _),
    List.forall_mem_nil _⟩⟩⟩⟩⟩

end B0102.Certificates.N20
