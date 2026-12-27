module

public import B0082.Statements.Main

@[expose] public section

universe u

namespace B0143

open B0073 B0073.BravermanHe

abbrev Network : Type 1 :=
  B0082.Network

namespace BravermanHe

def sessionIncidences : List ℕ :=
  [
    509, 517, 519, 526, 527, 529, 535, 536, 537, 539, 545, 546, 547, 548, 549, 568, 576, 577,
    578, 585, 586, 587, 588, 595, 596, 597, 598, 605, 606, 607, 608, 609, 615, 616, 617, 618,
    619, 625, 626, 627, 628, 629, 635, 636, 637, 638, 639, 647, 648, 649, 656, 658, 659, 665,
    666, 668, 669, 675, 676, 678, 679, 685, 686, 687, 688, 689, 695, 696, 697, 698, 699, 705,
    706, 707, 708, 709, 715, 716, 717, 718, 719, 725, 726, 727, 728, 729, 737, 738, 739, 746,
    747, 748, 749, 756, 757, 758, 759, 766, 767, 768, 769, 775, 776, 777, 778, 779, 785, 786,
    787, 788, 789, 795, 796, 797, 798, 799, 805, 806, 807, 808, 809, 815, 816, 817, 818, 819,
    827, 828, 829, 835, 837, 838, 839, 845, 847, 848, 849, 855, 857, 858, 859, 865, 866, 867,
    868, 869, 875, 876, 877, 878, 879, 885, 886, 887, 888, 889, 895, 896, 897, 898, 899, 905,
    906, 907, 908, 909
  ]

def certificateEnds (q : ℕ) : Fin 182 × Fin 182 :=
  let p := incidences.getD q (0, 0)
  (vertex p.1, vertex p.2)

def certificateNetwork : Network where
  V := Fin 182
  E := {q : Fin 910 // q.val ∉ sessionIncidences}
  S := {q : Fin 910 // q.val ∈ sessionIncidences}
  ends q := certificateEnds q.val
  cap _ := 1
  src q := (certificateEnds q.val).1
  snk q := (certificateEnds q.val).2

end BravermanHe

namespace Statements

/-- R0351 Linear certificate rate of the Braverman–He certificate network in characteristic zero:
  the network of Braverman and He obtained from the incidence graph of PG(2,9) by deleting the 166
  incidences of their Section 3, each becoming a session from its point to its line, with unit
  capacities on the remaining 744 edges, has a linear locally verifiable certificate as in R0184
  over F_9 delivering one symbol per session with one certificate symbol per edge, while the
  supremum of k/n, n ≥ 1, over its linear locally verifiable certificates over every field of
  characteristic zero is at most 372/415 -/
def BravermanHeCertificateRate : Prop :=
  BravermanHe.certificateNetwork.CertifiesRate (GaloisField 3 2) 1 1 ∧
    ∀ (K : Type u) [Field K] [CharZero K],
      BravermanHe.certificateNetwork.linearCertificateRate K ≤ 372 / 415

end Statements

end B0143
