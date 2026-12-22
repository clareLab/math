module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent8448 : Window (ConsistentMod acceptor dfa residue 3 30590) 8448 8472 :=
  window (by decide +kernel)

theorem consistent8472 : Window (ConsistentMod acceptor dfa residue 3 30590) 8472 8496 :=
  window (by decide +kernel)

theorem consistent8496 : Window (ConsistentMod acceptor dfa residue 3 30590) 8496 8520 :=
  window (by decide +kernel)

theorem consistent8520 : Window (ConsistentMod acceptor dfa residue 3 30590) 8520 8544 :=
  window (by decide +kernel)

theorem consistent8544 : Window (ConsistentMod acceptor dfa residue 3 30590) 8544 8568 :=
  window (by decide +kernel)

theorem consistent8568 : Window (ConsistentMod acceptor dfa residue 3 30590) 8568 8592 :=
  window (by decide +kernel)

theorem consistent8592 : Window (ConsistentMod acceptor dfa residue 3 30590) 8592 8616 :=
  window (by decide +kernel)

theorem consistent8616 : Window (ConsistentMod acceptor dfa residue 3 30590) 8616 8640 :=
  window (by decide +kernel)

theorem consistent8640 : Window (ConsistentMod acceptor dfa residue 3 30590) 8640 8664 :=
  window (by decide +kernel)

theorem consistent8664 : Window (ConsistentMod acceptor dfa residue 3 30590) 8664 8688 :=
  window (by decide +kernel)

theorem consistent8688 : Window (ConsistentMod acceptor dfa residue 3 30590) 8688 8712 :=
  window (by decide +kernel)

theorem consistent8712 : Window (ConsistentMod acceptor dfa residue 3 30590) 8712 8736 :=
  window (by decide +kernel)

theorem consistent8736 : Window (ConsistentMod acceptor dfa residue 3 30590) 8736 8760 :=
  window (by decide +kernel)

theorem consistent8760 : Window (ConsistentMod acceptor dfa residue 3 30590) 8760 8784 :=
  window (by decide +kernel)

theorem consistent8784 : Window (ConsistentMod acceptor dfa residue 3 30590) 8784 8808 :=
  window (by decide +kernel)

theorem consistent8808 : Window (ConsistentMod acceptor dfa residue 3 30590) 8808 8832 :=
  window (by decide +kernel)

theorem consistent8832 : Window (ConsistentMod acceptor dfa residue 3 30590) 8832 8856 :=
  window (by decide +kernel)

theorem consistent8856 : Window (ConsistentMod acceptor dfa residue 3 30590) 8856 8880 :=
  window (by decide +kernel)

theorem consistent8880 : Window (ConsistentMod acceptor dfa residue 3 30590) 8880 8904 :=
  window (by decide +kernel)

theorem consistent8904 : Window (ConsistentMod acceptor dfa residue 3 30590) 8904 8928 :=
  window (by decide +kernel)

theorem consistent8928 : Window (ConsistentMod acceptor dfa residue 3 30590) 8928 8952 :=
  window (by decide +kernel)

theorem consistent8952 : Window (ConsistentMod acceptor dfa residue 3 30590) 8952 8976 :=
  window (by decide +kernel)

theorem consistent8976 : Window (ConsistentMod acceptor dfa residue 3 30590) 8976 9000 :=
  window (by decide +kernel)

theorem consistent9000 : Window (ConsistentMod acceptor dfa residue 3 30590) 9000 9024 :=
  window (by decide +kernel)

theorem consistent9024 : Window (ConsistentMod acceptor dfa residue 3 30590) 9024 9048 :=
  window (by decide +kernel)

theorem consistent9048 : Window (ConsistentMod acceptor dfa residue 3 30590) 9048 9072 :=
  window (by decide +kernel)

theorem consistent9072 : Window (ConsistentMod acceptor dfa residue 3 30590) 9072 9096 :=
  window (by decide +kernel)

theorem consistent9096 : Window (ConsistentMod acceptor dfa residue 3 30590) 9096 9120 :=
  window (by decide +kernel)

theorem consistent9120 : Window (ConsistentMod acceptor dfa residue 3 30590) 9120 9144 :=
  window (by decide +kernel)

theorem consistent9144 : Window (ConsistentMod acceptor dfa residue 3 30590) 9144 9168 :=
  window (by decide +kernel)

theorem consistent9168 : Window (ConsistentMod acceptor dfa residue 3 30590) 9168 9192 :=
  window (by decide +kernel)

theorem consistent9192 : Window (ConsistentMod acceptor dfa residue 3 30590) 9192 9216 :=
  window (by decide +kernel)

theorem consistent_from8448 : Window (ConsistentMod acceptor dfa residue 3 30590) 8448 9216 :=
  (consistent8448
    |>.append consistent8472
    |>.append consistent8496
    |>.append consistent8520
    |>.append consistent8544
    |>.append consistent8568
    |>.append consistent8592
    |>.append consistent8616
    |>.append consistent8640
    |>.append consistent8664
    |>.append consistent8688
    |>.append consistent8712
    |>.append consistent8736
    |>.append consistent8760
    |>.append consistent8784
    |>.append consistent8808
    |>.append consistent8832
    |>.append consistent8856
    |>.append consistent8880
    |>.append consistent8904
    |>.append consistent8928
    |>.append consistent8952
    |>.append consistent8976
    |>.append consistent9000
    |>.append consistent9024
    |>.append consistent9048
    |>.append consistent9072
    |>.append consistent9096
    |>.append consistent9120
    |>.append consistent9144
    |>.append consistent9168
    |>.append consistent9192)

end B0029.Words.Three
