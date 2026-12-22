module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent5376 : Window (ConsistentMod acceptor dfa residue 3 30590) 5376 5400 :=
  window (by decide +kernel)

theorem consistent5400 : Window (ConsistentMod acceptor dfa residue 3 30590) 5400 5424 :=
  window (by decide +kernel)

theorem consistent5424 : Window (ConsistentMod acceptor dfa residue 3 30590) 5424 5448 :=
  window (by decide +kernel)

theorem consistent5448 : Window (ConsistentMod acceptor dfa residue 3 30590) 5448 5472 :=
  window (by decide +kernel)

theorem consistent5472 : Window (ConsistentMod acceptor dfa residue 3 30590) 5472 5496 :=
  window (by decide +kernel)

theorem consistent5496 : Window (ConsistentMod acceptor dfa residue 3 30590) 5496 5520 :=
  window (by decide +kernel)

theorem consistent5520 : Window (ConsistentMod acceptor dfa residue 3 30590) 5520 5544 :=
  window (by decide +kernel)

theorem consistent5544 : Window (ConsistentMod acceptor dfa residue 3 30590) 5544 5568 :=
  window (by decide +kernel)

theorem consistent5568 : Window (ConsistentMod acceptor dfa residue 3 30590) 5568 5592 :=
  window (by decide +kernel)

theorem consistent5592 : Window (ConsistentMod acceptor dfa residue 3 30590) 5592 5616 :=
  window (by decide +kernel)

theorem consistent5616 : Window (ConsistentMod acceptor dfa residue 3 30590) 5616 5640 :=
  window (by decide +kernel)

theorem consistent5640 : Window (ConsistentMod acceptor dfa residue 3 30590) 5640 5664 :=
  window (by decide +kernel)

theorem consistent5664 : Window (ConsistentMod acceptor dfa residue 3 30590) 5664 5688 :=
  window (by decide +kernel)

theorem consistent5688 : Window (ConsistentMod acceptor dfa residue 3 30590) 5688 5712 :=
  window (by decide +kernel)

theorem consistent5712 : Window (ConsistentMod acceptor dfa residue 3 30590) 5712 5736 :=
  window (by decide +kernel)

theorem consistent5736 : Window (ConsistentMod acceptor dfa residue 3 30590) 5736 5760 :=
  window (by decide +kernel)

theorem consistent5760 : Window (ConsistentMod acceptor dfa residue 3 30590) 5760 5784 :=
  window (by decide +kernel)

theorem consistent5784 : Window (ConsistentMod acceptor dfa residue 3 30590) 5784 5808 :=
  window (by decide +kernel)

theorem consistent5808 : Window (ConsistentMod acceptor dfa residue 3 30590) 5808 5832 :=
  window (by decide +kernel)

theorem consistent5832 : Window (ConsistentMod acceptor dfa residue 3 30590) 5832 5856 :=
  window (by decide +kernel)

theorem consistent5856 : Window (ConsistentMod acceptor dfa residue 3 30590) 5856 5880 :=
  window (by decide +kernel)

theorem consistent5880 : Window (ConsistentMod acceptor dfa residue 3 30590) 5880 5904 :=
  window (by decide +kernel)

theorem consistent5904 : Window (ConsistentMod acceptor dfa residue 3 30590) 5904 5928 :=
  window (by decide +kernel)

theorem consistent5928 : Window (ConsistentMod acceptor dfa residue 3 30590) 5928 5952 :=
  window (by decide +kernel)

theorem consistent5952 : Window (ConsistentMod acceptor dfa residue 3 30590) 5952 5976 :=
  window (by decide +kernel)

theorem consistent5976 : Window (ConsistentMod acceptor dfa residue 3 30590) 5976 6000 :=
  window (by decide +kernel)

theorem consistent6000 : Window (ConsistentMod acceptor dfa residue 3 30590) 6000 6024 :=
  window (by decide +kernel)

theorem consistent6024 : Window (ConsistentMod acceptor dfa residue 3 30590) 6024 6048 :=
  window (by decide +kernel)

theorem consistent6048 : Window (ConsistentMod acceptor dfa residue 3 30590) 6048 6072 :=
  window (by decide +kernel)

theorem consistent6072 : Window (ConsistentMod acceptor dfa residue 3 30590) 6072 6096 :=
  window (by decide +kernel)

theorem consistent6096 : Window (ConsistentMod acceptor dfa residue 3 30590) 6096 6120 :=
  window (by decide +kernel)

theorem consistent6120 : Window (ConsistentMod acceptor dfa residue 3 30590) 6120 6144 :=
  window (by decide +kernel)

theorem consistent_from5376 : Window (ConsistentMod acceptor dfa residue 3 30590) 5376 6144 :=
  (consistent5376
    |>.append consistent5400
    |>.append consistent5424
    |>.append consistent5448
    |>.append consistent5472
    |>.append consistent5496
    |>.append consistent5520
    |>.append consistent5544
    |>.append consistent5568
    |>.append consistent5592
    |>.append consistent5616
    |>.append consistent5640
    |>.append consistent5664
    |>.append consistent5688
    |>.append consistent5712
    |>.append consistent5736
    |>.append consistent5760
    |>.append consistent5784
    |>.append consistent5808
    |>.append consistent5832
    |>.append consistent5856
    |>.append consistent5880
    |>.append consistent5904
    |>.append consistent5928
    |>.append consistent5952
    |>.append consistent5976
    |>.append consistent6000
    |>.append consistent6024
    |>.append consistent6048
    |>.append consistent6072
    |>.append consistent6096
    |>.append consistent6120)

end B0029.Words.Three
