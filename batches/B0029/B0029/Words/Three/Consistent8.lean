module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent6144 : Window (ConsistentMod acceptor dfa residue 3 30590) 6144 6168 :=
  window (by decide +kernel)

theorem consistent6168 : Window (ConsistentMod acceptor dfa residue 3 30590) 6168 6192 :=
  window (by decide +kernel)

theorem consistent6192 : Window (ConsistentMod acceptor dfa residue 3 30590) 6192 6216 :=
  window (by decide +kernel)

theorem consistent6216 : Window (ConsistentMod acceptor dfa residue 3 30590) 6216 6240 :=
  window (by decide +kernel)

theorem consistent6240 : Window (ConsistentMod acceptor dfa residue 3 30590) 6240 6264 :=
  window (by decide +kernel)

theorem consistent6264 : Window (ConsistentMod acceptor dfa residue 3 30590) 6264 6288 :=
  window (by decide +kernel)

theorem consistent6288 : Window (ConsistentMod acceptor dfa residue 3 30590) 6288 6312 :=
  window (by decide +kernel)

theorem consistent6312 : Window (ConsistentMod acceptor dfa residue 3 30590) 6312 6336 :=
  window (by decide +kernel)

theorem consistent6336 : Window (ConsistentMod acceptor dfa residue 3 30590) 6336 6360 :=
  window (by decide +kernel)

theorem consistent6360 : Window (ConsistentMod acceptor dfa residue 3 30590) 6360 6384 :=
  window (by decide +kernel)

theorem consistent6384 : Window (ConsistentMod acceptor dfa residue 3 30590) 6384 6408 :=
  window (by decide +kernel)

theorem consistent6408 : Window (ConsistentMod acceptor dfa residue 3 30590) 6408 6432 :=
  window (by decide +kernel)

theorem consistent6432 : Window (ConsistentMod acceptor dfa residue 3 30590) 6432 6456 :=
  window (by decide +kernel)

theorem consistent6456 : Window (ConsistentMod acceptor dfa residue 3 30590) 6456 6480 :=
  window (by decide +kernel)

theorem consistent6480 : Window (ConsistentMod acceptor dfa residue 3 30590) 6480 6504 :=
  window (by decide +kernel)

theorem consistent6504 : Window (ConsistentMod acceptor dfa residue 3 30590) 6504 6528 :=
  window (by decide +kernel)

theorem consistent6528 : Window (ConsistentMod acceptor dfa residue 3 30590) 6528 6552 :=
  window (by decide +kernel)

theorem consistent6552 : Window (ConsistentMod acceptor dfa residue 3 30590) 6552 6576 :=
  window (by decide +kernel)

theorem consistent6576 : Window (ConsistentMod acceptor dfa residue 3 30590) 6576 6600 :=
  window (by decide +kernel)

theorem consistent6600 : Window (ConsistentMod acceptor dfa residue 3 30590) 6600 6624 :=
  window (by decide +kernel)

theorem consistent6624 : Window (ConsistentMod acceptor dfa residue 3 30590) 6624 6648 :=
  window (by decide +kernel)

theorem consistent6648 : Window (ConsistentMod acceptor dfa residue 3 30590) 6648 6672 :=
  window (by decide +kernel)

theorem consistent6672 : Window (ConsistentMod acceptor dfa residue 3 30590) 6672 6696 :=
  window (by decide +kernel)

theorem consistent6696 : Window (ConsistentMod acceptor dfa residue 3 30590) 6696 6720 :=
  window (by decide +kernel)

theorem consistent6720 : Window (ConsistentMod acceptor dfa residue 3 30590) 6720 6744 :=
  window (by decide +kernel)

theorem consistent6744 : Window (ConsistentMod acceptor dfa residue 3 30590) 6744 6768 :=
  window (by decide +kernel)

theorem consistent6768 : Window (ConsistentMod acceptor dfa residue 3 30590) 6768 6792 :=
  window (by decide +kernel)

theorem consistent6792 : Window (ConsistentMod acceptor dfa residue 3 30590) 6792 6816 :=
  window (by decide +kernel)

theorem consistent6816 : Window (ConsistentMod acceptor dfa residue 3 30590) 6816 6840 :=
  window (by decide +kernel)

theorem consistent6840 : Window (ConsistentMod acceptor dfa residue 3 30590) 6840 6864 :=
  window (by decide +kernel)

theorem consistent6864 : Window (ConsistentMod acceptor dfa residue 3 30590) 6864 6888 :=
  window (by decide +kernel)

theorem consistent6888 : Window (ConsistentMod acceptor dfa residue 3 30590) 6888 6912 :=
  window (by decide +kernel)

theorem consistent_from6144 : Window (ConsistentMod acceptor dfa residue 3 30590) 6144 6912 :=
  (consistent6144
    |>.append consistent6168
    |>.append consistent6192
    |>.append consistent6216
    |>.append consistent6240
    |>.append consistent6264
    |>.append consistent6288
    |>.append consistent6312
    |>.append consistent6336
    |>.append consistent6360
    |>.append consistent6384
    |>.append consistent6408
    |>.append consistent6432
    |>.append consistent6456
    |>.append consistent6480
    |>.append consistent6504
    |>.append consistent6528
    |>.append consistent6552
    |>.append consistent6576
    |>.append consistent6600
    |>.append consistent6624
    |>.append consistent6648
    |>.append consistent6672
    |>.append consistent6696
    |>.append consistent6720
    |>.append consistent6744
    |>.append consistent6768
    |>.append consistent6792
    |>.append consistent6816
    |>.append consistent6840
    |>.append consistent6864
    |>.append consistent6888)

end B0029.Words.Three
