module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent15360 : Window (ConsistentMod acceptor dfa residue 3 30590) 15360 15384 :=
  window (by decide +kernel)

theorem consistent15384 : Window (ConsistentMod acceptor dfa residue 3 30590) 15384 15408 :=
  window (by decide +kernel)

theorem consistent15408 : Window (ConsistentMod acceptor dfa residue 3 30590) 15408 15432 :=
  window (by decide +kernel)

theorem consistent15432 : Window (ConsistentMod acceptor dfa residue 3 30590) 15432 15456 :=
  window (by decide +kernel)

theorem consistent15456 : Window (ConsistentMod acceptor dfa residue 3 30590) 15456 15480 :=
  window (by decide +kernel)

theorem consistent15480 : Window (ConsistentMod acceptor dfa residue 3 30590) 15480 15504 :=
  window (by decide +kernel)

theorem consistent15504 : Window (ConsistentMod acceptor dfa residue 3 30590) 15504 15528 :=
  window (by decide +kernel)

theorem consistent15528 : Window (ConsistentMod acceptor dfa residue 3 30590) 15528 15552 :=
  window (by decide +kernel)

theorem consistent15552 : Window (ConsistentMod acceptor dfa residue 3 30590) 15552 15576 :=
  window (by decide +kernel)

theorem consistent15576 : Window (ConsistentMod acceptor dfa residue 3 30590) 15576 15600 :=
  window (by decide +kernel)

theorem consistent15600 : Window (ConsistentMod acceptor dfa residue 3 30590) 15600 15624 :=
  window (by decide +kernel)

theorem consistent15624 : Window (ConsistentMod acceptor dfa residue 3 30590) 15624 15648 :=
  window (by decide +kernel)

theorem consistent15648 : Window (ConsistentMod acceptor dfa residue 3 30590) 15648 15672 :=
  window (by decide +kernel)

theorem consistent15672 : Window (ConsistentMod acceptor dfa residue 3 30590) 15672 15696 :=
  window (by decide +kernel)

theorem consistent15696 : Window (ConsistentMod acceptor dfa residue 3 30590) 15696 15720 :=
  window (by decide +kernel)

theorem consistent15720 : Window (ConsistentMod acceptor dfa residue 3 30590) 15720 15744 :=
  window (by decide +kernel)

theorem consistent15744 : Window (ConsistentMod acceptor dfa residue 3 30590) 15744 15768 :=
  window (by decide +kernel)

theorem consistent15768 : Window (ConsistentMod acceptor dfa residue 3 30590) 15768 15792 :=
  window (by decide +kernel)

theorem consistent15792 : Window (ConsistentMod acceptor dfa residue 3 30590) 15792 15816 :=
  window (by decide +kernel)

theorem consistent15816 : Window (ConsistentMod acceptor dfa residue 3 30590) 15816 15840 :=
  window (by decide +kernel)

theorem consistent15840 : Window (ConsistentMod acceptor dfa residue 3 30590) 15840 15864 :=
  window (by decide +kernel)

theorem consistent15864 : Window (ConsistentMod acceptor dfa residue 3 30590) 15864 15888 :=
  window (by decide +kernel)

theorem consistent15888 : Window (ConsistentMod acceptor dfa residue 3 30590) 15888 15912 :=
  window (by decide +kernel)

theorem consistent15912 : Window (ConsistentMod acceptor dfa residue 3 30590) 15912 15936 :=
  window (by decide +kernel)

theorem consistent15936 : Window (ConsistentMod acceptor dfa residue 3 30590) 15936 15960 :=
  window (by decide +kernel)

theorem consistent15960 : Window (ConsistentMod acceptor dfa residue 3 30590) 15960 15984 :=
  window (by decide +kernel)

theorem consistent15984 : Window (ConsistentMod acceptor dfa residue 3 30590) 15984 16008 :=
  window (by decide +kernel)

theorem consistent16008 : Window (ConsistentMod acceptor dfa residue 3 30590) 16008 16032 :=
  window (by decide +kernel)

theorem consistent16032 : Window (ConsistentMod acceptor dfa residue 3 30590) 16032 16056 :=
  window (by decide +kernel)

theorem consistent16056 : Window (ConsistentMod acceptor dfa residue 3 30590) 16056 16080 :=
  window (by decide +kernel)

theorem consistent16080 : Window (ConsistentMod acceptor dfa residue 3 30590) 16080 16104 :=
  window (by decide +kernel)

theorem consistent16104 : Window (ConsistentMod acceptor dfa residue 3 30590) 16104 16128 :=
  window (by decide +kernel)

theorem consistent_from15360 : Window (ConsistentMod acceptor dfa residue 3 30590) 15360 16128 :=
  (consistent15360
    |>.append consistent15384
    |>.append consistent15408
    |>.append consistent15432
    |>.append consistent15456
    |>.append consistent15480
    |>.append consistent15504
    |>.append consistent15528
    |>.append consistent15552
    |>.append consistent15576
    |>.append consistent15600
    |>.append consistent15624
    |>.append consistent15648
    |>.append consistent15672
    |>.append consistent15696
    |>.append consistent15720
    |>.append consistent15744
    |>.append consistent15768
    |>.append consistent15792
    |>.append consistent15816
    |>.append consistent15840
    |>.append consistent15864
    |>.append consistent15888
    |>.append consistent15912
    |>.append consistent15936
    |>.append consistent15960
    |>.append consistent15984
    |>.append consistent16008
    |>.append consistent16032
    |>.append consistent16056
    |>.append consistent16080
    |>.append consistent16104)

end B0029.Words.Three
