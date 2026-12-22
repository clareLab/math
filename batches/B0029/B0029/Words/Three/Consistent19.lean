module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent14592 : Window (ConsistentMod acceptor dfa residue 3 30590) 14592 14616 :=
  window (by decide +kernel)

theorem consistent14616 : Window (ConsistentMod acceptor dfa residue 3 30590) 14616 14640 :=
  window (by decide +kernel)

theorem consistent14640 : Window (ConsistentMod acceptor dfa residue 3 30590) 14640 14664 :=
  window (by decide +kernel)

theorem consistent14664 : Window (ConsistentMod acceptor dfa residue 3 30590) 14664 14688 :=
  window (by decide +kernel)

theorem consistent14688 : Window (ConsistentMod acceptor dfa residue 3 30590) 14688 14712 :=
  window (by decide +kernel)

theorem consistent14712 : Window (ConsistentMod acceptor dfa residue 3 30590) 14712 14736 :=
  window (by decide +kernel)

theorem consistent14736 : Window (ConsistentMod acceptor dfa residue 3 30590) 14736 14760 :=
  window (by decide +kernel)

theorem consistent14760 : Window (ConsistentMod acceptor dfa residue 3 30590) 14760 14784 :=
  window (by decide +kernel)

theorem consistent14784 : Window (ConsistentMod acceptor dfa residue 3 30590) 14784 14808 :=
  window (by decide +kernel)

theorem consistent14808 : Window (ConsistentMod acceptor dfa residue 3 30590) 14808 14832 :=
  window (by decide +kernel)

theorem consistent14832 : Window (ConsistentMod acceptor dfa residue 3 30590) 14832 14856 :=
  window (by decide +kernel)

theorem consistent14856 : Window (ConsistentMod acceptor dfa residue 3 30590) 14856 14880 :=
  window (by decide +kernel)

theorem consistent14880 : Window (ConsistentMod acceptor dfa residue 3 30590) 14880 14904 :=
  window (by decide +kernel)

theorem consistent14904 : Window (ConsistentMod acceptor dfa residue 3 30590) 14904 14928 :=
  window (by decide +kernel)

theorem consistent14928 : Window (ConsistentMod acceptor dfa residue 3 30590) 14928 14952 :=
  window (by decide +kernel)

theorem consistent14952 : Window (ConsistentMod acceptor dfa residue 3 30590) 14952 14976 :=
  window (by decide +kernel)

theorem consistent14976 : Window (ConsistentMod acceptor dfa residue 3 30590) 14976 15000 :=
  window (by decide +kernel)

theorem consistent15000 : Window (ConsistentMod acceptor dfa residue 3 30590) 15000 15024 :=
  window (by decide +kernel)

theorem consistent15024 : Window (ConsistentMod acceptor dfa residue 3 30590) 15024 15048 :=
  window (by decide +kernel)

theorem consistent15048 : Window (ConsistentMod acceptor dfa residue 3 30590) 15048 15072 :=
  window (by decide +kernel)

theorem consistent15072 : Window (ConsistentMod acceptor dfa residue 3 30590) 15072 15096 :=
  window (by decide +kernel)

theorem consistent15096 : Window (ConsistentMod acceptor dfa residue 3 30590) 15096 15120 :=
  window (by decide +kernel)

theorem consistent15120 : Window (ConsistentMod acceptor dfa residue 3 30590) 15120 15144 :=
  window (by decide +kernel)

theorem consistent15144 : Window (ConsistentMod acceptor dfa residue 3 30590) 15144 15168 :=
  window (by decide +kernel)

theorem consistent15168 : Window (ConsistentMod acceptor dfa residue 3 30590) 15168 15192 :=
  window (by decide +kernel)

theorem consistent15192 : Window (ConsistentMod acceptor dfa residue 3 30590) 15192 15216 :=
  window (by decide +kernel)

theorem consistent15216 : Window (ConsistentMod acceptor dfa residue 3 30590) 15216 15240 :=
  window (by decide +kernel)

theorem consistent15240 : Window (ConsistentMod acceptor dfa residue 3 30590) 15240 15264 :=
  window (by decide +kernel)

theorem consistent15264 : Window (ConsistentMod acceptor dfa residue 3 30590) 15264 15288 :=
  window (by decide +kernel)

theorem consistent15288 : Window (ConsistentMod acceptor dfa residue 3 30590) 15288 15312 :=
  window (by decide +kernel)

theorem consistent15312 : Window (ConsistentMod acceptor dfa residue 3 30590) 15312 15336 :=
  window (by decide +kernel)

theorem consistent15336 : Window (ConsistentMod acceptor dfa residue 3 30590) 15336 15360 :=
  window (by decide +kernel)

theorem consistent_from14592 : Window (ConsistentMod acceptor dfa residue 3 30590) 14592 15360 :=
  (consistent14592
    |>.append consistent14616
    |>.append consistent14640
    |>.append consistent14664
    |>.append consistent14688
    |>.append consistent14712
    |>.append consistent14736
    |>.append consistent14760
    |>.append consistent14784
    |>.append consistent14808
    |>.append consistent14832
    |>.append consistent14856
    |>.append consistent14880
    |>.append consistent14904
    |>.append consistent14928
    |>.append consistent14952
    |>.append consistent14976
    |>.append consistent15000
    |>.append consistent15024
    |>.append consistent15048
    |>.append consistent15072
    |>.append consistent15096
    |>.append consistent15120
    |>.append consistent15144
    |>.append consistent15168
    |>.append consistent15192
    |>.append consistent15216
    |>.append consistent15240
    |>.append consistent15264
    |>.append consistent15288
    |>.append consistent15312
    |>.append consistent15336)

end B0029.Words.Three
