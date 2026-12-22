module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent10752 : Window (ConsistentMod acceptor dfa residue 3 30590) 10752 10776 :=
  window (by decide +kernel)

theorem consistent10776 : Window (ConsistentMod acceptor dfa residue 3 30590) 10776 10800 :=
  window (by decide +kernel)

theorem consistent10800 : Window (ConsistentMod acceptor dfa residue 3 30590) 10800 10824 :=
  window (by decide +kernel)

theorem consistent10824 : Window (ConsistentMod acceptor dfa residue 3 30590) 10824 10848 :=
  window (by decide +kernel)

theorem consistent10848 : Window (ConsistentMod acceptor dfa residue 3 30590) 10848 10872 :=
  window (by decide +kernel)

theorem consistent10872 : Window (ConsistentMod acceptor dfa residue 3 30590) 10872 10896 :=
  window (by decide +kernel)

theorem consistent10896 : Window (ConsistentMod acceptor dfa residue 3 30590) 10896 10920 :=
  window (by decide +kernel)

theorem consistent10920 : Window (ConsistentMod acceptor dfa residue 3 30590) 10920 10944 :=
  window (by decide +kernel)

theorem consistent10944 : Window (ConsistentMod acceptor dfa residue 3 30590) 10944 10968 :=
  window (by decide +kernel)

theorem consistent10968 : Window (ConsistentMod acceptor dfa residue 3 30590) 10968 10992 :=
  window (by decide +kernel)

theorem consistent10992 : Window (ConsistentMod acceptor dfa residue 3 30590) 10992 11016 :=
  window (by decide +kernel)

theorem consistent11016 : Window (ConsistentMod acceptor dfa residue 3 30590) 11016 11040 :=
  window (by decide +kernel)

theorem consistent11040 : Window (ConsistentMod acceptor dfa residue 3 30590) 11040 11064 :=
  window (by decide +kernel)

theorem consistent11064 : Window (ConsistentMod acceptor dfa residue 3 30590) 11064 11088 :=
  window (by decide +kernel)

theorem consistent11088 : Window (ConsistentMod acceptor dfa residue 3 30590) 11088 11112 :=
  window (by decide +kernel)

theorem consistent11112 : Window (ConsistentMod acceptor dfa residue 3 30590) 11112 11136 :=
  window (by decide +kernel)

theorem consistent11136 : Window (ConsistentMod acceptor dfa residue 3 30590) 11136 11160 :=
  window (by decide +kernel)

theorem consistent11160 : Window (ConsistentMod acceptor dfa residue 3 30590) 11160 11184 :=
  window (by decide +kernel)

theorem consistent11184 : Window (ConsistentMod acceptor dfa residue 3 30590) 11184 11208 :=
  window (by decide +kernel)

theorem consistent11208 : Window (ConsistentMod acceptor dfa residue 3 30590) 11208 11232 :=
  window (by decide +kernel)

theorem consistent11232 : Window (ConsistentMod acceptor dfa residue 3 30590) 11232 11256 :=
  window (by decide +kernel)

theorem consistent11256 : Window (ConsistentMod acceptor dfa residue 3 30590) 11256 11280 :=
  window (by decide +kernel)

theorem consistent11280 : Window (ConsistentMod acceptor dfa residue 3 30590) 11280 11304 :=
  window (by decide +kernel)

theorem consistent11304 : Window (ConsistentMod acceptor dfa residue 3 30590) 11304 11328 :=
  window (by decide +kernel)

theorem consistent11328 : Window (ConsistentMod acceptor dfa residue 3 30590) 11328 11352 :=
  window (by decide +kernel)

theorem consistent11352 : Window (ConsistentMod acceptor dfa residue 3 30590) 11352 11376 :=
  window (by decide +kernel)

theorem consistent11376 : Window (ConsistentMod acceptor dfa residue 3 30590) 11376 11400 :=
  window (by decide +kernel)

theorem consistent11400 : Window (ConsistentMod acceptor dfa residue 3 30590) 11400 11424 :=
  window (by decide +kernel)

theorem consistent11424 : Window (ConsistentMod acceptor dfa residue 3 30590) 11424 11448 :=
  window (by decide +kernel)

theorem consistent11448 : Window (ConsistentMod acceptor dfa residue 3 30590) 11448 11472 :=
  window (by decide +kernel)

theorem consistent11472 : Window (ConsistentMod acceptor dfa residue 3 30590) 11472 11496 :=
  window (by decide +kernel)

theorem consistent11496 : Window (ConsistentMod acceptor dfa residue 3 30590) 11496 11520 :=
  window (by decide +kernel)

theorem consistent_from10752 : Window (ConsistentMod acceptor dfa residue 3 30590) 10752 11520 :=
  (consistent10752
    |>.append consistent10776
    |>.append consistent10800
    |>.append consistent10824
    |>.append consistent10848
    |>.append consistent10872
    |>.append consistent10896
    |>.append consistent10920
    |>.append consistent10944
    |>.append consistent10968
    |>.append consistent10992
    |>.append consistent11016
    |>.append consistent11040
    |>.append consistent11064
    |>.append consistent11088
    |>.append consistent11112
    |>.append consistent11136
    |>.append consistent11160
    |>.append consistent11184
    |>.append consistent11208
    |>.append consistent11232
    |>.append consistent11256
    |>.append consistent11280
    |>.append consistent11304
    |>.append consistent11328
    |>.append consistent11352
    |>.append consistent11376
    |>.append consistent11400
    |>.append consistent11424
    |>.append consistent11448
    |>.append consistent11472
    |>.append consistent11496)

end B0029.Words.Three
