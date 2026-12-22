module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent7680 : Window (ConsistentMod acceptor dfa residue 3 30590) 7680 7704 :=
  window (by decide +kernel)

theorem consistent7704 : Window (ConsistentMod acceptor dfa residue 3 30590) 7704 7728 :=
  window (by decide +kernel)

theorem consistent7728 : Window (ConsistentMod acceptor dfa residue 3 30590) 7728 7752 :=
  window (by decide +kernel)

theorem consistent7752 : Window (ConsistentMod acceptor dfa residue 3 30590) 7752 7776 :=
  window (by decide +kernel)

theorem consistent7776 : Window (ConsistentMod acceptor dfa residue 3 30590) 7776 7800 :=
  window (by decide +kernel)

theorem consistent7800 : Window (ConsistentMod acceptor dfa residue 3 30590) 7800 7824 :=
  window (by decide +kernel)

theorem consistent7824 : Window (ConsistentMod acceptor dfa residue 3 30590) 7824 7848 :=
  window (by decide +kernel)

theorem consistent7848 : Window (ConsistentMod acceptor dfa residue 3 30590) 7848 7872 :=
  window (by decide +kernel)

theorem consistent7872 : Window (ConsistentMod acceptor dfa residue 3 30590) 7872 7896 :=
  window (by decide +kernel)

theorem consistent7896 : Window (ConsistentMod acceptor dfa residue 3 30590) 7896 7920 :=
  window (by decide +kernel)

theorem consistent7920 : Window (ConsistentMod acceptor dfa residue 3 30590) 7920 7944 :=
  window (by decide +kernel)

theorem consistent7944 : Window (ConsistentMod acceptor dfa residue 3 30590) 7944 7968 :=
  window (by decide +kernel)

theorem consistent7968 : Window (ConsistentMod acceptor dfa residue 3 30590) 7968 7992 :=
  window (by decide +kernel)

theorem consistent7992 : Window (ConsistentMod acceptor dfa residue 3 30590) 7992 8016 :=
  window (by decide +kernel)

theorem consistent8016 : Window (ConsistentMod acceptor dfa residue 3 30590) 8016 8040 :=
  window (by decide +kernel)

theorem consistent8040 : Window (ConsistentMod acceptor dfa residue 3 30590) 8040 8064 :=
  window (by decide +kernel)

theorem consistent8064 : Window (ConsistentMod acceptor dfa residue 3 30590) 8064 8088 :=
  window (by decide +kernel)

theorem consistent8088 : Window (ConsistentMod acceptor dfa residue 3 30590) 8088 8112 :=
  window (by decide +kernel)

theorem consistent8112 : Window (ConsistentMod acceptor dfa residue 3 30590) 8112 8136 :=
  window (by decide +kernel)

theorem consistent8136 : Window (ConsistentMod acceptor dfa residue 3 30590) 8136 8160 :=
  window (by decide +kernel)

theorem consistent8160 : Window (ConsistentMod acceptor dfa residue 3 30590) 8160 8184 :=
  window (by decide +kernel)

theorem consistent8184 : Window (ConsistentMod acceptor dfa residue 3 30590) 8184 8208 :=
  window (by decide +kernel)

theorem consistent8208 : Window (ConsistentMod acceptor dfa residue 3 30590) 8208 8232 :=
  window (by decide +kernel)

theorem consistent8232 : Window (ConsistentMod acceptor dfa residue 3 30590) 8232 8256 :=
  window (by decide +kernel)

theorem consistent8256 : Window (ConsistentMod acceptor dfa residue 3 30590) 8256 8280 :=
  window (by decide +kernel)

theorem consistent8280 : Window (ConsistentMod acceptor dfa residue 3 30590) 8280 8304 :=
  window (by decide +kernel)

theorem consistent8304 : Window (ConsistentMod acceptor dfa residue 3 30590) 8304 8328 :=
  window (by decide +kernel)

theorem consistent8328 : Window (ConsistentMod acceptor dfa residue 3 30590) 8328 8352 :=
  window (by decide +kernel)

theorem consistent8352 : Window (ConsistentMod acceptor dfa residue 3 30590) 8352 8376 :=
  window (by decide +kernel)

theorem consistent8376 : Window (ConsistentMod acceptor dfa residue 3 30590) 8376 8400 :=
  window (by decide +kernel)

theorem consistent8400 : Window (ConsistentMod acceptor dfa residue 3 30590) 8400 8424 :=
  window (by decide +kernel)

theorem consistent8424 : Window (ConsistentMod acceptor dfa residue 3 30590) 8424 8448 :=
  window (by decide +kernel)

theorem consistent_from7680 : Window (ConsistentMod acceptor dfa residue 3 30590) 7680 8448 :=
  (consistent7680
    |>.append consistent7704
    |>.append consistent7728
    |>.append consistent7752
    |>.append consistent7776
    |>.append consistent7800
    |>.append consistent7824
    |>.append consistent7848
    |>.append consistent7872
    |>.append consistent7896
    |>.append consistent7920
    |>.append consistent7944
    |>.append consistent7968
    |>.append consistent7992
    |>.append consistent8016
    |>.append consistent8040
    |>.append consistent8064
    |>.append consistent8088
    |>.append consistent8112
    |>.append consistent8136
    |>.append consistent8160
    |>.append consistent8184
    |>.append consistent8208
    |>.append consistent8232
    |>.append consistent8256
    |>.append consistent8280
    |>.append consistent8304
    |>.append consistent8328
    |>.append consistent8352
    |>.append consistent8376
    |>.append consistent8400
    |>.append consistent8424)

end B0029.Words.Three
