module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full7680 : Window (AtPhase acceptor counter phase 3 30590) 7680 7704 :=
  window (by decide +kernel)

theorem full7704 : Window (AtPhase acceptor counter phase 3 30590) 7704 7728 :=
  window (by decide +kernel)

theorem full7728 : Window (AtPhase acceptor counter phase 3 30590) 7728 7752 :=
  window (by decide +kernel)

theorem full7752 : Window (AtPhase acceptor counter phase 3 30590) 7752 7776 :=
  window (by decide +kernel)

theorem full7776 : Window (AtPhase acceptor counter phase 3 30590) 7776 7800 :=
  window (by decide +kernel)

theorem full7800 : Window (AtPhase acceptor counter phase 3 30590) 7800 7824 :=
  window (by decide +kernel)

theorem full7824 : Window (AtPhase acceptor counter phase 3 30590) 7824 7848 :=
  window (by decide +kernel)

theorem full7848 : Window (AtPhase acceptor counter phase 3 30590) 7848 7872 :=
  window (by decide +kernel)

theorem full7872 : Window (AtPhase acceptor counter phase 3 30590) 7872 7896 :=
  window (by decide +kernel)

theorem full7896 : Window (AtPhase acceptor counter phase 3 30590) 7896 7920 :=
  window (by decide +kernel)

theorem full7920 : Window (AtPhase acceptor counter phase 3 30590) 7920 7944 :=
  window (by decide +kernel)

theorem full7944 : Window (AtPhase acceptor counter phase 3 30590) 7944 7968 :=
  window (by decide +kernel)

theorem full7968 : Window (AtPhase acceptor counter phase 3 30590) 7968 7992 :=
  window (by decide +kernel)

theorem full7992 : Window (AtPhase acceptor counter phase 3 30590) 7992 8016 :=
  window (by decide +kernel)

theorem full8016 : Window (AtPhase acceptor counter phase 3 30590) 8016 8040 :=
  window (by decide +kernel)

theorem full8040 : Window (AtPhase acceptor counter phase 3 30590) 8040 8064 :=
  window (by decide +kernel)

theorem full8064 : Window (AtPhase acceptor counter phase 3 30590) 8064 8088 :=
  window (by decide +kernel)

theorem full8088 : Window (AtPhase acceptor counter phase 3 30590) 8088 8112 :=
  window (by decide +kernel)

theorem full8112 : Window (AtPhase acceptor counter phase 3 30590) 8112 8136 :=
  window (by decide +kernel)

theorem full8136 : Window (AtPhase acceptor counter phase 3 30590) 8136 8160 :=
  window (by decide +kernel)

theorem full8160 : Window (AtPhase acceptor counter phase 3 30590) 8160 8184 :=
  window (by decide +kernel)

theorem full8184 : Window (AtPhase acceptor counter phase 3 30590) 8184 8208 :=
  window (by decide +kernel)

theorem full8208 : Window (AtPhase acceptor counter phase 3 30590) 8208 8232 :=
  window (by decide +kernel)

theorem full8232 : Window (AtPhase acceptor counter phase 3 30590) 8232 8256 :=
  window (by decide +kernel)

theorem full8256 : Window (AtPhase acceptor counter phase 3 30590) 8256 8280 :=
  window (by decide +kernel)

theorem full8280 : Window (AtPhase acceptor counter phase 3 30590) 8280 8304 :=
  window (by decide +kernel)

theorem full8304 : Window (AtPhase acceptor counter phase 3 30590) 8304 8328 :=
  window (by decide +kernel)

theorem full8328 : Window (AtPhase acceptor counter phase 3 30590) 8328 8352 :=
  window (by decide +kernel)

theorem full8352 : Window (AtPhase acceptor counter phase 3 30590) 8352 8376 :=
  window (by decide +kernel)

theorem full8376 : Window (AtPhase acceptor counter phase 3 30590) 8376 8400 :=
  window (by decide +kernel)

theorem full8400 : Window (AtPhase acceptor counter phase 3 30590) 8400 8424 :=
  window (by decide +kernel)

theorem full8424 : Window (AtPhase acceptor counter phase 3 30590) 8424 8448 :=
  window (by decide +kernel)

theorem full_from7680 : Window (AtPhase acceptor counter phase 3 30590) 7680 8448 :=
  (full7680
    |>.append full7704
    |>.append full7728
    |>.append full7752
    |>.append full7776
    |>.append full7800
    |>.append full7824
    |>.append full7848
    |>.append full7872
    |>.append full7896
    |>.append full7920
    |>.append full7944
    |>.append full7968
    |>.append full7992
    |>.append full8016
    |>.append full8040
    |>.append full8064
    |>.append full8088
    |>.append full8112
    |>.append full8136
    |>.append full8160
    |>.append full8184
    |>.append full8208
    |>.append full8232
    |>.append full8256
    |>.append full8280
    |>.append full8304
    |>.append full8328
    |>.append full8352
    |>.append full8376
    |>.append full8400
    |>.append full8424)

end B0029.Words.Three
