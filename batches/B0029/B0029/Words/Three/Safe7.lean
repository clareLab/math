module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe14784 : Window (Safe acceptor 3 21278 3) 14784 14880 :=
  window (by decide +kernel)

theorem safe14880 : Window (Safe acceptor 3 21278 3) 14880 14976 :=
  window (by decide +kernel)

theorem safe14976 : Window (Safe acceptor 3 21278 3) 14976 15072 :=
  window (by decide +kernel)

theorem safe15072 : Window (Safe acceptor 3 21278 3) 15072 15168 :=
  window (by decide +kernel)

theorem safe15168 : Window (Safe acceptor 3 21278 3) 15168 15264 :=
  window (by decide +kernel)

theorem safe15264 : Window (Safe acceptor 3 21278 3) 15264 15360 :=
  window (by decide +kernel)

theorem safe15360 : Window (Safe acceptor 3 21278 3) 15360 15456 :=
  window (by decide +kernel)

theorem safe15456 : Window (Safe acceptor 3 21278 3) 15456 15552 :=
  window (by decide +kernel)

theorem safe15552 : Window (Safe acceptor 3 21278 3) 15552 15648 :=
  window (by decide +kernel)

theorem safe15648 : Window (Safe acceptor 3 21278 3) 15648 15744 :=
  window (by decide +kernel)

theorem safe15744 : Window (Safe acceptor 3 21278 3) 15744 15840 :=
  window (by decide +kernel)

theorem safe15840 : Window (Safe acceptor 3 21278 3) 15840 15936 :=
  window (by decide +kernel)

theorem safe15936 : Window (Safe acceptor 3 21278 3) 15936 16032 :=
  window (by decide +kernel)

theorem safe16032 : Window (Safe acceptor 3 21278 3) 16032 16128 :=
  window (by decide +kernel)

theorem safe16128 : Window (Safe acceptor 3 21278 3) 16128 16224 :=
  window (by decide +kernel)

theorem safe16224 : Window (Safe acceptor 3 21278 3) 16224 16320 :=
  window (by decide +kernel)

theorem safe16320 : Window (Safe acceptor 3 21278 3) 16320 16416 :=
  window (by decide +kernel)

theorem safe16416 : Window (Safe acceptor 3 21278 3) 16416 16512 :=
  window (by decide +kernel)

theorem safe16512 : Window (Safe acceptor 3 21278 3) 16512 16608 :=
  window (by decide +kernel)

theorem safe16608 : Window (Safe acceptor 3 21278 3) 16608 16704 :=
  window (by decide +kernel)

theorem safe16704 : Window (Safe acceptor 3 21278 3) 16704 16800 :=
  window (by decide +kernel)

theorem safe16800 : Window (Safe acceptor 3 21278 3) 16800 16896 :=
  window (by decide +kernel)

theorem safe_from14784 : Window (Safe acceptor 3 21278 3) 14784 16896 :=
  (safe14784
    |>.append safe14880
    |>.append safe14976
    |>.append safe15072
    |>.append safe15168
    |>.append safe15264
    |>.append safe15360
    |>.append safe15456
    |>.append safe15552
    |>.append safe15648
    |>.append safe15744
    |>.append safe15840
    |>.append safe15936
    |>.append safe16032
    |>.append safe16128
    |>.append safe16224
    |>.append safe16320
    |>.append safe16416
    |>.append safe16512
    |>.append safe16608
    |>.append safe16704
    |>.append safe16800)

end B0029.Words.Three
