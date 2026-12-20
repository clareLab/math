module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe19008 : Window (Safe acceptor 3 21278 3) 19008 19104 :=
  window (by decide +kernel)

theorem safe19104 : Window (Safe acceptor 3 21278 3) 19104 19200 :=
  window (by decide +kernel)

theorem safe19200 : Window (Safe acceptor 3 21278 3) 19200 19296 :=
  window (by decide +kernel)

theorem safe19296 : Window (Safe acceptor 3 21278 3) 19296 19392 :=
  window (by decide +kernel)

theorem safe19392 : Window (Safe acceptor 3 21278 3) 19392 19488 :=
  window (by decide +kernel)

theorem safe19488 : Window (Safe acceptor 3 21278 3) 19488 19584 :=
  window (by decide +kernel)

theorem safe19584 : Window (Safe acceptor 3 21278 3) 19584 19680 :=
  window (by decide +kernel)

theorem safe19680 : Window (Safe acceptor 3 21278 3) 19680 19776 :=
  window (by decide +kernel)

theorem safe19776 : Window (Safe acceptor 3 21278 3) 19776 19872 :=
  window (by decide +kernel)

theorem safe19872 : Window (Safe acceptor 3 21278 3) 19872 19968 :=
  window (by decide +kernel)

theorem safe19968 : Window (Safe acceptor 3 21278 3) 19968 20064 :=
  window (by decide +kernel)

theorem safe20064 : Window (Safe acceptor 3 21278 3) 20064 20160 :=
  window (by decide +kernel)

theorem safe20160 : Window (Safe acceptor 3 21278 3) 20160 20256 :=
  window (by decide +kernel)

theorem safe20256 : Window (Safe acceptor 3 21278 3) 20256 20352 :=
  window (by decide +kernel)

theorem safe20352 : Window (Safe acceptor 3 21278 3) 20352 20448 :=
  window (by decide +kernel)

theorem safe20448 : Window (Safe acceptor 3 21278 3) 20448 20544 :=
  window (by decide +kernel)

theorem safe20544 : Window (Safe acceptor 3 21278 3) 20544 20640 :=
  window (by decide +kernel)

theorem safe20640 : Window (Safe acceptor 3 21278 3) 20640 20736 :=
  window (by decide +kernel)

theorem safe20736 : Window (Safe acceptor 3 21278 3) 20736 20832 :=
  window (by decide +kernel)

theorem safe20832 : Window (Safe acceptor 3 21278 3) 20832 20928 :=
  window (by decide +kernel)

theorem safe20928 : Window (Safe acceptor 3 21278 3) 20928 21024 :=
  window (by decide +kernel)

theorem safe21024 : Window (Safe acceptor 3 21278 3) 21024 21120 :=
  window (by decide +kernel)

theorem safe_from19008 : Window (Safe acceptor 3 21278 3) 19008 21120 :=
  (safe19008
    |>.append safe19104
    |>.append safe19200
    |>.append safe19296
    |>.append safe19392
    |>.append safe19488
    |>.append safe19584
    |>.append safe19680
    |>.append safe19776
    |>.append safe19872
    |>.append safe19968
    |>.append safe20064
    |>.append safe20160
    |>.append safe20256
    |>.append safe20352
    |>.append safe20448
    |>.append safe20544
    |>.append safe20640
    |>.append safe20736
    |>.append safe20832
    |>.append safe20928
    |>.append safe21024)

end B0029.Words.Three
