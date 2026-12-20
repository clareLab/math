module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe6336 : Window (Safe acceptor 3 21278 3) 6336 6432 :=
  window (by decide +kernel)

theorem safe6432 : Window (Safe acceptor 3 21278 3) 6432 6528 :=
  window (by decide +kernel)

theorem safe6528 : Window (Safe acceptor 3 21278 3) 6528 6624 :=
  window (by decide +kernel)

theorem safe6624 : Window (Safe acceptor 3 21278 3) 6624 6720 :=
  window (by decide +kernel)

theorem safe6720 : Window (Safe acceptor 3 21278 3) 6720 6816 :=
  window (by decide +kernel)

theorem safe6816 : Window (Safe acceptor 3 21278 3) 6816 6912 :=
  window (by decide +kernel)

theorem safe6912 : Window (Safe acceptor 3 21278 3) 6912 7008 :=
  window (by decide +kernel)

theorem safe7008 : Window (Safe acceptor 3 21278 3) 7008 7104 :=
  window (by decide +kernel)

theorem safe7104 : Window (Safe acceptor 3 21278 3) 7104 7200 :=
  window (by decide +kernel)

theorem safe7200 : Window (Safe acceptor 3 21278 3) 7200 7296 :=
  window (by decide +kernel)

theorem safe7296 : Window (Safe acceptor 3 21278 3) 7296 7392 :=
  window (by decide +kernel)

theorem safe7392 : Window (Safe acceptor 3 21278 3) 7392 7488 :=
  window (by decide +kernel)

theorem safe7488 : Window (Safe acceptor 3 21278 3) 7488 7584 :=
  window (by decide +kernel)

theorem safe7584 : Window (Safe acceptor 3 21278 3) 7584 7680 :=
  window (by decide +kernel)

theorem safe7680 : Window (Safe acceptor 3 21278 3) 7680 7776 :=
  window (by decide +kernel)

theorem safe7776 : Window (Safe acceptor 3 21278 3) 7776 7872 :=
  window (by decide +kernel)

theorem safe7872 : Window (Safe acceptor 3 21278 3) 7872 7968 :=
  window (by decide +kernel)

theorem safe7968 : Window (Safe acceptor 3 21278 3) 7968 8064 :=
  window (by decide +kernel)

theorem safe8064 : Window (Safe acceptor 3 21278 3) 8064 8160 :=
  window (by decide +kernel)

theorem safe8160 : Window (Safe acceptor 3 21278 3) 8160 8256 :=
  window (by decide +kernel)

theorem safe8256 : Window (Safe acceptor 3 21278 3) 8256 8352 :=
  window (by decide +kernel)

theorem safe8352 : Window (Safe acceptor 3 21278 3) 8352 8448 :=
  window (by decide +kernel)

theorem safe_from6336 : Window (Safe acceptor 3 21278 3) 6336 8448 :=
  (safe6336
    |>.append safe6432
    |>.append safe6528
    |>.append safe6624
    |>.append safe6720
    |>.append safe6816
    |>.append safe6912
    |>.append safe7008
    |>.append safe7104
    |>.append safe7200
    |>.append safe7296
    |>.append safe7392
    |>.append safe7488
    |>.append safe7584
    |>.append safe7680
    |>.append safe7776
    |>.append safe7872
    |>.append safe7968
    |>.append safe8064
    |>.append safe8160
    |>.append safe8256
    |>.append safe8352)

end B0029.Words.Three
