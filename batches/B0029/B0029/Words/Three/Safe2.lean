module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe4224 : Window (Safe acceptor 3 21278 3) 4224 4320 :=
  window (by decide +kernel)

theorem safe4320 : Window (Safe acceptor 3 21278 3) 4320 4416 :=
  window (by decide +kernel)

theorem safe4416 : Window (Safe acceptor 3 21278 3) 4416 4512 :=
  window (by decide +kernel)

theorem safe4512 : Window (Safe acceptor 3 21278 3) 4512 4608 :=
  window (by decide +kernel)

theorem safe4608 : Window (Safe acceptor 3 21278 3) 4608 4704 :=
  window (by decide +kernel)

theorem safe4704 : Window (Safe acceptor 3 21278 3) 4704 4800 :=
  window (by decide +kernel)

theorem safe4800 : Window (Safe acceptor 3 21278 3) 4800 4896 :=
  window (by decide +kernel)

theorem safe4896 : Window (Safe acceptor 3 21278 3) 4896 4992 :=
  window (by decide +kernel)

theorem safe4992 : Window (Safe acceptor 3 21278 3) 4992 5088 :=
  window (by decide +kernel)

theorem safe5088 : Window (Safe acceptor 3 21278 3) 5088 5184 :=
  window (by decide +kernel)

theorem safe5184 : Window (Safe acceptor 3 21278 3) 5184 5280 :=
  window (by decide +kernel)

theorem safe5280 : Window (Safe acceptor 3 21278 3) 5280 5376 :=
  window (by decide +kernel)

theorem safe5376 : Window (Safe acceptor 3 21278 3) 5376 5472 :=
  window (by decide +kernel)

theorem safe5472 : Window (Safe acceptor 3 21278 3) 5472 5568 :=
  window (by decide +kernel)

theorem safe5568 : Window (Safe acceptor 3 21278 3) 5568 5664 :=
  window (by decide +kernel)

theorem safe5664 : Window (Safe acceptor 3 21278 3) 5664 5760 :=
  window (by decide +kernel)

theorem safe5760 : Window (Safe acceptor 3 21278 3) 5760 5856 :=
  window (by decide +kernel)

theorem safe5856 : Window (Safe acceptor 3 21278 3) 5856 5952 :=
  window (by decide +kernel)

theorem safe5952 : Window (Safe acceptor 3 21278 3) 5952 6048 :=
  window (by decide +kernel)

theorem safe6048 : Window (Safe acceptor 3 21278 3) 6048 6144 :=
  window (by decide +kernel)

theorem safe6144 : Window (Safe acceptor 3 21278 3) 6144 6240 :=
  window (by decide +kernel)

theorem safe6240 : Window (Safe acceptor 3 21278 3) 6240 6336 :=
  window (by decide +kernel)

theorem safe_from4224 : Window (Safe acceptor 3 21278 3) 4224 6336 :=
  (safe4224
    |>.append safe4320
    |>.append safe4416
    |>.append safe4512
    |>.append safe4608
    |>.append safe4704
    |>.append safe4800
    |>.append safe4896
    |>.append safe4992
    |>.append safe5088
    |>.append safe5184
    |>.append safe5280
    |>.append safe5376
    |>.append safe5472
    |>.append safe5568
    |>.append safe5664
    |>.append safe5760
    |>.append safe5856
    |>.append safe5952
    |>.append safe6048
    |>.append safe6144
    |>.append safe6240)

end B0029.Words.Three
