module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe21120 : Window (Safe acceptor 3 21278 3) 21120 21216 :=
  window (by decide +kernel)

theorem safe21216 : Window (Safe acceptor 3 21278 3) 21216 21278 :=
  window (by decide +kernel)

theorem safe_from21120 : Window (Safe acceptor 3 21278 3) 21120 21278 :=
  (safe21120
    |>.append safe21216)

end B0029.Words.Three
