# Tables

A function inlines into its caller and costs what its body costs at every call. A table gives the
function a trace of its own instead: each call fills one block of the table's rows, and the caller
reaches the block over a bus for one row of its own. This page covers the marks that make a table,
`:table`, `:mount` and `:protocol`, and the natives, tables written in Rust that Heka binds, among
them Hekate's Keccak chiplet.

```clojure
(ns guide.tables)
```

## Tables

### `:table`

`(defn ^:table name [params] body)`

`:table` gives a function a table of its own, with one block per call, and its parameters need
types. A call of a table cannot sit under a witness test, and a table cannot call itself.

```clojure
(defn ^:table twice [^u32 x]
  (+% x x))

(defcircuit doubled [^:secret ^u32 a ^:secret ^u32 b]
  (publish (+% (twice a) (twice b))))

;; run (doubled 3 4)
;=> (as u32 14)
```

### `:mount`

`(defn ^:mount name [params] body)`

`:mount` compiles a function as `:table` does and lays its blocks on the rows of the calling table,
which shares one trace and one height with the tables it mounts. The mark is refused beside
`:table`, and a mounted function called from two tables is refused.

```clojure
(defn ^:mount thrice [^u32 x]
  (+% x x x))

(defcircuit tripled [^:secret ^u32 a]
  (publish (thrice a)))

;; run (tripled 5)
;=> (as u32 15)
```

### `:protocol`

`^{:protocol :args}`, `^{:protocol :pair}`

`:protocol` chooses how a table answers its calls, and it needs `^:table` or `^:mount` beside it.
`:args` answers on two services, one for the arguments and one for the result, and `:pair` answers
on one service that carries a call's input and output in turn, the protocol of Hekate's Keccak
chiplet.

```clojure
(defn ^:table ^{:protocol :pair} spin [^[u32 2] v]
  (loop [r 0, s v]
    (if (< r 3)
      (recur (inc r) [(rotl (s 1) 1) (s 0)])
      s)))

(defcircuit spun [^:secret ^[u32 2] v]
  (publish (spin v)))

;; run (spun [1 2])
;=> [(as u32 8) (as u32 2)]
```

## Natives

### `defnative`

`(defnative name [params] -> type {:rust path})`

`defnative` binds a function to a table written in Rust, which `hkc` links. The evaluator runs the
Rust code on a call, and the compiled circuit attaches the Rust table and reaches it over its own
bus. The signature's widths must match the table's, and heka-std binds Hekate's Keccak chiplet this
way.

```clojure
(defnative f1600 [^[u64 25] state] -> [u64 25]
  {:rust heka_std::keccak::F1600})

(defcircuit permute [^:secret ^[u64 25] state]
  (publish (first (f1600 state))))

;; run (permute (vec (repeat 25 0)))
;=> (as u64 17376452488221285863)
```

The first lane of Keccak-f[1600] on the zero state is `0xF1258F7940E1DDE7`.

### `native`

`(native path [param-types] result-type)`

`native` gives the function bound to the Rust table at `path`, and `defnative` expands to a `def` of
it.

```clojure
(macroexpand-1 '(defnative f1600 [^[u64 25] state] -> [u64 25] {:rust heka_std::keccak::F1600}))
;=> (def f1600 (heka.core/native (quote heka_std::keccak::F1600) [[u64 25]] [u64 25]))
```