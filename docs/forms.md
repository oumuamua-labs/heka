# Forms

The forms on this page give a Heka program its structure: they name values, branch, loop, define
functions and write macros. Most are special forms the compiler knows by name or macros of the
prelude that expand into them. Each entry gives the shape of a call, its meaning, what it costs in a
circuit when it costs anything, and an example that runs.

```clojure
(ns guide.forms)
```

## Names

### `def`

`(def name value)`, `(def name "doc" value)`

`def` binds a name in the current namespace to the value of a form, computed once when the file
loads. A docstring may sit between the name and the value.

```clojure
(def fee 2)

(def total "The value of the note." 100)

(- total fee)
;=> 98
```

### `:private`

`(def ^:private name value)`

`:private` keeps a definition inside its namespace, and a reference from any other namespace is
refused. `defn-` puts the same flag on a function.

```clojure
(def ^:private salt 7)
```

### `ns`

`(ns name (:require spec ...))`

`ns` opens every file and names its namespace, and the namespace `app.payment` lives in
`hk/app/payment.hk`. Each spec of `:require` loads another namespace, written `a.b`, `[a.b]` or
`[a.b :as alias]`, and `alias/name` then reaches its public names. `ns` must be the first form of
its file.

```clojure
(ns guide.forms.other
  (:require [guide.forms :as forms]))

forms/fee
;=> 2

forms/salt
;! error: `guide.forms/salt` is private to `guide.forms`
```

```clojure
(ns guide.forms)
```

### `let`

`(let [name value ...] body ...)`

`let` names values for the forms in its body, and each binding reads the ones before it. A binding
may destructure its value. A vector pattern takes items by position, with `& name` for the rest and
`:as name` for the whole, and a map pattern takes keys, with `:keys` to bind keywords by their names
and `:or` for defaults.

```clojure
(let [[a b & more] [100 30 70 5]
      {:keys [owner value] :or {value 0}} {:owner :bob}]
  [a b more owner value])
;=> [100 30 (70 5) :bob 0]
```

### `do`

`(do form ...)`

`do` runs its forms in order and gives the value of the last.

```clojure
(do (assert (= (+ 1 1) 2)) :checked)
;=> :checked
```

### `fn`

`(fn [params] body ...)`, `(fn name [params] body ...)`

`fn` makes a function, which closes over the names in scope where it is written. A parameter after
`&` collects the remaining arguments, and an optional name lets the function call itself.

```clojure
((fn [x & more] [x more]) 1 2 3)
;=> [1 (2 3)]

((fn sum-to [n] (if (= n 0) 0 (+ n (sum-to (- n 1))))) 4)
;=> 10
```

## Branches

### `if`

`(if test then)`, `(if test then else)`

`if` runs `then` when its test holds and `else`, or gives `nil`, when it fails. A number in a test
must be a bit, and any other static value keeps Clojure's truth, where only `nil` and `false` fail.
On a static test the compiler keeps the one branch it picks. On a witness bit `if` selects between
both branches, which it evaluates in full, and the circuit is the same whatever the secret is. A
table call or a checked operation under a witness test is refused.

```clojure
[(if :ready :yes :no) (if nil :yes :no)]
;=> [:yes :no]

(if 0 :yes :no)
;! error: number in a condition must be a bit, got static integer

(defcircuit pick [^:secret ^bit c ^:secret ^u8 a ^:secret ^u8 b]
  (publish (if c a b)))

;; run (pick true 7 9)
;=> (as u8 7)
```

### `if-not`

`(if-not test then else)`

`if-not` is `if` with its branches swapped.

```clojure
(if-not (= 1 2) :differ :same)
;=> :differ
```

### `when`

`(when test body ...)`

`when` runs its body when the test holds and gives `nil` when it fails.

```clojure
[(when true :ran) (when false :ran)]
;=> [:ran nil]
```

### `when-not`

`(when-not test body ...)`

`when-not` runs its body when the test fails.

```clojure
(when-not false :ran)
;=> :ran
```

### `cond`

`(cond test expr ...)`

`cond` tries its tests in order and gives the expression after the first one that holds, or `nil`
when none does. A last test of `:else` always holds.

```clojure
(defn size [n]
  (cond
    (< n 10) :small
    (< n 100) :medium
    :else :large))

(map size [5 50 500])
;=> (:small :medium :large)
```

### `case`

`(case value constant expr ... default)`

`case` compares a value with constants and gives the expression after the one it equals, and a list
of constants matches any of them. Without a default, a value no constant matches fails an assertion.

```clojure
(defn kind [op]
  (case op
    (0 1) :load
    2 :store
    :other))

(map kind [1 2 3])
;=> (:load :store :other)
```

## Loops

### `loop`

`(loop [name init ...] body)`

`loop` binds names like `let` and runs its body, and a `recur` in the body runs it again on new
values. A loop whose bindings stay static runs while the program compiles. A binding is witness when
its annotation names a type or a witness value reaches it, and a loop with a witness binding becomes
a table: each pass is a row, each witness binding a column of state, and the loop's value is the
state on its last row. The number of passes must be static.

```clojure
(defcircuit fib []
  (loop [i 0, ^u32 a 0, ^u32 b 1]
    (if (< i 10)
      (recur (inc i) b (+% a b))
      (publish b))))

;; run (fib)
;=> (as u32 89)
```

Ten passes and the row the loop exits on fill 11 rows of the table.

```text report
guide.forms/fib: 11 rows of 16
```

Heka's test suite proves the same loop with `n` as a static parameter, in
`hkc/tests/programs/app/fib.hk`.

### `recur`

`(recur value ...)`

`recur` hands new values to the bindings of the enclosing `loop` or `fn` and runs it again. It must
be the last thing its branch does, and to a `fn` it takes static values alone.

```clojure
(loop [n 4, acc 1]
  (if (= n 0)
    acc
    (recur (dec n) (* acc n))))
;=> 24
```

### `for`

`(for [name coll ...] body)`

`for` runs its body once for each item of a static collection and gives the results as a sequence,
and several bindings nest. `:when test` skips an item, `:while test` stops at the first item that
fails it, and `:let [...]` names values for the clauses after it. In a circuit every pass lands in
the same row, side by side.

```clojure
(for [x [1 2 3]
      y [10 20]
      :let [s (+ x y)]
      :when (< s 22)]
  s)
;=> (11 21 12 13)

(for [x [1 2 3 4] :while (< x 3)] x)
;=> (1 2)
```

## Threading

### `->`

`(-> value form ...)`

`->` passes a value through forms as their first argument, which reads a chain of steps in the order
they run.

```clojure
(-> 100 (- 30) (* 2))
;=> 140
```

### `->>`

`(->> value form ...)`

`->>` passes the value as the last argument instead, the place sequence functions take their
collection.

```clojure
(->> [1 2 3] (map inc) (reduce +))
;=> 9
```

## Functions and macros

### `defn`

`(defn name "doc" {meta} [params] body ...)`

`defn` defines a function, with an optional docstring and an optional map of metadata. A call
inlines the function's body into the caller, and a function costs what its body costs at each call.
[Tables](tables.md) covers `^:table`, which gives a function a table of its own instead.

```clojure
(defn double [x]
  (* 2 x))

(double 21)
;=> 42
```

### `defn-`

`(defn- name [params] body ...)`

`defn-` defines a function like `defn` and marks it `:private`.

```clojure
(defn- bump [x]
  (+ x 1))

(bump 1)
;=> 2
```

### `defmacro`

`(defmacro name [params] body ...)`

`defmacro` defines a macro, a function that runs while the program compiles. It receives its
arguments as trees, without evaluating them, and returns the tree that replaces its call.

```clojure
(defmacro unless [test & body]
  `(if ~test nil (do ~@body)))

(unless false :ran)
;=> :ran
```

### `quote`

`(quote form)`, `'form`

`quote` gives its form back as data without evaluating it.

```clojure
[(quote (+ 1 2)) '(+ 1 2)]
;=> [(+ 1 2) (+ 1 2)]
```

### `syntax-quote`

`` `form ``

A syntax quote writes a template. It gives its form back as data like `quote`, writes each symbol
with its namespace, and lets `~` and `~@` put values into the form.

```clojure
`(fee ~(+ 1 1))
;=> (guide.forms/fee 2)
```

### `unquote`

`~form`

Inside a syntax quote, `~` evaluates its form and puts the value in its place.

```clojure
(let [n 3]
  `[n ~n])
;=> [guide.forms/n 3]
```

### `unquote-splicing`

`~@form`

Inside a syntax quote, `~@` evaluates a sequence and puts its items in its place, one after another.

```clojure
(let [xs [1 2]]
  `(+ ~@xs 3))
;=> (heka.core/+ 1 2 3)
```

### `gensym`

`(gensym)`, `(gensym prefix)`

`gensym` makes a fresh symbol that no other code uses, for the names a macro introduces into the
code it writes.

```clojure
(symbol? (gensym "tmp"))
;=> true
```

### `macroexpand-1`

`(macroexpand-1 form)`

`macroexpand-1` expands the macro at the head of a form once and gives the result.

```clojure
(macroexpand-1 '(-> ready (when (go))))
;=> (when ready (go))
```

### `macroexpand`

`(macroexpand form)`

`macroexpand` expands the head of a form until it is no longer a macro.

```clojure
(macroexpand '(-> ready (when (go))))
;=> (if ready (do (go)))
```

### `comment`

`(comment form ...)`

`comment` ignores its forms and gives `nil`, which keeps code out of a program without deleting it.

```clojure
(comment (this is never run))
;=> nil
```