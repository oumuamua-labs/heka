# Reading Heka

Heka is written in Lisp syntax, the syntax of Clojure, and this page teaches a reader who has never
seen it to read a Heka program. It covers how a form reads as a tree, the literals that write data,
the collections, names, metadata and quoting. Every example on the page runs, and at its end the
payment in [Your first Heka program](payment.md) reads line by line.

## A form is a tree

A Heka file is a sequence of forms, and a form is either a single value or a list in parentheses. A
list puts its operation first and the arguments after it, and `(+ 1 2)` adds 1 and 2. Lists nest,
and a nested list is an argument that runs first.

```clojure
(ns guide.reading)

(+ 1 (* 2 3))
;=> 7
```

The first form, `ns`, names the file's namespace, and every Heka file opens with one. The second
form is the tree below, the one a parser builds from `1 + 2 * 3` in other languages. Lisp needs no
precedence rules, since the parentheses already draw the tree.

```text
(+ 1 (* 2 3))

  +
  ├── 1
  └── *
      ├── 2
      └── 3
```

A quote mark `'` in front of a form keeps it from running and gives back the tree itself, a list
whose items are values. A program and its syntax tree are one thing, and this is what lets a Lisp
build and change code with ordinary functions.

```clojure
'(+ 1 (* 2 3))
;=> (+ 1 (* 2 3))

(first '(+ 1 (* 2 3)))
;=> +

(last '(+ 1 (* 2 3)))
;=> (* 2 3)
```

## Literals

A literal writes a value directly, and each kind of value has a shape of its own.

| Literal | Example                    | What it is                                                    |
|:--------|:---------------------------|:--------------------------------------------------------------|
| integer | `42`, `0x2A`, `-7`         | a whole number, in decimal or in hex after `0x`               |
| boolean | `true`, `false`            | a truth value                                                 |
| nil     | `nil`                      | the absence of a value                                        |
| string  | `"Alice"`                  | text, with escapes such as `\n` and `\u{48}`                  |
| keyword | `:owner`                   | a name that stands for itself, the usual key of a map         |
| symbol  | `alice`                    | a name that refers to a value, written `'alice` to keep it a name |

```clojure
[42 0x2A -7]
;=> [42 42 -7]

[true false nil "Alice" :owner 'alice]
;=> [true false nil "Alice" :owner alice]
```

An integer written this way is exact, up to 128 bits and a sign, and known while the program
compiles. A circuit computes over typed values instead, words of a fixed width and field elements,
and `as` turns an integer into one. The printer writes a typed value as the `as` form that makes it
and a bit as `true` or `false`, and [Types](types.md) covers every type.

```clojure
(as u64 100)
;=> (as u64 100)
```

## Collections

Four collections hold other values, and their brackets tell them apart.

| Literal | Example                      | What it is                              |
|:--------|:-----------------------------|:----------------------------------------|
| vector  | `[1 2 3]`                    | values in order, reached by position    |
| map     | `{:owner :alice :value 100}` | keys, each paired with a value          |
| set     | `#{1 2 3}`                   | values without repeats                  |
| list    | `'(1 2 3)`                   | values in order, the shape code takes   |

Commas count as whitespace, and a semicolon starts a comment that runs to the end of its line.

```clojure
[1, 2, 3] ; the commas change nothing
;=> [1 2 3]
```

A vector reads like a function of its positions and a map like a function of its keys, and a keyword
reads like a function of a map, which is how the payment reads the fields of a note.

```clojure
([10 20 30] 1)
;=> 20

({:owner :alice :value 100} :value)
;=> 100

(:value {:owner :alice :value 100})
;=> 100
```

## Names

`def` gives a value a name, `defn` defines a function, and `let` names values for the forms inside
it. A function's parameters sit in a vector after its name, and `let` pairs each name with its value
in one vector.

```clojure
(def note 100)

(defn change [total payment]
  (- total payment))

(change note 30)
;=> 70

(let [payment 30
      left (- note payment)]
  [payment left])
;=> [30 70]
```

`fn` writes a function without a name, and `#(...)` is its short form, where `%` stands for the
argument.

```clojure
(map (fn [x] (* x x)) [1 2 3])
;=> (1 4 9)

(map #(* % %) [1 2 3])
;=> (1 4 9)
```

## Metadata

A caret `^` attaches metadata to the form after it, and the compiler reads it. `^:secret` keeps a
circuit parameter with the prover, and `^u64` gives the parameter its type. The circuit below
publishes twice its secret amount, and its run prints the value it publishes.

```clojure
(defcircuit twice [^:secret ^u64 amount]
  (publish (+ amount amount)))

;; run (twice 21)
;=> (as u64 42)
```

[Phases](phases.md) covers the phases of a parameter, and [Layout](layout.md) the metadata that
shapes a table.

## Quoting and macros

A macro receives its arguments as trees and returns a new tree, which Heka runs in place of the
call. A syntax quote `` ` `` writes such a tree as a template, `~` puts a computed value into it,
and `~@` puts in the items of a sequence. The template writes each symbol with its namespace,
`heka.core` for the prelude's names, which keeps a macro's names meaning the same wherever it
expands.

```clojure
(let [x 3]
  `(+ 1 ~x))
;=> (heka.core/+ 1 3)

(let [xs [2 3]]
  `(+ 1 ~@xs))
;=> (heka.core/+ 1 2 3)
```

[Forms](forms.md) covers `defmacro` and the macros of the prelude.