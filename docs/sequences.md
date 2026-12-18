# Sequences

Heka carries Clojure's library of sequences, maps and sets for collections whose shape the program
knows while it compiles. A circuit builds its structure with it: the lists of rounds, the tables of
constants and the vectors of words it passes between functions. Each entry gives one sentence and an
example, and says where Heka departs from Clojure.

```clojure
(ns guide.sequences)
```

## Reading a sequence

### `seq`

`(seq coll)` gives the items of a collection as a list, or `nil` when there are none.

```clojure
[(seq [1 2]) (seq [])]
;=> [(1 2) nil]
```

### `first`

`(first coll)` gives the first item, or `nil` for an empty collection.

```clojure
(first [10 20 30])
;=> 10
```

### `second`

`(second coll)` gives the second item.

```clojure
(second [10 20 30])
;=> 20
```

### `last`

`(last coll)` gives the last item.

```clojure
(last [10 20 30])
;=> 30
```

### `rest`

`(rest coll)` gives every item after the first, an empty list when there are none.

```clojure
[(rest [10 20 30]) (rest [10])]
;=> [(20 30) ()]
```

### `next`

`(next coll)` gives every item after the first, `nil` when there are none.

```clojure
[(next [10 20 30]) (next [10])]
;=> [(20 30) nil]
```

### `butlast`

`(butlast coll)` gives every item but the last.

```clojure
(butlast [10 20 30])
;=> (10 20)
```

### `nth`

`(nth coll i)` gives the item at position `i`, counting from 0.

```clojure
(nth [10 20 30] 2)
;=> 30
```

### `count`

`(count coll)` gives the number of items.

```clojure
[(count [10 20 30]) (count {:a 1})]
;=> [3 1]
```

### `empty?`

`(empty? coll)` tells whether a collection has no items.

```clojure
[(empty? []) (empty? [1])]
;=> [true false]
```

## Building collections

### `list`

`(list x ...)` gives a list of its arguments.

```clojure
(list 1 2 3)
;=> (1 2 3)
```

### `vector`

`(vector x ...)` gives a vector of its arguments.

```clojure
(vector 1 2 3)
;=> [1 2 3]
```

### `vec`

`(vec coll)` gives the items of a collection as a vector.

```clojure
(vec (list 1 2 3))
;=> [1 2 3]
```

### `hash-map`

`(hash-map key value ...)` gives a map of its pairs of arguments.

```clojure
(hash-map :a 1 :b 2)
;=> {:a 1 :b 2}
```

### `hash-set`

`(hash-set x ...)` gives a set of its arguments.

```clojure
(contains? (hash-set 1 2 3) 2)
;=> true
```

### `set`

`(set coll)` gives the items of a collection as a set.

```clojure
(count (set [1 1 2]))
;=> 2
```

### `cons`

`(cons x coll)` gives a list with `x` before the items of `coll`.

```clojure
(cons 0 [1 2])
;=> (0 1 2)
```

### `conj`

`(conj coll x ...)` adds items where the collection grows fastest: a vector at the end, a list at
the front.

```clojure
[(conj [1 2] 3) (conj (list 1 2) 0)]
;=> [[1 2 3] (0 1 2)]
```

### `into`

`(into to from)` adds the items of `from` to the collection `to`, as `conj` adds them.

```clojure
(into [1] (list 2 3))
;=> [1 2 3]
```

### `range`

`(range end)`, `(range start end)`, `(range start end step)` gives integers from `start`, 0 when
left out, up to `end` excluded. Its arguments must be static integers, and no range is infinite.

```clojure
[(range 4) (range 2 10 3)]
;=> [(0 1 2 3) (2 5 8)]
```

### `repeat`

`(repeat n x)` gives `n` copies of `x`, and the count is required.

```clojure
(repeat 3 :x)
;=> (:x :x :x)
```

## Transforming

### `map`

`(map f coll ...)` gives `f` applied to each item, or to the items at each position of several
collections, as a list. Heka builds the whole list at once, where Clojure's `map` is lazy.

```clojure
[(map inc [1 2 3]) (map + [1 2] [10 20])]
;=> [(2 3 4) (11 22)]
```

### `mapv`

`(mapv f coll ...)` is `map` giving a vector.

```clojure
(mapv inc [1 2 3])
;=> [2 3 4]
```

### `map-indexed`

`(map-indexed f coll)` gives `f` applied to each position and item.

```clojure
(map-indexed vector [:a :b])
;=> ([0 :a] [1 :b])
```

### `mapcat`

`(mapcat f coll)` applies `f` to each item and joins the results.

```clojure
(mapcat (fn [x] [x x]) [1 2])
;=> (1 1 2 2)
```

### `filter`

`(filter pred coll)` keeps the items for which `pred` holds.

```clojure
(filter (fn [x] (< x 3)) [1 2 3 4])
;=> (1 2)
```

### `filterv`

`(filterv pred coll)` is `filter` giving a vector.

```clojure
(filterv (fn [x] (< x 3)) [1 2 3 4])
;=> [1 2]
```

### `remove`

`(remove pred coll)` drops the items for which `pred` holds.

```clojure
(remove (fn [x] (< x 3)) [1 2 3 4])
;=> (3 4)
```

### `reduce`

`(reduce f coll)`, `(reduce f init coll)` combines the items from the left with `f`, starting from
`init` or the first item.

```clojure
[(reduce + [1 2 3]) (reduce conj [] (list 1 2))]
;=> [6 [1 2]]
```

### `take`

`(take n coll)` gives the first `n` items, and `n` must be static.

```clojure
(take 2 [1 2 3])
;=> (1 2)
```

### `drop`

`(drop n coll)` gives the items after the first `n`.

```clojure
(drop 2 [1 2 3])
;=> (3)
```

### `take-while`

`(take-while pred coll)` gives the items before the first one `pred` fails.

```clojure
(take-while (fn [x] (< x 3)) [1 2 3 1])
;=> (1 2)
```

### `drop-while`

`(drop-while pred coll)` gives the items from the first one `pred` fails.

```clojure
(drop-while (fn [x] (< x 3)) [1 2 3 1])
;=> (3 1)
```

### `reverse`

`(reverse coll)` gives the items in reverse order.

```clojure
(reverse [1 2 3])
;=> (3 2 1)
```

### `partition`

`(partition n coll)` cuts the items into groups of `n` and drops a short last group.

```clojure
(partition 2 [1 2 3 4 5])
;=> ((1 2) (3 4))
```

### `interleave`

`(interleave a b ...)` takes one item from each collection in turn.

```clojure
(interleave [1 2] [:a :b])
;=> (1 :a 2 :b)
```

### `zipmap`

`(zipmap keys values)` pairs keys with values in a map.

```clojure
(zipmap [:a :b] [1 2])
;=> {:a 1 :b 2}
```

## Functions

### `apply`

`(apply f x ... coll)` calls `f` with the items of `coll` as its last arguments.

```clojure
(apply + 1 [2 3])
;=> 6
```

### `every?`

`(every? pred coll)` tells whether `pred` holds for every item.

```clojure
[(every? (fn [x] (< x 5)) [1 2]) (every? (fn [x] (< x 5)) [1 9])]
;=> [true false]
```

### `some`

`(some pred coll)` gives the first result of `pred` that holds, or `nil`, and a result that is a
number must be a bit, as in any test.

```clojure
[(some (fn [x] (< 1 x)) [1 2 3]) (some (fn [x] (< 5 x)) [1 2 3])]
;=> [true nil]
```

### `identity`

`(identity x)` gives `x`.

```clojure
(identity :same)
;=> :same
```

### `comp`

`(comp f g ...)` gives the function that applies the last function first.

```clojure
((comp inc (fn [x] (* 2 x))) 5)
;=> 11
```

### `partial`

`(partial f x ...)` gives `f` with its first arguments fixed.

```clojure
((partial + 10) 5)
;=> 15
```

### `constantly`

`(constantly x)` gives a function that returns `x` whatever its arguments.

```clojure
((constantly 7) 1 2)
;=> 7
```

## Maps

### `get`

`(get coll key)`, `(get coll key default)` gives the value at a key or position, else `default` or
`nil`.

```clojure
[(get {:a 1} :a) (get {:a 1} :b 0) (get [10 20] 1)]
;=> [1 0 20]
```

### `get-in`

`(get-in coll path)` follows a vector of keys into nested collections.

```clojure
(get-in {:note {:value 100}} [:note :value])
;=> 100
```

### `assoc`

`(assoc coll key value ...)` gives the collection with values set at keys, or at positions of a
vector.

```clojure
[(assoc {:a 1} :b 2) (assoc [1 2] 0 9)]
;=> [{:a 1 :b 2} [9 2]]
```

### `assoc-in`

`(assoc-in coll path value)` sets a value at a path of keys.

```clojure
(assoc-in {:note {:value 100}} [:note :value] 70)
;=> {:note {:value 70}}
```

### `update`

`(update coll key f arg ...)` gives the collection with `f` applied to the value at a key.

```clojure
(update {:value 100} :value - 30)
;=> {:value 70}
```

### `update-in`

`(update-in coll path f arg ...)` applies `f` to the value at a path of keys.

```clojure
(update-in {:note {:value 100}} [:note :value] + 5)
;=> {:note {:value 105}}
```

### `dissoc`

`(dissoc map key ...)` gives the map without the keys.

```clojure
(dissoc {:a 1 :b 2} :a)
;=> {:b 2}
```

### `keys`

`(keys map)` gives the keys of a map.

```clojure
(keys {:a 1 :b 2})
;=> (:a :b)
```

### `vals`

`(vals map)` gives the values of a map.

```clojure
(vals {:a 1 :b 2})
;=> (1 2)
```

### `merge`

`(merge map ...)` joins maps, and a later map's value wins at a shared key.

```clojure
(merge {:a 1 :b 2} {:b 3})
;=> {:a 1 :b 3}
```

### `contains?`

`(contains? coll key)` tells whether a map or a set holds a key, or a vector a position.

```clojure
[(contains? {:a 1} :a) (contains? [10 20] 2)]
;=> [true false]
```

## Names and strings

### `str`

`(str x ...)` joins the printed forms of its arguments into one string, and `nil` adds nothing.

```clojure
(str "fee:" 2 nil :usd)
;=> "fee:2:usd"
```

### `symbol`

`(symbol name)` gives the symbol of a string.

```clojure
(symbol "alice")
;=> alice
```

### `keyword`

`(keyword name)` gives the keyword of a string.

```clojure
(keyword "owner")
;=> :owner
```

### `name`

`(name x)` gives the name of a keyword or a symbol as a string.

```clojure
(name :owner)
;=> "owner"
```

### `utf8`

`(utf8 s)` gives the UTF-8 bytes of a string as `[u8 n]`, `n` its length in bytes.

```clojure
(utf8 "Heka")
;=> [(as u8 72) (as u8 101) (as u8 107) (as u8 97)]
```

### `hex`

`(hex s)` gives the bytes a string spells in hex, two digits a byte in either case, as `[u8 n]`.

```clojure
(hex "00Ff")
;=> [(as u8 0) (as u8 255)]

(hex "abc")
;! error: `hex` reads two digits a byte, and its string holds 3 characters

(hex "0g")
;! error: `hex` reads hex digits alone, and its string holds 'g' at offset 1
```

## Predicates

Each predicate gives a bit.

### `nil?`

`(nil? x)` tells whether `x` is `nil`.

```clojure
[(nil? nil) (nil? false)]
;=> [true false]
```

### `some?`

`(some? x)` tells whether `x` is anything but `nil`.

```clojure
[(some? false) (some? nil)]
;=> [true false]
```

### `true?`

`(true? x)` tells whether `x` is `true`.

```clojure
[(true? true) (true? 1)]
;=> [true false]
```

### `false?`

`(false? x)` tells whether `x` is `false`.

```clojure
[(false? false) (false? nil)]
;=> [true false]
```

### `string?`

`(string? x)` tells whether `x` is a string.

```clojure
[(string? "a") (string? :a)]
;=> [true false]
```

### `keyword?`

`(keyword? x)` tells whether `x` is a keyword.

```clojure
[(keyword? :a) (keyword? "a")]
;=> [true false]
```

### `symbol?`

`(symbol? x)` tells whether `x` is a symbol.

```clojure
[(symbol? 'a) (symbol? :a)]
;=> [true false]
```

### `list?`

`(list? x)` tells whether `x` is a list.

```clojure
[(list? '(1)) (list? [1])]
;=> [true false]
```

### `vector?`

`(vector? x)` tells whether `x` is a vector.

```clojure
[(vector? [1]) (vector? '(1))]
;=> [true false]
```

### `map?`

`(map? x)` tells whether `x` is a map.

```clojure
[(map? {:a 1}) (map? [1])]
;=> [true false]
```

### `set?`

`(set? x)` tells whether `x` is a set.

```clojure
[(set? #{1}) (set? [1])]
;=> [true false]
```

### `seq?`

`(seq? x)` tells whether `x` is a list, the sequence the library's functions give.

```clojure
[(seq? (map inc [1])) (seq? [1])]
;=> [true false]
```

### `sequential?`

`(sequential? x)` tells whether `x` keeps its items in order, a list or a vector.

```clojure
[(sequential? [1]) (sequential? #{1})]
;=> [true false]
```

### `coll?`

`(coll? x)` tells whether `x` is a collection.

```clojure
[(coll? #{1}) (coll? 1)]
;=> [true false]
```

### `fn?`

`(fn? x)` tells whether `x` is a function.

```clojure
[(fn? inc) (fn? :a)]
;=> [true false]
```