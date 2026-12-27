import Std

/- Independent finite check for Lemma 4. All indices into arrays are
   zero based. Enumerate multiplicities of counts (largest downwards),
   then residual positions as subsets, and merge the two interval lists.
   No reduction of the mathematical allocation problem is assumed by Lean.
   This is a proof of the Boolean computation only. -/
namespace Four

abbrev V := List Rat
abbrev N := List Nat
abbrev Interval := Rat × Rat

def q : Rat := 33/25
def t : Rat := 12499/100000
def y := 1+t

-- For j = 7,6,...,0 choose a multiplicity, checking the strict budget.
-- Total heads ≤ 8 and each count ≤ 7, checked by guard in 'verify'.
def vectors : Nat → Rat → List N
  | 0, _ => [[]]
  | j+1, budget => (List.range 9).flatMap fun (r : Nat) =>
    let cost := (r : Rat) * t * q^j
    if cost ≥ budget then [] else
      (vectors j (budget-cost)).map fun xs => List.replicate r j ++ xs

def subsets : N → List N
  | [] => [[]]
  | x::xs =>
    let l := subsets xs
    l ++ l.map (x :: ·)

def sorted (xs : V) : V := xs.mergeSort fun a b => decide (a ≥ b)

def values (m : N) (z : V) : V :=
  sorted ((m.zip z).flatMap fun (n, h) => (List.range n).map fun j => h/q^(j+1))

def mass (z : V) (idx : N) := (idx.map fun i => z[i]!).sum

-- Return true if an admissible order cannot be ruled out.
-- Fuel exhaustion is a possible order, hence conservative.
def merge (w : Interval) : Nat → List Interval → List Interval →
    Rat → Interval → Interval → Bool
  | 0, _, _, _, _, _ => true
  | k+1, own, heavy, last, x, z =>
    let lower := max (own.headD (0,0)).1 (heavy.headD w).1
    let place (h : Interval) (r s : Interval) (cont : Rat → Interval → Bool) :=
      let upper := min last h.2
      decide (r.1 ≤ s.2 ∧ lower ≤ upper) &&
        cont upper (r.1 + lower, r.2 + upper)
    let stop := heavy.isEmpty && decide (x.2 ≥ z.1 ∧ min x.2 z.2 + w.2 > y)
    let hnext := match heavy with
      | [] => false
      | h::hs => place h z x fun v z' => merge w k own hs v x z'
    let snext := match own with
      | [] => false
      | h::hs => place h x z fun v x' => merge w k hs heavy v x' z
    stop || hnext || snext

def named (m h : N) (a b : V) (bound : Rat) : Bool :=
  (m == [5] && h == [1,3,4]) ||
  (((m == [6,0] && h == [1,3,4,5]) ||
    (m == [6,1] && h == [2,3,4,5,6])) &&
      decide (a[0]! > 815/1000 ∧ b[0]! < 85/100 ∧ a[1]! > 154/1000 ∧
        b[1]! < 19/100 ∧ bound < y+15/1000))

def closed (m : N) (l r : V) : Bool :=
  let a := sorted l
  let b := sorted r
  let lo := values m l
  let hi := values m r
  let f := lo.length - 1
  let w : Interval := (lo[f]!, hi[f]!)
  let middle := (List.range f).drop 3
  let leaders := List.range 3
  let choices := leaders.flatMap fun i => (subsets middle).map (i :: ·)
  choices.all fun h =>
    let bound := mass hi h + w.2
    if bound ≤ y || mass lo h > 1 then true else
    let prefixFails := choices.all fun p =>
      p.any h.contains || mass lo p > 1+1/1000000 || mass hi p + w.2 ≤ y
    let H := h.map fun j => (lo[j]!, hi[j]! + w.2 - t)
    prefixFails && (named m (h ++ [f]) a b bound ||
      !merge w (m.length + H.length + 1) (a.zip b) H 1 (0,0) (0,0))

-- On exhaustion of the subdivision budget, report failure.
def cover (m : N) : Nat → V → V → Bool
  | 0, _, _ => false
  | d+1, l, r =>
    if l.sum > 1 then true else
    let b := l.zipWith (fun x u => min u (1-l.sum+x)) r
    if closed m l b then true else
    let width := fun i => b[i]! - l[i]!
    let j := (List.range l.length).foldl (fun i h => if width h > width i then h else i) 0
    let v := (b[j]!+l[j]!)/2
    cover m d (l.set j v) b && cover m d l (b.set j v)

def verify : Bool :=
  let roots := (vectors 8 1).filter fun m => 4 ≤ m.sum
  decide (9*t ≥ 1 ∧ t*q^8 ≥ 1) && roots.length == 138 &&
    roots.all fun m => m.sum ≤ 10 && cover m 21 (m.map fun j => t*q^j) (m.map fun _ => 1)

theorem finite_check : verify = true := by native_decide
#print axioms Four.finite_check
end Four
