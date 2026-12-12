import AllFibers
import Mathlib.Data.Finset.Sort

/-! CLI for the verified functions. The parser and formatting are outside the theorem statements. -/

open Abundancy

def positiveNat (s : String) : IO ℕ := do
  let some n := s.toNat? | throw (IO.userError "expected a positive natural number")
  if n = 0 then throw (IO.userError "expected a positive natural number")
  return n

def parseRatio (a b : String) : IO ℚ := do
  let some m := a.toInt? | throw (IO.userError "expected an integer numerator")
  return (m : ℚ) / (← positiveNat b)

def render (x : ℚ) : String :=
  match recover x with
  | none => "none"
  | some n => toString n

def fiberLine (d : ℕ) : String :=
  let entries := (fiber d).sort (· ≤ ·)
  if entries.isEmpty then "none"
  else String.intercalate " " (entries.map toString)

def forLines (f : String → IO String) : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    IO.println (← f line.trimAscii.toString)

def main (args : List String) : IO Unit := do
  match args with
  | ["--fiber", d] => IO.println (fiberLine (← positiveNat d))
  | ["--count", d] => IO.println (fiberCount (← positiveNat d))
  | ["--range", bound] =>
    let limit ← positiveNat bound
    for d in [1:limit+1] do
      if admissible d then IO.println d
  | ["--fibers"] =>
    forLines fun s ↦ do return fiberLine (← positiveNat s)
  | ["--inventory"] =>
    forLines fun s ↦ do
      let d ← positiveNat s
      return s!"{d} {admissible d} {fiberCount d} {fiberLine d}"
  | [a, b] =>
    let x ← parseRatio a b
    if 0 < x then
      let e := coords x
      let primes := (e.support.image fun p : Nat.Primes ↦ p.val).sort (· ≤ ·)
      let ps := primes.map fun p ↦ (p, if h : p.Prime then e ⟨p, h⟩ else 0)
      IO.println s!"(prime, exponent) = {repr ps}"
    IO.println s!"squarefree preimage = {render x}"
  | ["--batch"] =>
    forLines fun line ↦ do
      let [a, b] := line.splitOn " "
        | throw (IO.userError "expected one space between the two integers")
      return render (← parseRatio a b)
  | _ =>
    throw (IO.userError "Use NUM DEN, --batch, --fiber d, --count d, --fibers or --range N")
