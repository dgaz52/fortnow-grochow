module

public import PlanarHom.Complexity
public import Mathlib.Data.List.Lex

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Fortnow–Grochow Canonization: Core Definitions

Faithful formalization of the relativized complexity classes `P^A`, `FP^A`, `NP^A`,
the shortlex order on finite binary strings `Σ* = List Bool`, and the four
Fortnow–Grochow / Blass–Gurevich equivalence-relation classes `PEq^A`, `Ker^A`,
`CF^A`, and `LexEq^A`.

The computational model is `PlanarHom.Complexity.OracleTM2`, a concrete finite-control
multi-stack Turing transducer with explicit bit-costed oracle queries extending
Mathlib's `Turing.FinTM2`.
-/

namespace Mathproof.FortnowGrochow

open PlanarHom.Complexity

/-- Finite binary strings `Σ* = {0, 1}*`, with `false = 0` and `true = 1`. -/
abbrev Bits := PlanarHom.Complexity.Bits

/-- A decision oracle `A ⊆ Σ*`, represented by its indicator function `Σ* → Bool`. -/
abbrev Oracle := Bits → Bool

/-- The empty oracle `∅ ⊆ Σ*`. -/
def emptyOracle : Oracle := fun _ => false

/-- Bit-oracle lift: on query `q ∈ Σ*`, return the single Boolean bit `[A q]`. -/
def bitOracle (A : Oracle) : Bits → Bits := fun q => [A q]

/-- Relativized polynomial-time computable functions `FP^A`: total functions `Σ* → Σ*`
computed by a deterministic bit-costed `OracleTM2` in polynomial time with bit-oracle `A`. -/
def InFPO (A : Oracle) (f : Bits → Bits) : Prop :=
  TuringReduces f (bitOracle A)

/-- Relativized deterministic polynomial-time decidability `L ∈ P^A`. -/
def InPO (A : Oracle) (L : Set Bits) : Prop :=
  ∃ d : Bits → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ InFPO A (fun x => [d x])

/-- The complexity class `P^A`. -/
def PO (A : Oracle) : Set (Set Bits) := { L | InPO A L }

/-- Unary length code `v(m) = 1^m 0 ∈ Σ^{m+1}`. -/
def unary (m : ℕ) : Bits := List.replicate m true ++ [false]

/-- Standard self-delimiting pairing `⟨x, y⟩ = 1^{|x|} 0 x y`. -/
def pairCode (x y : Bits) : Bits := unary x.length ++ x ++ y

/-- Relativized nondeterministic polynomial-time decidability `L ∈ NP^A` via a
deterministic polynomial-time oracle witness verifier and a polynomial witness length bound. -/
def InNPO (A : Oracle) (L : Set Bits) : Prop :=
  ∃ (p : Polynomial ℕ) (V : Bits → Bool),
    InFPO A (fun z => [V z]) ∧
    ∀ x, x ∈ L ↔ ∃ w : Bits, w.length ≤ p.eval x.length ∧ V (pairCode x w) = true

/-- The complexity class `NP^A`. -/
def NPO (A : Oracle) : Set (Set Bits) := { L | InNPO A L }

/-- Strict shortlex order on `Σ*`: shorter strings come first; equal-length strings are
ordered lexicographically with `false < true` (`0 < 1`). -/
def slexLt (u v : Bits) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ List.Lex (· < ·) u v)

/-- Non-strict shortlex order `u ≤_slex v`. -/
def slexLe (u v : Bits) : Prop :=
  u = v ∨ slexLt u v

/-- Decidable Boolean version of lexicographic comparison on equal-length bitstrings. -/
def lexLtBool : Bits → Bits → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLtBool as bs else (!a && b)

/-- Decidable Boolean version of `slexLt`. -/
def slexLtBool (u v : Bits) : Bool :=
  decide (u.length < v.length) || (decide (u.length = v.length) && lexLtBool u v)

/-- `PEq^A`: equivalence relations on `Σ*` whose pair language `{⟨x, y⟩ : R x y}` lies in `P^A`. -/
def PEqO (A : Oracle) : Set (Bits → Bits → Prop) :=
  { R | Equivalence R ∧ { z | ∃ x y, z = pairCode x y ∧ R x y } ∈ PO A }

/-- `Ker^A = Ker(FP^A)`: equivalence relations admitting a complete invariant `f ∈ FP^A`. -/
def KerO (A : Oracle) : Set (Bits → Bits → Prop) :=
  { R | Equivalence R ∧ ∃ f : Bits → Bits, InFPO A f ∧ ∀ x y, R x y ↔ f x = f y }

/-- `CF^A = CF(FP^A)`: equivalence relations admitting a canonical form `c ∈ FP^A`. -/
def CFO (A : Oracle) : Set (Bits → Bits → Prop) :=
  { R | Equivalence R ∧ ∃ c : Bits → Bits, InFPO A c ∧
    (∀ x, R x (c x)) ∧ (∀ x y, R x y → c x = c y) }

/-- `LexEq^A = LexEq(FP^A)`: equivalence relations whose shortlex-first canonical form
lies in `FP^A`. -/
def LexEqO (A : Oracle) : Set (Bits → Bits → Prop) :=
  { R | Equivalence R ∧ ∃ c : Bits → Bits, InFPO A c ∧
    ∀ x, R x (c x) ∧ ∀ y, R x y → slexLe (c x) y }

/-- Unrelativized complexity classes (specialization to the empty oracle `∅`). -/
abbrev P : Set (Set Bits) := PO emptyOracle
abbrev NP : Set (Set Bits) := NPO emptyOracle
abbrev PEq : Set (Bits → Bits → Prop) := PEqO emptyOracle
abbrev Ker : Set (Bits → Bits → Prop) := KerO emptyOracle
abbrev CF : Set (Bits → Bits → Prop) := CFO emptyOracle
abbrev LexEq : Set (Bits → Bits → Prop) := LexEqO emptyOracle

end Mathproof.FortnowGrochow
