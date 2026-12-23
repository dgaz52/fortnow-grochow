module

public import Canonization.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Fortnow–Grochow Canonization: Self-Delimiting Encodings and Record Formats

Pure encoding, parsing, injectivity, disjointness, and length lemmas for:
- Unary length codes `v(m) = 1^m 0` (`unary`),
- Self-delimiting pairs `⟨x, y⟩ = v(|x|) x y` (`pairCode`),
- Headers `h(x, d) = v(|x|) x v(d)` (`header`),
- Anchor records `a(x, d) = 0 h(x, d) 0^{(|x|+2)^d}` (`anchor`),
- Witness records `b(x, d, w) = 1 h(x, d) w` (`witness`),
- Fixed-padding anchors and witnesses (`fixedAnchor`, `fixedWitness`),
- Bounded shortlex prefix queries `q(x, m, p) = h(x, m) p` (`prefixQuery`).
-/

namespace Mathproof.FortnowGrochow

/-! ## 1. Unary code `unary m = 1^m 0` -/

/-- Parse a leading unary-encoded natural number `1^m 0`, returning `(m, rest)`. -/
def parseUnary : Bits → Option (ℕ × Bits)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

@[simp] theorem unary_zero : unary 0 = [false] := rfl

@[simp] theorem unary_succ (m : ℕ) : unary (m + 1) = true :: unary m := by
  simp [unary, List.replicate_succ]

@[simp] theorem unary_length (m : ℕ) : (unary m).length = m + 1 := by
  simp [unary]

@[simp] theorem parseUnary_unary_append (m : ℕ) (rest : Bits) :
    parseUnary (unary m ++ rest) = some (m, rest) := by
  induction m with
  | zero => simp [parseUnary]
  | succ m ih => simp [unary_succ, parseUnary, ih]

theorem parseUnary_eq_some_iff (z : Bits) (m : ℕ) (rest : Bits) :
    parseUnary z = some (m, rest) ↔ z = unary m ++ rest := by
  constructor
  · intro h
    induction z generalizing m with
    | nil => simp [parseUnary] at h
    | cons b bs ih =>
      cases b with
      | false =>
        simp [parseUnary] at h
        rcases h with ⟨rfl, rfl⟩
        simp
      | true =>
        simp only [parseUnary, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨k, r⟩, hk, hpair⟩
        injection hpair with hm hrest
        subst hm
        subst hrest
        simp [unary_succ, ih k hk]
  · rintro rfl
    exact parseUnary_unary_append m rest

theorem unary_append_injective {m₁ m₂ : ℕ} {r₁ r₂ : Bits}
    (h : unary m₁ ++ r₁ = unary m₂ ++ r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  have h1 := congrArg parseUnary h
  simp only [parseUnary_unary_append, Option.some.injEq, Prod.mk.injEq] at h1
  exact h1

theorem unary_injective : Function.Injective unary := by
  intro m₁ m₂ h
  have h' : unary m₁ ++ [] = unary m₂ ++ [] := by simpa using h
  exact (unary_append_injective h').1

/-! ## 2. Pair code `pairCode x y = unary x.length ++ x ++ y` -/

/-- Parse a self-delimiting pair `⟨x, y⟩ = 1^{|x|} 0 x y`. -/
def parsePair (z : Bits) : Option (Bits × Bits) := do
  let (n, rest) ← parseUnary z
  if n ≤ rest.length then
    some (rest.take n, rest.drop n)
  else none

@[simp] theorem pairCode_length (x y : Bits) :
    (pairCode x y).length = 2 * x.length + y.length + 1 := by
  simp [pairCode]
  omega

@[simp] theorem parsePair_pairCode (x y : Bits) :
    parsePair (pairCode x y) = some (x, y) := by
  unfold parsePair pairCode
  rw [List.append_assoc, parseUnary_unary_append]
  simp

theorem parsePair_eq_some_iff (z x y : Bits) :
    parsePair z = some (x, y) ↔ z = pairCode x y := by
  constructor
  · intro h
    unfold parsePair at h
    cases hu : parseUnary z with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hu, bind, Option.bind_some] at h
      split at h
      · rename_i hle
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hx, hy⟩
        have hz : z = unary n ++ rest := (parseUnary_eq_some_iff z n rest).mp hu
        have hlen : x.length = n := by
          rw [← hx, List.length_take]
          exact Nat.min_eq_left hle
        rw [hz, pairCode, hlen, List.append_assoc, ← hx, ← hy, List.take_append_drop]
      · simp at h
  · rintro rfl
    exact parsePair_pairCode x y

theorem pairCode_injective : Function.Injective (fun p : Bits × Bits => pairCode p.1 p.2) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h1 := congrArg parsePair h
  simp only [parsePair_pairCode, Option.some.injEq, Prod.mk.injEq] at h1
  exact Prod.ext h1.1 h1.2

/-! ## 3. Header `header x d = unary x.length ++ x ++ unary d` -/

/-- Self-delimiting header `h(x, d) = 1^{|x|} 0 x 1^d 0`. -/
def header (x : Bits) (d : ℕ) : Bits := unary x.length ++ x ++ unary d

/-- Parse a leading header `h(x, d)` followed by an arbitrary tail. -/
def parseHeader (z : Bits) : Option (Bits × ℕ × Bits) := do
  let (x, afterX) ← parsePair z
  let (d, tail) ← parseUnary afterX
  some (x, d, tail)

@[simp] theorem header_length (x : Bits) (d : ℕ) :
    (header x d).length = 2 * x.length + d + 2 := by
  simp [header]
  omega

@[simp] theorem parseHeader_header_append (x : Bits) (d : ℕ) (tail : Bits) :
    parseHeader (header x d ++ tail) = some (x, d, tail) := by
  have h : header x d ++ tail = pairCode x (unary d ++ tail) := by
    simp [header, pairCode, List.append_assoc]
  rw [h]
  simp [parseHeader]

theorem parseHeader_eq_some_iff (z x : Bits) (d : ℕ) (tail : Bits) :
    parseHeader z = some (x, d, tail) ↔ z = header x d ++ tail := by
  constructor
  · intro h
    unfold parseHeader at h
    cases hp : parsePair z with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨x', afterX⟩
      simp only [hp, bind, Option.bind_some] at h
      cases hu : parseUnary afterX with
      | none => simp [hu] at h
      | some q =>
        rcases q with ⟨d', tail'⟩
        simp only [hu, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hz := (parsePair_eq_some_iff z x' afterX).mp hp
        have ha := (parseUnary_eq_some_iff afterX d' tail').mp hu
        rw [hz, ha]
        simp [header, pairCode, List.append_assoc]
  · rintro rfl
    exact parseHeader_header_append x d tail

theorem header_append_injective {x₁ x₂ : Bits} {d₁ d₂ : ℕ} {t₁ t₂ : Bits}
    (h : header x₁ d₁ ++ t₁ = header x₂ d₂ ++ t₂) : x₁ = x₂ ∧ d₁ = d₂ ∧ t₁ = t₂ := by
  have h1 := congrArg parseHeader h
  simp only [parseHeader_header_append, Option.some.injEq, Prod.mk.injEq] at h1
  exact h1

theorem header_injective {x₁ x₂ : Bits} {d₁ d₂ : ℕ}
    (h : header x₁ d₁ = header x₂ d₂) : x₁ = x₂ ∧ d₁ = d₂ := by
  have h' : header x₁ d₁ ++ [] = header x₂ d₂ ++ [] := by simpa using h
  have ⟨hx, hd, _⟩ := header_append_injective h'
  exact ⟨hx, hd⟩

/-! ## 4. All-zero predicate, Anchors, Witnesses, and Prefix Queries -/

/-- Decidable check that every bit in `bs` is `false` (`0`). -/
def isAllZero (bs : Bits) : Bool := bs.all (!·)

theorem isAllZero_eq_true_iff (bs : Bits) :
    isAllZero bs = true ↔ bs = List.replicate bs.length false := by
  induction bs with
  | nil => simp [isAllZero]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [isAllZero, List.all_cons, Bool.not_false, Bool.true_and,
        List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at ih ⊢
      exact ih
    | true =>
      simp [isAllZero, List.replicate_succ]

@[simp] theorem isAllZero_replicate_false (m : ℕ) :
    isAllZero (List.replicate m false) = true := by
  rw [isAllZero_eq_true_iff]
  simp

/-- Anchor record `a(x, d) = 0 h(x, d) 0^{(|x|+2)^d}`. -/
def anchor (x : Bits) (d : ℕ) : Bits :=
  false :: header x d ++ List.replicate ((x.length + 2) ^ d) false

/-- Witness record `b(x, d, w) = 1 h(x, d) w`. -/
def witness (x : Bits) (d : ℕ) (w : Bits) : Bits :=
  true :: header x d ++ w

/-- Fixed-padding anchor `a'(x) = 0 v(|x|) x 0^{(|x|+2)^e + 1}` (Step 3). -/
def fixedAnchor (e : ℕ) (x : Bits) : Bits :=
  false :: unary x.length ++ x ++ List.replicate ((x.length + 2) ^ e + 1) false

/-- Fixed-padding witness `b'(x, w) = 1 v(|x|) x w` (Step 3). -/
def fixedWitness (x w : Bits) : Bits :=
  true :: unary x.length ++ x ++ w

/-- Bounded shortlex prefix query `q(x, m, p) = 1^{|x|} 0 x 1^m 0 p` (Step 4). -/
def prefixQuery (x : Bits) (m : ℕ) (p : Bits) : Bits :=
  header x m ++ p

@[simp] theorem anchor_length (x : Bits) (d : ℕ) :
    (anchor x d).length = 2 * x.length + d + 3 + (x.length + 2) ^ d := by
  simp [anchor]
  omega

@[simp] theorem witness_length (x : Bits) (d : ℕ) (w : Bits) :
    (witness x d w).length = 2 * x.length + d + 3 + w.length := by
  simp [witness]
  omega

@[simp] theorem fixedAnchor_length (e : ℕ) (x : Bits) :
    (fixedAnchor e x).length = 2 * x.length + 3 + (x.length + 2) ^ e := by
  simp [fixedAnchor]
  omega

@[simp] theorem fixedWitness_length (x w : Bits) :
    (fixedWitness x w).length = 2 * x.length + 2 + w.length := by
  simp [fixedWitness]
  omega

@[simp] theorem prefixQuery_length (x : Bits) (m : ℕ) (p : Bits) :
    (prefixQuery x m p).length = 2 * x.length + m + 2 + p.length := by
  simp [prefixQuery]

theorem anchor_ne_witness (x₁ x₂ : Bits) (d₁ d₂ : ℕ) (w : Bits) :
    anchor x₁ d₁ ≠ witness x₂ d₂ w := by
  simp [anchor, witness]

theorem witness_injective {x₁ x₂ : Bits} {d₁ d₂ : ℕ} {w₁ w₂ : Bits}
    (h : witness x₁ d₁ w₁ = witness x₂ d₂ w₂) : x₁ = x₂ ∧ d₁ = d₂ ∧ w₁ = w₂ := by
  simp only [witness, List.cons_append, List.cons.injEq, true_and] at h
  exact header_append_injective h

theorem anchor_injective {x₁ x₂ : Bits} {d₁ d₂ : ℕ}
    (h : anchor x₁ d₁ = anchor x₂ d₂) : x₁ = x₂ ∧ d₁ = d₂ := by
  simp only [anchor, List.cons_append, List.cons.injEq, true_and] at h
  have ⟨hx, hd, _⟩ := header_append_injective h
  exact ⟨hx, hd⟩

theorem fixedAnchor_ne_fixedWitness (e : ℕ) (x₁ x₂ w : Bits) :
    fixedAnchor e x₁ ≠ fixedWitness x₂ w := by
  simp [fixedAnchor, fixedWitness]

theorem fixedAnchor_injective {e : ℕ} {x₁ x₂ : Bits}
    (h : fixedAnchor e x₁ = fixedAnchor e x₂) : x₁ = x₂ := by
  simp only [fixedAnchor, List.cons_append, List.cons.injEq, true_and] at h
  have h' : pairCode x₁ (List.replicate ((x₁.length + 2) ^ e + 1) false) =
      pairCode x₂ (List.replicate ((x₂.length + 2) ^ e + 1) false) := by
    simpa [pairCode] using h
  have hp := @pairCode_injective
    (x₁, List.replicate ((x₁.length + 2) ^ e + 1) false)
    (x₂, List.replicate ((x₂.length + 2) ^ e + 1) false) h'
  exact congrArg Prod.fst hp

theorem fixedWitness_injective {x₁ x₂ w₁ w₂ : Bits}
    (h : fixedWitness x₁ w₁ = fixedWitness x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  simp only [fixedWitness, List.cons_append, List.cons.injEq, true_and] at h
  have h' : pairCode x₁ w₁ = pairCode x₂ w₂ := by simpa [pairCode] using h
  have hp := @pairCode_injective (x₁, w₁) (x₂, w₂) h'
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

theorem prefixQuery_injective {x₁ x₂ p₁ p₂ : Bits} {m₁ m₂ : ℕ}
    (h : prefixQuery x₁ m₁ p₁ = prefixQuery x₂ m₂ p₂) : x₁ = x₂ ∧ m₁ = m₂ ∧ p₁ = p₂ :=
  header_append_injective h

theorem fixedWitness_length_lt_fixedAnchor (e : ℕ) (x w : Bits)
    (hw : w.length ≤ (x.length + 2) ^ e) :
    (fixedWitness x w).length < (fixedAnchor e x).length := by
  simp only [fixedWitness_length, fixedAnchor_length]
  omega

theorem witness_length_add_one_lt {e : ℕ} (he : 1 ≤ e) (x : Bits) (d : ℕ) (w : Bits)
    (hw : w.length ≤ (x.length + 2) ^ e) :
    (witness x d w).length + 1 < (d + 10) * (x.length + 2) ^ e := by
  simp only [witness_length]
  have hpow : x.length + 2 ≤ (x.length + 2) ^ e := Nat.le_self_pow (by omega) (x.length + 2)
  have hd : d ≤ d * (x.length + 2) ^ e := Nat.le_mul_of_pos_right d (by omega)
  have hmul : (d + 10) * (x.length + 2) ^ e = d * (x.length + 2) ^ e + 10 * (x.length + 2) ^ e :=
    Nat.add_mul d 10 _
  omega

theorem prefixQuery_length_le (x : Bits) (m : ℕ) (p : Bits)
    (hm : m ≤ x.length) (hp : p.length ≤ m) :
    (prefixQuery x m p).length ≤ 4 * x.length + 2 := by
  simp only [prefixQuery_length]
  omega

end Mathproof.FortnowGrochow
