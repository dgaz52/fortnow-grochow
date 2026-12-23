module

public import Canonization.Basic
public import Canonization.ArithmeticBounds
public import Canonization.OutputBounds
public import Canonization.Encodings

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Concrete Pure Polynomial-Time Machines for Steps 2 and 3

This file constructs concrete no-query `OracleTM2` (`PurePoly`) machines for the
pure polynomial-time pre-processors and post-processors used in:
- Step 2 (`CF^A = Ker^A → P^A = NP^A`): `step2Prep`, `step2Post`
- Step 3 (`LexEq^A = CF^A → P^A = NP^A`): `step3Prep`, `step3Post`

All arithmetic (`powCapped` and fixed-exponent powering `(n + 2)^e`) is performed
in unary on finite-control multi-stack `FinTM2` machines over `Bool`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open PlanarHom.Complexity
open Turing Turing.TM2

/-! ## Section 1: Target Pure Functions -/

def step2Branch (e : ℕ) (z : Bits) : Bool :=
  match z with
  | true :: rest =>
      match parseHeader rest with
      | some (x, d, w) => decide (1 ≤ d ∧ w.length ≤ (x.length + 2) ^ e)
      | none => false
  | _ => false

def step2Query (z : Bits) : Bits :=
  match z with
  | true :: rest =>
      match parseHeader rest with
      | some (x, _, w) => pairCode x w
      | none => []
  | _ => []

/-- On a witness query result `ans` and original input `z`: if `ans = [true]` (valid witness),
output `0 :: header x d`; otherwise output `1 :: z`. -/
def step2OnQuery (ans z : Bits) : Bits :=
  match ans, z with
  | true :: _, true :: rest =>
      match parseHeader rest with
      | some (x, d, _) => false :: header x d
      | none => true :: z
  | _, _ => true :: z

/-- On a non-witness input `z`: if `z` is a valid anchor `0 :: header x d ++ tail` with
`1 ≤ d`, `isAllZero tail = true`, and `powCapped (x.length + 2) (tail.length + 1) d = tail.length`,
output `0 :: header x d`; otherwise output `1 :: z`. -/
def step2OnSkip (z : Bits) : Bits :=
  match z with
  | false :: rest =>
      match parseHeader rest with
      | some (x, d, tail) =>
          if 1 ≤ d ∧ isAllZero tail = true ∧
              powCapped (x.length + 2) (tail.length + 1) d = tail.length then
            false :: header x d
          else true :: z
      | none => true :: z
  | _ => true :: z

def step3Branch (e : ℕ) (z : Bits) : Bool :=
  match z with
  | true :: rest =>
      match parsePair rest with
      | some (x, w) => decide (w.length ≤ (x.length + 2) ^ e)
      | none => false
  | _ => false

def step3Query (z : Bits) : Bits :=
  match z with
  | true :: rest => rest
  | _ => []

/-- On a witness query result `ans` and original input `z`: if `ans = [true]` and
`z = true :: pairCode x w`, output `fixedAnchor e x`; otherwise output `z`. -/
def step3OnQuery (e : ℕ) (ans z : Bits) : Bits :=
  match ans, z with
  | true :: _, true :: rest =>
      match parsePair rest with
      | some (x, _) => fixedAnchor e x
      | none => z
  | _, _ => z

/-! ## Section 2: Generic `Bool`-Stack `FinTM2` Toolkit -/

section BoolTM2

/-- Multi-step execution relation for a `FinTM2` with `Bool`-valued stacks. -/
def Runs {K Λ σ : Type} [DecidableEq K] (m : Λ → Stmt (fun _ : K => Bool) Λ σ)
    (c d : Cfg (fun _ : K => Bool) Λ σ) (n : ℕ) : Prop :=
  (flip Option.bind (step m))^[n] (some c) = some d

theorem Runs.refl {K Λ σ : Type} [DecidableEq K] {m : Λ → Stmt (fun _ : K => Bool) Λ σ}
    (c : Cfg (fun _ : K => Bool) Λ σ) : Runs m c c 0 := rfl

theorem Runs.step {K Λ σ : Type} [DecidableEq K] {m : Λ → Stmt (fun _ : K => Bool) Λ σ}
    {c d : Cfg (fun _ : K => Bool) Λ σ} (h : Turing.TM2.step m c = some d) :
    Runs m c d 1 := h

theorem Runs.trans {K Λ σ : Type} [DecidableEq K] {m : Λ → Stmt (fun _ : K => Bool) Λ σ}
    {c d e : Cfg (fun _ : K => Bool) Λ σ} {a b : ℕ}
    (h₁ : Runs m c d a) (h₂ : Runs m d e b) : Runs m c e (a + b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

/-- Lift a `Bool`-alphabet `FinTM2` with polynomial step bound into `PurePolyComputer`. -/
noncomputable def mkPurePolyComputer {f : Bits → Bits}
    {K Λ : Type} [Fintype K] [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
    (k₀ k₁ : K) (main : Λ) (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (time : Polynomial ℕ)
    (hrun : ∀ x : Bits, ∃ steps,
      Runs m ⟨some main, none, Function.update (fun _ => []) k₀ x⟩
        ⟨none, none, Function.update (fun _ => []) k₁ (f x)⟩ steps ∧
      steps ≤ time.eval x.length) :
    PurePolyComputer f :=
  let tm : FinTM2 := {
    K := K
    Γ := fun _ => Bool
    k₀ := k₀
    k₁ := k₁
    Λ := Λ
    main := main
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstance
    m := m }
  { machine := {
      core := { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
      finiteAlphabet := fun _ => inferInstanceAs (Fintype Bool)
      queryStack := k₀
      answerStack := k₀
      queryAlphabet := Equiv.refl Bool
      answerAlphabet := Equiv.refl Bool
      request := fun _ => none }
    noQueries := fun _ => rfl
    time := time
    computes := fun x => by
      obtain ⟨steps, hr, hle⟩ := hrun x
      refine ⟨steps, steps, [], ?_, hle⟩
      have hi : (OracleTM2.initial {
          core := { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
          finiteAlphabet := fun _ => inferInstanceAs (Fintype Bool)
          queryStack := k₀, answerStack := k₀
          queryAlphabet := Equiv.refl Bool, answerAlphabet := Equiv.refl Bool
          request := fun _ => none } x) =
          ⟨some main, none, Function.update (fun _ => []) k₀ x⟩ := by
        simp only [OracleTM2.initial, Turing.initList, Equiv.refl_symm, Equiv.coe_refl]
        congr 1
        funext k
        by_cases hk : k = k₀ <;> simp [hk, tm]
      have ho : (OracleTM2.final {
          core := { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
          finiteAlphabet := fun _ => inferInstanceAs (Fintype Bool)
          queryStack := k₀, answerStack := k₀
          queryAlphabet := Equiv.refl Bool, answerAlphabet := Equiv.refl Bool
          request := fun _ => none } (f x)) =
          ⟨none, none, Function.update (fun _ => []) k₁ (f x)⟩ := by
        simp only [OracleTM2.final, Turing.haltList, Equiv.refl_symm, Equiv.coe_refl]
        congr 1
        funext k
        by_cases hk : k = k₁ <;> simp [hk, tm]
      rw [hi, ho]
      exact run_of_iterate_step (fun _ => rfl) (fun _ => []) hr }

/-- Push `n` copies of bit `b` onto stack `s`, then continue with `next`. -/
def pushRep {K Λ σ : Type} (s : K) (b : Bool) :
    ℕ → Stmt (fun _ : K => Bool) Λ σ → Stmt (fun _ : K => Bool) Λ σ
  | 0, next => next
  | n + 1, next => .push s (fun _ => b) (pushRep s b n next)

theorem stepAux_pushRep {K Λ σ : Type} [DecidableEq K] (s : K) (b : Bool) (n : ℕ)
    (next : Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : K → Bits) :
    stepAux (pushRep s b n next) v S =
      stepAux next v (Function.update S s (List.replicate n b ++ S s)) := by
  induction n generalizing S with
  | zero =>
      simp [pushRep]
  | succ n ih =>
      simp only [pushRep, stepAux]
      rw [ih]
      congr 1
      funext k
      by_cases hk : k = s
      · subst hk
        simp only [Function.update_self, List.replicate_succ', List.append_assoc, List.singleton_append]
      · simp [hk]

/-- Loop statement that empties stack `s`. -/
def clearStmt {K Λ : Type} (s : K) (lSelf lNext : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop s (fun _ a => a)
    (.branch Option.isSome (.goto (fun _ => lSelf)) (.goto (fun _ => lNext)))

theorem runs_clear {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (s : K) (lSelf lNext : Λ) (hm : m lSelf = clearStmt s lSelf lNext)
    (v : Option Bool) (S : K → Bits) :
    Runs m ⟨some lSelf, v, S⟩ ⟨some lNext, none, Function.update S s []⟩ ((S s).length + 1) := by
  generalize hxs : S s = xs
  induction xs generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, hm, clearStmt, stepAux, hxs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
  | cons b bs ih =>
      have h1 : Runs m ⟨some lSelf, v, S⟩ ⟨some lSelf, some b, Function.update S s bs⟩ 1 := by
        apply Runs.step
        simp [step, hm, clearStmt, stepAux, hxs]
      have h2 := ih (some b) (Function.update S s bs) (by simp)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

/-- Loop statement that transfers stack `s` to stack `t` (reversing `s` onto `t`). -/
def transferStmt {K Λ : Type} (s t : K) (lSelf lNext : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop s (fun _ a => a)
    (.branch Option.isSome
      (.push t (fun v => v.getD false) (.goto (fun _ => lSelf)))
      (.goto (fun _ => lNext)))

theorem runs_transfer {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (s t : K) (hst : s ≠ t) (lSelf lNext : Λ) (hm : m lSelf = transferStmt s t lSelf lNext)
    (v : Option Bool) (S : K → Bits) :
    Runs m ⟨some lSelf, v, S⟩
      ⟨some lNext, none, Function.update (Function.update S s []) t ((S s).reverse ++ S t)⟩
      ((S s).length + 1) := by
  generalize hxs : S s = xs
  induction xs generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, hm, transferStmt, stepAux, hxs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append]
      congr 2
      funext k
      by_cases hkt : k = t
      · subst hkt; simp [hst.symm]
      · by_cases hks : k = s
        · subst hks; simp [hxs, hst]
        · simp [hks, hkt]
  | cons b bs ih =>
      have h1 : Runs m ⟨some lSelf, v, S⟩
          ⟨some lSelf, some b, Function.update (Function.update S s bs) t (b :: S t)⟩ 1 := by
        apply Runs.step
        simp [step, hm, transferStmt, stepAux, hxs, hst.symm]
      have h2 := ih (some b) (Function.update (Function.update S s bs) t (b :: S t)) (by simp [hst])
      have heq : Function.update (Function.update (Function.update (Function.update S s bs) t (b :: S t)) s [])
          t (bs.reverse ++ (Function.update (Function.update S s bs) t (b :: S t)) t) =
          Function.update (Function.update S s []) t ((b :: bs).reverse ++ S t) := by
        funext k
        by_cases hkt : k = t
        · subst hkt; simp [hst.symm]
        · by_cases hks : k = s
          · subst hks; simp [hst]
          · simp [hks, hkt]
      rw [heq] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

/-- Loop statement that duplicates stack `s` onto both `t₁` and `t₂`. -/
def dupStmt {K Λ : Type} (s t₁ t₂ : K) (lSelf lNext : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop s (fun _ a => a)
    (.branch Option.isSome
      (.push t₁ (fun v => v.getD false)
        (.push t₂ (fun v => v.getD false) (.goto (fun _ => lSelf))))
      (.goto (fun _ => lNext)))

theorem runs_dup {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (s t₁ t₂ : K) (h1 : s ≠ t₁) (h2 : s ≠ t₂) (h12 : t₁ ≠ t₂) (lSelf lNext : Λ)
    (hm : m lSelf = dupStmt s t₁ t₂ lSelf lNext)
    (v : Option Bool) (S : K → Bits) :
    Runs m ⟨some lSelf, v, S⟩
      ⟨some lNext, none,
        Function.update (Function.update (Function.update S s []) t₁ ((S s).reverse ++ S t₁))
          t₂ ((S s).reverse ++ S t₂)⟩
      ((S s).length + 1) := by
  generalize hxs : S s = xs
  induction xs generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, hm, dupStmt, stepAux, hxs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append]
      congr 2
      funext k
      by_cases hk2 : k = t₂
      · subst hk2; simp [h2.symm, h12]
      · by_cases hk1 : k = t₁
        · subst hk1; simp [h1.symm, h12]
        · by_cases hks : k = s
          · subst hks; simp [hxs, h1, h2]
          · simp [hks, hk1, hk2]
  | cons b bs ih =>
      let S' := Function.update (Function.update (Function.update S s bs) t₁ (b :: S t₁)) t₂ (b :: S t₂)
      have hs1 : Runs m ⟨some lSelf, v, S⟩ ⟨some lSelf, some b, S'⟩ 1 := by
        apply Runs.step
        simp [step, hm, dupStmt, stepAux, hxs, h1.symm, h2.symm, h12.symm, S']
      have hs2 := ih (some b) S' (by simp [S', h1, h2])
      have heq : Function.update (Function.update (Function.update S' s []) t₁ (bs.reverse ++ S' t₁))
          t₂ (bs.reverse ++ S' t₂) =
          Function.update (Function.update (Function.update S s []) t₁ ((b :: bs).reverse ++ S t₁))
            t₂ ((b :: bs).reverse ++ S t₂) := by
        funext k
        by_cases hk2 : k = t₂
        · subst hk2; simp [S', h2.symm, h12]
        · by_cases hk1 : k = t₁
          · subst hk1; simp [S', h1.symm, h12]
          · by_cases hks : k = s
            · subst hks; simp [S', h1, h2]
            · simp [S', hks, hk1, hk2]
      rw [heq] at hs2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs1.trans hs2

/-- Auxiliary function describing `frameEmitStmt`. -/
def frameOnto : Bits → Bits → Bits
  | [], acc => acc
  | c :: cs, acc => frameOnto cs (true :: c :: acc)

theorem frameOnto_append (u v acc : Bits) :
    frameOnto (u ++ v) acc = frameOnto v (frameOnto u acc) := by
  induction u generalizing acc with
  | nil => rfl
  | cons c cs ih => simp [frameOnto, ih]

theorem frameOnto_reverse (q z : Bits) :
    frameOnto q.reverse (false :: z) = BitEncoding.frame q ++ z := by
  induction q with
  | nil => rfl
  | cons a qs ih =>
      simp [List.reverse_cons, frameOnto_append, ih, frameOnto, BitEncoding.frame]

/-- Loop statement that pops `c` from `qrev` and pushes `c` then `true` onto `io`. -/
def frameEmitStmt {K Λ : Type} (qrev io : K) (lSelf lNext : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop qrev (fun _ a => a)
    (.branch Option.isSome
      (.push io (fun v => v.getD false)
        (.push io (fun _ => true) (.goto (fun _ => lSelf))))
      (.goto (fun _ => lNext)))

theorem runs_frameEmit {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (qrev io : K) (hne : qrev ≠ io) (lSelf lNext : Λ)
    (hm : m lSelf = frameEmitStmt qrev io lSelf lNext)
    (v : Option Bool) (S : K → Bits) :
    Runs m ⟨some lSelf, v, S⟩
      ⟨some lNext, none, Function.update (Function.update S qrev []) io (frameOnto (S qrev) (S io))⟩
      ((S qrev).length + 1) := by
  generalize hxs : S qrev = xs
  induction xs generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, hm, frameEmitStmt, stepAux, hxs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, frameOnto]
      congr 2
      funext k
      by_cases hki : k = io
      · subst hki; simp [hne.symm]
      · by_cases hkq : k = qrev
        · subst hkq; simp [hxs, hne]
        · simp [hkq, hki]
  | cons b bs ih =>
      let S' := Function.update (Function.update S qrev bs) io (true :: b :: S io)
      have h1 : Runs m ⟨some lSelf, v, S⟩ ⟨some lSelf, some b, S'⟩ 1 := by
        apply Runs.step
        simp [step, hm, frameEmitStmt, stepAux, hxs, hne.symm, S']
      have h2 := ih (some b) S' (by simp [S', hne])
      have heq : Function.update (Function.update S' qrev []) io (frameOnto bs (S' io)) =
          Function.update (Function.update S qrev []) io (frameOnto (b :: bs) (S io)) := by
        funext k
        by_cases hki : k = io
        · subst hki; simp [S', hne.symm, frameOnto]
        · by_cases hkq : k = qrev
          · subst hkq; simp [S', hne]
          · simp [S', hkq, hki]
      rw [heq] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

/-! ### Generic Unary `powCapped` Subroutine -/

/-- Configuration of the 8 distinct stacks used by the unary `powCapped` loop. -/
structure PowCappedStacks (K : Type) where
  base : K
  cap : K
  exp : K
  acc : K
  next : K
  bTmp : K
  aTmp : K
  cTmp : K

/-- Pairwise distinctness of the 8 stacks used by `powCapped`. -/
structure PowCappedStacks.Distinct {K : Type} (P : PowCappedStacks K) : Prop where
  base_cap : P.base ≠ P.cap
  base_exp : P.base ≠ P.exp
  base_acc : P.base ≠ P.acc
  base_next : P.base ≠ P.next
  base_bTmp : P.base ≠ P.bTmp
  base_aTmp : P.base ≠ P.aTmp
  base_cTmp : P.base ≠ P.cTmp
  cap_exp : P.cap ≠ P.exp
  cap_acc : P.cap ≠ P.acc
  cap_next : P.cap ≠ P.next
  cap_bTmp : P.cap ≠ P.bTmp
  cap_aTmp : P.cap ≠ P.aTmp
  cap_cTmp : P.cap ≠ P.cTmp
  exp_acc : P.exp ≠ P.acc
  exp_next : P.exp ≠ P.next
  exp_bTmp : P.exp ≠ P.bTmp
  exp_aTmp : P.exp ≠ P.aTmp
  exp_cTmp : P.exp ≠ P.cTmp
  acc_next : P.acc ≠ P.next
  acc_bTmp : P.acc ≠ P.bTmp
  acc_aTmp : P.acc ≠ P.aTmp
  acc_cTmp : P.acc ≠ P.cTmp
  next_bTmp : P.next ≠ P.bTmp
  next_aTmp : P.next ≠ P.aTmp
  next_cTmp : P.next ≠ P.cTmp
  bTmp_aTmp : P.bTmp ≠ P.aTmp
  bTmp_cTmp : P.bTmp ≠ P.cTmp
  aTmp_cTmp : P.aTmp ≠ P.cTmp

def PowCappedStacks.mem {K : Type} (P : PowCappedStacks K) (k : K) : Prop :=
  k = P.base ∨ k = P.cap ∨ k = P.exp ∨ k = P.acc ∨
  k = P.next ∨ k = P.bTmp ∨ k = P.aTmp ∨ k = P.cTmp

/-- Labels used by the unary `powCapped` loop. -/
structure PowCappedLabels (Λ : Type) where
  lInit : Λ
  lMulLoop : Λ
  lAddAcc : Λ
  lRestoreAcc : Λ
  lFin1 : Λ
  lFin2 : Λ
  lFin3 : Λ
  lFin4 : Λ
  lDone : Λ

/-- Program specification for the 8 labels of `powCapped`. -/
structure PowCappedProg {K Λ : Type} (P : PowCappedStacks K) (L : PowCappedLabels Λ)
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)) : Prop where
  hInit : m L.lInit =
    .pop P.exp (fun _ a => a)
      (.branch Option.isSome (.goto (fun _ => L.lMulLoop)) (.goto (fun _ => L.lDone)))
  hMulLoop : m L.lMulLoop =
    .pop P.base (fun _ a => a)
      (.branch Option.isSome
        (.push P.bTmp (fun _ => true) (.goto (fun _ => L.lAddAcc)))
        (.goto (fun _ => L.lFin1)))
  hAddAcc : m L.lAddAcc =
    .pop P.acc (fun _ a => a)
      (.branch Option.isSome
        (.push P.aTmp (fun _ => true)
          (.pop P.cap (fun _ a => a)
            (.branch Option.isSome
              (.push P.cTmp (fun _ => true) (.push P.next (fun _ => true) (.goto (fun _ => L.lAddAcc))))
              (.goto (fun _ => L.lAddAcc)))))
        (.goto (fun _ => L.lRestoreAcc)))
  hRestoreAcc : m L.lRestoreAcc = transferStmt P.aTmp P.acc L.lRestoreAcc L.lMulLoop
  hFin1 : m L.lFin1 = transferStmt P.bTmp P.base L.lFin1 L.lFin2
  hFin2 : m L.lFin2 = transferStmt P.cTmp P.cap L.lFin2 L.lFin3
  hFin3 : m L.lFin3 = clearStmt P.acc L.lFin3 L.lFin4
  hFin4 : m L.lFin4 = transferStmt P.next P.acc L.lFin4 L.lInit

private theorem runs_powCapped_addAcc {K Λ : Type} [DecidableEq K]
    {P : PowCappedStacks K} (hd : P.Distinct) {L : PowCappedLabels Λ}
    {m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)} (hp : PowCappedProg P L m)
    (v : Option Bool) (S : K → Bits) :
    ∃ S', Runs m ⟨some L.lAddAcc, v, S⟩ ⟨some L.lRestoreAcc, none, S'⟩ ((S P.acc).length + 1) ∧
      S' P.acc = [] ∧
      (S' P.aTmp).length = (S P.aTmp).length + (S P.acc).length ∧
      (S' P.cap).length = (S P.cap).length - (S P.acc).length ∧
      (S' P.cTmp).length = (S P.cTmp).length + min (S P.acc).length (S P.cap).length ∧
      (S' P.next).length = (S P.next).length + min (S P.acc).length (S P.cap).length ∧
      (∀ k, k ≠ P.acc → k ≠ P.aTmp → k ≠ P.cap → k ≠ P.cTmp → k ≠ P.next → S' k = S k) := by
  generalize hacc : S P.acc = accList
  induction accList generalizing v S with
  | nil =>
      refine ⟨S, ?_, hacc, by simp, by simp, by simp, by simp, fun _ _ _ _ _ _ => rfl⟩
      apply Runs.step
      simp only [step, hp.hAddAcc, stepAux, hacc, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2
      funext k
      by_cases hk : k = P.acc
      · subst hk; simp [hacc]
      · simp [hk]
  | cons a as ih =>
      cases hcap : S P.cap with
      | nil =>
          let S₁ := Function.update (Function.update S P.acc as) P.aTmp (true :: S P.aTmp)
          have h1 : Runs m ⟨some L.lAddAcc, v, S⟩ ⟨some L.lAddAcc, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, hp.hAddAcc, stepAux, hacc, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons, Function.update_of_ne hd.acc_aTmp.symm]
            have hcap1 : S₁ P.cap = [] := by
              simp [S₁, hd.cap_acc, hd.cap_aTmp, hcap]
            rw [show (Function.update (Function.update S P.acc as) P.aTmp (true :: S P.aTmp)) P.cap = [] from hcap1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2
            funext k
            by_cases hk : k = P.cap
            · subst hk; simp [S₁, hd.cap_acc, hd.cap_aTmp, hcap]
            · simp [S₁, hk]
          obtain ⟨S', hr, ha', hat', hcap', hct', hnx', hother⟩ :=
            ih none S₁ (by simp [S₁, hd.acc_aTmp])
          refine ⟨S', ?_, ha', ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hacc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hr
          · simp [S₁, hd.acc_aTmp, hacc] at hat' ⊢; omega
          · simp [S₁, hd.cap_acc, hd.cap_aTmp, hcap, hacc] at hcap' ⊢; omega
          · simp [S₁, hd.acc_cTmp.symm, hd.aTmp_cTmp.symm, hd.cap_acc, hd.cap_aTmp, hcap, hacc] at hct' ⊢; omega
          · simp [S₁, hd.acc_next.symm, hd.next_aTmp, hd.cap_acc, hd.cap_aTmp, hcap, hacc] at hnx' ⊢; omega
          · intro k h1' h2' h3' h4' h5'
            rw [hother k h1' h2' h3' h4' h5']
            simp [S₁, h1', h2']
      | cons c cs =>
          let S₁ := Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update S P.acc as)
                  P.aTmp (true :: S P.aTmp))
                P.cap cs)
              P.cTmp (true :: S P.cTmp))
            P.next (true :: S P.next)
          have h1 : Runs m ⟨some L.lAddAcc, v, S⟩ ⟨some L.lAddAcc, some c, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, hp.hAddAcc, stepAux, hacc, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons, Function.update_of_ne hd.acc_aTmp.symm]
            have hcap1 : (Function.update (Function.update S P.acc as) P.aTmp (true :: S P.aTmp)) P.cap = c :: cs := by
              simp [hd.cap_acc, hd.cap_aTmp, hcap]
            rw [hcap1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
            congr 2
            funext k
            by_cases hkn : k = P.next
            · subst hkn; simp [S₁, hd.acc_next.symm, hd.next_aTmp, hd.cap_next.symm, hd.next_cTmp]
            · by_cases hkc : k = P.cTmp
              · subst hkc; simp [S₁, hd.acc_cTmp.symm, hd.aTmp_cTmp.symm, hd.cap_cTmp.symm, hkn]
              · simp [S₁, hkn, hkc]
          obtain ⟨S', hr, ha', hat', hcap', hct', hnx', hother⟩ :=
            ih (some c) S₁ (by simp [S₁, hd.acc_aTmp, hd.cap_acc.symm, hd.acc_cTmp, hd.acc_next])
          refine ⟨S', ?_, ha', ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hacc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hr
          · simp [S₁, hd.acc_aTmp, hd.cap_aTmp.symm, hd.aTmp_cTmp, hd.next_aTmp.symm, hacc] at hat' ⊢; omega
          · simp [S₁, hd.cap_cTmp, hd.cap_next, hcap, hacc] at hcap' ⊢; omega
          · simp [S₁, hd.next_cTmp.symm, hd.cap_cTmp, hd.cap_next, hcap, hacc] at hct' ⊢; omega
          · simp [S₁, hd.cap_cTmp, hd.cap_next, hcap, hacc] at hnx' ⊢; omega
          · intro k h1' h2' h3' h4' h5'
            rw [hother k h1' h2' h3' h4' h5']
            simp [S₁, h1', h2', h3', h4', h5']

private theorem runs_powCapped_mulLoop {K Λ : Type} [DecidableEq K]
    {P : PowCappedStacks K} (hd : P.Distinct) {L : PowCappedLabels Λ}
    {m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)} (hp : PowCappedProg P L m)
    (v : Option Bool) (S : K → Bits)
    (haTmp : S P.aTmp = [])
    (hcapEq : (S P.cap).length + (S P.next).length = (S P.cap).length + (S P.cTmp).length) :
    ∃ S', Runs m ⟨some L.lMulLoop, v, S⟩ ⟨some L.lFin1, none, S'⟩
        ((S P.base).length * (2 * (S P.acc).length + 3) + 1) ∧
      S' P.base = [] ∧
      (S' P.bTmp).length = (S P.bTmp).length + (S P.base).length ∧
      (S' P.acc).length = (S P.acc).length ∧
      S' P.aTmp = [] ∧
      (S' P.next).length = min ((S P.cap).length + (S P.next).length)
        ((S P.next).length + (S P.base).length * (S P.acc).length) ∧
      (S' P.cap).length + (S' P.cTmp).length = (S P.cap).length + (S P.cTmp).length ∧
      (S' P.cTmp).length = (S' P.next).length ∧
      (∀ k, k ≠ P.base → k ≠ P.bTmp → k ≠ P.acc → k ≠ P.aTmp →
            k ≠ P.cap → k ≠ P.cTmp → k ≠ P.next → S' k = S k) := by
  generalize hbase : S P.base = baseList
  induction baseList generalizing v S with
  | nil =>
      refine ⟨S, ?_, hbase, by simp [hbase], rfl, haTmp, by simp [hbase], rfl, by omega,
        fun _ _ _ _ _ _ _ _ => rfl⟩
      simp only [hbase, List.length_nil, Nat.zero_mul, Nat.zero_add]
      apply Runs.step
      simp only [step, hp.hMulLoop, stepAux, hbase, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2
      funext k
      by_cases hk : k = P.base
      · subst hk; simp [hbase]
      · simp [hk]
  | cons b bs ih =>
      let S₁ := Function.update (Function.update S P.base bs) P.bTmp (true :: S P.bTmp)
      have h1 : Runs m ⟨some L.lMulLoop, v, S⟩ ⟨some L.lAddAcc, some b, S₁⟩ 1 := by
        apply Runs.step
        simp [step, hp.hMulLoop, stepAux, hbase, hd.base_bTmp.symm, S₁]
      obtain ⟨S₂, h2, ha2, hat2, hcap2, hct2, hnx2, hoth2⟩ :=
        runs_powCapped_addAcc hd hp (some b) S₁
      have h3 := runs_transfer m P.aTmp P.acc hd.acc_aTmp.symm L.lRestoreAcc L.lMulLoop
        hp.hRestoreAcc none S₂
      let S₃ := Function.update (Function.update S₂ P.aTmp []) P.acc ((S₂ P.aTmp).reverse ++ S₂ P.acc)
      have hS₁_acc : S₁ P.acc = S P.acc := by simp [S₁, hd.base_acc.symm, hd.acc_bTmp]
      have hS₁_aTmp : S₁ P.aTmp = [] := by simp [S₁, hd.base_aTmp.symm, hd.bTmp_aTmp.symm, haTmp]
      have hS₁_cap : S₁ P.cap = S P.cap := by simp [S₁, hd.base_cap.symm, hd.cap_bTmp]
      have hS₁_cTmp : S₁ P.cTmp = S P.cTmp := by simp [S₁, hd.base_cTmp.symm, hd.bTmp_cTmp.symm]
      have hS₁_next : S₁ P.next = S P.next := by simp [S₁, hd.base_next.symm, hd.next_bTmp]
      have hS₁_base : S₁ P.base = bs := by simp [S₁, hd.base_bTmp]
      have hS₁_bTmp : S₁ P.bTmp = true :: S P.bTmp := by simp [S₁]
      have hS₃_base : S₃ P.base = bs := by
        simp [S₃, hd.base_acc, hd.base_aTmp,
          hoth2 P.base hd.base_acc hd.base_aTmp hd.base_cap hd.base_cTmp hd.base_next, hS₁_base]
      have hS₃_bTmp : S₃ P.bTmp = true :: S P.bTmp := by
        simp [S₃, hd.acc_bTmp.symm, hd.bTmp_aTmp,
          hoth2 P.bTmp hd.acc_bTmp.symm hd.bTmp_aTmp hd.cap_bTmp.symm hd.bTmp_cTmp hd.next_bTmp.symm,
          hS₁_bTmp]
      have hS₃_acc_len : (S₃ P.acc).length = (S P.acc).length := by
        simp [S₃, ha2, hat2, hS₁_aTmp, hS₁_acc]
      have hS₃_aTmp : S₃ P.aTmp = [] := by simp [S₃, hd.acc_aTmp.symm]
      have hS₃_cap_len : (S₃ P.cap).length = (S P.cap).length - (S P.acc).length := by
        simp [S₃, hd.cap_acc, hd.cap_aTmp, hcap2, hS₁_cap, hS₁_acc]
      have hS₃_cTmp_len : (S₃ P.cTmp).length =
          (S P.cTmp).length + min (S P.acc).length (S P.cap).length := by
        simp [S₃, hd.acc_cTmp.symm, hd.aTmp_cTmp.symm, hct2, hS₁_cTmp, hS₁_acc, hS₁_cap]
      have hS₃_next_len : (S₃ P.next).length =
          (S P.next).length + min (S P.acc).length (S P.cap).length := by
        simp [S₃, hd.acc_next.symm, hd.next_aTmp, hnx2, hS₁_next, hS₁_acc, hS₁_cap]
      obtain ⟨S', h4, hbase', hbTmp', hacc', haTmp', hnx', hcapct', hctnx', hoth'⟩ :=
        ih none S₃ hS₃_aTmp (by omega) hS₃_base
      have hstep_eq : 1 + ((S₁ P.acc).length + 1) + ((S₂ P.aTmp).length + 1) +
          ((S₃ P.base).length * (2 * (S₃ P.acc).length + 3) + 1) =
          (bs.length + 1) * (2 * (S P.acc).length + 3) + 1 := by
        rw [hS₁_acc, hat2, hS₁_aTmp, hS₁_acc, hS₃_base, hS₃_acc_len]
        simp only [List.length_nil, Nat.zero_add]
        ring
      refine ⟨S', ?_, hbase', ?_, ?_, haTmp', ?_, ?_, hctnx', ?_⟩
      · have hrun := ((h1.trans h2).trans h3).trans h4
        have hstep' : 1 + ((S₁ P.acc).length + 1) + ((S₂ P.aTmp).length + 1) +
            (bs.length * (2 * (S₃ P.acc).length + 3) + 1) =
            (bs.length + 1) * (2 * (S P.acc).length + 3) + 1 := by
          rw [hS₃_base] at hstep_eq; exact hstep_eq
        simpa [hstep'] using hrun
      · rw [hbTmp', hS₃_bTmp]; simp; omega
      · rw [hacc', hS₃_acc_len]
      · rw [hnx', hS₃_cap_len, hS₃_next_len, hS₃_acc_len]
        simp only [List.length_cons]
        have hmul : (bs.length + 1) * (S P.acc).length =
            (S P.acc).length + bs.length * (S P.acc).length := by ring
        omega
      · rw [hcapct', hS₃_cap_len, hS₃_cTmp_len]; omega
      · intro k hkb hkbt hka hkat hkc hkct hkn
        rw [hoth' k hkb hkbt hka hkat hkc hkct hkn]
        simp only [S₃, Function.update_of_ne hka, Function.update_of_ne hkat]
        rw [hoth2 k hka hkat hkc hkct hkn]
        simp [S₁, hkb, hkbt]

private theorem runs_powCapped_step {K Λ : Type} [DecidableEq K]
    {P : PowCappedStacks K} (hd : P.Distinct) {L : PowCappedLabels Λ}
    {m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)} (hp : PowCappedProg P L m)
    (v : Option Bool) (S : K → Bits) (e : Bool) (es : Bits)
    (hexp : S P.exp = e :: es)
    (hnext : S P.next = []) (hbTmp : S P.bTmp = [])
    (haTmp : S P.aTmp = []) (hcTmp : S P.cTmp = [])
    (hle : (S P.acc).length ≤ (S P.cap).length) :
    ∃ S' steps, Runs m ⟨some L.lInit, v, S⟩ ⟨some L.lInit, none, S'⟩ steps ∧
      steps ≤ (S P.base).length * (2 * (S P.cap).length + 4) + 3 * (S P.cap).length + 6 ∧
      (S' P.base).length = (S P.base).length ∧
      (S' P.cap).length = (S P.cap).length ∧
      S' P.exp = es ∧
      (S' P.acc).length = min (S P.cap).length ((S P.acc).length * (S P.base).length) ∧
      S' P.next = [] ∧ S' P.bTmp = [] ∧ S' P.aTmp = [] ∧ S' P.cTmp = [] ∧
      (∀ k, ¬ P.mem k → S' k = S k) := by
  let S₁ := Function.update S P.exp es
  have h1 : Runs m ⟨some L.lInit, v, S⟩ ⟨some L.lMulLoop, some e, S₁⟩ 1 := by
    apply Runs.step
    simp [step, hp.hInit, stepAux, hexp, S₁]
  have hS₁_base : S₁ P.base = S P.base := by simp [S₁, hd.base_exp]
  have hS₁_cap : S₁ P.cap = S P.cap := by simp [S₁, hd.cap_exp]
  have hS₁_acc : S₁ P.acc = S P.acc := by simp [S₁, hd.exp_acc.symm]
  have hS₁_next : S₁ P.next = [] := by simp [S₁, hd.exp_next.symm, hnext]
  have hS₁_bTmp : S₁ P.bTmp = [] := by simp [S₁, hd.exp_bTmp.symm, hbTmp]
  have hS₁_aTmp : S₁ P.aTmp = [] := by simp [S₁, hd.exp_aTmp.symm, haTmp]
  have hS₁_cTmp : S₁ P.cTmp = [] := by simp [S₁, hd.exp_cTmp.symm, hcTmp]
  obtain ⟨S₂, h2, hb2, hbt2, ha2, hat2, hnx2, hcapct2, hctnx2, hoth2⟩ :=
    runs_powCapped_mulLoop hd hp (some e) S₁ hS₁_aTmp (by simp [hS₁_next, hS₁_cTmp])
  have h3 := runs_transfer m P.bTmp P.base hd.base_bTmp.symm L.lFin1 L.lFin2 hp.hFin1 none S₂
  let S₃ := Function.update (Function.update S₂ P.bTmp []) P.base ((S₂ P.bTmp).reverse ++ S₂ P.base)
  have h4 := runs_transfer m P.cTmp P.cap hd.cap_cTmp.symm L.lFin2 L.lFin3 hp.hFin2 none S₃
  let S₄ := Function.update (Function.update S₃ P.cTmp []) P.cap ((S₃ P.cTmp).reverse ++ S₃ P.cap)
  have h5 := runs_clear m P.acc L.lFin3 L.lFin4 hp.hFin3 none S₄
  let S₅ := Function.update S₄ P.acc []
  have h6 := runs_transfer m P.next P.acc hd.acc_next.symm L.lFin4 L.lInit hp.hFin4 none S₅
  let S₆ := Function.update (Function.update S₅ P.next []) P.acc ((S₅ P.next).reverse ++ S₅ P.acc)
  have hS₂_bTmp_len : (S₂ P.bTmp).length = (S P.base).length := by
    rw [hbt2, hS₁_bTmp, hS₁_base]; simp
  have hS₂_next_len : (S₂ P.next).length = min (S P.cap).length ((S P.acc).length * (S P.base).length) := by
    rw [hnx2, hS₁_cap, hS₁_next, hS₁_base, hS₁_acc]
    simp [Nat.mul_comm]
  have hS₃_cTmp_len : (S₃ P.cTmp).length = (S₂ P.next).length := by
    simp [S₃, hd.bTmp_cTmp.symm, hd.base_cTmp.symm, hctnx2]
  have hS₄_acc_len : (S₄ P.acc).length = (S P.acc).length := by
    simp [S₄, S₃, hd.cap_acc.symm, hd.acc_cTmp, hd.base_acc.symm, hd.acc_bTmp, ha2, hS₁_acc]
  have hS₅_next_len : (S₅ P.next).length = (S₂ P.next).length := by
    simp [S₅, S₄, S₃, hd.acc_next.symm, hd.cap_next.symm, hd.next_cTmp, hd.base_next.symm, hd.next_bTmp]
  refine ⟨S₆, _, ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS₁_base, hS₁_acc, hS₂_bTmp_len, hS₃_cTmp_len, hS₄_acc_len, hS₅_next_len, hS₂_next_len]
    have hmin : min (S P.cap).length ((S P.acc).length * (S P.base).length) ≤ (S P.cap).length :=
      Nat.min_le_left _ _
    have hmul : (S P.base).length * (2 * (S P.acc).length + 3) ≤
        (S P.base).length * (2 * (S P.cap).length + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    have hring : (S P.base).length * (2 * (S P.cap).length + 3) + (S P.base).length =
        (S P.base).length * (2 * (S P.cap).length + 4) := by ring
    omega
  · simp [S₆, S₅, S₄, S₃, hd.base_acc, hd.base_next, hd.base_cap, hd.base_cTmp, hb2, hS₂_bTmp_len]
  · simp [S₆, S₅, S₄, S₃, hd.cap_acc, hd.cap_next, hd.cap_bTmp, hd.base_cap.symm,
      hd.base_cTmp.symm, hd.bTmp_cTmp.symm]
    rw [Nat.add_comm, hcapct2, hS₁_cap, hS₁_cTmp]; simp
  · simp only [S₆, S₅, S₄, S₃, Function.update_of_ne hd.exp_acc, Function.update_of_ne hd.exp_next,
      Function.update_of_ne hd.cap_exp.symm, Function.update_of_ne hd.exp_cTmp,
      Function.update_of_ne hd.base_exp.symm, Function.update_of_ne hd.exp_bTmp]
    rw [hoth2 P.exp hd.base_exp.symm hd.exp_bTmp hd.exp_acc hd.exp_aTmp hd.cap_exp.symm hd.exp_cTmp hd.exp_next]
    simp [S₁]
  · simp [S₆, S₅, S₄, S₃, hd.acc_next.symm, hd.cap_next.symm, hd.next_cTmp, hd.base_next.symm,
      hd.next_bTmp, hS₂_next_len]
  · simp [S₆, hd.acc_next.symm]
  · simp [S₆, S₅, S₄, S₃, hd.acc_bTmp.symm, hd.next_bTmp.symm, hd.cap_bTmp.symm, hd.bTmp_cTmp,
      hd.base_bTmp.symm]
  · simp [S₆, S₅, S₄, S₃, hd.acc_aTmp.symm, hd.next_aTmp.symm, hd.cap_aTmp.symm, hd.aTmp_cTmp,
      hd.base_aTmp.symm, hd.bTmp_aTmp.symm, hat2]
  · simp [S₆, S₅, S₄, hd.acc_cTmp.symm, hd.next_cTmp.symm, hd.cap_cTmp.symm]
  · intro k hk
    simp only [PowCappedStacks.mem, not_or] at hk
    rcases hk with ⟨hkb, hkc, hke, hka, hkn, hkbt, hkat, hkct⟩
    simp only [S₆, S₅, S₄, S₃, Function.update_of_ne hka, Function.update_of_ne hkn,
      Function.update_of_ne hkc, Function.update_of_ne hkct,
      Function.update_of_ne hkb, Function.update_of_ne hkbt]
    rw [hoth2 k hkb hkbt hka hkat hkc hkct hkn]
    simp [S₁, hke]

private def powCappedFrom (base cap : ℕ) : ℕ → ℕ → ℕ
  | a, 0 => a
  | a, j + 1 => powCappedFrom base cap (min cap (a * base)) j

private theorem powCappedFrom_eq {base cap : ℕ} (hb : 1 ≤ base) (a j : ℕ) (ha : a ≤ cap) :
    powCappedFrom base cap a j = min cap (a * base ^ j) := by
  induction j generalizing a with
  | zero =>
      simp [powCappedFrom, ha]
  | succ j ih =>
      simp only [powCappedFrom]
      rw [ih (min cap (a * base)) (Nat.min_le_left _ _)]
      rw [pow_succ', ← Nat.mul_assoc]
      rcases le_total cap (a * base) with h | h
      · rw [min_eq_left h]
        have hpos : 1 ≤ base ^ j := Nat.one_le_pow j base (by omega)
        have h1 : cap ≤ cap * base ^ j := Nat.le_mul_of_pos_right cap (by omega)
        have h2 : cap ≤ a * base * base ^ j := le_trans h (Nat.le_mul_of_pos_right _ (by omega))
        rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_right h]

/-- Full unary `powCapped` run theorem: starting at `lInit` with `(S acc).length = min (S cap).length 1`
and `1 ≤ (S base).length`, reaches `lDone` with `(S' acc).length = powCapped (S base).length (S cap).length (S exp).length`
in `≤ (S exp).length * ((S base).length * (2 * (S cap).length + 4) + 3 * (S cap).length + 6) + 1` steps. -/
theorem runs_powCapped {K Λ : Type} [DecidableEq K]
    {P : PowCappedStacks K} (hd : P.Distinct) {L : PowCappedLabels Λ}
    {m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)} (hp : PowCappedProg P L m)
    (v : Option Bool) (S : K → Bits)
    (hb : 1 ≤ (S P.base).length)
    (hacc : (S P.acc).length = min (S P.cap).length 1)
    (hnext : S P.next = []) (hbTmp : S P.bTmp = [])
    (haTmp : S P.aTmp = []) (hcTmp : S P.cTmp = []) :
    ∃ S' steps, Runs m ⟨some L.lInit, v, S⟩ ⟨some L.lDone, none, S'⟩ steps ∧
      steps ≤ (S P.exp).length *
        ((S P.base).length * (2 * (S P.cap).length + 4) + 3 * (S P.cap).length + 6) + 1 ∧
      (S' P.base).length = (S P.base).length ∧
      (S' P.cap).length = (S P.cap).length ∧
      S' P.exp = [] ∧
      (S' P.acc).length = powCapped (S P.base).length (S P.cap).length (S P.exp).length ∧
      S' P.next = [] ∧ S' P.bTmp = [] ∧ S' P.aTmp = [] ∧ S' P.cTmp = [] ∧
      (∀ k, ¬ P.mem k → S' k = S k) := by
  have hmain : ∀ (expList : Bits) (v : Option Bool) (S : K → Bits),
      S P.exp = expList →
      (S P.acc).length ≤ (S P.cap).length →
      S P.next = [] → S P.bTmp = [] → S P.aTmp = [] → S P.cTmp = [] →
      ∃ S' steps, Runs m ⟨some L.lInit, v, S⟩ ⟨some L.lDone, none, S'⟩ steps ∧
        steps ≤ expList.length *
          ((S P.base).length * (2 * (S P.cap).length + 4) + 3 * (S P.cap).length + 6) + 1 ∧
        (S' P.base).length = (S P.base).length ∧
        (S' P.cap).length = (S P.cap).length ∧
        S' P.exp = [] ∧
        (S' P.acc).length = powCappedFrom (S P.base).length (S P.cap).length (S P.acc).length expList.length ∧
        S' P.next = [] ∧ S' P.bTmp = [] ∧ S' P.aTmp = [] ∧ S' P.cTmp = [] ∧
        (∀ k, ¬ P.mem k → S' k = S k) := by
    intro expList
    induction expList with
    | nil =>
        intro v S hexp _ hnx hbt hat hct
        refine ⟨S, 1, ?_, by simp, rfl, rfl, hexp, rfl, hnx, hbt, hat, hct, fun _ _ => rfl⟩
        apply Runs.step
        simp only [step, hp.hInit, stepAux, hexp, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2
        funext k
        by_cases hk : k = P.exp
        · subst hk; simp [hexp]
        · simp [hk]
    | cons e es ih =>
        intro v S hexp hle hnx hbt hat hct
        obtain ⟨S₁, s₁, h1, hs₁, hb₁, hcap₁, hexp₁, hacc₁, hnx₁, hbt₁, hat₁, hct₁, hoth₁⟩ :=
          runs_powCapped_step hd hp v S e es hexp hnx hbt hat hct hle
        obtain ⟨S₂, s₂, h2, hs₂, hb₂, hcap₂, hexp₂, hacc₂, hnx₂, hbt₂, hat₂, hct₂, hoth₂⟩ :=
          ih none S₁ hexp₁ (by rw [hacc₁, hcap₁]; exact Nat.min_le_left _ _) hnx₁ hbt₁ hat₁ hct₁
        refine ⟨S₂, s₁ + s₂, h1.trans h2, ?_, hb₂.trans hb₁, hcap₂.trans hcap₁, hexp₂, ?_,
          hnx₂, hbt₂, hat₂, hct₂, fun k hk => (hoth₂ k hk).trans (hoth₁ k hk)⟩
        · rw [hb₁, hcap₁] at hs₂
          simp only [List.length_cons]
          have : (es.length + 1) * ((S P.base).length * (2 * (S P.cap).length + 4) +
              3 * (S P.cap).length + 6) =
              ((S P.base).length * (2 * (S P.cap).length + 4) + 3 * (S P.cap).length + 6) +
              es.length * ((S P.base).length * (2 * (S P.cap).length + 4) +
                3 * (S P.cap).length + 6) := by ring
          omega
        · rw [hacc₂, hb₁, hcap₁, hacc₁]
          rfl
  obtain ⟨S', steps, hr, hst, hb', hcap', hexp', hacc', hnx', hbt', hat', hct', hoth'⟩ :=
    hmain (S P.exp) v S rfl (by omega) hnext hbTmp haTmp hcTmp
  refine ⟨S', steps, hr, hst, hb', hcap', hexp', ?_, hnx', hbt', hat', hct', hoth'⟩
  rw [hacc', powCappedFrom_eq hb _ _ (by omega), powCapped_eq hb, hacc]
  rcases eq_or_ne (S P.cap).length 0 with h0 | hpos
  · simp [h0]
  · have h1 : min (S P.cap).length 1 = 1 := min_eq_right (by omega)
    simp [h1]

end BoolTM2

/-! ## Section 3: Step 2 Pre-Processor (`purePoly_step2Prep`) -/

section Step2Prep

private inductive S2PrepStack
  | io | save | work | qrev | xlen | wlen
  | base | cap | exp | acc | next | bTmp | aTmp | cTmp
  deriving DecidableEq, Fintype

private inductive S2PrepLabel
  | saveIo | dupSave | checkFirst
  | parseXLen | parseX | parseD0 | parseDPos
  | readWFalse | clearBaseFalse | readWPos | prepPow
  | powInit | powMulLoop | powAddAcc | powRestoreAcc
  | powFin1 | powFin2 | powFin3 | powFin4
  | cmpLen
  | cleanTrue1 | cleanTrue2 | cleanTrue3
  | cleanFalse1 | cleanFalse2 | cleanFalse3
  | failWork | failQrev | failXLen | failBase
  | emitFalse | frameFalse | pushFalseHalt
  | emitTrue | frameTrue | pushTrueHalt
  deriving DecidableEq, Fintype

private def s2PrepPowStacks : PowCappedStacks S2PrepStack where
  base := .base; cap := .cap; exp := .exp; acc := .acc
  next := .next; bTmp := .bTmp; aTmp := .aTmp; cTmp := .cTmp

private theorem s2PrepPowStacks_distinct : s2PrepPowStacks.Distinct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def s2PrepPowLabels : PowCappedLabels S2PrepLabel where
  lInit := .powInit; lMulLoop := .powMulLoop; lAddAcc := .powAddAcc
  lRestoreAcc := .powRestoreAcc; lFin1 := .powFin1; lFin2 := .powFin2
  lFin3 := .powFin3; lFin4 := .powFin4; lDone := .cmpLen

private def s2PrepProg (e : ℕ) :
    S2PrepLabel → Stmt (fun _ : S2PrepStack => Bool) S2PrepLabel (Option Bool)
  | .saveIo => transferStmt .io .save .saveIo .dupSave
  | .dupSave => dupStmt .save .io .work .dupSave .checkFirst
  | .checkFirst =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .parseXLen))
            (.goto (fun _ => .failWork)))
          (.goto (fun _ => .emitFalse)))
  | .parseXLen =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .qrev (fun _ => true)
              (.push .xlen (fun _ => true)
                (.push .base (fun _ => true) (.goto (fun _ => .parseXLen)))))
            (.push .qrev (fun _ => false) (.goto (fun _ => .parseX))))
          (.goto (fun _ => .failQrev)))
  | .parseX =>
      .pop .xlen (fun _ a => a)
        (.branch Option.isSome
          (.pop .work (fun _ a => a)
            (.branch Option.isSome
              (.push .qrev (fun v => v.getD false) (.goto (fun _ => .parseX)))
              (.goto (fun _ => .failQrev))))
          (.goto (fun _ => .parseD0)))
  | .parseD0 =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .parseDPos))
            (.goto (fun _ => .readWFalse)))
          (.goto (fun _ => .failQrev)))
  | .parseDPos =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .parseDPos))
            (.goto (fun _ => .readWPos)))
          (.goto (fun _ => .failQrev)))
  | .readWFalse => transferStmt .work .qrev .readWFalse .clearBaseFalse
  | .clearBaseFalse => clearStmt .base .clearBaseFalse .emitFalse
  | .readWPos =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.push .qrev (fun v => v.getD false)
            (.push .cap (fun _ => true)
              (.push .wlen (fun _ => true) (.goto (fun _ => .readWPos)))))
          (.goto (fun _ => .prepPow)))
  | .prepPow =>
      .push .cap (fun _ => true)
        (.push .base (fun _ => true)
          (.push .base (fun _ => true)
            (.push .acc (fun _ => true)
              (pushRep .exp true e (.goto (fun _ => .powInit))))))
  | .powInit =>
      .pop .exp (fun _ a => a)
        (.branch Option.isSome (.goto (fun _ => .powMulLoop)) (.goto (fun _ => .cmpLen)))
  | .powMulLoop =>
      .pop .base (fun _ a => a)
        (.branch Option.isSome
          (.push .bTmp (fun _ => true) (.goto (fun _ => .powAddAcc)))
          (.goto (fun _ => .powFin1)))
  | .powAddAcc =>
      .pop .acc (fun _ a => a)
        (.branch Option.isSome
          (.push .aTmp (fun _ => true)
            (.pop .cap (fun _ a => a)
              (.branch Option.isSome
                (.push .cTmp (fun _ => true)
                  (.push .next (fun _ => true) (.goto (fun _ => .powAddAcc))))
                (.goto (fun _ => .powAddAcc)))))
          (.goto (fun _ => .powRestoreAcc)))
  | .powRestoreAcc => transferStmt .aTmp .acc .powRestoreAcc .powMulLoop
  | .powFin1 => transferStmt .bTmp .base .powFin1 .powFin2
  | .powFin2 => transferStmt .cTmp .cap .powFin2 .powFin3
  | .powFin3 => clearStmt .acc .powFin3 .powFin4
  | .powFin4 => transferStmt .next .acc .powFin4 .powInit
  | .cmpLen =>
      .pop .wlen (fun _ a => a)
        (.branch Option.isSome
          (.pop .acc (fun _ a => a)
            (.branch Option.isSome
              (.goto (fun _ => .cmpLen))
              (.goto (fun _ => .cleanFalse1))))
          (.goto (fun _ => .cleanTrue1)))
  | .cleanTrue1 => clearStmt .acc .cleanTrue1 .cleanTrue2
  | .cleanTrue2 => clearStmt .base .cleanTrue2 .cleanTrue3
  | .cleanTrue3 => clearStmt .cap .cleanTrue3 .emitTrue
  | .cleanFalse1 => clearStmt .wlen .cleanFalse1 .cleanFalse2
  | .cleanFalse2 => clearStmt .base .cleanFalse2 .cleanFalse3
  | .cleanFalse3 => clearStmt .cap .cleanFalse3 .emitFalse
  | .failWork => clearStmt .work .failWork .emitFalse
  | .failQrev => clearStmt .qrev .failQrev .failXLen
  | .failXLen => clearStmt .xlen .failXLen .failBase
  | .failBase => clearStmt .base .failBase .emitFalse
  | .emitFalse => .push .io (fun _ => false) (.goto (fun _ => .frameFalse))
  | .frameFalse => frameEmitStmt .qrev .io .frameFalse .pushFalseHalt
  | .pushFalseHalt => .push .io (fun _ => false) (.load (fun _ => none) .halt)
  | .emitTrue => .push .io (fun _ => false) (.goto (fun _ => .frameTrue))
  | .frameTrue => frameEmitStmt .qrev .io .frameTrue .pushTrueHalt
  | .pushTrueHalt => .push .io (fun _ => true) (.load (fun _ => none) .halt)

private theorem s2PrepPowProg (e : ℕ) :
    PowCappedProg s2PrepPowStacks s2PrepPowLabels (s2PrepProg e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: emit `b :: frame q ++ z` when `io = z`, `qrev = q.reverse`, and all other stacks empty. -/
private theorem s2Prep_emit (e : ℕ) (b : Bool) (v : Option Bool) (z q : Bits) :
    Runs (s2PrepProg e)
      ⟨some (if b then .emitTrue else .emitFalse), v,
        Function.update (Function.update (fun _ => []) .io z) .qrev q.reverse⟩
      ⟨none, none, Function.update (fun _ => []) .io (b :: BitEncoding.frame q ++ z)⟩
      (q.length + 3) := by
  cases b with
  | false =>
      let S₀ : S2PrepStack → Bits :=
        Function.update (Function.update (fun _ => []) .io z) .qrev q.reverse
      let S₁ : S2PrepStack → Bits := Function.update S₀ .io (false :: z)
      have h1 : Runs (s2PrepProg e) ⟨some .emitFalse, v, S₀⟩ ⟨some .frameFalse, v, S₁⟩ 1 := by
        apply Runs.step
        simp [step, s2PrepProg, stepAux, S₀, S₁]
      have h2 := runs_frameEmit (s2PrepProg e) .qrev .io (by decide) .frameFalse .pushFalseHalt rfl v S₁
      let S₂ : S2PrepStack → Bits :=
        Function.update (Function.update S₁ .qrev []) .io (frameOnto (S₁ .qrev) (S₁ .io))
      have hS₁_qrev : S₁ .qrev = q.reverse := by simp [S₁, S₀]
      have hS₁_io : S₁ .io = false :: z := by simp [S₁]
      have hS₂_eq : S₂ = Function.update (fun _ => []) .io (BitEncoding.frame q ++ z) := by
        funext k
        cases k <;> simp [S₂, S₁, S₀, frameOnto_reverse]
      have h3 : Runs (s2PrepProg e) ⟨some .pushFalseHalt, none, S₂⟩
          ⟨none, none, Function.update (fun _ => []) .io (false :: BitEncoding.frame q ++ z)⟩ 1 := by
        rw [hS₂_eq]
        apply Runs.step
        simp [step, s2PrepProg, stepAux]
      have hrun := (h1.trans h2).trans h3
      rw [hS₁_qrev, List.length_reverse] at hrun
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun
  | true =>
      let S₀ : S2PrepStack → Bits :=
        Function.update (Function.update (fun _ => []) .io z) .qrev q.reverse
      let S₁ : S2PrepStack → Bits := Function.update S₀ .io (false :: z)
      have h1 : Runs (s2PrepProg e) ⟨some .emitTrue, v, S₀⟩ ⟨some .frameTrue, v, S₁⟩ 1 := by
        apply Runs.step
        simp [step, s2PrepProg, stepAux, S₀, S₁]
      have h2 := runs_frameEmit (s2PrepProg e) .qrev .io (by decide) .frameTrue .pushTrueHalt rfl v S₁
      let S₂ : S2PrepStack → Bits :=
        Function.update (Function.update S₁ .qrev []) .io (frameOnto (S₁ .qrev) (S₁ .io))
      have hS₁_qrev : S₁ .qrev = q.reverse := by simp [S₁, S₀]
      have hS₂_eq : S₂ = Function.update (fun _ => []) .io (BitEncoding.frame q ++ z) := by
        funext k
        cases k <;> simp [S₂, S₁, S₀, frameOnto_reverse]
      have h3 : Runs (s2PrepProg e) ⟨some .pushTrueHalt, none, S₂⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: BitEncoding.frame q ++ z)⟩ 1 := by
        rw [hS₂_eq]
        apply Runs.step
        simp [step, s2PrepProg, stepAux]
      have hrun := (h1.trans h2).trans h3
      rw [hS₁_qrev, List.length_reverse] at hrun
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s2Prep_failQrev (e : ℕ) (v : Option Bool) (S : S2PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S k = []) :
    ∃ steps, Runs (s2PrepProg e) ⟨some .failQrev, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io (false :: BitEncoding.frame [] ++ S .io)⟩ steps ∧
      steps ≤ (S .qrev).length + (S .xlen).length + (S .base).length + 6 := by
  have h1 := runs_clear (s2PrepProg e) .qrev .failQrev .failXLen rfl v S
  let S₁ := Function.update S .qrev []
  have h2 := runs_clear (s2PrepProg e) .xlen .failXLen .failBase rfl none S₁
  let S₂ := Function.update S₁ .xlen []
  have h3 := runs_clear (s2PrepProg e) .base .failBase .emitFalse rfl none S₂
  let S₃ := Function.update S₂ .base []
  have hS₃ : S₃ = Function.update (Function.update (fun _ => []) .io (S .io)) .qrev [].reverse := by
    funext k
    cases k <;> simp [S₃, S₂, S₁]
    all_goals exact hother _ (by decide) (by decide) (by decide) (by decide)
  have h4 := s2Prep_emit e false none (S .io) []
  rw [← hS₃] at h4
  refine ⟨_, ((h1.trans h2).trans h3).trans h4, ?_⟩
  simp [S₂, S₁]; omega

private theorem s2Prep_parseXLen (e : ℕ) (v : Option Bool) (S : S2PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S k = []) :
    match parseUnary (S .work) with
    | none =>
        ∃ steps, Runs (s2PrepProg e) ⟨some .parseXLen, v, S⟩
            ⟨none, none, Function.update (fun _ => []) .io (false :: BitEncoding.frame [] ++ S .io)⟩ steps ∧
          steps ≤ 2 * (S .work).length + (S .qrev).length + (S .xlen).length + (S .base).length + 7 + 2 * (S .work).length
    | some (n, rest) =>
        Runs (s2PrepProg e) ⟨some .parseXLen, v, S⟩
          ⟨some .parseX, some false,
            Function.update
              (Function.update
                (Function.update
                  (Function.update S .work rest)
                  .qrev (false :: List.replicate n true ++ S .qrev))
                .xlen (List.replicate n true ++ S .xlen))
              .base (List.replicate n true ++ S .base)⟩
          (n + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs (s2PrepProg e) ⟨some .parseXLen, v, S⟩ ⟨some .failQrev, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s2PrepProg, stepAux, hw, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .work
        · subst hk; simp [hw]
        · simp [hk]
      obtain ⟨s₂, h2, hs₂⟩ := s2Prep_failQrev e none S (fun k h1 h2 h3 h4 => by
        by_cases hkw : k = .work
        · subst hkw; exact hw
        · exact hother k h1 hkw h2 h3 h4)
      exact ⟨1 + s₂, h1.trans h2, by omega⟩
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          apply Runs.step
          simp only [step, s2PrepProg, stepAux, hw, List.head?_cons, Option.isSome_some,
            Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp
      | true =>
          let S₁ := Function.update
            (Function.update
              (Function.update
                (Function.update S .work bs)
                .qrev (true :: S .qrev))
              .xlen (true :: S .xlen))
            .base (true :: S .base)
          have h1 : Runs (s2PrepProg e) ⟨some .parseXLen, v, S⟩ ⟨some .parseXLen, some true, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PrepProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5
            have : S₁ k = S k := by simp [S₁, h2, h3, h4, h5]
            rw [this]; exact hother k h1 h2 h3 h4 h5
          have hih := ih (some true) S₁ hoth₁ (by simp [S₁])
          cases hpu : parseUnary bs with
          | none =>
              simp only [parseUnary, hpu, Option.map_none] at hih ⊢
              obtain ⟨s₂, h2, hs₂⟩ := hih
              have hS₁_io : S₁ .io = S .io := by simp [S₁]
              rw [hS₁_io] at h2
              refine ⟨1 + s₂, h1.trans h2, ?_⟩
              simp [S₁] at hs₂ ⊢
              omega
          | some p =>
              rcases p with ⟨n, rest⟩
              simp only [parseUnary, hpu, Option.map_some] at hih ⊢
              have hrun := h1.trans hih
              have hEq : Function.update (Function.update (Function.update (Function.update S₁ .work rest)
                  .qrev (false :: List.replicate n true ++ S₁ .qrev))
                  .xlen (List.replicate n true ++ S₁ .xlen))
                  .base (List.replicate n true ++ S₁ .base) =
                  Function.update (Function.update (Function.update (Function.update S .work rest)
                    .qrev (false :: List.replicate (n + 1) true ++ S .qrev))
                    .xlen (List.replicate (n + 1) true ++ S .xlen))
                    .base (List.replicate (n + 1) true ++ S .base) := by
                funext k
                cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
              rw [hEq] at hrun
              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s2Prep_parseX (e : ℕ) (v : Option Bool) (S : S2PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S k = []) :
    if (S .xlen).length ≤ (S .work).length then
      Runs (s2PrepProg e) ⟨some .parseX, v, S⟩
        ⟨some .parseD0, none,
          Function.update
            (Function.update
              (Function.update S .xlen [])
              .work ((S .work).drop (S .xlen).length))
            .qrev (((S .work).take (S .xlen).length).reverse ++ S .qrev)⟩
        ((S .xlen).length + 1)
    else
      ∃ steps, Runs (s2PrepProg e) ⟨some .parseX, v, S⟩
          ⟨none, none, Function.update (fun _ => []) .io (false :: BitEncoding.frame [] ++ S .io)⟩ steps ∧
        steps ≤ (S .work).length + (S .qrev).length + (S .xlen).length + (S .base).length + (S .work).length + 7 := by
  generalize hx : S .xlen = xl
  induction xl generalizing v S with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append, Nat.zero_add]
      apply Runs.step
      simp only [step, s2PrepProg, stepAux, hx, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hx]
  | cons _ xs ih =>
      cases hw : S .work with
      | nil =>
          simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, ↓reduceIte]
          let S₁ := Function.update S .xlen xs
          have h1 : Runs (s2PrepProg e) ⟨some .parseX, v, S⟩ ⟨some .failQrev, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PrepProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = [] := by simp [hw]
            rw [hw1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [S₁, hw]
          obtain ⟨s₂, h2, hs₂⟩ := s2Prep_failQrev e none S₁ (fun k h1 h2 h3 h4 => by
            by_cases hkw : k = .work
            · subst hkw; simp [S₁, hw]
            · simp [S₁, h3]; exact hother k h1 hkw h2 h3 h4)
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          rw [hS₁_io] at h2
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁, hw] at hs₂; omega
      | cons c cs =>
          let S₁ := Function.update
            (Function.update (Function.update S .xlen xs) .work cs)
            .qrev (c :: S .qrev)
          have h1 : Runs (s2PrepProg e) ⟨some .parseX, v, S⟩ ⟨some .parseX, some c, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PrepProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = c :: cs := by simp [hw]
            rw [hw1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
              List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5
            have : S₁ k = S k := by simp [S₁, h2, h3, h4]
            rw [this]; exact hother k h1 h2 h3 h4 h5
          have hih := ih (some c) S₁ hoth₁ (by simp [S₁])
          have hS₁_work : S₁ .work = cs := by simp [S₁]
          rw [hS₁_work] at hih
          simp only [List.length_cons, Nat.succ_le_succ_iff]
          by_cases hle : xs.length ≤ cs.length
          · simp only [hle, ↓reduceIte] at hih ⊢
            have hrun := h1.trans hih
            have hEq : Function.update (Function.update (Function.update S₁ .xlen [])
                .work (cs.drop xs.length)) .qrev ((cs.take xs.length).reverse ++ S₁ .qrev) =
                Function.update (Function.update (Function.update S .xlen [])
                  .work ((c :: cs).drop (xs.length + 1)))
                  .qrev (((c :: cs).take (xs.length + 1)).reverse ++ S .qrev) := by
              funext k; cases k <;> simp [S₁]
            rw [hEq] at hrun
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun
          · simp only [hle, ↓reduceIte] at hih ⊢
            obtain ⟨s₂, h2, hs₂⟩ := hih
            have hS₁_io : S₁ .io = S .io := by simp [S₁]
            rw [hS₁_io] at h2
            refine ⟨1 + s₂, h1.trans h2, ?_⟩
            simp [S₁] at hs₂; omega

private theorem s2Prep_parseDPos (e : ℕ) (v : Option Bool) (S : S2PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .base → S k = []) :
    match parseUnary (S .work) with
    | none =>
        ∃ steps, Runs (s2PrepProg e) ⟨some .parseDPos, v, S⟩
            ⟨none, none, Function.update (fun _ => []) .io (false :: BitEncoding.frame [] ++ S .io)⟩ steps ∧
          steps ≤ (S .work).length + (S .qrev).length + (S .base).length + 7
    | some (k, rest) =>
        Runs (s2PrepProg e) ⟨some .parseDPos, v, S⟩
          ⟨some .readWPos, some false, Function.update S .work rest⟩ (k + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs (s2PrepProg e) ⟨some .parseDPos, v, S⟩ ⟨some .failQrev, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s2PrepProg, stepAux, hw, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .work
        · subst hk; simp [hw]
        · simp [hk]
      obtain ⟨s₂, h2, hs₂⟩ := s2Prep_failQrev e none S (fun k h1 h2 h3 h4 => by
        by_cases hkw : k = .work
        · subst hkw; exact hw
        · exact hother k h1 hkw h2 h4)
      have hxl : S .xlen = [] := hother .xlen (by decide) (by decide) (by decide) (by decide)
      rw [hxl] at hs₂
      exact ⟨1 + s₂, h1.trans h2, by simp at hs₂ ⊢; omega⟩
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          apply Runs.step
          simp [step, s2PrepProg, stepAux, hw]
      | true =>
          let S₁ := Function.update S .work bs
          have h1 : Runs (s2PrepProg e) ⟨some .parseDPos, v, S⟩ ⟨some .parseDPos, some true, S₁⟩ 1 := by
            apply Runs.step
            simp [step, s2PrepProg, stepAux, hw, S₁]
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .base → S₁ k = [] := by
            intro k h1 h2 h3 h4
            simp [S₁, h2]; exact hother k h1 h2 h3 h4
          have hih := ih (some true) S₁ hoth₁ (by simp [S₁])
          cases hpu : parseUnary bs with
          | none =>
              simp only [parseUnary, hpu, Option.map_none] at hih ⊢
              obtain ⟨s₂, h2, hs₂⟩ := hih
              have hS₁_io : S₁ .io = S .io := by simp [S₁]
              rw [hS₁_io] at h2
              refine ⟨1 + s₂, h1.trans h2, ?_⟩
              simp [S₁] at hs₂ ⊢; omega
          | some p =>
              rcases p with ⟨k, rest⟩
              simp only [parseUnary, hpu, Option.map_some] at hih ⊢
              have hrun := h1.trans hih
              have hEq : Function.update S₁ .work rest = Function.update S .work rest := by
                funext k; cases k <;> simp [S₁]
              rw [hEq] at hrun
              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s2Prep_readWPos (e : ℕ) (v : Option Bool) (S : S2PrepStack → Bits) :
    Runs (s2PrepProg e) ⟨some .readWPos, v, S⟩
      ⟨some .prepPow, none,
        Function.update
          (Function.update
            (Function.update
              (Function.update S .work [])
              .qrev ((S .work).reverse ++ S .qrev))
            .cap (List.replicate (S .work).length true ++ S .cap))
          .wlen (List.replicate (S .work).length true ++ S .wlen)⟩
      ((S .work).length + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, s2PrepProg, stepAux, hw, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, List.length_nil,
        List.replicate_zero]
      congr 2; funext k; cases k <;> simp [hw]
  | cons c cs ih =>
      let S₁ := Function.update
        (Function.update
          (Function.update (Function.update S .work cs) .qrev (c :: S .qrev))
          .cap (true :: S .cap))
        .wlen (true :: S .wlen)
      have h1 : Runs (s2PrepProg e) ⟨some .readWPos, v, S⟩ ⟨some .readWPos, some c, S₁⟩ 1 := by
        apply Runs.step
        simp only [step, s2PrepProg, stepAux, hw, List.head?_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, List.tail_cons]
        rfl
      have h2 := ih (some c) S₁ (by simp [S₁])
      have hEq : Function.update (Function.update (Function.update (Function.update S₁ .work [])
          .qrev (cs.reverse ++ S₁ .qrev))
          .cap (List.replicate cs.length true ++ S₁ .cap))
          .wlen (List.replicate cs.length true ++ S₁ .wlen) =
          Function.update (Function.update (Function.update (Function.update S .work [])
            .qrev ((c :: cs).reverse ++ S .qrev))
            .cap (List.replicate (c :: cs).length true ++ S .cap))
            .wlen (List.replicate (c :: cs).length true ++ S .wlen) := by
        funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
      rw [hEq] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

private theorem s2Prep_cmpLen (e : ℕ) (v : Option Bool) (S : S2PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .qrev → k ≠ .wlen → k ≠ .acc → k ≠ .base → k ≠ .cap → S k = []) :
    ∃ steps, Runs (s2PrepProg e) ⟨some .cmpLen, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io
          (decide ((S .wlen).length ≤ (S .acc).length) ::
            BitEncoding.frame (S .qrev).reverse ++ S .io)⟩ steps ∧
      steps ≤ (S .wlen).length + (S .acc).length + (S .base).length + (S .cap).length +
        (S .qrev).length + 10 := by
  generalize hwl : S .wlen = wl
  induction wl generalizing v S with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, decide_true]
      have h1 : Runs (s2PrepProg e) ⟨some .cmpLen, v, S⟩ ⟨some .cleanTrue1, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s2PrepProg, stepAux, hwl, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .wlen
        · subst hk; simp [hwl]
        · simp [hk]
      have h2 := runs_clear (s2PrepProg e) .acc .cleanTrue1 .cleanTrue2 rfl none S
      let S₂ := Function.update S .acc []
      have h3 := runs_clear (s2PrepProg e) .base .cleanTrue2 .cleanTrue3 rfl none S₂
      let S₃ := Function.update S₂ .base []
      have h4 := runs_clear (s2PrepProg e) .cap .cleanTrue3 .emitTrue rfl none S₃
      let S₄ := Function.update S₃ .cap []
      have hS₄ : S₄ = Function.update (Function.update (fun _ => []) .io (S .io))
          .qrev (S .qrev).reverse.reverse := by
        funext k; cases k <;> simp [S₄, S₃, S₂, hwl]
        all_goals exact hother _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h5 := s2Prep_emit e true none (S .io) (S .qrev).reverse
      rw [← hS₄] at h5
      refine ⟨_, (((h1.trans h2).trans h3).trans h4).trans h5, ?_⟩
      simp [S₃, S₂]; omega
  | cons _ ws ih =>
      cases hacc : S .acc with
      | nil =>
          simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, decide_false]
          let S₁ := Function.update S .wlen ws
          have h1 : Runs (s2PrepProg e) ⟨some .cmpLen, v, S⟩ ⟨some .cleanFalse1, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PrepProg, stepAux, hwl, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have ha1 : (Function.update S .wlen ws) .acc = [] := by simp [hacc]
            rw [ha1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [S₁, hacc]
          have h2 := runs_clear (s2PrepProg e) .wlen .cleanFalse1 .cleanFalse2 rfl none S₁
          let S₂ := Function.update S₁ .wlen []
          have h3 := runs_clear (s2PrepProg e) .base .cleanFalse2 .cleanFalse3 rfl none S₂
          let S₃ := Function.update S₂ .base []
          have h4 := runs_clear (s2PrepProg e) .cap .cleanFalse3 .emitFalse rfl none S₃
          let S₄ := Function.update S₃ .cap []
          have hS₄ : S₄ = Function.update (Function.update (fun _ => []) .io (S .io))
              .qrev (S .qrev).reverse.reverse := by
            funext k; cases k <;> simp [S₄, S₃, S₂, S₁, hacc]
            all_goals exact hother _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have h5 := s2Prep_emit e false none (S .io) (S .qrev).reverse
          rw [← hS₄] at h5
          refine ⟨_, (((h1.trans h2).trans h3).trans h4).trans h5, ?_⟩
          simp [S₃, S₂, S₁]; omega
      | cons a as =>
          let S₁ := Function.update (Function.update S .wlen ws) .acc as
          have h1 : Runs (s2PrepProg e) ⟨some .cmpLen, v, S⟩ ⟨some .cmpLen, some a, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PrepProg, stepAux, hwl, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have ha1 : (Function.update S .wlen ws) .acc = a :: as := by simp [hacc]
            rw [ha1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .qrev → k ≠ .wlen → k ≠ .acc → k ≠ .base → k ≠ .cap → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5 h6
            simp [S₁, h3, h4]; exact hother k h1 h2 h3 h4 h5 h6
          obtain ⟨s₂, h2, hs₂⟩ := ih (some a) S₁ hoth₁ (by simp [S₁])
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          have hS₁_qrev : S₁ .qrev = S .qrev := by simp [S₁]
          have hS₁_acc : S₁ .acc = as := by simp [S₁]
          rw [hS₁_io, hS₁_qrev, hS₁_acc] at h2
          simp only [List.length_cons, Nat.succ_le_succ_iff]
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁] at hs₂; omega

/-- Concrete `PurePoly` machine for the Step 2 pre-processor. -/
theorem purePoly_step2Prep (e : ℕ) :
    PurePoly (fun z => step2Branch e z :: BitEncoding.frame (step2Query z) ++ z) := by
  let P : Polynomial ℕ :=
    Polynomial.C (3 * e + 20) * (Polynomial.X + Polynomial.C 4) ^ 2 + Polynomial.C 100
  refine ⟨mkPurePolyComputer .io .io .saveIo (s2PrepProg e) P (fun z => ?_)⟩
  -- Save `io = z` into `save`, then duplicate `save` to `io = z` and `work = z`
  let S₀ : S2PrepStack → Bits := Function.update (fun _ => []) .io z
  have hSave := runs_transfer (s2PrepProg e) .io .save (by decide) .saveIo .dupSave rfl none S₀
  let S₁ := Function.update (Function.update S₀ .io []) .save ((S₀ .io).reverse ++ S₀ .save)
  have hDup := runs_dup (s2PrepProg e) .save .io .work (by decide) (by decide) (by decide)
    .dupSave .checkFirst rfl none S₁
  let S₂ := Function.update (Function.update (Function.update S₁ .save []) .io ((S₁ .save).reverse ++ S₁ .io))
    .work ((S₁ .save).reverse ++ S₁ .work)
  have hS₂ : S₂ = Function.update (Function.update (fun _ => []) .io z) .work z := by
    funext k; cases k <;> simp [S₂, S₁, S₀]
  have hInit : Runs (s2PrepProg e) ⟨some .saveIo, none, S₀⟩
      ⟨some .checkFirst, none, Function.update (Function.update (fun _ => []) .io z) .work z⟩
      (2 * z.length + 2) := by
    have hr : Runs (s2PrepProg e) ⟨some .saveIo, none, S₀⟩ ⟨some .checkFirst, none, S₂⟩
        ((S₀ .io).length + 1 + ((S₁ .save).length + 1)) := hSave.trans hDup
    rw [hS₂] at hr
    have hlen : (S₀ .io).length + 1 + ((S₁ .save).length + 1) = 2 * z.length + 2 := by
      simp [S₁, S₀]; omega
    rwa [hlen] at hr
  have hPoly : ∀ t, t ≤ e * ((z.length + 2) * (2 * (z.length + 1) + 4) +
      3 * (z.length + 1) + 6) + 15 * z.length + 40 → t ≤ P.eval z.length := by
    intro t ht
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have h1 : (z.length + 2) * (2 * (z.length + 1) + 4) + 3 * (z.length + 1) + 6 ≤
        3 * (z.length + 4) ^ 2 := by nlinarith
    have h2 : e * ((z.length + 2) * (2 * (z.length + 1) + 4) + 3 * (z.length + 1) + 6) ≤
        3 * e * (z.length + 4) ^ 2 := by
      calc e * _ ≤ e * (3 * (z.length + 4) ^ 2) := Nat.mul_le_mul_left e h1
        _ = 3 * e * (z.length + 4) ^ 2 := by ring
    nlinarith
  cases z with
  | nil =>
      simp only [step2Branch, step2Query]
      have hcf : Runs (s2PrepProg e)
          ⟨some .checkFirst, none, Function.update (Function.update (fun _ => []) .io []) .work []⟩
          ⟨some .emitFalse, none, Function.update (Function.update (fun _ => []) .io []) .qrev [].reverse⟩ 1 := by
        apply Runs.step
        simp only [step, s2PrepProg, stepAux, Function.update_self, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 2; funext k; cases k <;> simp
      have hem := s2Prep_emit e false none [] []
      exact ⟨_, (hInit.trans hcf).trans hem, hPoly _ (by simp)⟩
  | cons b0 rest =>
      cases b0 with
      | false =>
          simp only [step2Branch, step2Query]
          let S₃ : S2PrepStack → Bits :=
            Function.update (Function.update (fun _ => []) .io (false :: rest)) .work rest
          have hcf : Runs (s2PrepProg e)
              ⟨some .checkFirst, none, Function.update (Function.update (fun _ => []) .io (false :: rest)) .work (false :: rest)⟩
              ⟨some .failWork, some false, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s2PrepProg, stepAux, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃]
          have hfw := runs_clear (s2PrepProg e) .work .failWork .emitFalse rfl (some false) S₃
          have hS₄ : Function.update S₃ .work [] =
              Function.update (Function.update (fun _ => []) .io (false :: rest)) .qrev [].reverse := by
            funext k; cases k <;> simp [S₃]
          rw [hS₄] at hfw
          have hem := s2Prep_emit e false none (false :: rest) []
          refine ⟨_, ((hInit.trans hcf).trans hfw).trans hem, hPoly _ ?_⟩
          simp [S₃]; omega
      | true =>
          let z0 : Bits := true :: rest
          let S₃ : S2PrepStack → Bits :=
            Function.update (Function.update (fun _ => []) .io z0) .work rest
          have hcf : Runs (s2PrepProg e)
              ⟨some .checkFirst, none, Function.update (Function.update (fun _ => []) .io z0) .work z0⟩
              ⟨some .parseXLen, some true, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s2PrepProg, stepAux, z0, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃, z0]
          have hpxl := s2Prep_parseXLen e (some true) S₃ (fun k h1 h2 _ _ _ => by simp [S₃, h1, h2])
          have hS₃_work : S₃ .work = rest := by simp [S₃]
          have hS₃_io : S₃ .io = z0 := by simp [S₃]
          rw [hS₃_work] at hpxl
          cases hpu : parseUnary rest with
          | none =>
              have hph : parseHeader rest = none := by simp [parseHeader, parsePair, hpu]
              simp only [step2Branch, step2Query, hph]
              simp only [hpu] at hpxl
              obtain ⟨s₂, h2, hs₂⟩ := hpxl
              rw [hS₃_io] at h2
              refine ⟨_, (hInit.trans hcf).trans h2, hPoly _ ?_⟩
              simp [S₃, z0] at hs₂ ⊢; omega
          | some p1 =>
              rcases p1 with ⟨n, r1⟩
              simp only [hpu] at hpxl
              have hrest_eq : rest = unary n ++ r1 := (parseUnary_eq_some_iff rest n r1).mp hpu
              have hn_le : n + 1 + r1.length = rest.length := by
                have := congrArg List.length hrest_eq; simp at this; omega
              let S₄ := Function.update
                (Function.update
                  (Function.update
                    (Function.update S₃ .work r1)
                    .qrev (false :: List.replicate n true ++ S₃ .qrev))
                  .xlen (List.replicate n true ++ S₃ .xlen))
                .base (List.replicate n true ++ S₃ .base)
              have hpx := s2Prep_parseX e (some false) S₄ (fun k h1 h2 h3 h4 h5 => by
                simp [S₄, S₃, h1, h2, h3, h4, h5])
              have hS₄_xlen : (S₄ .xlen).length = n := by simp [S₄, S₃]
              have hS₄_work : S₄ .work = r1 := by simp [S₄]
              have hS₄_io : S₄ .io = z0 := by simp [S₄, S₃]
              rw [hS₄_xlen, hS₄_work] at hpx
              by_cases hle : n ≤ r1.length
              · simp only [hle, ↓reduceIte] at hpx
                let x := r1.take n
                let afterX := r1.drop n
                have hpp : parsePair rest = some (x, afterX) := by
                  simp [parsePair, hpu, hle, x, afterX]
                have hx_len : x.length = n := by simp [x, Nat.min_eq_left hle]
                have hqrev4 : S₄ .qrev = (unary n).reverse := by
                  simp [S₄, S₃, unary, List.reverse_append]
                let S₅ := Function.update
                  (Function.update (Function.update S₄ .xlen []) .work afterX)
                  .qrev (x.reverse ++ S₄ .qrev)
                have hqrev5 : S₅ .qrev = (unary x.length ++ x).reverse := by
                  simp [S₅, hqrev4, hx_len, List.reverse_append]
                cases haX : afterX with
                | nil =>
                    have hph : parseHeader rest = none := by simp [parseHeader, hpp, haX, parseUnary]
                    simp only [step2Branch, step2Query, hph]
                    have hd0 : Runs (s2PrepProg e) ⟨some .parseD0, none, S₅⟩ ⟨some .failQrev, none, S₅⟩ 1 := by
                      apply Runs.step
                      simp only [step, s2PrepProg, stepAux, show S₅ .work = [] by simp [S₅, haX],
                        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
                      congr 2; funext k; cases k <;> simp [S₅, haX]
                    obtain ⟨sf, hf, hsf⟩ := s2Prep_failQrev e none S₅ (fun k h1 h2 h3 h4 => by
                      cases k <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | simp [S₅, S₄, S₃, haX])
                    have hS₅_io : S₅ .io = z0 := by simp [S₅, S₄, S₃]
                    rw [hS₅_io] at hf
                    refine ⟨_, (((hInit.trans hcf).trans hpxl).trans hpx).trans (hd0.trans hf), hPoly _ ?_⟩
                    simp [S₅, S₄, S₃, z0, x] at hsf ⊢; omega
                | cons bd afterD =>
                    cases bd with
                    | false =>
                        -- d = 0: parseHeader succeeds with (x, 0, afterD), step2Branch = false, step2Query = pairCode x afterD
                        have hph : parseHeader rest = some (x, 0, afterD) := by
                          simp [parseHeader, hpp, haX, parseUnary]
                        simp only [step2Branch, step2Query, hph]
                        have hdec0 : decide (1 ≤ 0 ∧ afterD.length ≤ (x.length + 2) ^ e) = false := by simp
                        rw [hdec0]
                        let S₆ := Function.update S₅ .work afterD
                        have hd0 : Runs (s2PrepProg e) ⟨some .parseD0, none, S₅⟩ ⟨some .readWFalse, some false, S₆⟩ 1 := by
                          apply Runs.step
                          simp only [step, s2PrepProg, stepAux, show S₅ .work = false :: afterD by simp [S₅, haX],
                            List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
                            Bool.cond_false, List.tail_cons]
                          rfl
                        have hrw := runs_transfer (s2PrepProg e) .work .qrev (by decide)
                          .readWFalse .clearBaseFalse rfl (some false) S₆
                        let S₇ := Function.update (Function.update S₆ .work []) .qrev ((S₆ .work).reverse ++ S₆ .qrev)
                        have hcb := runs_clear (s2PrepProg e) .base .clearBaseFalse .emitFalse rfl none S₇
                        let S₈ := Function.update S₇ .base []
                        have hS₈ : S₈ = Function.update (Function.update (fun _ => []) .io z0)
                            .qrev (pairCode x afterD).reverse := by
                          funext k
                          cases k <;> simp [S₈, S₇, S₆, S₅, S₄, S₃, hx_len, pairCode, unary, List.reverse_append, List.append_assoc]
                        have hcb' : Runs (s2PrepProg e) ⟨some .clearBaseFalse, none, S₇⟩ ⟨some .emitFalse, none, S₈⟩ ((S₇ .base).length + 1) := hcb
                        rw [hS₈] at hcb'
                        have hem := s2Prep_emit e false none z0 (pairCode x afterD)
                        refine ⟨_, (((((hInit.trans hcf).trans hpxl).trans hpx).trans hd0).trans hrw).trans (hcb'.trans hem), hPoly _ ?_⟩
                        have haD_len : afterD.length < r1.length - n := by
                          have : afterX.length = r1.length - n := by simp [afterX]
                          rw [haX] at this; simp at this; omega
                        simp [S₇, S₆, S₅, S₄, S₃, z0, pairCode_length, hx_len]; omega
                    | true =>
                        -- d ≥ 1: enter parseDPos on afterD
                        let S₆ := Function.update S₅ .work afterD
                        have hd0 : Runs (s2PrepProg e) ⟨some .parseD0, none, S₅⟩ ⟨some .parseDPos, some true, S₆⟩ 1 := by
                          apply Runs.step
                          simp only [step, s2PrepProg, stepAux, show S₅ .work = true :: afterD by simp [S₅, haX],
                            List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
                            List.tail_cons]
                          rfl
                        have hpd := s2Prep_parseDPos e (some true) S₆ (fun k h1 h2 h3 h4 => by
                          cases k <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | simp [S₆, S₅, S₄, S₃])
                        have hS₆_work : S₆ .work = afterD := by simp [S₆]
                        have hS₆_io : S₆ .io = z0 := by simp [S₆, S₅, S₄, S₃]
                        rw [hS₆_work] at hpd
                        cases hpuD : parseUnary afterD with
                        | none =>
                            have hph : parseHeader rest = none := by
                              simp [parseHeader, hpp, haX, parseUnary, hpuD]
                            simp only [step2Branch, step2Query, hph]
                            simp only [hpuD] at hpd
                            obtain ⟨sf, hf, hsf⟩ := hpd
                            rw [hS₆_io] at hf
                            refine ⟨_, ((((hInit.trans hcf).trans hpxl).trans hpx).trans hd0).trans hf, hPoly _ ?_⟩
                            have haD_len : afterD.length ≤ r1.length := by
                              have : afterX.length = r1.length - n := by simp [afterX]
                              rw [haX] at this; simp at this; omega
                            simp [S₆, S₅, S₄, S₃, z0, x] at hsf ⊢; omega
                        | some p2 =>
                            rcases p2 with ⟨k, w⟩
                            have hph : parseHeader rest = some (x, k + 1, w) := by
                              simp [parseHeader, hpp, haX, parseUnary, hpuD]
                            simp only [step2Branch, step2Query, hph]
                            have hdec1 : decide (1 ≤ k + 1 ∧ w.length ≤ (x.length + 2) ^ e) =
                                decide (w.length ≤ (x.length + 2) ^ e) := by
                              congr 1; exact propext ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
                            rw [hdec1]
                            simp only [hpuD] at hpd
                            have haD_eq : afterD = unary k ++ w := (parseUnary_eq_some_iff afterD k w).mp hpuD
                            have hkw_len : k + 1 + w.length = afterD.length := by
                              have := congrArg List.length haD_eq; simp at this; omega
                            have haD_len : afterD.length + 1 = r1.length - n := by
                              have : afterX.length = r1.length - n := by simp [afterX]
                              rw [haX] at this; simp at this; omega
                            let S₇ := Function.update S₆ .work w
                            have hrw := s2Prep_readWPos e (some false) S₇
                            let S₈ := Function.update (Function.update (Function.update (Function.update S₇ .work [])
                                .qrev ((S₇ .work).reverse ++ S₇ .qrev))
                                .cap (List.replicate (S₇ .work).length true ++ S₇ .cap))
                                .wlen (List.replicate (S₇ .work).length true ++ S₇ .wlen)
                            let S₉' := Function.update
                              (Function.update
                                (Function.update
                                  (Function.update S₈ .cap (true :: S₈ .cap))
                                  .base (true :: true :: S₈ .base))
                                .acc (true :: S₈ .acc))
                              .exp (List.replicate e true ++ S₈ .exp)
                            have hprep : Runs (s2PrepProg e) ⟨some .prepPow, none, S₈⟩
                                ⟨some .powInit, none, S₉'⟩ 1 := by
                              apply Runs.step
                              simp only [step, s2PrepProg, stepAux, stepAux_pushRep]
                              congr 2; funext k; cases k <;> simp [S₉']
                            have hS₉_base : (S₉' .base).length = x.length + 2 := by
                              simp [S₉', S₈, S₇, S₆, S₅, S₄, S₃, hx_len]
                            have hS₉_cap : (S₉' .cap).length = w.length + 1 := by
                              simp [S₉', S₈, S₇, S₆, S₅, S₄, S₃]
                            have hS₉_exp : (S₉' .exp).length = e := by
                              simp [S₉', S₈, S₇, S₆, S₅, S₄, S₃]
                            have hS₉_acc : (S₉' .acc).length = min (S₉' .cap).length 1 := by
                              simp [S₉', S₈, S₇, S₆, S₅, S₄, S₃]
                            obtain ⟨S₁₀, spow, hpow, hspow, hb10, hcap10, hexp10, hacc10,
                                hnx10, hbt10, hat10, hct10, hoth10⟩ :=
                              runs_powCapped s2PrepPowStacks_distinct (s2PrepPowProg e) none S₉'
                                (by simp only [s2PrepPowStacks]; omega)
                                (by simp only [s2PrepPowStacks]; exact hS₉_acc)
                                (by simp [s2PrepPowStacks, S₉', S₈, S₇, S₆, S₅, S₄, S₃])
                                (by simp [s2PrepPowStacks, S₉', S₈, S₇, S₆, S₅, S₄, S₃])
                                (by simp [s2PrepPowStacks, S₉', S₈, S₇, S₆, S₅, S₄, S₃])
                                (by simp [s2PrepPowStacks, S₉', S₈, S₇, S₆, S₅, S₄, S₃])
                            simp only [s2PrepPowStacks, s2PrepPowLabels] at hpow hspow hb10 hcap10 hexp10 hacc10 hnx10 hbt10 hat10 hct10
                            have hoth10_clean : ∀ k, k ≠ .io → k ≠ .qrev → k ≠ .wlen → k ≠ .acc →
                                k ≠ .base → k ≠ .cap → S₁₀ k = [] := by
                              intro k hk1 hk2 hk3 hk4 hk5 hk6
                              cases k
                              · exact absurd rfl hk1
                              · rw [hoth10 .save (by simp [PowCappedStacks.mem, s2PrepPowStacks])]
                                simp [S₉', S₈, S₇, S₆, S₅, S₄, S₃]
                              · rw [hoth10 .work (by simp [PowCappedStacks.mem, s2PrepPowStacks])]
                                simp [S₉', S₈]
                              · exact absurd rfl hk2
                              · rw [hoth10 .xlen (by simp [PowCappedStacks.mem, s2PrepPowStacks])]
                                simp [S₉', S₈, S₇, S₆, S₅]
                              · exact absurd rfl hk3
                              · exact absurd rfl hk5
                              · exact absurd rfl hk6
                              · exact hexp10
                              · exact absurd rfl hk4
                              · exact hnx10
                              · exact hbt10
                              · exact hat10
                              · exact hct10
                            obtain ⟨scmp, hcmp, hscmp⟩ := s2Prep_cmpLen e none S₁₀ hoth10_clean
                            have hS₁₀_io : S₁₀ .io = z0 := by
                              rw [hoth10 .io (by simp [PowCappedStacks.mem, s2PrepPowStacks])]
                              simp [S₉', S₈, S₇, S₆, S₅, S₄, S₃]
                            have hS₁₀_wlen : (S₁₀ .wlen).length = w.length := by
                              rw [hoth10 .wlen (by simp [PowCappedStacks.mem, s2PrepPowStacks])]
                              simp [S₉', S₈, S₇, S₆, S₅, S₄, S₃]
                            have hS₁₀_qrev : S₁₀ .qrev = (pairCode x w).reverse := by
                              rw [hoth10 .qrev (by simp [PowCappedStacks.mem, s2PrepPowStacks])]
                              simp [S₉', S₈, S₇, S₆, S₅, S₄, S₃, hx_len, pairCode, unary, List.reverse_append, List.append_assoc]
                            have hdec : decide ((S₁₀ .wlen).length ≤ (S₁₀ .acc).length) =
                                decide (w.length ≤ (x.length + 2) ^ e) := by
                              rw [hS₁₀_wlen, hacc10, hS₉_base, hS₉_cap, hS₉_exp,
                                powCapped_eq (by omega : 1 ≤ x.length + 2)]
                              congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
                            rw [hdec, hS₁₀_qrev, List.reverse_reverse, hS₁₀_io] at hcmp
                            refine ⟨_, ((((((hInit.trans hcf).trans hpxl).trans hpx).trans hd0).trans hpd).trans
                              ((hrw.trans hprep).trans hpow)).trans hcmp, hPoly _ ?_⟩
                            rw [hS₉_base, hS₉_cap, hS₉_exp] at hspow
                            rw [hS₁₀_wlen, hacc10, hS₉_base, hS₉_cap, hS₉_exp, hb10, hS₉_base,
                              hcap10, hS₉_cap, hS₁₀_qrev, List.length_reverse, pairCode_length] at hscmp
                            have hpc_le : powCapped (x.length + 2) (w.length + 1) e ≤ w.length + 1 := by
                              rw [powCapped_eq (by omega)]; exact Nat.min_le_left _ _
                            have hmul_le : (x.length + 2) * (2 * (w.length + 1) + 4) + 3 * (w.length + 1) + 6 ≤
                                (z0.length + 2) * (2 * (z0.length + 1) + 4) + 3 * (z0.length + 1) + 6 := by
                              have hxl : x.length ≤ z0.length := by simp [z0]; omega
                              have hwl : w.length ≤ z0.length := by simp [z0]; omega
                              nlinarith
                            have he_le : e * ((x.length + 2) * (2 * (w.length + 1) + 4) + 3 * (w.length + 1) + 6) ≤
                                e * ((z0.length + 2) * (2 * (z0.length + 1) + 4) + 3 * (z0.length + 1) + 6) :=
                              Nat.mul_le_mul_left e hmul_le
                            have hS₇_w : (S₇ .work).length = w.length := by simp [S₇]
                            rw [hS₇_w]
                            simp only [z0, List.length_cons] at hmul_le he_le ⊢
                            omega
              · simp only [hle, ↓reduceIte] at hpx
                have hph : parseHeader rest = none := by simp [parseHeader, parsePair, hpu, hle]
                simp only [step2Branch, step2Query, hph]
                obtain ⟨sf, hf, hsf⟩ := hpx
                rw [hS₄_io] at hf
                refine ⟨_, ((hInit.trans hcf).trans hpxl).trans hf, hPoly _ ?_⟩
                simp [S₄, S₃, z0] at hsf ⊢; omega

end Step2Prep

/-! ## Section 4: Step 3 Pre-Processor (`purePoly_step3Prep`) -/

section Step3Prep

private inductive S3PrepStack
  | io | save | work | qrev | xlen | wlen
  | base | cap | exp | acc | next | bTmp | aTmp | cTmp
  deriving DecidableEq, Fintype

private inductive S3PrepLabel
  | saveIo | dupSave | checkFirst
  | parseXLen | parseX | readW | prepPow
  | powInit | powMulLoop | powAddAcc | powRestoreAcc
  | powFin1 | powFin2 | powFin3 | powFin4
  | cmpLen
  | cleanTrue1 | cleanTrue2 | cleanTrue3
  | cleanFalse1 | cleanFalse2 | cleanFalse3
  | failWork | failXLen | failBase
  | emitFalse | frameFalse | pushFalseHalt
  | emitTrue | frameTrue | pushTrueHalt
  deriving DecidableEq, Fintype

private def s3PrepPowStacks : PowCappedStacks S3PrepStack where
  base := .base; cap := .cap; exp := .exp; acc := .acc
  next := .next; bTmp := .bTmp; aTmp := .aTmp; cTmp := .cTmp

private theorem s3PrepPowStacks_distinct : s3PrepPowStacks.Distinct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def s3PrepPowLabels : PowCappedLabels S3PrepLabel where
  lInit := .powInit; lMulLoop := .powMulLoop; lAddAcc := .powAddAcc
  lRestoreAcc := .powRestoreAcc; lFin1 := .powFin1; lFin2 := .powFin2
  lFin3 := .powFin3; lFin4 := .powFin4; lDone := .cmpLen

private def s3PrepProg (e : ℕ) :
    S3PrepLabel → Stmt (fun _ : S3PrepStack => Bool) S3PrepLabel (Option Bool)
  | .saveIo => transferStmt .io .save .saveIo .dupSave
  | .dupSave => dupStmt .save .io .work .dupSave .checkFirst
  | .checkFirst =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .parseXLen))
            (.goto (fun _ => .failWork)))
          (.goto (fun _ => .emitFalse)))
  | .parseXLen =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .qrev (fun _ => true)
              (.push .xlen (fun _ => true)
                (.push .base (fun _ => true) (.goto (fun _ => .parseXLen)))))
            (.push .qrev (fun _ => false) (.goto (fun _ => .parseX))))
          (.goto (fun _ => .failXLen)))
  | .parseX =>
      .pop .xlen (fun _ a => a)
        (.branch Option.isSome
          (.pop .work (fun _ a => a)
            (.branch Option.isSome
              (.push .qrev (fun v => v.getD false) (.goto (fun _ => .parseX)))
              (.goto (fun _ => .failXLen))))
          (.goto (fun _ => .readW)))
  | .readW =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.push .qrev (fun v => v.getD false)
            (.push .cap (fun _ => true)
              (.push .wlen (fun _ => true) (.goto (fun _ => .readW)))))
          (.goto (fun _ => .prepPow)))
  | .prepPow =>
      .push .cap (fun _ => true)
        (.push .base (fun _ => true)
          (.push .base (fun _ => true)
            (.push .acc (fun _ => true)
              (pushRep .exp true e (.goto (fun _ => .powInit))))))
  | .powInit =>
      .pop .exp (fun _ a => a)
        (.branch Option.isSome (.goto (fun _ => .powMulLoop)) (.goto (fun _ => .cmpLen)))
  | .powMulLoop =>
      .pop .base (fun _ a => a)
        (.branch Option.isSome
          (.push .bTmp (fun _ => true) (.goto (fun _ => .powAddAcc)))
          (.goto (fun _ => .powFin1)))
  | .powAddAcc =>
      .pop .acc (fun _ a => a)
        (.branch Option.isSome
          (.push .aTmp (fun _ => true)
            (.pop .cap (fun _ a => a)
              (.branch Option.isSome
                (.push .cTmp (fun _ => true)
                  (.push .next (fun _ => true) (.goto (fun _ => .powAddAcc))))
                (.goto (fun _ => .powAddAcc)))))
          (.goto (fun _ => .powRestoreAcc)))
  | .powRestoreAcc => transferStmt .aTmp .acc .powRestoreAcc .powMulLoop
  | .powFin1 => transferStmt .bTmp .base .powFin1 .powFin2
  | .powFin2 => transferStmt .cTmp .cap .powFin2 .powFin3
  | .powFin3 => clearStmt .acc .powFin3 .powFin4
  | .powFin4 => transferStmt .next .acc .powFin4 .powInit
  | .cmpLen =>
      .pop .wlen (fun _ a => a)
        (.branch Option.isSome
          (.pop .acc (fun _ a => a)
            (.branch Option.isSome
              (.goto (fun _ => .cmpLen))
              (.goto (fun _ => .cleanFalse1))))
          (.goto (fun _ => .cleanTrue1)))
  | .cleanTrue1 => clearStmt .acc .cleanTrue1 .cleanTrue2
  | .cleanTrue2 => clearStmt .base .cleanTrue2 .cleanTrue3
  | .cleanTrue3 => clearStmt .cap .cleanTrue3 .emitTrue
  | .cleanFalse1 => clearStmt .wlen .cleanFalse1 .cleanFalse2
  | .cleanFalse2 => clearStmt .base .cleanFalse2 .cleanFalse3
  | .cleanFalse3 => clearStmt .cap .cleanFalse3 .emitFalse
  | .failWork => clearStmt .work .failWork .emitFalse
  | .failXLen => clearStmt .xlen .failXLen .failBase
  | .failBase => clearStmt .base .failBase .emitFalse
  | .emitFalse => .push .io (fun _ => false) (.goto (fun _ => .frameFalse))
  | .frameFalse => frameEmitStmt .qrev .io .frameFalse .pushFalseHalt
  | .pushFalseHalt => .push .io (fun _ => false) (.load (fun _ => none) .halt)
  | .emitTrue => .push .io (fun _ => false) (.goto (fun _ => .frameTrue))
  | .frameTrue => frameEmitStmt .qrev .io .frameTrue .pushTrueHalt
  | .pushTrueHalt => .push .io (fun _ => true) (.load (fun _ => none) .halt)

private theorem s3PrepPowProg (e : ℕ) :
    PowCappedProg s3PrepPowStacks s3PrepPowLabels (s3PrepProg e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem s3Prep_emit (e : ℕ) (b : Bool) (v : Option Bool) (z q : Bits) :
    Runs (s3PrepProg e)
      ⟨some (if b then .emitTrue else .emitFalse), v,
        Function.update (Function.update (fun _ => []) .io z) .qrev q.reverse⟩
      ⟨none, none, Function.update (fun _ => []) .io (b :: BitEncoding.frame q ++ z)⟩
      (q.length + 3) := by
  cases b with
  | false =>
      let S₀ : S3PrepStack → Bits :=
        Function.update (Function.update (fun _ => []) .io z) .qrev q.reverse
      let S₁ : S3PrepStack → Bits := Function.update S₀ .io (false :: z)
      have h1 : Runs (s3PrepProg e) ⟨some .emitFalse, v, S₀⟩ ⟨some .frameFalse, v, S₁⟩ 1 := by
        apply Runs.step; simp [step, s3PrepProg, stepAux, S₀, S₁]
      have h2 := runs_frameEmit (s3PrepProg e) .qrev .io (by decide) .frameFalse .pushFalseHalt rfl v S₁
      let S₂ : S3PrepStack → Bits :=
        Function.update (Function.update S₁ .qrev []) .io (frameOnto (S₁ .qrev) (S₁ .io))
      have hS₁_qrev : S₁ .qrev = q.reverse := by simp [S₁, S₀]
      have hS₂_eq : S₂ = Function.update (fun _ => []) .io (BitEncoding.frame q ++ z) := by
        funext k; cases k <;> simp [S₂, S₁, S₀, frameOnto_reverse]
      have h3 : Runs (s3PrepProg e) ⟨some .pushFalseHalt, none, S₂⟩
          ⟨none, none, Function.update (fun _ => []) .io (false :: BitEncoding.frame q ++ z)⟩ 1 := by
        rw [hS₂_eq]; apply Runs.step; simp [step, s3PrepProg, stepAux]
      have hrun := (h1.trans h2).trans h3
      rw [hS₁_qrev, List.length_reverse] at hrun
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun
  | true =>
      let S₀ : S3PrepStack → Bits :=
        Function.update (Function.update (fun _ => []) .io z) .qrev q.reverse
      let S₁ : S3PrepStack → Bits := Function.update S₀ .io (false :: z)
      have h1 : Runs (s3PrepProg e) ⟨some .emitTrue, v, S₀⟩ ⟨some .frameTrue, v, S₁⟩ 1 := by
        apply Runs.step; simp [step, s3PrepProg, stepAux, S₀, S₁]
      have h2 := runs_frameEmit (s3PrepProg e) .qrev .io (by decide) .frameTrue .pushTrueHalt rfl v S₁
      let S₂ : S3PrepStack → Bits :=
        Function.update (Function.update S₁ .qrev []) .io (frameOnto (S₁ .qrev) (S₁ .io))
      have hS₁_qrev : S₁ .qrev = q.reverse := by simp [S₁, S₀]
      have hS₂_eq : S₂ = Function.update (fun _ => []) .io (BitEncoding.frame q ++ z) := by
        funext k; cases k <;> simp [S₂, S₁, S₀, frameOnto_reverse]
      have h3 : Runs (s3PrepProg e) ⟨some .pushTrueHalt, none, S₂⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: BitEncoding.frame q ++ z)⟩ 1 := by
        rw [hS₂_eq]; apply Runs.step; simp [step, s3PrepProg, stepAux]
      have hrun := (h1.trans h2).trans h3
      rw [hS₁_qrev, List.length_reverse] at hrun
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s3Prep_failXLen (e : ℕ) (v : Option Bool) (S : S3PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S k = []) :
    ∃ steps, Runs (s3PrepProg e) ⟨some .failXLen, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io
          (false :: BitEncoding.frame (S .qrev).reverse ++ S .io)⟩ steps ∧
      steps ≤ (S .xlen).length + (S .base).length + (S .qrev).length + 6 := by
  have h1 := runs_clear (s3PrepProg e) .xlen .failXLen .failBase rfl v S
  let S₁ := Function.update S .xlen []
  have h2 := runs_clear (s3PrepProg e) .base .failBase .emitFalse rfl none S₁
  let S₂ := Function.update S₁ .base []
  have hS₂ : S₂ = Function.update (Function.update (fun _ => []) .io (S .io))
      .qrev (S .qrev).reverse.reverse := by
    funext k; cases k <;> simp [S₂, S₁]
    all_goals exact hother _ (by decide) (by decide) (by decide) (by decide)
  have h3 := s3Prep_emit e false none (S .io) (S .qrev).reverse
  rw [← hS₂] at h3
  refine ⟨_, (h1.trans h2).trans h3, ?_⟩
  simp [S₁]; omega

private theorem s3Prep_parseXLen (e : ℕ) (v : Option Bool) (S : S3PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S k = []) :
    match parseUnary (S .work) with
    | none =>
        ∃ steps, Runs (s3PrepProg e) ⟨some .parseXLen, v, S⟩
            ⟨none, none, Function.update (fun _ => []) .io
              (false :: BitEncoding.frame ((S .work).reverse ++ S .qrev).reverse ++ S .io)⟩ steps ∧
          steps ≤ 4 * (S .work).length + (S .qrev).length + (S .xlen).length + (S .base).length + 7
    | some (n, rest) =>
        Runs (s3PrepProg e) ⟨some .parseXLen, v, S⟩
          ⟨some .parseX, some false,
            Function.update
              (Function.update
                (Function.update
                  (Function.update S .work rest)
                  .qrev (false :: List.replicate n true ++ S .qrev))
                .xlen (List.replicate n true ++ S .xlen))
              .base (List.replicate n true ++ S .base)⟩
          (n + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [parseUnary, List.reverse_nil, List.nil_append]
      have h1 : Runs (s3PrepProg e) ⟨some .parseXLen, v, S⟩ ⟨some .failXLen, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s3PrepProg, stepAux, hw, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .work
        · subst hk; simp [hw]
        · simp [hk]
      obtain ⟨s₂, h2, hs₂⟩ := s3Prep_failXLen e none S (fun k h1 h2 h3 h4 => by
        by_cases hkw : k = .work
        · subst hkw; exact hw
        · exact hother k h1 hkw h2 h3 h4)
      exact ⟨1 + s₂, h1.trans h2, by omega⟩
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          apply Runs.step
          simp only [step, s3PrepProg, stepAux, hw, List.head?_cons, Option.isSome_some,
            Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp
      | true =>
          let S₁ := Function.update
            (Function.update
              (Function.update (Function.update S .work bs) .qrev (true :: S .qrev))
              .xlen (true :: S .xlen))
            .base (true :: S .base)
          have h1 : Runs (s3PrepProg e) ⟨some .parseXLen, v, S⟩ ⟨some .parseXLen, some true, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s3PrepProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5
            have : S₁ k = S k := by simp [S₁, h2, h3, h4, h5]
            rw [this]; exact hother k h1 h2 h3 h4 h5
          have hih := ih (some true) S₁ hoth₁ (by simp [S₁])
          cases hpu : parseUnary bs with
          | none =>
              simp only [parseUnary, hpu, Option.map_none] at hih ⊢
              obtain ⟨s₂, h2, hs₂⟩ := hih
              have hS₁_io : S₁ .io = S .io := by simp [S₁]
              have hS₁_q : bs.reverse ++ S₁ .qrev = (true :: bs).reverse ++ S .qrev := by
                simp [S₁]
              rw [hS₁_io, hS₁_q] at h2
              refine ⟨1 + s₂, h1.trans h2, ?_⟩
              simp [S₁] at hs₂ ⊢; omega
          | some p =>
              rcases p with ⟨n, rest⟩
              simp only [parseUnary, hpu, Option.map_some] at hih ⊢
              have hrun := h1.trans hih
              have hEq : Function.update (Function.update (Function.update (Function.update S₁ .work rest)
                  .qrev (false :: List.replicate n true ++ S₁ .qrev))
                  .xlen (List.replicate n true ++ S₁ .xlen))
                  .base (List.replicate n true ++ S₁ .base) =
                  Function.update (Function.update (Function.update (Function.update S .work rest)
                    .qrev (false :: List.replicate (n + 1) true ++ S .qrev))
                    .xlen (List.replicate (n + 1) true ++ S .xlen))
                    .base (List.replicate (n + 1) true ++ S .base) := by
                funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
              rw [hEq] at hrun
              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s3Prep_parseX (e : ℕ) (v : Option Bool) (S : S3PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S k = []) :
    if (S .xlen).length ≤ (S .work).length then
      Runs (s3PrepProg e) ⟨some .parseX, v, S⟩
        ⟨some .readW, none,
          Function.update
            (Function.update
              (Function.update S .xlen [])
              .work ((S .work).drop (S .xlen).length))
            .qrev (((S .work).take (S .xlen).length).reverse ++ S .qrev)⟩
        ((S .xlen).length + 1)
    else
      ∃ steps, Runs (s3PrepProg e) ⟨some .parseX, v, S⟩
          ⟨none, none, Function.update (fun _ => []) .io
            (false :: BitEncoding.frame ((S .work).reverse ++ S .qrev).reverse ++ S .io)⟩ steps ∧
        steps ≤ 2 * (S .work).length + (S .qrev).length + (S .xlen).length + (S .base).length + 7 := by
  generalize hx : S .xlen = xl
  induction xl generalizing v S with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append, Nat.zero_add]
      apply Runs.step
      simp only [step, s3PrepProg, stepAux, hx, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hx]
  | cons _ xs ih =>
      cases hw : S .work with
      | nil =>
          simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, ↓reduceIte,
            List.reverse_nil, List.nil_append]
          let S₁ := Function.update S .xlen xs
          have h1 : Runs (s3PrepProg e) ⟨some .parseX, v, S⟩ ⟨some .failXLen, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s3PrepProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = [] := by simp [hw]
            rw [hw1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [S₁, hw]
          obtain ⟨s₂, h2, hs₂⟩ := s3Prep_failXLen e none S₁ (fun k h1 h2 h3 h4 => by
            by_cases hkw : k = .work
            · subst hkw; simp [S₁, hw]
            · simp [S₁, h3]; exact hother k h1 hkw h2 h3 h4)
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          have hS₁_q : S₁ .qrev = S .qrev := by simp [S₁]
          rw [hS₁_io, hS₁_q] at h2
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁, hw] at hs₂; omega
      | cons c cs =>
          let S₁ := Function.update
            (Function.update (Function.update S .xlen xs) .work cs)
            .qrev (c :: S .qrev)
          have h1 : Runs (s3PrepProg e) ⟨some .parseX, v, S⟩ ⟨some .parseX, some c, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s3PrepProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = c :: cs := by simp [hw]
            rw [hw1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
              List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .qrev → k ≠ .xlen → k ≠ .base → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5
            have : S₁ k = S k := by simp [S₁, h2, h3, h4]
            rw [this]; exact hother k h1 h2 h3 h4 h5
          have hih := ih (some c) S₁ hoth₁ (by simp [S₁])
          have hS₁_work : S₁ .work = cs := by simp [S₁]
          rw [hS₁_work] at hih
          simp only [List.length_cons, Nat.succ_le_succ_iff]
          by_cases hle : xs.length ≤ cs.length
          · simp only [hle, ↓reduceIte] at hih ⊢
            have hrun := h1.trans hih
            have hEq : Function.update (Function.update (Function.update S₁ .xlen [])
                .work (cs.drop xs.length)) .qrev ((cs.take xs.length).reverse ++ S₁ .qrev) =
                Function.update (Function.update (Function.update S .xlen [])
                  .work ((c :: cs).drop (xs.length + 1)))
                  .qrev (((c :: cs).take (xs.length + 1)).reverse ++ S .qrev) := by
              funext k; cases k <;> simp [S₁]
            rw [hEq] at hrun
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun
          · simp only [hle, ↓reduceIte] at hih ⊢
            obtain ⟨s₂, h2, hs₂⟩ := hih
            have hS₁_io : S₁ .io = S .io := by simp [S₁]
            have hS₁_q : cs.reverse ++ S₁ .qrev = (c :: cs).reverse ++ S .qrev := by simp [S₁]
            rw [hS₁_io, hS₁_q] at h2
            refine ⟨1 + s₂, h1.trans h2, ?_⟩
            simp [S₁] at hs₂; omega

private theorem s3Prep_readW (e : ℕ) (v : Option Bool) (S : S3PrepStack → Bits) :
    Runs (s3PrepProg e) ⟨some .readW, v, S⟩
      ⟨some .prepPow, none,
        Function.update
          (Function.update
            (Function.update
              (Function.update S .work [])
              .qrev ((S .work).reverse ++ S .qrev))
            .cap (List.replicate (S .work).length true ++ S .cap))
          .wlen (List.replicate (S .work).length true ++ S .wlen)⟩
      ((S .work).length + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, s3PrepProg, stepAux, hw, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, List.length_nil,
        List.replicate_zero]
      congr 2; funext k; cases k <;> simp [hw]
  | cons c cs ih =>
      let S₁ := Function.update
        (Function.update
          (Function.update (Function.update S .work cs) .qrev (c :: S .qrev))
          .cap (true :: S .cap))
        .wlen (true :: S .wlen)
      have h1 : Runs (s3PrepProg e) ⟨some .readW, v, S⟩ ⟨some .readW, some c, S₁⟩ 1 := by
        apply Runs.step
        simp only [step, s3PrepProg, stepAux, hw, List.head?_cons, Option.isSome_some,
          Bool.cond_true, Option.getD_some, List.tail_cons]
        rfl
      have h2 := ih (some c) S₁ (by simp [S₁])
      have hEq : Function.update (Function.update (Function.update (Function.update S₁ .work [])
          .qrev (cs.reverse ++ S₁ .qrev))
          .cap (List.replicate cs.length true ++ S₁ .cap))
          .wlen (List.replicate cs.length true ++ S₁ .wlen) =
          Function.update (Function.update (Function.update (Function.update S .work [])
            .qrev ((c :: cs).reverse ++ S .qrev))
            .cap (List.replicate (c :: cs).length true ++ S .cap))
            .wlen (List.replicate (c :: cs).length true ++ S .wlen) := by
        funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
      rw [hEq] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

private theorem s3Prep_cmpLen (e : ℕ) (v : Option Bool) (S : S3PrepStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .qrev → k ≠ .wlen → k ≠ .acc → k ≠ .base → k ≠ .cap → S k = []) :
    ∃ steps, Runs (s3PrepProg e) ⟨some .cmpLen, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io
          (decide ((S .wlen).length ≤ (S .acc).length) ::
            BitEncoding.frame (S .qrev).reverse ++ S .io)⟩ steps ∧
      steps ≤ (S .wlen).length + (S .acc).length + (S .base).length + (S .cap).length +
        (S .qrev).length + 10 := by
  generalize hwl : S .wlen = wl
  induction wl generalizing v S with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, decide_true]
      have h1 : Runs (s3PrepProg e) ⟨some .cmpLen, v, S⟩ ⟨some .cleanTrue1, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s3PrepProg, stepAux, hwl, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .wlen
        · subst hk; simp [hwl]
        · simp [hk]
      have h2 := runs_clear (s3PrepProg e) .acc .cleanTrue1 .cleanTrue2 rfl none S
      let S₂ := Function.update S .acc []
      have h3 := runs_clear (s3PrepProg e) .base .cleanTrue2 .cleanTrue3 rfl none S₂
      let S₃ := Function.update S₂ .base []
      have h4 := runs_clear (s3PrepProg e) .cap .cleanTrue3 .emitTrue rfl none S₃
      let S₄ := Function.update S₃ .cap []
      have hS₄ : S₄ = Function.update (Function.update (fun _ => []) .io (S .io))
          .qrev (S .qrev).reverse.reverse := by
        funext k; cases k <;> simp [S₄, S₃, S₂, hwl]
        all_goals exact hother _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h5 := s3Prep_emit e true none (S .io) (S .qrev).reverse
      rw [← hS₄] at h5
      refine ⟨_, (((h1.trans h2).trans h3).trans h4).trans h5, ?_⟩
      simp [S₃, S₂]; omega
  | cons _ ws ih =>
      cases hacc : S .acc with
      | nil =>
          simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, decide_false]
          let S₁ := Function.update S .wlen ws
          have h1 : Runs (s3PrepProg e) ⟨some .cmpLen, v, S⟩ ⟨some .cleanFalse1, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s3PrepProg, stepAux, hwl, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have ha1 : (Function.update S .wlen ws) .acc = [] := by simp [hacc]
            rw [ha1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [S₁, hacc]
          have h2 := runs_clear (s3PrepProg e) .wlen .cleanFalse1 .cleanFalse2 rfl none S₁
          let S₂ := Function.update S₁ .wlen []
          have h3 := runs_clear (s3PrepProg e) .base .cleanFalse2 .cleanFalse3 rfl none S₂
          let S₃ := Function.update S₂ .base []
          have h4 := runs_clear (s3PrepProg e) .cap .cleanFalse3 .emitFalse rfl none S₃
          let S₄ := Function.update S₃ .cap []
          have hS₄ : S₄ = Function.update (Function.update (fun _ => []) .io (S .io))
              .qrev (S .qrev).reverse.reverse := by
            funext k; cases k <;> simp [S₄, S₃, S₂, S₁, hacc]
            all_goals exact hother _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have h5 := s3Prep_emit e false none (S .io) (S .qrev).reverse
          rw [← hS₄] at h5
          refine ⟨_, (((h1.trans h2).trans h3).trans h4).trans h5, ?_⟩
          simp [S₃, S₂, S₁]; omega
      | cons a as =>
          let S₁ := Function.update (Function.update S .wlen ws) .acc as
          have h1 : Runs (s3PrepProg e) ⟨some .cmpLen, v, S⟩ ⟨some .cmpLen, some a, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s3PrepProg, stepAux, hwl, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have ha1 : (Function.update S .wlen ws) .acc = a :: as := by simp [hacc]
            rw [ha1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .qrev → k ≠ .wlen → k ≠ .acc → k ≠ .base → k ≠ .cap → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5 h6
            simp [S₁, h3, h4]; exact hother k h1 h2 h3 h4 h5 h6
          obtain ⟨s₂, h2, hs₂⟩ := ih (some a) S₁ hoth₁ (by simp [S₁])
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          have hS₁_qrev : S₁ .qrev = S .qrev := by simp [S₁]
          have hS₁_acc : S₁ .acc = as := by simp [S₁]
          rw [hS₁_io, hS₁_qrev, hS₁_acc] at h2
          simp only [List.length_cons, Nat.succ_le_succ_iff]
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁] at hs₂; omega

/-- Concrete `PurePoly` machine for the Step 3 pre-processor. -/
theorem purePoly_step3Prep (e : ℕ) :
    PurePoly (fun z => step3Branch e z :: BitEncoding.frame (step3Query z) ++ z) := by
  let P : Polynomial ℕ :=
    Polynomial.C (3 * e + 20) * (Polynomial.X + Polynomial.C 4) ^ 2 + Polynomial.C 100
  refine ⟨mkPurePolyComputer .io .io .saveIo (s3PrepProg e) P (fun z => ?_)⟩
  let S₀ : S3PrepStack → Bits := Function.update (fun _ => []) .io z
  have hSave := runs_transfer (s3PrepProg e) .io .save (by decide) .saveIo .dupSave rfl none S₀
  let S₁ := Function.update (Function.update S₀ .io []) .save ((S₀ .io).reverse ++ S₀ .save)
  have hDup := runs_dup (s3PrepProg e) .save .io .work (by decide) (by decide) (by decide)
    .dupSave .checkFirst rfl none S₁
  let S₂ := Function.update (Function.update (Function.update S₁ .save []) .io ((S₁ .save).reverse ++ S₁ .io))
    .work ((S₁ .save).reverse ++ S₁ .work)
  have hS₂ : S₂ = Function.update (Function.update (fun _ => []) .io z) .work z := by
    funext k; cases k <;> simp [S₂, S₁, S₀]
  have hInit : Runs (s3PrepProg e) ⟨some .saveIo, none, S₀⟩
      ⟨some .checkFirst, none, Function.update (Function.update (fun _ => []) .io z) .work z⟩
      (2 * z.length + 2) := by
    have hr : Runs (s3PrepProg e) ⟨some .saveIo, none, S₀⟩ ⟨some .checkFirst, none, S₂⟩
        ((S₀ .io).length + 1 + ((S₁ .save).length + 1)) := hSave.trans hDup
    rw [hS₂] at hr
    have hlen : (S₀ .io).length + 1 + ((S₁ .save).length + 1) = 2 * z.length + 2 := by
      simp [S₁, S₀]; omega
    rwa [hlen] at hr
  have hPoly : ∀ t, t ≤ e * ((z.length + 2) * (2 * (z.length + 1) + 4) +
      3 * (z.length + 1) + 6) + 15 * z.length + 40 → t ≤ P.eval z.length := by
    intro t ht
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have h1 : (z.length + 2) * (2 * (z.length + 1) + 4) + 3 * (z.length + 1) + 6 ≤
        3 * (z.length + 4) ^ 2 := by nlinarith
    have h2 : e * ((z.length + 2) * (2 * (z.length + 1) + 4) + 3 * (z.length + 1) + 6) ≤
        3 * e * (z.length + 4) ^ 2 := by
      calc e * _ ≤ e * (3 * (z.length + 4) ^ 2) := Nat.mul_le_mul_left e h1
        _ = 3 * e * (z.length + 4) ^ 2 := by ring
    nlinarith
  cases z with
  | nil =>
      simp only [step3Branch, step3Query]
      have hcf : Runs (s3PrepProg e)
          ⟨some .checkFirst, none, Function.update (Function.update (fun _ => []) .io []) .work []⟩
          ⟨some .emitFalse, none, Function.update (Function.update (fun _ => []) .io []) .qrev [].reverse⟩ 1 := by
        apply Runs.step
        simp only [step, s3PrepProg, stepAux, Function.update_self, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 2; funext k; cases k <;> simp
      have hem := s3Prep_emit e false none [] []
      exact ⟨_, (hInit.trans hcf).trans hem, hPoly _ (by simp)⟩
  | cons b0 rest =>
      cases b0 with
      | false =>
          simp only [step3Branch, step3Query]
          let S₃ : S3PrepStack → Bits :=
            Function.update (Function.update (fun _ => []) .io (false :: rest)) .work rest
          have hcf : Runs (s3PrepProg e)
              ⟨some .checkFirst, none, Function.update (Function.update (fun _ => []) .io (false :: rest)) .work (false :: rest)⟩
              ⟨some .failWork, some false, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s3PrepProg, stepAux, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃]
          have hfw := runs_clear (s3PrepProg e) .work .failWork .emitFalse rfl (some false) S₃
          have hS₄ : Function.update S₃ .work [] =
              Function.update (Function.update (fun _ => []) .io (false :: rest)) .qrev [].reverse := by
            funext k; cases k <;> simp [S₃]
          rw [hS₄] at hfw
          have hem := s3Prep_emit e false none (false :: rest) []
          refine ⟨_, ((hInit.trans hcf).trans hfw).trans hem, hPoly _ ?_⟩
          simp [S₃]; omega
      | true =>
          let z0 : Bits := true :: rest
          let S₃ : S3PrepStack → Bits :=
            Function.update (Function.update (fun _ => []) .io z0) .work rest
          have hcf : Runs (s3PrepProg e)
              ⟨some .checkFirst, none, Function.update (Function.update (fun _ => []) .io z0) .work z0⟩
              ⟨some .parseXLen, some true, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s3PrepProg, stepAux, z0, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃, z0]
          have hpxl := s3Prep_parseXLen e (some true) S₃ (fun k h1 h2 _ _ _ => by simp [S₃, h1, h2])
          have hS₃_work : S₃ .work = rest := by simp [S₃]
          have hS₃_io : S₃ .io = z0 := by simp [S₃]
          have hS₃_qrev : S₃ .qrev = [] := by simp [S₃]
          rw [hS₃_work] at hpxl
          cases hpu : parseUnary rest with
          | none =>
              have hpp : parsePair rest = none := by simp [parsePair, hpu]
              simp only [step3Branch, step3Query, hpp]
              simp only [hpu] at hpxl
              obtain ⟨s₂, h2, hs₂⟩ := hpxl
              rw [hS₃_io, hS₃_qrev, List.append_nil, List.reverse_reverse] at h2
              refine ⟨_, (hInit.trans hcf).trans h2, hPoly _ ?_⟩
              simp [S₃, z0] at hs₂ ⊢; omega
          | some p1 =>
              rcases p1 with ⟨n, r1⟩
              simp only [hpu] at hpxl
              have hrest_eq : rest = unary n ++ r1 := (parseUnary_eq_some_iff rest n r1).mp hpu
              have hn_le : n + 1 + r1.length = rest.length := by
                have := congrArg List.length hrest_eq; simp at this; omega
              let S₄ := Function.update
                (Function.update
                  (Function.update
                    (Function.update S₃ .work r1)
                    .qrev (false :: List.replicate n true ++ S₃ .qrev))
                  .xlen (List.replicate n true ++ S₃ .xlen))
                .base (List.replicate n true ++ S₃ .base)
              have hpx := s3Prep_parseX e (some false) S₄ (fun k h1 h2 h3 h4 h5 => by
                simp [S₄, S₃, h1, h2, h3, h4, h5])
              have hS₄_xlen : (S₄ .xlen).length = n := by simp [S₄, S₃]
              have hS₄_work : S₄ .work = r1 := by simp [S₄]
              have hS₄_io : S₄ .io = z0 := by simp [S₄, S₃]
              rw [hS₄_xlen, hS₄_work] at hpx
              by_cases hle : n ≤ r1.length
              · simp only [hle, ↓reduceIte] at hpx
                let x := r1.take n
                let w := r1.drop n
                have hpp : parsePair rest = some (x, w) := by
                  simp [parsePair, hpu, hle, x, w]
                simp only [step3Branch, step3Query, hpp]
                have hx_len : x.length = n := by simp [x, Nat.min_eq_left hle]
                have hrest_pair : rest = pairCode x w := (parsePair_eq_some_iff rest x w).mp hpp
                let S₅ := Function.update
                  (Function.update (Function.update S₄ .xlen []) .work w)
                  .qrev (x.reverse ++ S₄ .qrev)
                have hrw := s3Prep_readW e none S₅
                let S₆ := Function.update
                  (Function.update
                    (Function.update (Function.update S₅ .work [])
                      .qrev ((S₅ .work).reverse ++ S₅ .qrev))
                    .cap (List.replicate (S₅ .work).length true ++ S₅ .cap))
                  .wlen (List.replicate (S₅ .work).length true ++ S₅ .wlen)
                let S₇ := Function.update
                  (Function.update
                    (Function.update
                      (Function.update S₆ .cap (true :: S₆ .cap))
                      .base (true :: true :: S₆ .base))
                    .acc (true :: S₆ .acc))
                  .exp (List.replicate e true ++ S₆ .exp)
                have hprep : Runs (s3PrepProg e) ⟨some .prepPow, none, S₆⟩
                    ⟨some .powInit, none, S₇⟩ 1 := by
                  apply Runs.step
                  simp only [step, s3PrepProg, stepAux, stepAux_pushRep]
                  congr 2; funext k; cases k <;> simp [S₇]
                have hS₇_base : (S₇ .base).length = x.length + 2 := by
                  simp [S₇, S₆, S₅, S₄, S₃, hx_len]
                have hS₇_cap : (S₇ .cap).length = w.length + 1 := by
                  simp [S₇, S₆, S₅, S₄, S₃]
                have hS₇_exp : (S₇ .exp).length = e := by
                  simp [S₇, S₆, S₅, S₄, S₃]
                have hS₇_acc : (S₇ .acc).length = min (S₇ .cap).length 1 := by
                  simp [S₇, S₆, S₅, S₄, S₃]
                obtain ⟨S₈, spow, hpow, hspow, hb8, hcap8, hexp8, hacc8,
                    hnx8, hbt8, hat8, hct8, hoth8⟩ :=
                  runs_powCapped s3PrepPowStacks_distinct (s3PrepPowProg e) none S₇
                    (by simp only [s3PrepPowStacks]; omega)
                    (by simp only [s3PrepPowStacks]; exact hS₇_acc)
                    (by simp [s3PrepPowStacks, S₇, S₆, S₅, S₄, S₃])
                    (by simp [s3PrepPowStacks, S₇, S₆, S₅, S₄, S₃])
                    (by simp [s3PrepPowStacks, S₇, S₆, S₅, S₄, S₃])
                    (by simp [s3PrepPowStacks, S₇, S₆, S₅, S₄, S₃])
                simp only [s3PrepPowStacks, s3PrepPowLabels] at hpow hspow hb8 hcap8 hexp8 hacc8 hnx8 hbt8 hat8 hct8
                have hoth8_clean : ∀ k, k ≠ .io → k ≠ .qrev → k ≠ .wlen → k ≠ .acc →
                    k ≠ .base → k ≠ .cap → S₈ k = [] := by
                  intro k hk1 hk2 hk3 hk4 hk5 hk6
                  cases k
                  · exact absurd rfl hk1
                  · rw [hoth8 .save (by simp [PowCappedStacks.mem, s3PrepPowStacks])]
                    simp [S₇, S₆, S₅, S₄, S₃]
                  · rw [hoth8 .work (by simp [PowCappedStacks.mem, s3PrepPowStacks])]
                    simp [S₇, S₆]
                  · exact absurd rfl hk2
                  · rw [hoth8 .xlen (by simp [PowCappedStacks.mem, s3PrepPowStacks])]
                    simp [S₇, S₆, S₅]
                  · exact absurd rfl hk3
                  · exact absurd rfl hk5
                  · exact absurd rfl hk6
                  · exact hexp8
                  · exact absurd rfl hk4
                  · exact hnx8
                  · exact hbt8
                  · exact hat8
                  · exact hct8
                obtain ⟨scmp, hcmp, hscmp⟩ := s3Prep_cmpLen e none S₈ hoth8_clean
                have hS₈_io : S₈ .io = z0 := by
                  rw [hoth8 .io (by simp [PowCappedStacks.mem, s3PrepPowStacks])]
                  simp [S₇, S₆, S₅, S₄, S₃]
                have hS₈_wlen : (S₈ .wlen).length = w.length := by
                  rw [hoth8 .wlen (by simp [PowCappedStacks.mem, s3PrepPowStacks])]
                  simp [S₇, S₆, S₅, S₄, S₃]
                have hS₈_qrev : S₈ .qrev = rest.reverse := by
                  rw [hoth8 .qrev (by simp [PowCappedStacks.mem, s3PrepPowStacks]), hrest_pair]
                  simp [S₇, S₆, S₅, S₄, S₃, hx_len, pairCode, unary, List.reverse_append, List.append_assoc]
                have hdec : decide ((S₈ .wlen).length ≤ (S₈ .acc).length) =
                    decide (w.length ≤ (x.length + 2) ^ e) := by
                  rw [hS₈_wlen, hacc8, hS₇_base, hS₇_cap, hS₇_exp,
                    powCapped_eq (by omega : 1 ≤ x.length + 2)]
                  congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
                rw [hdec, hS₈_qrev, List.reverse_reverse, hS₈_io] at hcmp
                refine ⟨_, (((((hInit.trans hcf).trans hpxl).trans hpx).trans hrw).trans
                  (hprep.trans hpow)).trans hcmp, hPoly _ ?_⟩
                rw [hS₇_base, hS₇_cap, hS₇_exp] at hspow
                rw [hS₈_wlen, hacc8, hS₇_base, hS₇_cap, hS₇_exp, hb8, hS₇_base,
                  hcap8, hS₇_cap, hS₈_qrev, List.length_reverse] at hscmp
                have hpc_le : powCapped (x.length + 2) (w.length + 1) e ≤ w.length + 1 := by
                  rw [powCapped_eq (by omega)]; exact Nat.min_le_left _ _
                have hw_le : w.length ≤ rest.length := by simp [w]; omega
                have hmul_le : (x.length + 2) * (2 * (w.length + 1) + 4) + 3 * (w.length + 1) + 6 ≤
                    (z0.length + 2) * (2 * (z0.length + 1) + 4) + 3 * (z0.length + 1) + 6 := by
                  have hxl : x.length ≤ z0.length := by simp [z0]; omega
                  have hwl : w.length ≤ z0.length := by simp [z0]; omega
                  nlinarith
                have he_le : e * ((x.length + 2) * (2 * (w.length + 1) + 4) + 3 * (w.length + 1) + 6) ≤
                    e * ((z0.length + 2) * (2 * (z0.length + 1) + 4) + 3 * (z0.length + 1) + 6) :=
                  Nat.mul_le_mul_left e hmul_le
                have hS₅_w : (S₅ .work).length = w.length := by simp [S₅]
                rw [hS₅_w]
                simp only [z0, List.length_cons] at hmul_le he_le ⊢
                omega
              · simp only [hle, ↓reduceIte] at hpx
                have hpp : parsePair rest = none := by simp [parsePair, hpu, hle]
                simp only [step3Branch, step3Query, hpp]
                obtain ⟨sf, hf, hsf⟩ := hpx
                have hq_eq : (r1.reverse ++ S₄ .qrev).reverse = rest := by
                  rw [hrest_eq]
                  simp [S₄, S₃, unary, List.reverse_append]
                rw [hS₄_io, hq_eq] at hf
                refine ⟨_, ((hInit.trans hcf).trans hpxl).trans hf, hPoly _ ?_⟩
                simp [S₄, S₃, z0] at hsf ⊢; omega

end Step3Prep

/-! ## Section 5: Step 2 Post-Processor (`purePoly_step2Post`) -/

section Step2Post

private inductive S2PostStack
  | io | save | work | hdrRev | xlen | tlen
  | base | cap | exp | acc | next | bTmp | aTmp | cTmp
  deriving DecidableEq, Fintype

private inductive S2PostLabel
  | start
  | unframeHead | unframeSkipF | unframeSkipT
  | qSave | qDup | qCheckFirst | qParseXLen | qParseX | qParseD
  | skipSave | skipDup | skipCheckFirst
  | sParseXLen | sParseX | sParseD0 | sParseDPos | sReadTail | sPrepPow
  | powInit | powMulLoop | powAddAcc | powRestoreAcc
  | powFin1 | powFin2 | powFin3 | powFin4
  | cmpEq
  | succWork | succCleanBase | succCleanCap | succClearIo | succEmit | succPushHalt
  | failWork | failHdr | failXLen
  | failAll1 | failAll2 | failAll3 | failAll4 | failAll5 | failAll6 | failAll7 | failAll8
  | failPushHalt
  deriving DecidableEq, Fintype

private def s2PostPowStacks : PowCappedStacks S2PostStack where
  base := .base; cap := .cap; exp := .exp; acc := .acc
  next := .next; bTmp := .bTmp; aTmp := .aTmp; cTmp := .cTmp

private theorem s2PostPowStacks_distinct : s2PostPowStacks.Distinct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def s2PostPowLabels : PowCappedLabels S2PostLabel where
  lInit := .powInit; lMulLoop := .powMulLoop; lAddAcc := .powAddAcc
  lRestoreAcc := .powRestoreAcc; lFin1 := .powFin1; lFin2 := .powFin2
  lFin3 := .powFin3; lFin4 := .powFin4; lDone := .cmpEq

private def s2PostProg :
    S2PostLabel → Stmt (fun _ : S2PostStack => Bool) S2PostLabel (Option Bool)
  | .start =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .unframeHead))
            (.goto (fun _ => .skipSave)))
          (.load (fun _ => none) .halt))
  | .unframeHead =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.branch (fun v => v.getD false)
                  (.goto (fun _ => .unframeSkipT))
                  (.goto (fun _ => .unframeSkipF)))
                (.load (fun _ => none) .halt)))
            (.push .io (fun _ => true) (.load (fun _ => none) .halt)))
          (.load (fun _ => none) .halt))
  | .unframeSkipF =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.goto (fun _ => .unframeSkipF))
                (.load (fun _ => none) .halt)))
            (.push .io (fun _ => true) (.load (fun _ => none) .halt)))
          (.load (fun _ => none) .halt))
  | .unframeSkipT =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.goto (fun _ => .unframeSkipT))
                (.load (fun _ => none) .halt)))
            (.goto (fun _ => .qSave)))
          (.load (fun _ => none) .halt))
  | .qSave => transferStmt .io .save .qSave .qDup
  | .qDup => dupStmt .save .io .work .qDup .qCheckFirst
  | .qCheckFirst =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .qParseXLen))
            (.goto (fun _ => .failWork)))
          (.goto (fun _ => .failPushHalt)))
  | .qParseXLen =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .hdrRev (fun _ => true)
              (.push .xlen (fun _ => true) (.goto (fun _ => .qParseXLen))))
            (.push .hdrRev (fun _ => false) (.goto (fun _ => .qParseX))))
          (.goto (fun _ => .failHdr)))
  | .qParseX =>
      .pop .xlen (fun _ a => a)
        (.branch Option.isSome
          (.pop .work (fun _ a => a)
            (.branch Option.isSome
              (.push .hdrRev (fun v => v.getD false) (.goto (fun _ => .qParseX)))
              (.goto (fun _ => .failHdr))))
          (.goto (fun _ => .qParseD)))
  | .qParseD =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .hdrRev (fun _ => true) (.goto (fun _ => .qParseD)))
            (.push .hdrRev (fun _ => false) (.goto (fun _ => .succWork))))
          (.goto (fun _ => .failHdr)))
  | .skipSave => transferStmt .io .save .skipSave .skipDup
  | .skipDup => dupStmt .save .io .work .skipDup .skipCheckFirst
  | .skipCheckFirst =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .failWork))
            (.goto (fun _ => .sParseXLen)))
          (.goto (fun _ => .failPushHalt)))
  | .sParseXLen =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .hdrRev (fun _ => true)
              (.push .xlen (fun _ => true)
                (.push .base (fun _ => true) (.goto (fun _ => .sParseXLen)))))
            (.push .hdrRev (fun _ => false) (.goto (fun _ => .sParseX))))
          (.goto (fun _ => .failAll1)))
  | .sParseX =>
      .pop .xlen (fun _ a => a)
        (.branch Option.isSome
          (.pop .work (fun _ a => a)
            (.branch Option.isSome
              (.push .hdrRev (fun v => v.getD false) (.goto (fun _ => .sParseX)))
              (.goto (fun _ => .failAll1))))
          (.goto (fun _ => .sParseD0)))
  | .sParseD0 =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .hdrRev (fun _ => true)
              (.push .exp (fun _ => true) (.goto (fun _ => .sParseDPos))))
            (.goto (fun _ => .failAll1)))
          (.goto (fun _ => .failAll1)))
  | .sParseDPos =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .hdrRev (fun _ => true)
              (.push .exp (fun _ => true) (.goto (fun _ => .sParseDPos))))
            (.push .hdrRev (fun _ => false) (.goto (fun _ => .sReadTail))))
          (.goto (fun _ => .failAll1)))
  | .sReadTail =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .failAll1))
            (.push .cap (fun _ => true)
              (.push .tlen (fun _ => true) (.goto (fun _ => .sReadTail)))))
          (.goto (fun _ => .sPrepPow)))
  | .sPrepPow =>
      .push .cap (fun _ => true)
        (.push .base (fun _ => true)
          (.push .base (fun _ => true)
            (.push .acc (fun _ => true) (.goto (fun _ => .powInit)))))
  | .powInit =>
      .pop .exp (fun _ a => a)
        (.branch Option.isSome (.goto (fun _ => .powMulLoop)) (.goto (fun _ => .cmpEq)))
  | .powMulLoop =>
      .pop .base (fun _ a => a)
        (.branch Option.isSome
          (.push .bTmp (fun _ => true) (.goto (fun _ => .powAddAcc)))
          (.goto (fun _ => .powFin1)))
  | .powAddAcc =>
      .pop .acc (fun _ a => a)
        (.branch Option.isSome
          (.push .aTmp (fun _ => true)
            (.pop .cap (fun _ a => a)
              (.branch Option.isSome
                (.push .cTmp (fun _ => true)
                  (.push .next (fun _ => true) (.goto (fun _ => .powAddAcc))))
                (.goto (fun _ => .powAddAcc)))))
          (.goto (fun _ => .powRestoreAcc)))
  | .powRestoreAcc => transferStmt .aTmp .acc .powRestoreAcc .powMulLoop
  | .powFin1 => transferStmt .bTmp .base .powFin1 .powFin2
  | .powFin2 => transferStmt .cTmp .cap .powFin2 .powFin3
  | .powFin3 => clearStmt .acc .powFin3 .powFin4
  | .powFin4 => transferStmt .next .acc .powFin4 .powInit
  | .cmpEq =>
      .pop .tlen (fun _ a => a)
        (.branch Option.isSome
          (.pop .acc (fun _ a => a)
            (.branch Option.isSome
              (.goto (fun _ => .cmpEq))
              (.goto (fun _ => .failAll1))))
          (.pop .acc (fun _ a => a)
            (.branch Option.isSome
              (.goto (fun _ => .failAll1))
              (.goto (fun _ => .succCleanBase)))))
  | .succWork => clearStmt .work .succWork .succCleanBase
  | .succCleanBase => clearStmt .base .succCleanBase .succCleanCap
  | .succCleanCap => clearStmt .cap .succCleanCap .succClearIo
  | .succClearIo => clearStmt .io .succClearIo .succEmit
  | .succEmit => transferStmt .hdrRev .io .succEmit .succPushHalt
  | .succPushHalt => .push .io (fun _ => false) (.load (fun _ => none) .halt)
  | .failWork => clearStmt .work .failWork .failPushHalt
  | .failHdr => clearStmt .hdrRev .failHdr .failXLen
  | .failXLen => clearStmt .xlen .failXLen .failPushHalt
  | .failAll1 => clearStmt .work .failAll1 .failAll2
  | .failAll2 => clearStmt .hdrRev .failAll2 .failAll3
  | .failAll3 => clearStmt .xlen .failAll3 .failAll4
  | .failAll4 => clearStmt .base .failAll4 .failAll5
  | .failAll5 => clearStmt .exp .failAll5 .failAll6
  | .failAll6 => clearStmt .cap .failAll6 .failAll7
  | .failAll7 => clearStmt .tlen .failAll7 .failAll8
  | .failAll8 => clearStmt .acc .failAll8 .failPushHalt
  | .failPushHalt => .push .io (fun _ => true) (.load (fun _ => none) .halt)

private theorem s2PostPowProg :
    PowCappedProg s2PostPowStacks s2PostPowLabels s2PostProg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem s2Post_failAll (v : Option Bool) (S : S2PostStack → Bits)
    (hsave : S .save = []) (hnx : S .next = []) (hbt : S .bTmp = [])
    (hat : S .aTmp = []) (hct : S .cTmp = []) :
    ∃ steps, Runs s2PostProg ⟨some .failAll1, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
      steps ≤ (S .work).length + (S .hdrRev).length + (S .xlen).length + (S .base).length +
        (S .exp).length + (S .cap).length + (S .tlen).length + (S .acc).length + 9 := by
  have h1 := runs_clear s2PostProg .work .failAll1 .failAll2 rfl v S
  let S₁ := Function.update S .work []
  have h2 := runs_clear s2PostProg .hdrRev .failAll2 .failAll3 rfl none S₁
  let S₂ := Function.update S₁ .hdrRev []
  have h3 := runs_clear s2PostProg .xlen .failAll3 .failAll4 rfl none S₂
  let S₃ := Function.update S₂ .xlen []
  have h4 := runs_clear s2PostProg .base .failAll4 .failAll5 rfl none S₃
  let S₄ := Function.update S₃ .base []
  have h5 := runs_clear s2PostProg .exp .failAll5 .failAll6 rfl none S₄
  let S₅ := Function.update S₄ .exp []
  have h6 := runs_clear s2PostProg .cap .failAll6 .failAll7 rfl none S₅
  let S₆ := Function.update S₅ .cap []
  have h7 := runs_clear s2PostProg .tlen .failAll7 .failAll8 rfl none S₆
  let S₇ := Function.update S₆ .tlen []
  have h8 := runs_clear s2PostProg .acc .failAll8 .failPushHalt rfl none S₇
  let S₈ := Function.update S₇ .acc []
  have hS₈ : S₈ = Function.update (fun _ => []) .io (S .io) := by
    funext k; cases k <;> simp [S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁, hsave, hnx, hbt, hat, hct]
  have h9 : Runs s2PostProg ⟨some .failPushHalt, none, S₈⟩
      ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ 1 := by
    rw [hS₈]; apply Runs.step; simp [step, s2PostProg, stepAux]
  refine ⟨_, (((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9, ?_⟩
  simp [S₇, S₆, S₅, S₄, S₃, S₂, S₁]; omega

private theorem s2Post_succCleanBase (v : Option Bool) (S : S2PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .hdrRev → k ≠ .base → k ≠ .cap → S k = []) :
    ∃ steps, Runs s2PostProg ⟨some .succCleanBase, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io (false :: (S .hdrRev).reverse)⟩ steps ∧
      steps ≤ (S .base).length + (S .cap).length + (S .io).length + (S .hdrRev).length + 5 := by
  have h1 := runs_clear s2PostProg .base .succCleanBase .succCleanCap rfl v S
  let S₁ := Function.update S .base []
  have h2 := runs_clear s2PostProg .cap .succCleanCap .succClearIo rfl none S₁
  let S₂ := Function.update S₁ .cap []
  have h3 := runs_clear s2PostProg .io .succClearIo .succEmit rfl none S₂
  let S₃ := Function.update S₂ .io []
  have h4 := runs_transfer s2PostProg .hdrRev .io (by decide) .succEmit .succPushHalt rfl none S₃
  let S₄ := Function.update (Function.update S₃ .hdrRev []) .io ((S₃ .hdrRev).reverse ++ S₃ .io)
  have hS₄ : S₄ = Function.update (fun _ => []) .io (S .hdrRev).reverse := by
    funext k; cases k <;> simp [S₄, S₃, S₂, S₁]
    all_goals exact hother _ (by decide) (by decide) (by decide) (by decide)
  have h5 : Runs s2PostProg ⟨some .succPushHalt, none, S₄⟩
      ⟨none, none, Function.update (fun _ => []) .io (false :: (S .hdrRev).reverse)⟩ 1 := by
    rw [hS₄]; apply Runs.step; simp [step, s2PostProg, stepAux]
  refine ⟨_, (((h1.trans h2).trans h3).trans h4).trans h5, ?_⟩
  simp [S₃, S₂, S₁]; omega

private theorem s2Post_failHdr (v : Option Bool) (S : S2PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .hdrRev → k ≠ .xlen → S k = []) :
    ∃ steps, Runs s2PostProg ⟨some .failHdr, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
      steps ≤ (S .hdrRev).length + (S .xlen).length + 3 := by
  have h1 := runs_clear s2PostProg .hdrRev .failHdr .failXLen rfl v S
  let S₁ := Function.update S .hdrRev []
  have h2 := runs_clear s2PostProg .xlen .failXLen .failPushHalt rfl none S₁
  let S₂ := Function.update S₁ .xlen []
  have hS₂ : S₂ = Function.update (fun _ => []) .io (S .io) := by
    funext k; cases k <;> simp [S₂, S₁]
    all_goals exact hother _ (by decide) (by decide) (by decide)
  have h3 : Runs s2PostProg ⟨some .failPushHalt, none, S₂⟩
      ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ 1 := by
    rw [hS₂]; apply Runs.step; simp [step, s2PostProg, stepAux]
  refine ⟨_, (h1.trans h2).trans h3, ?_⟩
  simp [S₁]; omega

private theorem s2Post_unframeSkipF (v : Option Bool) (xs : Bits) :
    match BitEncoding.unframe xs with
    | none =>
        ∃ steps, Runs s2PostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io xs⟩
            ⟨none, none, Function.update (fun _ => []) .io []⟩ steps ∧
          steps ≤ xs.length + 1
    | some (_, z) =>
        ∃ steps, Runs s2PostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io xs⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ steps ∧
          steps ≤ xs.length + 1 := by
  suffices h : ∀ n (xs : Bits), xs.length ≤ n → ∀ v : Option Bool,
      match BitEncoding.unframe xs with
      | none =>
          ∃ steps, Runs s2PostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io xs⟩
              ⟨none, none, Function.update (fun _ => []) .io []⟩ steps ∧
            steps ≤ xs.length + 1
      | some (_, z) =>
          ∃ steps, Runs s2PostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io xs⟩
              ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ steps ∧
            steps ≤ xs.length + 1 from h xs.length xs le_rfl v
  intro n
  induction n with
  | zero =>
      intro xs hlen v
      cases xs with
      | nil =>
          simp only [BitEncoding.unframe]
          refine ⟨1, Runs.step ?_, by simp⟩
          simp [step, s2PostProg, stepAux]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs hlen v
      cases xs with
      | nil =>
          simp only [BitEncoding.unframe]
          refine ⟨1, Runs.step ?_, by simp⟩
          simp [step, s2PostProg, stepAux]
      | cons b rest =>
          cases b with
          | false =>
              simp only [BitEncoding.unframe]
              refine ⟨1, Runs.step ?_, by simp⟩
              simp [step, s2PostProg, stepAux]
          | true =>
              cases rest with
              | nil =>
                  simp only [BitEncoding.unframe]
                  refine ⟨1, Runs.step ?_, by simp⟩
                  simp [step, s2PostProg, stepAux]
              | cons c cs =>
                  have h1 : Runs s2PostProg
                      ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io (true :: c :: cs)⟩
                      ⟨some .unframeSkipF, some c, Function.update (fun _ => []) .io cs⟩ 1 := by
                    apply Runs.step
                    simp [step, s2PostProg, stepAux]
                  have hih := ih cs (by simp at hlen; omega) (some c)
                  cases hu : BitEncoding.unframe cs with
                  | none =>
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at hih ⊢
                      obtain ⟨s₂, h2, hs₂⟩ := hih
                      exact ⟨1 + s₂, h1.trans h2, by simp; omega⟩
                  | some p =>
                      rcases p with ⟨w, z⟩
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure] at hih ⊢
                      obtain ⟨s₂, h2, hs₂⟩ := hih
                      exact ⟨1 + s₂, h1.trans h2, by simp; omega⟩

private theorem s2Post_unframeSkipT (v : Option Bool) (xs : Bits) :
    match BitEncoding.unframe xs with
    | none =>
        ∃ steps, Runs s2PostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io xs⟩
            ⟨none, none, Function.update (fun _ => []) .io []⟩ steps ∧
          steps ≤ xs.length + 1
    | some (_, z) =>
        ∃ steps, Runs s2PostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io xs⟩
            ⟨some .qSave, some false, Function.update (fun _ => []) .io z⟩ steps ∧
          steps ≤ xs.length + 1 := by
  suffices h : ∀ n (xs : Bits), xs.length ≤ n → ∀ v : Option Bool,
      match BitEncoding.unframe xs with
      | none =>
          ∃ steps, Runs s2PostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io xs⟩
              ⟨none, none, Function.update (fun _ => []) .io []⟩ steps ∧
            steps ≤ xs.length + 1
      | some (_, z) =>
          ∃ steps, Runs s2PostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io xs⟩
              ⟨some .qSave, some false, Function.update (fun _ => []) .io z⟩ steps ∧
            steps ≤ xs.length + 1 from h xs.length xs le_rfl v
  intro n
  induction n with
  | zero =>
      intro xs hlen v
      cases xs with
      | nil =>
          simp only [BitEncoding.unframe]
          refine ⟨1, Runs.step ?_, by simp⟩
          simp [step, s2PostProg, stepAux]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs hlen v
      cases xs with
      | nil =>
          simp only [BitEncoding.unframe]
          refine ⟨1, Runs.step ?_, by simp⟩
          simp [step, s2PostProg, stepAux]
      | cons b rest =>
          cases b with
          | false =>
              simp only [BitEncoding.unframe]
              refine ⟨1, Runs.step ?_, by simp⟩
              simp [step, s2PostProg, stepAux]
          | true =>
              cases rest with
              | nil =>
                  simp only [BitEncoding.unframe]
                  refine ⟨1, Runs.step ?_, by simp⟩
                  simp [step, s2PostProg, stepAux]
              | cons c cs =>
                  have h1 : Runs s2PostProg
                      ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io (true :: c :: cs)⟩
                      ⟨some .unframeSkipT, some c, Function.update (fun _ => []) .io cs⟩ 1 := by
                    apply Runs.step
                    simp [step, s2PostProg, stepAux]
                  have hih := ih cs (by simp at hlen; omega) (some c)
                  cases hu : BitEncoding.unframe cs with
                  | none =>
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at hih ⊢
                      obtain ⟨s₂, h2, hs₂⟩ := hih
                      exact ⟨1 + s₂, h1.trans h2, by simp; omega⟩
                  | some p =>
                      rcases p with ⟨w, z⟩
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure] at hih ⊢
                      obtain ⟨s₂, h2, hs₂⟩ := hih
                      exact ⟨1 + s₂, h1.trans h2, by simp; omega⟩

private theorem s2Post_qParseXLen (v : Option Bool) (S : S2PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .hdrRev → k ≠ .xlen → S k = []) :
    match parseUnary (S .work) with
    | none =>
        ∃ steps, Runs s2PostProg ⟨some .qParseXLen, v, S⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
          steps ≤ 3 * (S .work).length + (S .hdrRev).length + (S .xlen).length + 4
    | some (n, rest) =>
        Runs s2PostProg ⟨some .qParseXLen, v, S⟩
          ⟨some .qParseX, some false,
            Function.update
              (Function.update
                (Function.update S .work rest)
                .hdrRev (false :: List.replicate n true ++ S .hdrRev))
              .xlen (List.replicate n true ++ S .xlen)⟩
          (n + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs s2PostProg ⟨some .qParseXLen, v, S⟩ ⟨some .failHdr, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s2PostProg, stepAux, hw, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .work
        · subst hk; simp [hw]
        · simp [hk]
      obtain ⟨s₂, h2, hs₂⟩ := s2Post_failHdr none S (fun k h1 h2 h3 => by
        by_cases hkw : k = .work
        · subst hkw; exact hw
        · exact hother k h1 hkw h2 h3)
      exact ⟨1 + s₂, h1.trans h2, by omega⟩
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          apply Runs.step
          simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
            Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp
      | true =>
          let S₁ := Function.update
            (Function.update (Function.update S .work bs) .hdrRev (true :: S .hdrRev))
            .xlen (true :: S .xlen)
          have h1 : Runs s2PostProg ⟨some .qParseXLen, v, S⟩ ⟨some .qParseXLen, some true, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .hdrRev → k ≠ .xlen → S₁ k = [] := by
            intro k h1 h2 h3 h4
            have : S₁ k = S k := by simp [S₁, h2, h3, h4]
            rw [this]; exact hother k h1 h2 h3 h4
          have hih := ih (some true) S₁ hoth₁ (by simp [S₁])
          cases hpu : parseUnary bs with
          | none =>
              simp only [parseUnary, hpu, Option.map_none] at hih ⊢
              obtain ⟨s₂, h2, hs₂⟩ := hih
              have hS₁_io : S₁ .io = S .io := by simp [S₁]
              rw [hS₁_io] at h2
              refine ⟨1 + s₂, h1.trans h2, ?_⟩
              simp [S₁] at hs₂ ⊢; omega
          | some p =>
              rcases p with ⟨n, rest⟩
              simp only [parseUnary, hpu, Option.map_some] at hih ⊢
              have hrun := h1.trans hih
              have hEq : Function.update (Function.update (Function.update S₁ .work rest)
                  .hdrRev (false :: List.replicate n true ++ S₁ .hdrRev))
                  .xlen (List.replicate n true ++ S₁ .xlen) =
                  Function.update (Function.update (Function.update S .work rest)
                    .hdrRev (false :: List.replicate (n + 1) true ++ S .hdrRev))
                    .xlen (List.replicate (n + 1) true ++ S .xlen) := by
                funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
              rw [hEq] at hrun
              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s2Post_qParseX (v : Option Bool) (S : S2PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .hdrRev → k ≠ .xlen → S k = []) :
    if (S .xlen).length ≤ (S .work).length then
      Runs s2PostProg ⟨some .qParseX, v, S⟩
        ⟨some .qParseD, none,
          Function.update
            (Function.update
              (Function.update S .xlen [])
              .work ((S .work).drop (S .xlen).length))
            .hdrRev (((S .work).take (S .xlen).length).reverse ++ S .hdrRev)⟩
        ((S .xlen).length + 1)
    else
      ∃ steps, Runs s2PostProg ⟨some .qParseX, v, S⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
        steps ≤ 2 * (S .work).length + (S .hdrRev).length + (S .xlen).length + 4 := by
  generalize hx : S .xlen = xl
  induction xl generalizing v S with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append, Nat.zero_add]
      apply Runs.step
      simp only [step, s2PostProg, stepAux, hx, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hx]
  | cons _ xs ih =>
      cases hw : S .work with
      | nil =>
          simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, ↓reduceIte]
          let S₁ := Function.update S .xlen xs
          have h1 : Runs s2PostProg ⟨some .qParseX, v, S⟩ ⟨some .failHdr, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = [] := by simp [hw]
            rw [hw1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [S₁, hw]
          obtain ⟨s₂, h2, hs₂⟩ := s2Post_failHdr none S₁ (fun k h1 h2 h3 => by
            by_cases hkw : k = .work
            · subst hkw; simp [S₁, hw]
            · simp [S₁, h3]; exact hother k h1 hkw h2 h3)
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          rw [hS₁_io] at h2
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁, hw] at hs₂; omega
      | cons c cs =>
          let S₁ := Function.update
            (Function.update (Function.update S .xlen xs) .work cs)
            .hdrRev (c :: S .hdrRev)
          have h1 : Runs s2PostProg ⟨some .qParseX, v, S⟩ ⟨some .qParseX, some c, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = c :: cs := by simp [hw]
            rw [hw1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
              List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .hdrRev → k ≠ .xlen → S₁ k = [] := by
            intro k h1 h2 h3 h4
            have : S₁ k = S k := by simp [S₁, h2, h3, h4]
            rw [this]; exact hother k h1 h2 h3 h4
          have hih := ih (some c) S₁ hoth₁ (by simp [S₁])
          have hS₁_work : S₁ .work = cs := by simp [S₁]
          rw [hS₁_work] at hih
          simp only [List.length_cons, Nat.succ_le_succ_iff]
          by_cases hle : xs.length ≤ cs.length
          · simp only [hle, ↓reduceIte] at hih ⊢
            have hrun := h1.trans hih
            have hEq : Function.update (Function.update (Function.update S₁ .xlen [])
                .work (cs.drop xs.length)) .hdrRev ((cs.take xs.length).reverse ++ S₁ .hdrRev) =
                Function.update (Function.update (Function.update S .xlen [])
                  .work ((c :: cs).drop (xs.length + 1)))
                  .hdrRev (((c :: cs).take (xs.length + 1)).reverse ++ S .hdrRev) := by
              funext k; cases k <;> simp [S₁]
            rw [hEq] at hrun
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun
          · simp only [hle, ↓reduceIte] at hih ⊢
            obtain ⟨s₂, h2, hs₂⟩ := hih
            have hS₁_io : S₁ .io = S .io := by simp [S₁]
            rw [hS₁_io] at h2
            refine ⟨1 + s₂, h1.trans h2, ?_⟩
            simp [S₁] at hs₂; omega

private theorem s2Post_qParseD (v : Option Bool) (S : S2PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .hdrRev → S k = []) :
    match parseUnary (S .work) with
    | none =>
        ∃ steps, Runs s2PostProg ⟨some .qParseD, v, S⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
          steps ≤ 2 * (S .work).length + (S .hdrRev).length + 4
    | some (d, rest) =>
        Runs s2PostProg ⟨some .qParseD, v, S⟩
          ⟨some .succWork, some false,
            Function.update
              (Function.update S .work rest)
              .hdrRev (false :: List.replicate d true ++ S .hdrRev)⟩
          (d + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs s2PostProg ⟨some .qParseD, v, S⟩ ⟨some .failHdr, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s2PostProg, stepAux, hw, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .work
        · subst hk; simp [hw]
        · simp [hk]
      obtain ⟨s₂, h2, hs₂⟩ := s2Post_failHdr none S (fun k h1 h2 _ => by
        by_cases hkw : k = .work
        · subst hkw; exact hw
        · exact hother k h1 hkw h2)
      have hxl : S .xlen = [] := hother .xlen (by decide) (by decide) (by decide)
      rw [hxl] at hs₂
      exact ⟨1 + s₂, h1.trans h2, by simp at hs₂ ⊢; omega⟩
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          apply Runs.step
          simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
            Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
            List.replicate_zero, List.nil_append]
          rfl
      | true =>
          let S₁ := Function.update (Function.update S .work bs) .hdrRev (true :: S .hdrRev)
          have h1 : Runs s2PostProg ⟨some .qParseD, v, S⟩ ⟨some .qParseD, some true, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .hdrRev → S₁ k = [] := by
            intro k h1 h2 h3
            have : S₁ k = S k := by simp [S₁, h2, h3]
            rw [this]; exact hother k h1 h2 h3
          have hih := ih (some true) S₁ hoth₁ (by simp [S₁])
          cases hpu : parseUnary bs with
          | none =>
              simp only [parseUnary, hpu, Option.map_none] at hih ⊢
              obtain ⟨s₂, h2, hs₂⟩ := hih
              have hS₁_io : S₁ .io = S .io := by simp [S₁]
              rw [hS₁_io] at h2
              refine ⟨1 + s₂, h1.trans h2, ?_⟩
              simp [S₁] at hs₂ ⊢; omega
          | some p =>
              rcases p with ⟨d, rest⟩
              simp only [parseUnary, hpu, Option.map_some] at hih ⊢
              have hrun := h1.trans hih
              have hEq : Function.update (Function.update S₁ .work rest)
                  .hdrRev (false :: List.replicate d true ++ S₁ .hdrRev) =
                  Function.update (Function.update S .work rest)
                    .hdrRev (false :: List.replicate (d + 1) true ++ S .hdrRev) := by
                funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
              rw [hEq] at hrun
              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s2Post_qSave (v : Option Bool) (z : Bits) :
    ∃ steps, Runs s2PostProg ⟨some .qSave, v, Function.update (fun _ => []) .io z⟩
        ⟨none, none, Function.update (fun _ => []) .io (step2OnQuery [true] z)⟩ steps ∧
      steps ≤ 12 * z.length + 25 := by
  let S₀ : S2PostStack → Bits := Function.update (fun _ => []) .io z
  have hSave := runs_transfer s2PostProg .io .save (by decide) .qSave .qDup rfl v S₀
  let S₁ := Function.update (Function.update S₀ .io []) .save ((S₀ .io).reverse ++ S₀ .save)
  have hDup := runs_dup s2PostProg .save .io .work (by decide) (by decide) (by decide)
    .qDup .qCheckFirst rfl none S₁
  let S₂ := Function.update (Function.update (Function.update S₁ .save []) .io ((S₁ .save).reverse ++ S₁ .io))
    .work ((S₁ .save).reverse ++ S₁ .work)
  have hS₂ : S₂ = Function.update (Function.update (fun _ => []) .io z) .work z := by
    funext k; cases k <;> simp [S₂, S₁, S₀]
  have hInit : Runs s2PostProg ⟨some .qSave, v, S₀⟩
      ⟨some .qCheckFirst, none, Function.update (Function.update (fun _ => []) .io z) .work z⟩
      (2 * z.length + 2) := by
    have hr : Runs s2PostProg ⟨some .qSave, v, S₀⟩ ⟨some .qCheckFirst, none, S₂⟩
        ((S₀ .io).length + 1 + ((S₁ .save).length + 1)) := hSave.trans hDup
    rw [hS₂] at hr
    have hlen : (S₀ .io).length + 1 + ((S₁ .save).length + 1) = 2 * z.length + 2 := by
      simp [S₁, S₀]; omega
    rwa [hlen] at hr
  cases z with
  | nil =>
      simp only [step2OnQuery]
      have h1 : Runs s2PostProg
          ⟨some .qCheckFirst, none, Function.update (Function.update (fun _ => []) .io []) .work []⟩
          ⟨some .failPushHalt, none, Function.update (fun _ => []) .io []⟩ 1 := by
        apply Runs.step
        simp only [step, s2PostProg, stepAux, Function.update_self, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 2; funext k; cases k <;> simp
      have h2 : Runs s2PostProg ⟨some .failPushHalt, none, Function.update (fun _ => []) .io []⟩
          ⟨none, none, Function.update (fun _ => []) .io [true]⟩ 1 := by
        apply Runs.step; simp [step, s2PostProg, stepAux]
      exact ⟨_, (hInit.trans h1).trans h2, by simp⟩
  | cons b0 rest =>
      cases b0 with
      | false =>
          simp only [step2OnQuery]
          let S₃ : S2PostStack → Bits :=
            Function.update (Function.update (fun _ => []) .io (false :: rest)) .work rest
          have h1 : Runs s2PostProg
              ⟨some .qCheckFirst, none, Function.update (Function.update (fun _ => []) .io (false :: rest)) .work (false :: rest)⟩
              ⟨some .failWork, some false, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃]
          have h2 := runs_clear s2PostProg .work .failWork .failPushHalt rfl (some false) S₃
          have hS₄ : Function.update S₃ .work [] = Function.update (fun _ => []) .io (false :: rest) := by
            funext k; cases k <;> simp [S₃]
          rw [hS₄] at h2
          have h3 : Runs s2PostProg ⟨some .failPushHalt, none, Function.update (fun _ => []) .io (false :: rest)⟩
              ⟨none, none, Function.update (fun _ => []) .io (true :: false :: rest)⟩ 1 := by
            apply Runs.step; simp [step, s2PostProg, stepAux]
          refine ⟨_, ((hInit.trans h1).trans h2).trans h3, ?_⟩
          simp [S₃]; omega
      | true =>
          let z0 : Bits := true :: rest
          let S₃ : S2PostStack → Bits :=
            Function.update (Function.update (fun _ => []) .io z0) .work rest
          have h1 : Runs s2PostProg
              ⟨some .qCheckFirst, none, Function.update (Function.update (fun _ => []) .io z0) .work z0⟩
              ⟨some .qParseXLen, some true, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, z0, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃, z0]
          have hpxl := s2Post_qParseXLen (some true) S₃ (fun k h1 h2 _ _ => by simp [S₃, h1, h2])
          have hS₃_work : S₃ .work = rest := by simp [S₃]
          have hS₃_io : S₃ .io = z0 := by simp [S₃]
          rw [hS₃_work] at hpxl
          cases hpu : parseUnary rest with
          | none =>
              have hph : parseHeader rest = none := by simp [parseHeader, parsePair, hpu]
              simp only [step2OnQuery, hph]
              simp only [hpu] at hpxl
              obtain ⟨sf, hf, hsf⟩ := hpxl
              rw [hS₃_io] at hf
              refine ⟨_, (hInit.trans h1).trans hf, ?_⟩
              simp [S₃, z0] at hsf ⊢; omega
          | some p1 =>
              rcases p1 with ⟨n, r1⟩
              simp only [hpu] at hpxl
              have hrest_eq : rest = unary n ++ r1 := (parseUnary_eq_some_iff rest n r1).mp hpu
              have hn_le : n + 1 + r1.length = rest.length := by
                have := congrArg List.length hrest_eq; simp at this; omega
              let S₄ := Function.update
                (Function.update (Function.update S₃ .work r1)
                  .hdrRev (false :: List.replicate n true ++ S₃ .hdrRev))
                .xlen (List.replicate n true ++ S₃ .xlen)
              have hpx := s2Post_qParseX (some false) S₄ (fun k h1 h2 h3 h4 => by
                simp [S₄, S₃, h1, h2, h3, h4])
              have hS₄_xlen : (S₄ .xlen).length = n := by simp [S₄, S₃]
              have hS₄_work : S₄ .work = r1 := by simp [S₄]
              have hS₄_io : S₄ .io = z0 := by simp [S₄, S₃]
              rw [hS₄_xlen, hS₄_work] at hpx
              by_cases hle : n ≤ r1.length
              · simp only [hle, ↓reduceIte] at hpx
                let x := r1.take n
                let afterX := r1.drop n
                have hpp : parsePair rest = some (x, afterX) := by
                  simp [parsePair, hpu, hle, x, afterX]
                have hx_len : x.length = n := by simp [x, Nat.min_eq_left hle]
                let S₅ := Function.update
                  (Function.update (Function.update S₄ .xlen []) .work afterX)
                  .hdrRev (x.reverse ++ S₄ .hdrRev)
                have hpd := s2Post_qParseD none S₅ (fun k h1 h2 h3 => by
                  cases k <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | simp [S₅, S₄, S₃])
                have hS₅_work : S₅ .work = afterX := by simp [S₅]
                have hS₅_io : S₅ .io = z0 := by simp [S₅, S₄, S₃]
                rw [hS₅_work] at hpd
                cases hpuD : parseUnary afterX with
                | none =>
                    have hph : parseHeader rest = none := by simp [parseHeader, hpp, hpuD]
                    simp only [step2OnQuery, hph]
                    simp only [hpuD] at hpd
                    obtain ⟨sf, hf, hsf⟩ := hpd
                    rw [hS₅_io] at hf
                    refine ⟨_, (((hInit.trans h1).trans hpxl).trans hpx).trans hf, ?_⟩
                    simp [S₅, S₄, S₃, z0, x, afterX] at hsf ⊢; omega
                | some p2 =>
                    rcases p2 with ⟨d, w⟩
                    have hph : parseHeader rest = some (x, d, w) := by simp [parseHeader, hpp, hpuD]
                    simp only [step2OnQuery, hph]
                    simp only [hpuD] at hpd
                    have haX_eq : afterX = unary d ++ w := (parseUnary_eq_some_iff afterX d w).mp hpuD
                    have hdw_len : d + 1 + w.length = afterX.length := by
                      have := congrArg List.length haX_eq; simp at this; omega
                    let S₆ := Function.update (Function.update S₅ .work w)
                      .hdrRev (false :: List.replicate d true ++ S₅ .hdrRev)
                    have hsw := runs_clear s2PostProg .work .succWork .succCleanBase rfl (some false) S₆
                    let S₇ := Function.update S₆ .work []
                    obtain ⟨sc, hc, hsc⟩ := s2Post_succCleanBase none S₇ (fun k h1 h2 h3 h4 => by
                      cases k <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | simp [S₇, S₆, S₅, S₄, S₃])
                    have hhdr : (S₇ .hdrRev).reverse = header x d := by
                      have hrev : S₇ .hdrRev = (header x d).reverse := by
                        simp [S₇, S₆, S₅, S₄, S₃, hx_len, header, unary, List.reverse_append, List.append_assoc]
                      rw [hrev, List.reverse_reverse]
                    rw [hhdr] at hc
                    refine ⟨_, ((((hInit.trans h1).trans hpxl).trans hpx).trans hpd).trans (hsw.trans hc), ?_⟩
                    simp [S₇, S₆, S₅, S₄, S₃, z0, x, afterX] at hsc hdw_len ⊢; omega
              · simp only [hle, ↓reduceIte] at hpx
                have hph : parseHeader rest = none := by simp [parseHeader, parsePair, hpu, hle]
                simp only [step2OnQuery, hph]
                obtain ⟨sf, hf, hsf⟩ := hpx
                rw [hS₄_io] at hf
                refine ⟨_, ((hInit.trans h1).trans hpxl).trans hf, ?_⟩
                simp [S₄, S₃, z0] at hsf ⊢; omega

private theorem s2Post_sParseXLen (v : Option Bool) (S : S2PostStack → Bits)
    (hsave : S .save = []) (hnx : S .next = []) (hbt : S .bTmp = [])
    (hat : S .aTmp = []) (hct : S .cTmp = []) :
    match parseUnary (S .work) with
    | none =>
        ∃ steps, Runs s2PostProg ⟨some .sParseXLen, v, S⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
          steps ≤ 4 * (S .work).length + (S .hdrRev).length + (S .xlen).length + (S .base).length +
            (S .exp).length + (S .cap).length + (S .tlen).length + (S .acc).length + 10
    | some (n, rest) =>
        Runs s2PostProg ⟨some .sParseXLen, v, S⟩
          ⟨some .sParseX, some false,
            Function.update
              (Function.update
                (Function.update
                  (Function.update S .work rest)
                  .hdrRev (false :: List.replicate n true ++ S .hdrRev))
                .xlen (List.replicate n true ++ S .xlen))
              .base (List.replicate n true ++ S .base)⟩
          (n + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs s2PostProg ⟨some .sParseXLen, v, S⟩ ⟨some .failAll1, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s2PostProg, stepAux, hw, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .work
        · subst hk; simp [hw]
        · simp [hk]
      obtain ⟨s₂, h2, hs₂⟩ := s2Post_failAll none S hsave hnx hbt hat hct
      simp [hw] at hs₂
      exact ⟨1 + s₂, h1.trans h2, by omega⟩
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          apply Runs.step
          simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
            Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp
      | true =>
          let S₁ := Function.update
            (Function.update
              (Function.update (Function.update S .work bs) .hdrRev (true :: S .hdrRev))
              .xlen (true :: S .xlen))
            .base (true :: S .base)
          have h1 : Runs s2PostProg ⟨some .sParseXLen, v, S⟩ ⟨some .sParseXLen, some true, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, List.tail_cons]
            rfl
          have hih := ih (some true) S₁ (by simp [S₁, hsave]) (by simp [S₁, hnx])
            (by simp [S₁, hbt]) (by simp [S₁, hat]) (by simp [S₁, hct]) (by simp [S₁])
          cases hpu : parseUnary bs with
          | none =>
              simp only [parseUnary, hpu, Option.map_none] at hih ⊢
              obtain ⟨s₂, h2, hs₂⟩ := hih
              have hS₁_io : S₁ .io = S .io := by simp [S₁]
              rw [hS₁_io] at h2
              refine ⟨1 + s₂, h1.trans h2, ?_⟩
              simp [S₁] at hs₂ ⊢; omega
          | some p =>
              rcases p with ⟨n, rest⟩
              simp only [parseUnary, hpu, Option.map_some] at hih ⊢
              have hrun := h1.trans hih
              have hEq : Function.update (Function.update (Function.update (Function.update S₁ .work rest)
                  .hdrRev (false :: List.replicate n true ++ S₁ .hdrRev))
                  .xlen (List.replicate n true ++ S₁ .xlen))
                  .base (List.replicate n true ++ S₁ .base) =
                  Function.update (Function.update (Function.update (Function.update S .work rest)
                    .hdrRev (false :: List.replicate (n + 1) true ++ S .hdrRev))
                    .xlen (List.replicate (n + 1) true ++ S .xlen))
                    .base (List.replicate (n + 1) true ++ S .base) := by
                funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
              rw [hEq] at hrun
              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s2Post_sParseX (v : Option Bool) (S : S2PostStack → Bits)
    (hsave : S .save = []) (hnx : S .next = []) (hbt : S .bTmp = [])
    (hat : S .aTmp = []) (hct : S .cTmp = []) :
    if (S .xlen).length ≤ (S .work).length then
      Runs s2PostProg ⟨some .sParseX, v, S⟩
        ⟨some .sParseD0, none,
          Function.update
            (Function.update
              (Function.update S .xlen [])
              .work ((S .work).drop (S .xlen).length))
            .hdrRev (((S .work).take (S .xlen).length).reverse ++ S .hdrRev)⟩
        ((S .xlen).length + 1)
    else
      ∃ steps, Runs s2PostProg ⟨some .sParseX, v, S⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
        steps ≤ 2 * (S .work).length + (S .hdrRev).length + (S .xlen).length + (S .base).length +
          (S .exp).length + (S .cap).length + (S .tlen).length + (S .acc).length + 10 := by
  generalize hx : S .xlen = xl
  induction xl generalizing v S with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append, Nat.zero_add]
      apply Runs.step
      simp only [step, s2PostProg, stepAux, hx, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hx]
  | cons _ xs ih =>
      cases hw : S .work with
      | nil =>
          simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, ↓reduceIte]
          let S₁ := Function.update S .xlen xs
          have h1 : Runs s2PostProg ⟨some .sParseX, v, S⟩ ⟨some .failAll1, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = [] := by simp [hw]
            rw [hw1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [S₁, hw]
          obtain ⟨s₂, h2, hs₂⟩ := s2Post_failAll none S₁ (by simp [S₁, hsave]) (by simp [S₁, hnx])
            (by simp [S₁, hbt]) (by simp [S₁, hat]) (by simp [S₁, hct])
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          rw [hS₁_io] at h2
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁, hw] at hs₂; omega
      | cons c cs =>
          let S₁ := Function.update
            (Function.update (Function.update S .xlen xs) .work cs)
            .hdrRev (c :: S .hdrRev)
          have h1 : Runs s2PostProg ⟨some .sParseX, v, S⟩ ⟨some .sParseX, some c, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = c :: cs := by simp [hw]
            rw [hw1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
              List.tail_cons]
            rfl
          have hih := ih (some c) S₁ (by simp [S₁, hsave]) (by simp [S₁, hnx])
            (by simp [S₁, hbt]) (by simp [S₁, hat]) (by simp [S₁, hct]) (by simp [S₁])
          have hS₁_work : S₁ .work = cs := by simp [S₁]
          rw [hS₁_work] at hih
          simp only [List.length_cons, Nat.succ_le_succ_iff]
          by_cases hle : xs.length ≤ cs.length
          · simp only [hle, ↓reduceIte] at hih ⊢
            have hrun := h1.trans hih
            have hEq : Function.update (Function.update (Function.update S₁ .xlen [])
                .work (cs.drop xs.length)) .hdrRev ((cs.take xs.length).reverse ++ S₁ .hdrRev) =
                Function.update (Function.update (Function.update S .xlen [])
                  .work ((c :: cs).drop (xs.length + 1)))
                  .hdrRev (((c :: cs).take (xs.length + 1)).reverse ++ S .hdrRev) := by
              funext k; cases k <;> simp [S₁]
            rw [hEq] at hrun
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun
          · simp only [hle, ↓reduceIte] at hih ⊢
            obtain ⟨s₂, h2, hs₂⟩ := hih
            have hS₁_io : S₁ .io = S .io := by simp [S₁]
            rw [hS₁_io] at h2
            refine ⟨1 + s₂, h1.trans h2, ?_⟩
            simp [S₁] at hs₂; omega

private theorem s2Post_sParseDPos (v : Option Bool) (S : S2PostStack → Bits)
    (hsave : S .save = []) (hnx : S .next = []) (hbt : S .bTmp = [])
    (hat : S .aTmp = []) (hct : S .cTmp = []) :
    match parseUnary (S .work) with
    | none =>
        ∃ steps, Runs s2PostProg ⟨some .sParseDPos, v, S⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
          steps ≤ 3 * (S .work).length + (S .hdrRev).length + (S .xlen).length + (S .base).length +
            (S .exp).length + (S .cap).length + (S .tlen).length + (S .acc).length + 10
    | some (k, rest) =>
        Runs s2PostProg ⟨some .sParseDPos, v, S⟩
          ⟨some .sReadTail, some false,
            Function.update
              (Function.update
                (Function.update S .work rest)
                .hdrRev (false :: List.replicate k true ++ S .hdrRev))
              .exp (List.replicate k true ++ S .exp)⟩
          (k + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs s2PostProg ⟨some .sParseDPos, v, S⟩ ⟨some .failAll1, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s2PostProg, stepAux, hw, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .work
        · subst hk; simp [hw]
        · simp [hk]
      obtain ⟨s₂, h2, hs₂⟩ := s2Post_failAll none S hsave hnx hbt hat hct
      simp [hw] at hs₂
      exact ⟨1 + s₂, h1.trans h2, by omega⟩
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          apply Runs.step
          simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
            Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp
      | true =>
          let S₁ := Function.update
            (Function.update (Function.update S .work bs) .hdrRev (true :: S .hdrRev))
            .exp (true :: S .exp)
          have h1 : Runs s2PostProg ⟨some .sParseDPos, v, S⟩ ⟨some .sParseDPos, some true, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, List.tail_cons]
            rfl
          have hih := ih (some true) S₁ (by simp [S₁, hsave]) (by simp [S₁, hnx])
            (by simp [S₁, hbt]) (by simp [S₁, hat]) (by simp [S₁, hct]) (by simp [S₁])
          cases hpu : parseUnary bs with
          | none =>
              simp only [parseUnary, hpu, Option.map_none] at hih ⊢
              obtain ⟨s₂, h2, hs₂⟩ := hih
              have hS₁_io : S₁ .io = S .io := by simp [S₁]
              rw [hS₁_io] at h2
              refine ⟨1 + s₂, h1.trans h2, ?_⟩
              simp [S₁] at hs₂ ⊢; omega
          | some p =>
              rcases p with ⟨k, rest⟩
              simp only [parseUnary, hpu, Option.map_some] at hih ⊢
              have hrun := h1.trans hih
              have hEq : Function.update (Function.update (Function.update S₁ .work rest)
                  .hdrRev (false :: List.replicate k true ++ S₁ .hdrRev))
                  .exp (List.replicate k true ++ S₁ .exp) =
                  Function.update (Function.update (Function.update S .work rest)
                    .hdrRev (false :: List.replicate (k + 1) true ++ S .hdrRev))
                    .exp (List.replicate (k + 1) true ++ S .exp) := by
                funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
              rw [hEq] at hrun
              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s2Post_sReadTail (v : Option Bool) (S : S2PostStack → Bits)
    (hsave : S .save = []) (hnx : S .next = []) (hbt : S .bTmp = [])
    (hat : S .aTmp = []) (hct : S .cTmp = []) :
    if isAllZero (S .work) = true then
      Runs s2PostProg ⟨some .sReadTail, v, S⟩
        ⟨some .sPrepPow, none,
          Function.update
            (Function.update
              (Function.update S .work [])
              .cap (List.replicate (S .work).length true ++ S .cap))
            .tlen (List.replicate (S .work).length true ++ S .tlen)⟩
        ((S .work).length + 1)
    else
      ∃ steps, Runs s2PostProg ⟨some .sReadTail, v, S⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: S .io)⟩ steps ∧
        steps ≤ 3 * (S .work).length + (S .hdrRev).length + (S .xlen).length + (S .base).length +
          (S .exp).length + (S .cap).length + (S .tlen).length + (S .acc).length + 10 := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [isAllZero, List.all_nil, ↓reduceIte, List.length_nil, List.replicate_zero,
        List.nil_append, Nat.zero_add]
      apply Runs.step
      simp only [step, s2PostProg, stepAux, hw, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hw]
  | cons b bs ih =>
      cases b with
      | true =>
          simp only [isAllZero, List.all_cons, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          let S₁ := Function.update S .work bs
          have h1 : Runs s2PostProg ⟨some .sReadTail, v, S⟩ ⟨some .failAll1, some true, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, List.tail_cons]
            rfl
          obtain ⟨s₂, h2, hs₂⟩ := s2Post_failAll (some true) S₁ (by simp [S₁, hsave]) (by simp [S₁, hnx])
            (by simp [S₁, hbt]) (by simp [S₁, hat]) (by simp [S₁, hct])
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          rw [hS₁_io] at h2
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁] at hs₂ ⊢; omega
      | false =>
          let S₁ := Function.update
            (Function.update (Function.update S .work bs) .cap (true :: S .cap))
            .tlen (true :: S .tlen)
          have h1 : Runs s2PostProg ⟨some .sReadTail, v, S⟩ ⟨some .sReadTail, some false, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            rfl
          have hih := ih (some false) S₁ (by simp [S₁, hsave]) (by simp [S₁, hnx])
            (by simp [S₁, hbt]) (by simp [S₁, hat]) (by simp [S₁, hct]) (by simp [S₁])
          have hiz : isAllZero (false :: bs) = isAllZero bs := by simp [isAllZero]
          rw [hiz]
          by_cases h0 : isAllZero bs = true
          · simp only [h0, ↓reduceIte] at hih ⊢
            have hrun := h1.trans hih
            have hEq : Function.update (Function.update (Function.update S₁ .work [])
                .cap (List.replicate bs.length true ++ S₁ .cap))
                .tlen (List.replicate bs.length true ++ S₁ .tlen) =
                Function.update (Function.update (Function.update S .work [])
                  .cap (List.replicate (false :: bs).length true ++ S .cap))
                  .tlen (List.replicate (false :: bs).length true ++ S .tlen) := by
              funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
            rw [hEq] at hrun
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun
          · simp only [h0, ↓reduceIte] at hih ⊢
            obtain ⟨s₂, h2, hs₂⟩ := hih
            have hS₁_io : S₁ .io = S .io := by simp [S₁]
            rw [hS₁_io] at h2
            refine ⟨1 + s₂, h1.trans h2, ?_⟩
            simp [S₁] at hs₂ ⊢; omega

private theorem s2Post_cmpEq (v : Option Bool) (S : S2PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .hdrRev → k ≠ .tlen → k ≠ .acc → k ≠ .base → k ≠ .cap → S k = []) :
    ∃ steps, Runs s2PostProg ⟨some .cmpEq, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io
          (if (S .acc).length = (S .tlen).length then false :: (S .hdrRev).reverse else true :: S .io)⟩
        steps ∧
      steps ≤ (S .tlen).length + (S .acc).length + (S .base).length + (S .cap).length +
        (S .io).length + (S .hdrRev).length + 12 := by
  generalize htl : S .tlen = tl
  induction tl generalizing v S with
  | nil =>
      cases hacc : S .acc with
      | nil =>
          simp only [List.length_nil, ↓reduceIte]
          have h1 : Runs s2PostProg ⟨some .cmpEq, v, S⟩ ⟨some .succCleanBase, none, S⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, htl, List.head?_nil, Option.isSome_none,
              Bool.cond_false, List.tail_nil]
            have ha1 : (Function.update S .tlen []) .acc = [] := by simp [hacc]
            rw [ha1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [htl, hacc]
          obtain ⟨s₂, h2, hs₂⟩ := s2Post_succCleanBase none S (fun k h1 h2 h3 h4 => by
            cases k <;> (first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact htl | exact hacc | exact hother _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
          exact ⟨1 + s₂, h1.trans h2, by omega⟩
      | cons a as =>
          simp only [List.length_cons, List.length_nil, Nat.succ_ne_zero, ↓reduceIte]
          let S₁ := Function.update S .acc as
          have h1 : Runs s2PostProg ⟨some .cmpEq, v, S⟩ ⟨some .failAll1, some a, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, htl, List.head?_nil, Option.isSome_none,
              Bool.cond_false, List.tail_nil]
            have ha1 : (Function.update S .tlen []) .acc = a :: as := by simp [hacc]
            rw [ha1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₁, htl]
          obtain ⟨s₂, h2, hs₂⟩ := s2Post_failAll (some a) S₁
            (by simp [S₁, hother .save (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp [S₁, hother .next (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp [S₁, hother .bTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp [S₁, hother .aTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp [S₁, hother .cTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          rw [hS₁_io] at h2
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          have hw0 : S .work = [] := hother .work (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hx0 : S .xlen = [] := hother .xlen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have he0 : S .exp = [] := hother .exp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp [S₁, hw0, hx0, he0, htl] at hs₂; omega
  | cons _ ts ih =>
      cases hacc : S .acc with
      | nil =>
          simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one, ↓reduceIte]
          let S₁ := Function.update S .tlen ts
          have h1 : Runs s2PostProg ⟨some .cmpEq, v, S⟩ ⟨some .failAll1, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, htl, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have ha1 : (Function.update S .tlen ts) .acc = [] := by simp [hacc]
            rw [ha1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [S₁, hacc]
          obtain ⟨s₂, h2, hs₂⟩ := s2Post_failAll none S₁
            (by simp [S₁, hother .save (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp [S₁, hother .next (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp [S₁, hother .bTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp [S₁, hother .aTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
            (by simp [S₁, hother .cTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          rw [hS₁_io] at h2
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          have hw0 : S .work = [] := hother .work (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hx0 : S .xlen = [] := hother .xlen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have he0 : S .exp = [] := hother .exp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp [S₁, hw0, hx0, he0, hacc] at hs₂; omega
      | cons a as =>
          let S₁ := Function.update (Function.update S .tlen ts) .acc as
          have h1 : Runs s2PostProg ⟨some .cmpEq, v, S⟩ ⟨some .cmpEq, some a, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, htl, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have ha1 : (Function.update S .tlen ts) .acc = a :: as := by simp [hacc]
            rw [ha1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .hdrRev → k ≠ .tlen → k ≠ .acc → k ≠ .base → k ≠ .cap → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5 h6
            simp [S₁, h3, h4]; exact hother k h1 h2 h3 h4 h5 h6
          obtain ⟨s₂, h2, hs₂⟩ := ih (some a) S₁ hoth₁ (by simp [S₁])
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          have hS₁_hdr : S₁ .hdrRev = S .hdrRev := by simp [S₁]
          have hS₁_acc : S₁ .acc = as := by simp [S₁]
          rw [hS₁_io, hS₁_hdr, hS₁_acc] at h2
          simp only [List.length_cons, Nat.add_right_cancel_iff]
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁] at hs₂; omega

private theorem s2Post_skipSave (v : Option Bool) (z : Bits) :
    ∃ steps, Runs s2PostProg ⟨some .skipSave, v, Function.update (fun _ => []) .io z⟩
        ⟨none, none, Function.update (fun _ => []) .io (step2OnSkip z)⟩ steps ∧
      steps ≤ z.length * ((z.length + 2) * (2 * (z.length + 1) + 4) +
        3 * (z.length + 1) + 6) + 20 * z.length + 40 := by
  let S₀ : S2PostStack → Bits := Function.update (fun _ => []) .io z
  have hSave := runs_transfer s2PostProg .io .save (by decide) .skipSave .skipDup rfl v S₀
  let S₁ := Function.update (Function.update S₀ .io []) .save ((S₀ .io).reverse ++ S₀ .save)
  have hDup := runs_dup s2PostProg .save .io .work (by decide) (by decide) (by decide)
    .skipDup .skipCheckFirst rfl none S₁
  let S₂ := Function.update (Function.update (Function.update S₁ .save []) .io ((S₁ .save).reverse ++ S₁ .io))
    .work ((S₁ .save).reverse ++ S₁ .work)
  have hS₂ : S₂ = Function.update (Function.update (fun _ => []) .io z) .work z := by
    funext k; cases k <;> simp [S₂, S₁, S₀]
  have hInit : Runs s2PostProg ⟨some .skipSave, v, S₀⟩
      ⟨some .skipCheckFirst, none, Function.update (Function.update (fun _ => []) .io z) .work z⟩
      (2 * z.length + 2) := by
    have hr : Runs s2PostProg ⟨some .skipSave, v, S₀⟩ ⟨some .skipCheckFirst, none, S₂⟩
        ((S₀ .io).length + 1 + ((S₁ .save).length + 1)) := hSave.trans hDup
    rw [hS₂] at hr
    have hlen : (S₀ .io).length + 1 + ((S₁ .save).length + 1) = 2 * z.length + 2 := by
      simp [S₁, S₀]; omega
    rwa [hlen] at hr
  cases z with
  | nil =>
      simp only [step2OnSkip]
      have h1 : Runs s2PostProg
          ⟨some .skipCheckFirst, none, Function.update (Function.update (fun _ => []) .io []) .work []⟩
          ⟨some .failPushHalt, none, Function.update (fun _ => []) .io []⟩ 1 := by
        apply Runs.step
        simp only [step, s2PostProg, stepAux, Function.update_self, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 2; funext k; cases k <;> simp
      have h2 : Runs s2PostProg ⟨some .failPushHalt, none, Function.update (fun _ => []) .io []⟩
          ⟨none, none, Function.update (fun _ => []) .io [true]⟩ 1 := by
        apply Runs.step; simp [step, s2PostProg, stepAux]
      exact ⟨_, (hInit.trans h1).trans h2, by simp⟩
  | cons b0 rest =>
      cases b0 with
      | true =>
          simp only [step2OnSkip]
          let S₃ : S2PostStack → Bits :=
            Function.update (Function.update (fun _ => []) .io (true :: rest)) .work rest
          have h1 : Runs s2PostProg
              ⟨some .skipCheckFirst, none, Function.update (Function.update (fun _ => []) .io (true :: rest)) .work (true :: rest)⟩
              ⟨some .failWork, some true, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃]
          have h2 := runs_clear s2PostProg .work .failWork .failPushHalt rfl (some true) S₃
          have hS₄ : Function.update S₃ .work [] = Function.update (fun _ => []) .io (true :: rest) := by
            funext k; cases k <;> simp [S₃]
          rw [hS₄] at h2
          have h3 : Runs s2PostProg ⟨some .failPushHalt, none, Function.update (fun _ => []) .io (true :: rest)⟩
              ⟨none, none, Function.update (fun _ => []) .io (true :: true :: rest)⟩ 1 := by
            apply Runs.step; simp [step, s2PostProg, stepAux]
          refine ⟨_, ((hInit.trans h1).trans h2).trans h3, ?_⟩
          simp [S₃]; omega
      | false =>
          let z0 : Bits := false :: rest
          let S₃ : S2PostStack → Bits :=
            Function.update (Function.update (fun _ => []) .io z0) .work rest
          have h1 : Runs s2PostProg
              ⟨some .skipCheckFirst, none, Function.update (Function.update (fun _ => []) .io z0) .work z0⟩
              ⟨some .sParseXLen, some false, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s2PostProg, stepAux, z0, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃, z0]
          have hpxl := s2Post_sParseXLen (some false) S₃ (by simp [S₃]) (by simp [S₃])
            (by simp [S₃]) (by simp [S₃]) (by simp [S₃])
          have hS₃_work : S₃ .work = rest := by simp [S₃]
          have hS₃_io : S₃ .io = z0 := by simp [S₃]
          rw [hS₃_work] at hpxl
          cases hpu : parseUnary rest with
          | none =>
              have hph : parseHeader rest = none := by simp [parseHeader, parsePair, hpu]
              simp only [step2OnSkip, hph]
              simp only [hpu] at hpxl
              obtain ⟨sf, hf, hsf⟩ := hpxl
              rw [hS₃_io] at hf
              refine ⟨_, (hInit.trans h1).trans hf, ?_⟩
              simp [S₃, z0] at hsf ⊢; omega
          | some p1 =>
              rcases p1 with ⟨n, r1⟩
              simp only [hpu] at hpxl
              have hrest_eq : rest = unary n ++ r1 := (parseUnary_eq_some_iff rest n r1).mp hpu
              have hn_le : n + 1 + r1.length = rest.length := by
                have := congrArg List.length hrest_eq; simp at this; omega
              let S₄ := Function.update
                (Function.update
                  (Function.update (Function.update S₃ .work r1)
                    .hdrRev (false :: List.replicate n true ++ S₃ .hdrRev))
                  .xlen (List.replicate n true ++ S₃ .xlen))
                .base (List.replicate n true ++ S₃ .base)
              have hpx := s2Post_sParseX (some false) S₄ (by simp [S₄, S₃]) (by simp [S₄, S₃])
                (by simp [S₄, S₃]) (by simp [S₄, S₃]) (by simp [S₄, S₃])
              have hS₄_xlen : (S₄ .xlen).length = n := by simp [S₄, S₃]
              have hS₄_work : S₄ .work = r1 := by simp [S₄]
              have hS₄_io : S₄ .io = z0 := by simp [S₄, S₃]
              rw [hS₄_xlen, hS₄_work] at hpx
              by_cases hle : n ≤ r1.length
              · simp only [hle, ↓reduceIte] at hpx
                let x := r1.take n
                let afterX := r1.drop n
                have hpp : parsePair rest = some (x, afterX) := by
                  simp [parsePair, hpu, hle, x, afterX]
                have hx_len : x.length = n := by simp [x, Nat.min_eq_left hle]
                let S₅ := Function.update
                  (Function.update (Function.update S₄ .xlen []) .work afterX)
                  .hdrRev (x.reverse ++ S₄ .hdrRev)
                cases haX : afterX with
                | nil =>
                    have hph : parseHeader rest = none := by simp [parseHeader, hpp, haX, parseUnary]
                    simp only [step2OnSkip, hph]
                    have hd0 : Runs s2PostProg ⟨some .sParseD0, none, S₅⟩ ⟨some .failAll1, none, S₅⟩ 1 := by
                      apply Runs.step
                      simp only [step, s2PostProg, stepAux, show S₅ .work = [] by simp [S₅, haX],
                        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
                      congr 2; funext k; cases k <;> simp [S₅, haX]
                    obtain ⟨sf, hf, hsf⟩ := s2Post_failAll none S₅ (by simp [S₅, S₄, S₃])
                      (by simp [S₅, S₄, S₃]) (by simp [S₅, S₄, S₃]) (by simp [S₅, S₄, S₃]) (by simp [S₅, S₄, S₃])
                    have hS₅_io : S₅ .io = z0 := by simp [S₅, S₄, S₃]
                    rw [hS₅_io] at hf
                    refine ⟨_, (((hInit.trans h1).trans hpxl).trans hpx).trans (hd0.trans hf), ?_⟩
                    simp [S₅, S₄, S₃, z0, x, haX] at hsf ⊢; omega
                | cons bd afterD =>
                    cases bd with
                    | false =>
                        have hph : parseHeader rest = some (x, 0, afterD) := by
                          simp [parseHeader, hpp, haX, parseUnary]
                        simp only [step2OnSkip, hph]
                        have hcond : ¬ (1 ≤ 0 ∧ isAllZero afterD = true ∧
                            powCapped (x.length + 2) (afterD.length + 1) 0 = afterD.length) := by omega
                        simp only [hcond, ↓reduceIte]
                        let S₆ := Function.update S₅ .work afterD
                        have hd0 : Runs s2PostProg ⟨some .sParseD0, none, S₅⟩ ⟨some .failAll1, some false, S₆⟩ 1 := by
                          apply Runs.step
                          simp only [step, s2PostProg, stepAux, show S₅ .work = false :: afterD by simp [S₅, haX],
                            List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
                            Bool.cond_false, List.tail_cons]
                          rfl
                        obtain ⟨sf, hf, hsf⟩ := s2Post_failAll (some false) S₆ (by simp [S₆, S₅, S₄, S₃])
                          (by simp [S₆, S₅, S₄, S₃]) (by simp [S₆, S₅, S₄, S₃]) (by simp [S₆, S₅, S₄, S₃]) (by simp [S₆, S₅, S₄, S₃])
                        have hS₆_io : S₆ .io = z0 := by simp [S₆, S₅, S₄, S₃]
                        rw [hS₆_io] at hf
                        have haD_len : afterD.length ≤ r1.length := by
                          have : afterX.length = r1.length - n := by simp [afterX]
                          rw [haX] at this; simp at this; omega
                        refine ⟨_, (((hInit.trans h1).trans hpxl).trans hpx).trans (hd0.trans hf), ?_⟩
                        simp [S₆, S₅, S₄, S₃, z0, x] at hsf ⊢; omega
                    | true =>
                        let S₆ := Function.update
                          (Function.update (Function.update S₅ .work afterD) .hdrRev (true :: S₅ .hdrRev))
                          .exp (true :: S₅ .exp)
                        have hd0 : Runs s2PostProg ⟨some .sParseD0, none, S₅⟩ ⟨some .sParseDPos, some true, S₆⟩ 1 := by
                          apply Runs.step
                          simp only [step, s2PostProg, stepAux, show S₅ .work = true :: afterD by simp [S₅, haX],
                            List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
                            List.tail_cons]
                          rfl
                        have hpd := s2Post_sParseDPos (some true) S₆ (by simp [S₆, S₅, S₄, S₃])
                          (by simp [S₆, S₅, S₄, S₃]) (by simp [S₆, S₅, S₄, S₃]) (by simp [S₆, S₅, S₄, S₃]) (by simp [S₆, S₅, S₄, S₃])
                        have hS₆_work : S₆ .work = afterD := by simp [S₆]
                        have hS₆_io : S₆ .io = z0 := by simp [S₆, S₅, S₄, S₃]
                        rw [hS₆_work] at hpd
                        have haD_len : afterD.length + 1 = r1.length - n := by
                          have : afterX.length = r1.length - n := by simp [afterX]
                          rw [haX] at this; simp at this; omega
                        cases hpuD : parseUnary afterD with
                        | none =>
                            have hph : parseHeader rest = none := by
                              simp [parseHeader, hpp, haX, parseUnary, hpuD]
                            simp only [step2OnSkip, hph]
                            simp only [hpuD] at hpd
                            obtain ⟨sf, hf, hsf⟩ := hpd
                            rw [hS₆_io] at hf
                            refine ⟨_, ((((hInit.trans h1).trans hpxl).trans hpx).trans hd0).trans hf, ?_⟩
                            simp [S₆, S₅, S₄, S₃, z0, x] at hsf ⊢; omega
                        | some p2 =>
                            rcases p2 with ⟨k, tail⟩
                            have hph : parseHeader rest = some (x, k + 1, tail) := by
                              simp [parseHeader, hpp, haX, parseUnary, hpuD]
                            simp only [step2OnSkip, hph]
                            simp only [hpuD] at hpd
                            have haD_eq : afterD = unary k ++ tail := (parseUnary_eq_some_iff afterD k tail).mp hpuD
                            have hkt_len : k + 1 + tail.length = afterD.length := by
                              have := congrArg List.length haD_eq; simp at this; omega
                            let S₇ := Function.update
                              (Function.update (Function.update S₆ .work tail)
                                .hdrRev (false :: List.replicate k true ++ S₆ .hdrRev))
                              .exp (List.replicate k true ++ S₆ .exp)
                            have hrt := s2Post_sReadTail (some false) S₇ (by simp [S₇, S₆, S₅, S₄, S₃])
                              (by simp [S₇, S₆, S₅, S₄, S₃]) (by simp [S₇, S₆, S₅, S₄, S₃])
                              (by simp [S₇, S₆, S₅, S₄, S₃]) (by simp [S₇, S₆, S₅, S₄, S₃])
                            have hS₇_work : S₇ .work = tail := by simp [S₇]
                            have hS₇_io : S₇ .io = z0 := by simp [S₇, S₆, S₅, S₄, S₃]
                            rw [hS₇_work] at hrt
                            by_cases hiz : isAllZero tail = true
                            · simp only [hiz, ↓reduceIte] at hrt
                              let S₈ := Function.update
                                (Function.update (Function.update S₇ .work [])
                                  .cap (List.replicate tail.length true ++ S₇ .cap))
                                .tlen (List.replicate tail.length true ++ S₇ .tlen)
                              let S₉ := Function.update
                                (Function.update
                                  (Function.update S₈ .cap (true :: S₈ .cap))
                                  .base (true :: true :: S₈ .base))
                                .acc (true :: S₈ .acc)
                              have hprep : Runs s2PostProg ⟨some .sPrepPow, none, S₈⟩
                                  ⟨some .powInit, none, S₉⟩ 1 := by
                                apply Runs.step
                                simp only [step, s2PostProg, stepAux]
                                congr 2; funext k; cases k <;> simp [S₉]
                              have hS₉_base : (S₉ .base).length = x.length + 2 := by
                                simp [S₉, S₈, S₇, S₆, S₅, S₄, S₃, hx_len]
                              have hS₉_cap : (S₉ .cap).length = tail.length + 1 := by
                                simp [S₉, S₈, S₇, S₆, S₅, S₄, S₃]
                              have hS₉_exp : (S₉ .exp).length = k + 1 := by
                                simp [S₉, S₈, S₇, S₆, S₅, S₄, S₃]
                              have hS₉_acc : (S₉ .acc).length = min (S₉ .cap).length 1 := by
                                simp [S₉, S₈, S₇, S₆, S₅, S₄, S₃]
                              obtain ⟨S₁₀, spow, hpow, hspow, hb10, hcap10, hexp10, hacc10,
                                  hnx10, hbt10, hat10, hct10, hoth10⟩ :=
                                runs_powCapped s2PostPowStacks_distinct s2PostPowProg none S₉
                                  (by simp only [s2PostPowStacks]; omega)
                                  (by simp only [s2PostPowStacks]; exact hS₉_acc)
                                  (by simp [s2PostPowStacks, S₉, S₈, S₇, S₆, S₅, S₄, S₃])
                                  (by simp [s2PostPowStacks, S₉, S₈, S₇, S₆, S₅, S₄, S₃])
                                  (by simp [s2PostPowStacks, S₉, S₈, S₇, S₆, S₅, S₄, S₃])
                                  (by simp [s2PostPowStacks, S₉, S₈, S₇, S₆, S₅, S₄, S₃])
                              simp only [s2PostPowStacks, s2PostPowLabels] at hpow hspow hb10 hcap10 hexp10 hacc10 hnx10 hbt10 hat10 hct10
                              have hoth10_clean : ∀ k, k ≠ .io → k ≠ .hdrRev → k ≠ .tlen → k ≠ .acc →
                                  k ≠ .base → k ≠ .cap → S₁₀ k = [] := by
                                intro k hk1 hk2 hk3 hk4 hk5 hk6
                                cases k
                                · exact absurd rfl hk1
                                · rw [hoth10 .save (by simp [PowCappedStacks.mem, s2PostPowStacks])]
                                  simp [S₉, S₈, S₇, S₆, S₅, S₄, S₃]
                                · rw [hoth10 .work (by simp [PowCappedStacks.mem, s2PostPowStacks])]
                                  simp [S₉, S₈]
                                · exact absurd rfl hk2
                                · rw [hoth10 .xlen (by simp [PowCappedStacks.mem, s2PostPowStacks])]
                                  simp [S₉, S₈, S₇, S₆, S₅]
                                · exact absurd rfl hk3
                                · exact absurd rfl hk5
                                · exact absurd rfl hk6
                                · exact hexp10
                                · exact absurd rfl hk4
                                · exact hnx10
                                · exact hbt10
                                · exact hat10
                                · exact hct10
                              obtain ⟨scmp, hcmp, hscmp⟩ := s2Post_cmpEq none S₁₀ hoth10_clean
                              have hS₁₀_io : S₁₀ .io = z0 := by
                                rw [hoth10 .io (by simp [PowCappedStacks.mem, s2PostPowStacks])]
                                simp [S₉, S₈, S₇, S₆, S₅, S₄, S₃]
                              have hS₁₀_tlen : (S₁₀ .tlen).length = tail.length := by
                                rw [hoth10 .tlen (by simp [PowCappedStacks.mem, s2PostPowStacks])]
                                simp [S₉, S₈, S₇, S₆, S₅, S₄, S₃]
                              have hS₁₀_hdr : (S₁₀ .hdrRev).reverse = header x (k + 1) := by
                                have hrev : S₁₀ .hdrRev = (header x (k + 1)).reverse := by
                                  rw [hoth10 .hdrRev (by simp [PowCappedStacks.mem, s2PostPowStacks])]
                                  simp only [S₉, S₈, S₇, S₆, S₅, S₄, S₃, Function.update_self,
                                    Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
                                    List.append_nil, hx_len, header, unary, List.reverse_append,
                                    List.reverse_cons, List.reverse_nil, List.nil_append,
                                    List.reverse_replicate, List.append_assoc, List.cons_append]
                                  congr 1
                                  rw [List.replicate_succ', List.append_assoc]; rfl
                                rw [hrev, List.reverse_reverse]
                              have hcond_eq : (if (S₁₀ .acc).length = (S₁₀ .tlen).length then
                                  false :: (S₁₀ .hdrRev).reverse else true :: S₁₀ .io) =
                                  (if 1 ≤ k + 1 ∧ isAllZero tail = true ∧
                                      powCapped (x.length + 2) (tail.length + 1) (k + 1) = tail.length then
                                    false :: header x (k + 1) else true :: z0) := by
                                rw [hacc10, hS₉_base, hS₉_cap, hS₉_exp, hS₁₀_tlen, hS₁₀_hdr, hS₁₀_io]
                                by_cases hpc : powCapped (x.length + 2) (tail.length + 1) (k + 1) = tail.length
                                · simp [hpc, hiz]
                                · simp [hpc]
                              rw [hcond_eq] at hcmp
                              refine ⟨_, ((((((hInit.trans h1).trans hpxl).trans hpx).trans hd0).trans hpd).trans
                                ((hrt.trans hprep).trans hpow)).trans hcmp, ?_⟩
                              rw [hS₉_base, hS₉_cap, hS₉_exp] at hspow
                              rw [hS₁₀_tlen, hacc10, hS₉_base, hS₉_cap, hS₉_exp, hb10, hS₉_base,
                                hcap10, hS₉_cap, hS₁₀_io,
                                show (S₁₀ .hdrRev).length = (header x (k + 1)).length by
                                  rw [← List.length_reverse, hS₁₀_hdr],
                                header_length] at hscmp
                              have hpc_le : powCapped (x.length + 2) (tail.length + 1) (k + 1) ≤ tail.length + 1 := by
                                rw [powCapped_eq (by omega)]; exact Nat.min_le_left _ _
                              have hmul_le : (k + 1) * ((x.length + 2) * (2 * (tail.length + 1) + 4) +
                                  3 * (tail.length + 1) + 6) ≤
                                  z0.length * ((z0.length + 2) * (2 * (z0.length + 1) + 4) +
                                    3 * (z0.length + 1) + 6) := by
                                have hk1 : k + 1 ≤ z0.length := by simp [z0]; omega
                                have hxl : x.length ≤ z0.length := by simp [z0]; omega
                                have htl : tail.length ≤ z0.length := by simp [z0]; omega
                                have hinner : (x.length + 2) * (2 * (tail.length + 1) + 4) + 3 * (tail.length + 1) + 6 ≤
                                    (z0.length + 2) * (2 * (z0.length + 1) + 4) + 3 * (z0.length + 1) + 6 :=
                                  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)) le_rfl
                                exact Nat.mul_le_mul hk1 hinner
                              simp only [z0, List.length_cons] at hscmp hmul_le ⊢
                              omega
                            · simp only [hiz, ↓reduceIte] at hrt
                              have hcond : ¬ (1 ≤ k + 1 ∧ isAllZero tail = true ∧
                                  powCapped (x.length + 2) (tail.length + 1) (k + 1) = tail.length) := by
                                intro h; exact hiz h.2.1
                              simp only [hcond, ↓reduceIte]
                              obtain ⟨sf, hf, hsf⟩ := hrt
                              rw [hS₇_io] at hf
                              refine ⟨_, (((((hInit.trans h1).trans hpxl).trans hpx).trans hd0).trans hpd).trans hf, ?_⟩
                              simp [S₇, S₆, S₅, S₄, S₃, z0, x] at hsf ⊢; omega
              · simp only [hle, ↓reduceIte] at hpx
                have hph : parseHeader rest = none := by simp [parseHeader, parsePair, hpu, hle]
                simp only [step2OnSkip, hph]
                obtain ⟨sf, hf, hsf⟩ := hpx
                rw [hS₄_io] at hf
                refine ⟨_, ((hInit.trans h1).trans hpxl).trans hf, ?_⟩
                simp [S₄, S₃, z0] at hsf ⊢; omega

/-- Concrete `PurePoly` machine for the Step 2 post-processor. -/
theorem purePoly_step2Post :
    PurePoly (fun w =>
      match w with
      | true :: rest =>
          match BitEncoding.unframe rest with
          | some (ans, z) => step2OnQuery ans z
          | none => []
      | false :: z => step2OnSkip z
      | [] => []) := by
  let P : Polynomial ℕ :=
    Polynomial.C 3 * (Polynomial.X + Polynomial.C 4) ^ 3 + Polynomial.C 30 * Polynomial.X + Polynomial.C 100
  refine ⟨mkPurePolyComputer .io .io .start s2PostProg P (fun w => ?_)⟩
  have hPoly : ∀ t, t ≤ w.length * ((w.length + 2) * (2 * (w.length + 1) + 4) +
      3 * (w.length + 1) + 6) + 25 * w.length + 50 → t ≤ P.eval w.length := by
    intro t ht
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have h1 : (w.length + 2) * (2 * (w.length + 1) + 4) + 3 * (w.length + 1) + 6 ≤
        3 * (w.length + 4) ^ 2 := by nlinarith
    have h2 : w.length * ((w.length + 2) * (2 * (w.length + 1) + 4) + 3 * (w.length + 1) + 6) ≤
        3 * (w.length + 4) ^ 3 := by
      calc w.length * _ ≤ (w.length + 4) * (3 * (w.length + 4) ^ 2) := Nat.mul_le_mul (by omega) h1
        _ = 3 * (w.length + 4) ^ 3 := by ring
    omega
  cases w with
  | nil =>
      refine ⟨1, Runs.step ?_, hPoly _ (by simp)⟩
      simp [step, s2PostProg, stepAux]
  | cons b0 rest =>
      cases b0 with
      | false =>
          have h1 : Runs s2PostProg
              ⟨some .start, none, Function.update (fun _ => []) .io (false :: rest)⟩
              ⟨some .skipSave, some false, Function.update (fun _ => []) .io rest⟩ 1 := by
            apply Runs.step; simp [step, s2PostProg, stepAux]
          obtain ⟨s₂, h2, hs₂⟩ := s2Post_skipSave (some false) rest
          refine ⟨1 + s₂, h1.trans h2, hPoly _ ?_⟩
          have hmul : rest.length * ((rest.length + 2) * (2 * (rest.length + 1) + 4) + 3 * (rest.length + 1) + 6) ≤
              (rest.length + 1) * (((rest.length + 1) + 2) * (2 * ((rest.length + 1) + 1) + 4) + 3 * ((rest.length + 1) + 1) + 6) := by
            apply Nat.mul_le_mul (by omega); nlinarith
          simp only [List.length_cons]
          omega
      | true =>
          have h1 : Runs s2PostProg
              ⟨some .start, none, Function.update (fun _ => []) .io (true :: rest)⟩
              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io rest⟩ 1 := by
            apply Runs.step; simp [step, s2PostProg, stepAux]
          cases rest with
          | nil =>
              simp only [BitEncoding.unframe]
              have h2 : Runs s2PostProg ⟨some .unframeHead, some true, Function.update (fun _ => []) .io []⟩
                  ⟨none, none, Function.update (fun _ => []) .io []⟩ 1 := by
                apply Runs.step; simp [step, s2PostProg, stepAux]
              exact ⟨_, h1.trans h2, hPoly _ (by simp)⟩
          | cons b1 rest1 =>
              cases b1 with
              | false =>
                  simp only [BitEncoding.unframe, step2OnQuery]
                  have h2 : Runs s2PostProg
                      ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (false :: rest1)⟩
                      ⟨none, none, Function.update (fun _ => []) .io (true :: rest1)⟩ 1 := by
                    apply Runs.step; simp [step, s2PostProg, stepAux]
                  exact ⟨_, h1.trans h2, hPoly _ (by simp)⟩
              | true =>
                  cases rest1 with
                  | nil =>
                      simp only [BitEncoding.unframe]
                      have h2 : Runs s2PostProg
                          ⟨some .unframeHead, some true, Function.update (fun _ => []) .io [true]⟩
                          ⟨none, none, Function.update (fun _ => []) .io []⟩ 1 := by
                        apply Runs.step; simp [step, s2PostProg, stepAux]
                      exact ⟨_, h1.trans h2, hPoly _ (by simp)⟩
                  | cons ans0 rest2 =>
                      cases ans0 with
                      | false =>
                          have h2 : Runs s2PostProg
                              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (true :: false :: rest2)⟩
                              ⟨some .unframeSkipF, some false, Function.update (fun _ => []) .io rest2⟩ 1 := by
                            apply Runs.step; simp [step, s2PostProg, stepAux]
                          have huf := s2Post_unframeSkipF (some false) rest2
                          cases hu : BitEncoding.unframe rest2 with
                          | none =>
                              simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at huf ⊢
                              obtain ⟨s₃, h3, hs₃⟩ := huf
                              exact ⟨_, (h1.trans h2).trans h3, hPoly _ (by simp; omega)⟩
                          | some p =>
                              rcases p with ⟨ansRest, z⟩
                              simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure, step2OnQuery] at huf ⊢
                              obtain ⟨s₃, h3, hs₃⟩ := huf
                              exact ⟨_, (h1.trans h2).trans h3, hPoly _ (by simp; omega)⟩
                      | true =>
                          have h2 : Runs s2PostProg
                              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (true :: true :: rest2)⟩
                              ⟨some .unframeSkipT, some true, Function.update (fun _ => []) .io rest2⟩ 1 := by
                            apply Runs.step; simp [step, s2PostProg, stepAux]
                          have huf := s2Post_unframeSkipT (some true) rest2
                          cases hu : BitEncoding.unframe rest2 with
                          | none =>
                              simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at huf ⊢
                              obtain ⟨s₃, h3, hs₃⟩ := huf
                              exact ⟨_, (h1.trans h2).trans h3, hPoly _ (by simp; omega)⟩
                          | some p =>
                              rcases p with ⟨ansRest, z⟩
                              simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure] at huf ⊢
                              obtain ⟨s₃, h3, hs₃⟩ := huf
                              obtain ⟨s₄, h4, hs₄⟩ := s2Post_qSave (some false) z
                              have hz_le : z.length ≤ rest2.length := by
                                have hlen : ∀ (s : Bits) (a b : Bits), BitEncoding.unframe s = some (a, b) → b.length ≤ s.length := by
                                  intro s
                                  suffices ∀ m (s : Bits), s.length ≤ m → ∀ a b, BitEncoding.unframe s = some (a, b) → b.length ≤ s.length from
                                    this s.length s le_rfl
                                  intro m
                                  induction m with
                                  | zero =>
                                      intro s hs a b h
                                      cases s with
                                      | nil => simp [BitEncoding.unframe] at h
                                      | cons _ _ => simp at hs
                                  | succ m ihm =>
                                      intro s hs a b h
                                      cases s with
                                      | nil => simp [BitEncoding.unframe] at h
                                      | cons c cs =>
                                        cases c with
                                        | false =>
                                          simp [BitEncoding.unframe] at h
                                          rcases h with ⟨_, rfl⟩; simp
                                        | true =>
                                          cases cs with
                                          | nil => simp [BitEncoding.unframe] at h
                                          | cons d ds =>
                                            simp only [BitEncoding.unframe, bind, Option.bind_eq_some_iff, pure] at h
                                            rcases h with ⟨⟨w', z'⟩, h', heq⟩
                                            simp only [Option.some.injEq, Prod.mk.injEq] at heq
                                            rcases heq with ⟨_, rfl⟩
                                            have := ihm ds (by simp at hs; omega) w' z' h'
                                            simp; omega
                                exact hlen rest2 ansRest z hu
                              have hstep2_eq : step2OnQuery (true :: ansRest) z = step2OnQuery [true] z := by
                                cases z with | nil => rfl | cons b _ => cases b <;> rfl
                              rw [hstep2_eq]
                              exact ⟨_, ((h1.trans h2).trans h3).trans h4, hPoly _ (by simp; omega)⟩

end Step2Post

/-! ## Section 6: Step 3 Post-Processor (`purePoly_step3Post`) -/

section Step3Post

private inductive S3PostStack
  | io | save | work | prefRev | xlen
  | base | exp | acc | next | bTmp | aTmp
  deriving DecidableEq, Fintype

private inductive S3PostLabel
  | start
  | unframeHead | unframeSkipF | unframeSkipT
  | qSave | qDup | qCheckFirst | parseXLen | parseX
  | succClearWork | succClearIo | prepPow
  | powInit | powMulLoop | powAddAcc | powRestoreAcc | powFin1 | powFin2 | powFin3
  | emitClearBase | emitZero1 | emitAcc | emitPref | emitHead
  | failWork | failPref | failXLen | failBase | failHalt
  deriving DecidableEq, Fintype

private def s3PostProg (e : ℕ) :
    S3PostLabel → Stmt (fun _ : S3PostStack => Bool) S3PostLabel (Option Bool)
  | .start =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .unframeHead))
            (.load (fun _ => none) .halt))
          (.load (fun _ => none) .halt))
  | .unframeHead =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.branch (fun v => v.getD false)
                  (.goto (fun _ => .unframeSkipT))
                  (.goto (fun _ => .unframeSkipF)))
                (.load (fun _ => none) .halt)))
            (.load (fun _ => none) .halt))
          (.load (fun _ => none) .halt))
  | .unframeSkipF =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.goto (fun _ => .unframeSkipF))
                (.load (fun _ => none) .halt)))
            (.load (fun _ => none) .halt))
          (.load (fun _ => none) .halt))
  | .unframeSkipT =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.goto (fun _ => .unframeSkipT))
                (.load (fun _ => none) .halt)))
            (.goto (fun _ => .qSave)))
          (.load (fun _ => none) .halt))
  | .qSave => transferStmt .io .save .qSave .qDup
  | .qDup => dupStmt .save .io .work .qDup .qCheckFirst
  | .qCheckFirst =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .parseXLen))
            (.goto (fun _ => .failWork)))
          (.load (fun _ => none) .halt))
  | .parseXLen =>
      .pop .work (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .prefRev (fun _ => true)
              (.push .xlen (fun _ => true)
                (.push .base (fun _ => true) (.goto (fun _ => .parseXLen)))))
            (.push .prefRev (fun _ => false) (.goto (fun _ => .parseX))))
          (.goto (fun _ => .failPref)))
  | .parseX =>
      .pop .xlen (fun _ a => a)
        (.branch Option.isSome
          (.pop .work (fun _ a => a)
            (.branch Option.isSome
              (.push .prefRev (fun v => v.getD false) (.goto (fun _ => .parseX)))
              (.goto (fun _ => .failPref))))
          (.goto (fun _ => .succClearWork)))
  | .succClearWork => clearStmt .work .succClearWork .succClearIo
  | .succClearIo => clearStmt .io .succClearIo .prepPow
  | .prepPow =>
      .push .base (fun _ => true)
        (.push .base (fun _ => true)
          (.push .acc (fun _ => false)
            (pushRep .exp true e (.goto (fun _ => .powInit)))))
  | .powInit =>
      .pop .exp (fun _ a => a)
        (.branch Option.isSome (.goto (fun _ => .powMulLoop)) (.goto (fun _ => .emitClearBase)))
  | .powMulLoop =>
      .pop .base (fun _ a => a)
        (.branch Option.isSome
          (.push .bTmp (fun _ => true) (.goto (fun _ => .powAddAcc)))
          (.goto (fun _ => .powFin1)))
  | .powAddAcc =>
      .pop .acc (fun _ a => a)
        (.branch Option.isSome
          (.push .aTmp (fun _ => false)
            (.push .next (fun _ => false) (.goto (fun _ => .powAddAcc))))
          (.goto (fun _ => .powRestoreAcc)))
  | .powRestoreAcc => transferStmt .aTmp .acc .powRestoreAcc .powMulLoop
  | .powFin1 => transferStmt .bTmp .base .powFin1 .powFin2
  | .powFin2 => clearStmt .acc .powFin2 .powFin3
  | .powFin3 => transferStmt .next .acc .powFin3 .powInit
  | .emitClearBase => clearStmt .base .emitClearBase .emitZero1
  | .emitZero1 => .push .io (fun _ => false) (.goto (fun _ => .emitAcc))
  | .emitAcc => transferStmt .acc .io .emitAcc .emitPref
  | .emitPref => transferStmt .prefRev .io .emitPref .emitHead
  | .emitHead => .push .io (fun _ => false) (.load (fun _ => none) .halt)
  | .failWork => clearStmt .work .failWork .failHalt
  | .failPref => clearStmt .prefRev .failPref .failXLen
  | .failXLen => clearStmt .xlen .failXLen .failBase
  | .failBase => clearStmt .base .failBase .failHalt
  | .failHalt => .load (fun _ => none) .halt

private theorem s3Post_powAddAcc (e : ℕ) (v : Option Bool) (S : S3PostStack → Bits) :
    Runs (s3PostProg e) ⟨some .powAddAcc, v, S⟩
      ⟨some .powRestoreAcc, none,
        Function.update
          (Function.update
            (Function.update S .acc [])
            .aTmp (List.replicate (S .acc).length false ++ S .aTmp))
          .next (List.replicate (S .acc).length false ++ S .next)⟩
      ((S .acc).length + 1) := by
  generalize ha : S .acc = al
  induction al generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, s3PostProg, stepAux, ha, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.length_nil, List.replicate_zero, List.nil_append]
      congr 2; funext k; cases k <;> simp [ha]
  | cons a as ih =>
      let S₁ := Function.update
        (Function.update (Function.update S .acc as) .aTmp (false :: S .aTmp))
        .next (false :: S .next)
      have h1 : Runs (s3PostProg e) ⟨some .powAddAcc, v, S⟩ ⟨some .powAddAcc, some a, S₁⟩ 1 := by
        apply Runs.step
        simp only [step, s3PostProg, stepAux, ha, List.head?_cons, Option.isSome_some,
          Bool.cond_true, List.tail_cons]
        rfl
      have h2 := ih (some a) S₁ (by simp [S₁])
      have hEq : Function.update (Function.update (Function.update S₁ .acc [])
          .aTmp (List.replicate as.length false ++ S₁ .aTmp))
          .next (List.replicate as.length false ++ S₁ .next) =
          Function.update (Function.update (Function.update S .acc [])
            .aTmp (List.replicate (a :: as).length false ++ S .aTmp))
            .next (List.replicate (a :: as).length false ++ S .next) := by
        funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
      rw [hEq] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

private theorem s3Post_powMulLoop (e : ℕ) (v : Option Bool) (S : S3PostStack → Bits)
    (haTmp : S .aTmp = []) :
    ∃ S', Runs (s3PostProg e) ⟨some .powMulLoop, v, S⟩ ⟨some .powFin1, none, S'⟩
        ((S .base).length * (2 * (S .acc).length + 3) + 1) ∧
      S' .base = [] ∧
      (S' .bTmp).length = (S .bTmp).length + (S .base).length ∧
      (S' .acc).length = (S .acc).length ∧
      S' .aTmp = [] ∧
      S' .next = List.replicate ((S .base).length * (S .acc).length) false ++ S .next ∧
      (∀ k, k ≠ .base → k ≠ .bTmp → k ≠ .acc → k ≠ .aTmp → k ≠ .next → S' k = S k) := by
  generalize hb : S .base = bl
  induction bl generalizing v S with
  | nil =>
      refine ⟨S, ?_, hb, by simp, rfl, haTmp, by simp, fun _ _ _ _ _ _ => rfl⟩
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      apply Runs.step
      simp only [step, s3PostProg, stepAux, hb, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hb]
  | cons b bs ih =>
      let S₁ := Function.update (Function.update S .base bs) .bTmp (true :: S .bTmp)
      have h1 : Runs (s3PostProg e) ⟨some .powMulLoop, v, S⟩ ⟨some .powAddAcc, some b, S₁⟩ 1 := by
        apply Runs.step
        simp [step, s3PostProg, stepAux, hb, S₁]
      have h2 := s3Post_powAddAcc e (some b) S₁
      let S₂ := Function.update
        (Function.update (Function.update S₁ .acc [])
          .aTmp (List.replicate (S₁ .acc).length false ++ S₁ .aTmp))
        .next (List.replicate (S₁ .acc).length false ++ S₁ .next)
      have h3 := runs_transfer (s3PostProg e) .aTmp .acc (by decide) .powRestoreAcc .powMulLoop rfl none S₂
      let S₃ := Function.update (Function.update S₂ .aTmp []) .acc ((S₂ .aTmp).reverse ++ S₂ .acc)
      have hS₁_acc : S₁ .acc = S .acc := by simp [S₁]
      have hS₁_aTmp : S₁ .aTmp = [] := by simp [S₁, haTmp]
      have hS₁_next : S₁ .next = S .next := by simp [S₁]
      have hS₃_base : S₃ .base = bs := by simp [S₃, S₂, S₁]
      have hS₃_bTmp : S₃ .bTmp = true :: S .bTmp := by simp [S₃, S₂, S₁]
      have hS₃_acc_len : (S₃ .acc).length = (S .acc).length := by simp [S₃, S₂, hS₁_acc, hS₁_aTmp]
      have hS₃_aTmp : S₃ .aTmp = [] := by simp [S₃]
      have hS₃_next : S₃ .next = List.replicate (S .acc).length false ++ S .next := by
        simp [S₃, S₂, hS₁_acc, hS₁_next]
      obtain ⟨S', h4, hb', hbt', ha', hat', hnx', hoth'⟩ := ih none S₃ hS₃_aTmp hS₃_base
      have hstep : 1 + ((S₁ .acc).length + 1) + ((S₂ .aTmp).length + 1) +
          (bs.length * (2 * (S₃ .acc).length + 3) + 1) =
          (bs.length + 1) * (2 * (S .acc).length + 3) + 1 := by
        simp only [S₂, Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, hS₁_acc, hS₁_aTmp, List.append_nil, List.length_replicate, hS₃_acc_len]
        ring
      refine ⟨S', ?_, hb', ?_, ?_, hat', ?_, ?_⟩
      · have hrun := ((h1.trans h2).trans h3).trans h4
        simpa [hstep] using hrun
      · rw [hbt', hS₃_bTmp]; simp; omega
      · rw [ha', hS₃_acc_len]
      · rw [hnx', hS₃_next, hS₃_acc_len, ← List.append_assoc, ← List.replicate_add]
        simp only [List.length_cons]
        have hmul : (bs.length + 1) * (S .acc).length = bs.length * (S .acc).length + (S .acc).length := by ring
        rw [hmul]
      · intro k hk1 hk2 hk3 hk4 hk5
        rw [hoth' k hk1 hk2 hk3 hk4 hk5]
        simp [S₃, S₂, S₁, hk1, hk2, hk3, hk4, hk5]

private theorem s3Post_powStep (e : ℕ) (v : Option Bool) (S : S3PostStack → Bits)
    (eb : Bool) (es : Bits) (hexp : S .exp = eb :: es)
    (hnext : S .next = []) (hbTmp : S .bTmp = []) (haTmp : S .aTmp = []) :
    ∃ S' steps, Runs (s3PostProg e) ⟨some .powInit, v, S⟩ ⟨some .powInit, none, S'⟩ steps ∧
      steps = (S .base).length * (2 * (S .acc).length + 4) + (S .acc).length +
        (S .base).length * (S .acc).length + 5 ∧
      (S' .base).length = (S .base).length ∧
      S' .exp = es ∧
      S' .acc = List.replicate ((S .acc).length * (S .base).length) false ∧
      S' .next = [] ∧ S' .bTmp = [] ∧ S' .aTmp = [] ∧
      (∀ k, k ≠ .base → k ≠ .exp → k ≠ .acc → k ≠ .next → k ≠ .bTmp → k ≠ .aTmp → S' k = S k) := by
  let S₁ := Function.update S .exp es
  have h1 : Runs (s3PostProg e) ⟨some .powInit, v, S⟩ ⟨some .powMulLoop, some eb, S₁⟩ 1 := by
    apply Runs.step; simp [step, s3PostProg, stepAux, hexp, S₁]
  have hS₁_base : S₁ .base = S .base := by simp [S₁]
  have hS₁_acc : S₁ .acc = S .acc := by simp [S₁]
  have hS₁_next : S₁ .next = [] := by simp [S₁, hnext]
  have hS₁_bTmp : S₁ .bTmp = [] := by simp [S₁, hbTmp]
  have hS₁_aTmp : S₁ .aTmp = [] := by simp [S₁, haTmp]
  obtain ⟨S₂, h2, hb2, hbt2, ha2, hat2, hnx2, hoth2⟩ := s3Post_powMulLoop e (some eb) S₁ hS₁_aTmp
  have h3 := runs_transfer (s3PostProg e) .bTmp .base (by decide) .powFin1 .powFin2 rfl none S₂
  let S₃ := Function.update (Function.update S₂ .bTmp []) .base ((S₂ .bTmp).reverse ++ S₂ .base)
  have h4 := runs_clear (s3PostProg e) .acc .powFin2 .powFin3 rfl none S₃
  let S₄ := Function.update S₃ .acc []
  have h5 := runs_transfer (s3PostProg e) .next .acc (by decide) .powFin3 .powInit rfl none S₄
  let S₅ := Function.update (Function.update S₄ .next []) .acc ((S₄ .next).reverse ++ S₄ .acc)
  have hS₂_bTmp_len : (S₂ .bTmp).length = (S .base).length := by
    rw [hbt2, hS₁_bTmp, hS₁_base]; simp
  have hS₂_next : S₂ .next = List.replicate ((S .base).length * (S .acc).length) false := by
    rw [hnx2, hS₁_base, hS₁_acc, hS₁_next, List.append_nil]
  have hS₃_acc_len : (S₃ .acc).length = (S .acc).length := by
    simp [S₃, ha2, hS₁_acc]
  have hS₄_next : S₄ .next = List.replicate ((S .base).length * (S .acc).length) false := by
    simp [S₄, S₃, hS₂_next]
  refine ⟨S₅, _, (((h1.trans h2).trans h3).trans h4).trans h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS₁_base, hS₁_acc, hS₂_bTmp_len, hS₃_acc_len, hS₄_next, List.length_replicate]
    ring
  · simp [S₅, S₄, S₃, hb2, hS₂_bTmp_len]
  · simp only [S₅, S₄, S₃, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hoth2 .exp (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [S₁]
  · simp [S₅, S₄, S₃, hS₂_next, Nat.mul_comm]
  · simp [S₅]
  · simp [S₅, S₄, S₃]
  · simp [S₅, S₄, S₃, hat2]
  · intro k hk1 hk2 hk3 hk4 hk5 hk6
    simp only [S₅, S₄, S₃, Function.update_of_ne hk3, Function.update_of_ne hk4,
      Function.update_of_ne hk1, Function.update_of_ne hk5]
    rw [hoth2 k hk1 hk5 hk3 hk6 hk4]
    simp [S₁, hk2]

private theorem s3Post_pow (e : ℕ) (j : ℕ) (v : Option Bool) (S : S3PostStack → Bits)
    (hb : 1 ≤ (S .base).length) (hexp : (S .exp).length = j)
    (hacc : S .acc = List.replicate (S .acc).length false)
    (hnext : S .next = []) (hbTmp : S .bTmp = []) (haTmp : S .aTmp = []) :
    ∃ S' steps, Runs (s3PostProg e) ⟨some .powInit, v, S⟩ ⟨some .emitClearBase, none, S'⟩ steps ∧
      steps ≤ j * ((S .base).length * (3 * ((S .acc).length * (S .base).length ^ j) + 4) +
        (S .acc).length * (S .base).length ^ j + 5) + 1 ∧
      (S' .base).length = (S .base).length ∧
      S' .exp = [] ∧
      S' .acc = List.replicate ((S .acc).length * (S .base).length ^ j) false ∧
      S' .next = [] ∧ S' .bTmp = [] ∧ S' .aTmp = [] ∧
      (∀ k, k ≠ .base → k ≠ .exp → k ≠ .acc → k ≠ .next → k ≠ .bTmp → k ≠ .aTmp → S' k = S k) := by
  induction j generalizing v S with
  | zero =>
      have hexp0 : S .exp = [] := List.eq_nil_of_length_eq_zero hexp
      refine ⟨S, 1, ?_, by simp, rfl, hexp0, by simpa using hacc, hnext, hbTmp, haTmp,
        fun _ _ _ _ _ _ _ => rfl⟩
      apply Runs.step
      simp only [step, s3PostProg, stepAux, hexp0, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hexp0]
  | succ j ih =>
      cases hexp_c : S .exp with
      | nil => rw [hexp_c] at hexp; simp at hexp
      | cons eb es =>
          have hes_len : es.length = j := by rw [hexp_c] at hexp; simp at hexp; exact hexp
          obtain ⟨S₁, s₁, h1, hs₁, hb₁, hexp₁, hacc₁, hnx₁, hbt₁, hat₁, hoth₁⟩ :=
            s3Post_powStep e v S eb es hexp_c hnext hbTmp haTmp
          obtain ⟨S₂, s₂, h2, hs₂, hb₂, hexp₂, hacc₂, hnx₂, hbt₂, hat₂, hoth₂⟩ :=
            ih none S₁ (by omega) (by rw [hexp₁]; exact hes_len)
              (by rw [hacc₁]; simp) hnx₁ hbt₁ hat₁
          have hacc₁_len : (S₁ .acc).length = (S .acc).length * (S .base).length := by
            rw [hacc₁]; simp
          have hpow_eq : (S₁ .acc).length * (S₁ .base).length ^ j =
              (S .acc).length * (S .base).length ^ (j + 1) := by
            rw [hacc₁_len, hb₁, pow_succ', ← Nat.mul_assoc]
          refine ⟨S₂, s₁ + s₂, h1.trans h2, ?_, hb₂.trans hb₁, hexp₂, ?_,
            hnx₂, hbt₂, hat₂, fun k h1 h2 h3 h4 h5 h6 => (hoth₂ k h1 h2 h3 h4 h5 h6).trans (hoth₁ k h1 h2 h3 h4 h5 h6)⟩
          · rw [hpow_eq, hb₁] at hs₂
            have h1_le_pow : 1 ≤ (S .base).length ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
            have ha_le : (S .acc).length ≤ (S .acc).length * (S .base).length ^ (j + 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
            have hstep1_le : s₁ ≤ (S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) +
                (S .acc).length * (S .base).length ^ (j + 1) + 5 := by
              rw [hs₁]
              have hm1 : (S .base).length * (2 * (S .acc).length + 4) + (S .base).length * (S .acc).length =
                  (S .base).length * (3 * (S .acc).length + 4) := by ring
              have hm2 : (S .base).length * (3 * (S .acc).length + 4) ≤
                  (S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            have hsucc_mul : (j + 1) * ((S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) +
                (S .acc).length * (S .base).length ^ (j + 1) + 5) =
                ((S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) +
                  (S .acc).length * (S .base).length ^ (j + 1) + 5) +
                j * ((S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) +
                  (S .acc).length * (S .base).length ^ (j + 1) + 5) := by ring
            omega
          · rw [hacc₂, hpow_eq]

private theorem s3Post_unframeSkipF (e : ℕ) (v : Option Bool) (xs : Bits) :
    match BitEncoding.unframe xs with
    | none =>
        ∃ steps, Runs (s3PostProg e) ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io xs⟩
            ⟨none, none, Function.update (fun _ => []) .io []⟩ steps ∧
          steps ≤ xs.length + 1
    | some (_, z) =>
        ∃ steps, Runs (s3PostProg e) ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io xs⟩
            ⟨none, none, Function.update (fun _ => []) .io z⟩ steps ∧
          steps ≤ xs.length + 1 := by
  suffices h : ∀ n (xs : Bits), xs.length ≤ n → ∀ v : Option Bool,
      match BitEncoding.unframe xs with
      | none =>
          ∃ steps, Runs (s3PostProg e) ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io xs⟩
              ⟨none, none, Function.update (fun _ => []) .io []⟩ steps ∧
            steps ≤ xs.length + 1
      | some (_, z) =>
          ∃ steps, Runs (s3PostProg e) ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io xs⟩
              ⟨none, none, Function.update (fun _ => []) .io z⟩ steps ∧
            steps ≤ xs.length + 1 from h xs.length xs le_rfl v
  intro n
  induction n with
  | zero =>
      intro xs hlen v
      cases xs with
      | nil =>
          simp only [BitEncoding.unframe]
          refine ⟨1, Runs.step ?_, by simp⟩
          simp [step, s3PostProg, stepAux]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs hlen v
      cases xs with
      | nil =>
          simp only [BitEncoding.unframe]
          refine ⟨1, Runs.step ?_, by simp⟩
          simp [step, s3PostProg, stepAux]
      | cons b rest =>
          cases b with
          | false =>
              simp only [BitEncoding.unframe]
              refine ⟨1, Runs.step ?_, by simp⟩
              simp [step, s3PostProg, stepAux]
          | true =>
              cases rest with
              | nil =>
                  simp only [BitEncoding.unframe]
                  refine ⟨1, Runs.step ?_, by simp⟩
                  simp [step, s3PostProg, stepAux]
              | cons c cs =>
                  have h1 : Runs (s3PostProg e)
                      ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io (true :: c :: cs)⟩
                      ⟨some .unframeSkipF, some c, Function.update (fun _ => []) .io cs⟩ 1 := by
                    apply Runs.step; simp [step, s3PostProg, stepAux]
                  have hih := ih cs (by simp at hlen; omega) (some c)
                  cases hu : BitEncoding.unframe cs with
                  | none =>
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at hih ⊢
                      obtain ⟨s₂, h2, hs₂⟩ := hih
                      exact ⟨1 + s₂, h1.trans h2, by simp; omega⟩
                  | some p =>
                      rcases p with ⟨w, z⟩
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure] at hih ⊢
                      obtain ⟨s₂, h2, hs₂⟩ := hih
                      exact ⟨1 + s₂, h1.trans h2, by simp; omega⟩

private theorem s3Post_unframeSkipT (e : ℕ) (v : Option Bool) (xs : Bits) :
    match BitEncoding.unframe xs with
    | none =>
        ∃ steps, Runs (s3PostProg e) ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io xs⟩
            ⟨none, none, Function.update (fun _ => []) .io []⟩ steps ∧
          steps ≤ xs.length + 1
    | some (_, z) =>
        ∃ steps, Runs (s3PostProg e) ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io xs⟩
            ⟨some .qSave, some false, Function.update (fun _ => []) .io z⟩ steps ∧
          steps ≤ xs.length + 1 := by
  suffices h : ∀ n (xs : Bits), xs.length ≤ n → ∀ v : Option Bool,
      match BitEncoding.unframe xs with
      | none =>
          ∃ steps, Runs (s3PostProg e) ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io xs⟩
              ⟨none, none, Function.update (fun _ => []) .io []⟩ steps ∧
            steps ≤ xs.length + 1
      | some (_, z) =>
          ∃ steps, Runs (s3PostProg e) ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io xs⟩
              ⟨some .qSave, some false, Function.update (fun _ => []) .io z⟩ steps ∧
            steps ≤ xs.length + 1 from h xs.length xs le_rfl v
  intro n
  induction n with
  | zero =>
      intro xs hlen v
      cases xs with
      | nil =>
          simp only [BitEncoding.unframe]
          refine ⟨1, Runs.step ?_, by simp⟩
          simp [step, s3PostProg, stepAux]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs hlen v
      cases xs with
      | nil =>
          simp only [BitEncoding.unframe]
          refine ⟨1, Runs.step ?_, by simp⟩
          simp [step, s3PostProg, stepAux]
      | cons b rest =>
          cases b with
          | false =>
              simp only [BitEncoding.unframe]
              refine ⟨1, Runs.step ?_, by simp⟩
              simp [step, s3PostProg, stepAux]
          | true =>
              cases rest with
              | nil =>
                  simp only [BitEncoding.unframe]
                  refine ⟨1, Runs.step ?_, by simp⟩
                  simp [step, s3PostProg, stepAux]
              | cons c cs =>
                  have h1 : Runs (s3PostProg e)
                      ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io (true :: c :: cs)⟩
                      ⟨some .unframeSkipT, some c, Function.update (fun _ => []) .io cs⟩ 1 := by
                    apply Runs.step; simp [step, s3PostProg, stepAux]
                  have hih := ih cs (by simp at hlen; omega) (some c)
                  cases hu : BitEncoding.unframe cs with
                  | none =>
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at hih ⊢
                      obtain ⟨s₂, h2, hs₂⟩ := hih
                      exact ⟨1 + s₂, h1.trans h2, by simp; omega⟩
                  | some p =>
                      rcases p with ⟨w, z⟩
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure] at hih ⊢
                      obtain ⟨s₂, h2, hs₂⟩ := hih
                      exact ⟨1 + s₂, h1.trans h2, by simp; omega⟩

private theorem s3Post_failPref (e : ℕ) (v : Option Bool) (S : S3PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .prefRev → k ≠ .xlen → k ≠ .base → S k = []) :
    ∃ steps, Runs (s3PostProg e) ⟨some .failPref, v, S⟩
        ⟨none, none, Function.update (fun _ => []) .io (S .io)⟩ steps ∧
      steps ≤ (S .prefRev).length + (S .xlen).length + (S .base).length + 4 := by
  have h1 := runs_clear (s3PostProg e) .prefRev .failPref .failXLen rfl v S
  let S₁ := Function.update S .prefRev []
  have h2 := runs_clear (s3PostProg e) .xlen .failXLen .failBase rfl none S₁
  let S₂ := Function.update S₁ .xlen []
  have h3 := runs_clear (s3PostProg e) .base .failBase .failHalt rfl none S₂
  let S₃ := Function.update S₂ .base []
  have hS₃ : S₃ = Function.update (fun _ => []) .io (S .io) := by
    funext k; cases k <;> simp [S₃, S₂, S₁]
    all_goals exact hother _ (by decide) (by decide) (by decide) (by decide)
  have h4 : Runs (s3PostProg e) ⟨some .failHalt, none, S₃⟩
      ⟨none, none, Function.update (fun _ => []) .io (S .io)⟩ 1 := by
    rw [hS₃]; apply Runs.step; simp [step, s3PostProg, stepAux]
  refine ⟨_, ((h1.trans h2).trans h3).trans h4, ?_⟩
  simp [S₂, S₁]; omega

private theorem s3Post_parseXLen (e : ℕ) (v : Option Bool) (S : S3PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .prefRev → k ≠ .xlen → k ≠ .base → S k = []) :
    match parseUnary (S .work) with
    | none =>
        ∃ steps, Runs (s3PostProg e) ⟨some .parseXLen, v, S⟩
            ⟨none, none, Function.update (fun _ => []) .io (S .io)⟩ steps ∧
          steps ≤ 4 * (S .work).length + (S .prefRev).length + (S .xlen).length + (S .base).length + 5
    | some (n, rest) =>
        Runs (s3PostProg e) ⟨some .parseXLen, v, S⟩
          ⟨some .parseX, some false,
            Function.update
              (Function.update
                (Function.update
                  (Function.update S .work rest)
                  .prefRev (false :: List.replicate n true ++ S .prefRev))
                .xlen (List.replicate n true ++ S .xlen))
              .base (List.replicate n true ++ S .base)⟩
          (n + 1) := by
  generalize hw : S .work = w
  induction w generalizing v S with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs (s3PostProg e) ⟨some .parseXLen, v, S⟩ ⟨some .failPref, none, S⟩ 1 := by
        apply Runs.step
        simp only [step, s3PostProg, stepAux, hw, List.head?_nil, Option.isSome_none,
          Bool.cond_false, List.tail_nil]
        congr 2; funext k; by_cases hk : k = .work
        · subst hk; simp [hw]
        · simp [hk]
      obtain ⟨s₂, h2, hs₂⟩ := s3Post_failPref e none S (fun k h1 h2 h3 h4 => by
        by_cases hkw : k = .work
        · subst hkw; exact hw
        · exact hother k h1 hkw h2 h3 h4)
      exact ⟨1 + s₂, h1.trans h2, by omega⟩
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          apply Runs.step
          simp only [step, s3PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
            Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp
      | true =>
          let S₁ := Function.update
            (Function.update
              (Function.update (Function.update S .work bs) .prefRev (true :: S .prefRev))
              .xlen (true :: S .xlen))
            .base (true :: S .base)
          have h1 : Runs (s3PostProg e) ⟨some .parseXLen, v, S⟩ ⟨some .parseXLen, some true, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s3PostProg, stepAux, hw, List.head?_cons, Option.isSome_some,
              Bool.cond_true, Option.getD_some, List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .prefRev → k ≠ .xlen → k ≠ .base → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5
            have : S₁ k = S k := by simp [S₁, h2, h3, h4, h5]
            rw [this]; exact hother k h1 h2 h3 h4 h5
          have hih := ih (some true) S₁ hoth₁ (by simp [S₁])
          cases hpu : parseUnary bs with
          | none =>
              simp only [parseUnary, hpu, Option.map_none] at hih ⊢
              obtain ⟨s₂, h2, hs₂⟩ := hih
              have hS₁_io : S₁ .io = S .io := by simp [S₁]
              rw [hS₁_io] at h2
              refine ⟨1 + s₂, h1.trans h2, ?_⟩
              simp [S₁] at hs₂ ⊢; omega
          | some p =>
              rcases p with ⟨n, rest⟩
              simp only [parseUnary, hpu, Option.map_some] at hih ⊢
              have hrun := h1.trans hih
              have hEq : Function.update (Function.update (Function.update (Function.update S₁ .work rest)
                  .prefRev (false :: List.replicate n true ++ S₁ .prefRev))
                  .xlen (List.replicate n true ++ S₁ .xlen))
                  .base (List.replicate n true ++ S₁ .base) =
                  Function.update (Function.update (Function.update (Function.update S .work rest)
                    .prefRev (false :: List.replicate (n + 1) true ++ S .prefRev))
                    .xlen (List.replicate (n + 1) true ++ S .xlen))
                    .base (List.replicate (n + 1) true ++ S .base) := by
                funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
              rw [hEq] at hrun
              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun

private theorem s3Post_parseX (e : ℕ) (v : Option Bool) (S : S3PostStack → Bits)
    (hother : ∀ k, k ≠ .io → k ≠ .work → k ≠ .prefRev → k ≠ .xlen → k ≠ .base → S k = []) :
    if (S .xlen).length ≤ (S .work).length then
      Runs (s3PostProg e) ⟨some .parseX, v, S⟩
        ⟨some .succClearWork, none,
          Function.update
            (Function.update
              (Function.update S .xlen [])
              .work ((S .work).drop (S .xlen).length))
            .prefRev (((S .work).take (S .xlen).length).reverse ++ S .prefRev)⟩
        ((S .xlen).length + 1)
    else
      ∃ steps, Runs (s3PostProg e) ⟨some .parseX, v, S⟩
          ⟨none, none, Function.update (fun _ => []) .io (S .io)⟩ steps ∧
        steps ≤ 2 * (S .work).length + (S .prefRev).length + (S .xlen).length + (S .base).length + 5 := by
  generalize hx : S .xlen = xl
  induction xl generalizing v S with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append, Nat.zero_add]
      apply Runs.step
      simp only [step, s3PostProg, stepAux, hx, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hx]
  | cons _ xs ih =>
      cases hw : S .work with
      | nil =>
          simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, ↓reduceIte]
          let S₁ := Function.update S .xlen xs
          have h1 : Runs (s3PostProg e) ⟨some .parseX, v, S⟩ ⟨some .failPref, none, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s3PostProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = [] := by simp [hw]
            rw [hw1]
            simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 2; funext k; cases k <;> simp [S₁, hw]
          obtain ⟨s₂, h2, hs₂⟩ := s3Post_failPref e none S₁ (fun k h1 h2 h3 h4 => by
            by_cases hkw : k = .work
            · subst hkw; simp [S₁, hw]
            · simp [S₁, h3]; exact hother k h1 hkw h2 h3 h4)
          have hS₁_io : S₁ .io = S .io := by simp [S₁]
          rw [hS₁_io] at h2
          refine ⟨1 + s₂, h1.trans h2, ?_⟩
          simp [S₁] at hs₂; omega
      | cons c cs =>
          let S₁ := Function.update
            (Function.update (Function.update S .xlen xs) .work cs)
            .prefRev (c :: S .prefRev)
          have h1 : Runs (s3PostProg e) ⟨some .parseX, v, S⟩ ⟨some .parseX, some c, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, s3PostProg, stepAux, hx, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons]
            have hw1 : (Function.update S .xlen xs) .work = c :: cs := by simp [hw]
            rw [hw1]
            simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some,
              List.tail_cons]
            rfl
          have hoth₁ : ∀ k, k ≠ .io → k ≠ .work → k ≠ .prefRev → k ≠ .xlen → k ≠ .base → S₁ k = [] := by
            intro k h1 h2 h3 h4 h5
            have : S₁ k = S k := by simp [S₁, h2, h3, h4]
            rw [this]; exact hother k h1 h2 h3 h4 h5
          have hih := ih (some c) S₁ hoth₁ (by simp [S₁])
          have hS₁_work : S₁ .work = cs := by simp [S₁]
          rw [hS₁_work] at hih
          simp only [List.length_cons, Nat.succ_le_succ_iff]
          by_cases hle : xs.length ≤ cs.length
          · simp only [hle, ↓reduceIte] at hih ⊢
            have hrun := h1.trans hih
            have hEq : Function.update (Function.update (Function.update S₁ .xlen [])
                .work (cs.drop xs.length)) .prefRev ((cs.take xs.length).reverse ++ S₁ .prefRev) =
                Function.update (Function.update (Function.update S .xlen [])
                  .work ((c :: cs).drop (xs.length + 1)))
                  .prefRev (((c :: cs).take (xs.length + 1)).reverse ++ S .prefRev) := by
              funext k; cases k <;> simp [S₁]
            rw [hEq] at hrun
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrun
          · simp only [hle, ↓reduceIte] at hih ⊢
            obtain ⟨s₂, h2, hs₂⟩ := hih
            have hS₁_io : S₁ .io = S .io := by simp [S₁]
            rw [hS₁_io] at h2
            refine ⟨1 + s₂, h1.trans h2, ?_⟩
            simp [S₁] at hs₂; omega

private theorem s3Post_qSave (e : ℕ) (v : Option Bool) (z : Bits) :
    ∃ steps, Runs (s3PostProg e) ⟨some .qSave, v, Function.update (fun _ => []) .io z⟩
        ⟨none, none, Function.update (fun _ => []) .io (step3OnQuery e [true] z)⟩ steps ∧
      steps ≤ e * ((z.length + 2) * (3 * (z.length + 2) ^ e + 4) + (z.length + 2) ^ e + 5) +
        (z.length + 2) ^ e + 15 * z.length + 30 := by
  let S₀ : S3PostStack → Bits := Function.update (fun _ => []) .io z
  have hSave := runs_transfer (s3PostProg e) .io .save (by decide) .qSave .qDup rfl v S₀
  let S₁ := Function.update (Function.update S₀ .io []) .save ((S₀ .io).reverse ++ S₀ .save)
  have hDup := runs_dup (s3PostProg e) .save .io .work (by decide) (by decide) (by decide)
    .qDup .qCheckFirst rfl none S₁
  let S₂ := Function.update (Function.update (Function.update S₁ .save []) .io ((S₁ .save).reverse ++ S₁ .io))
    .work ((S₁ .save).reverse ++ S₁ .work)
  have hS₂ : S₂ = Function.update (Function.update (fun _ => []) .io z) .work z := by
    funext k; cases k <;> simp [S₂, S₁, S₀]
  have hInit : Runs (s3PostProg e) ⟨some .qSave, v, S₀⟩
      ⟨some .qCheckFirst, none, Function.update (Function.update (fun _ => []) .io z) .work z⟩
      (2 * z.length + 2) := by
    have hr : Runs (s3PostProg e) ⟨some .qSave, v, S₀⟩ ⟨some .qCheckFirst, none, S₂⟩
        ((S₀ .io).length + 1 + ((S₁ .save).length + 1)) := hSave.trans hDup
    rw [hS₂] at hr
    have hlen : (S₀ .io).length + 1 + ((S₁ .save).length + 1) = 2 * z.length + 2 := by
      simp [S₁, S₀]; omega
    rwa [hlen] at hr
  cases z with
  | nil =>
      simp only [step3OnQuery]
      have h1 : Runs (s3PostProg e)
          ⟨some .qCheckFirst, none, Function.update (Function.update (fun _ => []) .io []) .work []⟩
          ⟨none, none, Function.update (fun _ => []) .io []⟩ 1 := by
        apply Runs.step
        simp only [step, s3PostProg, stepAux, Function.update_self, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 2; funext k; cases k <;> simp
      exact ⟨_, hInit.trans h1, by simp⟩
  | cons b0 rest =>
      cases b0 with
      | false =>
          simp only [step3OnQuery]
          let S₃ : S3PostStack → Bits :=
            Function.update (Function.update (fun _ => []) .io (false :: rest)) .work rest
          have h1 : Runs (s3PostProg e)
              ⟨some .qCheckFirst, none, Function.update (Function.update (fun _ => []) .io (false :: rest)) .work (false :: rest)⟩
              ⟨some .failWork, some false, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s3PostProg, stepAux, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃]
          have h2 := runs_clear (s3PostProg e) .work .failWork .failHalt rfl (some false) S₃
          have hS₄ : Function.update S₃ .work [] = Function.update (fun _ => []) .io (false :: rest) := by
            funext k; cases k <;> simp [S₃]
          rw [hS₄] at h2
          have h3 : Runs (s3PostProg e) ⟨some .failHalt, none, Function.update (fun _ => []) .io (false :: rest)⟩
              ⟨none, none, Function.update (fun _ => []) .io (false :: rest)⟩ 1 := by
            apply Runs.step; simp [step, s3PostProg, stepAux]
          refine ⟨_, ((hInit.trans h1).trans h2).trans h3, ?_⟩
          simp [S₃]; omega
      | true =>
          let z0 : Bits := true :: rest
          let S₃ : S3PostStack → Bits :=
            Function.update (Function.update (fun _ => []) .io z0) .work rest
          have h1 : Runs (s3PostProg e)
              ⟨some .qCheckFirst, none, Function.update (Function.update (fun _ => []) .io z0) .work z0⟩
              ⟨some .parseXLen, some true, S₃⟩ 1 := by
            apply Runs.step
            simp only [step, s3PostProg, stepAux, z0, Function.update_self, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 2; funext k; cases k <;> simp [S₃, z0]
          have hpxl := s3Post_parseXLen e (some true) S₃ (fun k h1 h2 _ _ _ => by simp [S₃, h1, h2])
          have hS₃_work : S₃ .work = rest := by simp [S₃]
          have hS₃_io : S₃ .io = z0 := by simp [S₃]
          rw [hS₃_work] at hpxl
          cases hpu : parseUnary rest with
          | none =>
              have hpp : parsePair rest = none := by simp [parsePair, hpu]
              simp only [step3OnQuery, hpp]
              simp only [hpu] at hpxl
              obtain ⟨sf, hf, hsf⟩ := hpxl
              rw [hS₃_io] at hf
              refine ⟨_, (hInit.trans h1).trans hf, ?_⟩
              simp [S₃, z0] at hsf ⊢; omega
          | some p1 =>
              rcases p1 with ⟨n, r1⟩
              simp only [hpu] at hpxl
              have hrest_eq : rest = unary n ++ r1 := (parseUnary_eq_some_iff rest n r1).mp hpu
              have hn_le : n + 1 + r1.length = rest.length := by
                have := congrArg List.length hrest_eq; simp at this; omega
              let S₄ := Function.update
                (Function.update
                  (Function.update (Function.update S₃ .work r1)
                    .prefRev (false :: List.replicate n true ++ S₃ .prefRev))
                  .xlen (List.replicate n true ++ S₃ .xlen))
                .base (List.replicate n true ++ S₃ .base)
              have hpx := s3Post_parseX e (some false) S₄ (fun k h1 h2 h3 h4 h5 => by
                simp [S₄, S₃, h1, h2, h3, h4, h5])
              have hS₄_xlen : (S₄ .xlen).length = n := by simp [S₄, S₃]
              have hS₄_work : S₄ .work = r1 := by simp [S₄]
              have hS₄_io : S₄ .io = z0 := by simp [S₄, S₃]
              rw [hS₄_xlen, hS₄_work] at hpx
              by_cases hle : n ≤ r1.length
              · simp only [hle, ↓reduceIte] at hpx
                let x := r1.take n
                let w := r1.drop n
                have hpp : parsePair rest = some (x, w) := by
                  simp [parsePair, hpu, hle, x, w]
                simp only [step3OnQuery, hpp]
                have hx_len : x.length = n := by simp [x, Nat.min_eq_left hle]
                let S₅ := Function.update
                  (Function.update (Function.update S₄ .xlen []) .work w)
                  .prefRev (x.reverse ++ S₄ .prefRev)
                have hcw := runs_clear (s3PostProg e) .work .succClearWork .succClearIo rfl none S₅
                let S₆ := Function.update S₅ .work []
                have hcio := runs_clear (s3PostProg e) .io .succClearIo .prepPow rfl none S₆
                let S₇ := Function.update S₆ .io []
                let S₈ := Function.update
                  (Function.update
                    (Function.update S₇ .base (true :: true :: S₇ .base))
                    .acc (false :: S₇ .acc))
                  .exp (List.replicate e true ++ S₇ .exp)
                have hprep : Runs (s3PostProg e) ⟨some .prepPow, none, S₇⟩
                    ⟨some .powInit, none, S₈⟩ 1 := by
                  apply Runs.step
                  simp only [step, s3PostProg, stepAux, stepAux_pushRep]
                  congr 2; funext k; cases k <;> simp [S₈]
                have hS₈_base : (S₈ .base).length = x.length + 2 := by
                  simp [S₈, S₇, S₆, S₅, S₄, S₃, hx_len]
                have hS₈_exp : (S₈ .exp).length = e := by
                  simp [S₈, S₇, S₆, S₅, S₄, S₃]
                have hS₈_acc : S₈ .acc = [false] := by
                  simp [S₈, S₇, S₆, S₅, S₄, S₃]
                obtain ⟨S₉, spow, hpow, hspow, hb9, hexp9, hacc9, hnx9, hbt9, hat9, hoth9⟩ :=
                  s3Post_pow e e none S₈ (by omega) hS₈_exp
                    (by rw [hS₈_acc]; rfl)
                    (by simp [S₈, S₇, S₆, S₅, S₄, S₃])
                    (by simp [S₈, S₇, S₆, S₅, S₄, S₃])
                    (by simp [S₈, S₇, S₆, S₅, S₄, S₃])
                have hcb := runs_clear (s3PostProg e) .base .emitClearBase .emitZero1 rfl none S₉
                let S₁₀ := Function.update S₉ .base []
                let S₁₁ := Function.update S₁₀ .io (false :: S₁₀ .io)
                have hz1 : Runs (s3PostProg e) ⟨some .emitZero1, none, S₁₀⟩
                    ⟨some .emitAcc, none, S₁₁⟩ 1 := by
                  apply Runs.step; simp [step, s3PostProg, stepAux, S₁₁]
                have hea := runs_transfer (s3PostProg e) .acc .io (by decide) .emitAcc .emitPref rfl none S₁₁
                let S₁₂ := Function.update (Function.update S₁₁ .acc []) .io ((S₁₁ .acc).reverse ++ S₁₁ .io)
                have hep := runs_transfer (s3PostProg e) .prefRev .io (by decide) .emitPref .emitHead rfl none S₁₂
                let S₁₃ := Function.update (Function.update S₁₂ .prefRev []) .io ((S₁₂ .prefRev).reverse ++ S₁₂ .io)
                have hS₉_io : S₉ .io = [] := by
                  rw [hoth9 .io (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                  simp [S₈, S₇]
                have hS₉_pref : S₉ .prefRev = (unary x.length ++ x).reverse := by
                  rw [hoth9 .prefRev (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                  simp [S₈, S₇, S₆, S₅, S₄, S₃, hx_len, unary, List.reverse_append]
                have hS₉_acc : S₉ .acc = List.replicate ((x.length + 2) ^ e) false := by
                  rw [hacc9, hS₈_acc, hS₈_base]; simp
                have hS₁₃_eq : S₁₃ = Function.update (fun _ => []) .io
                    (unary x.length ++ x ++ List.replicate ((x.length + 2) ^ e + 1) false) := by
                  funext k
                  cases k
                  · simp only [S₁₃, S₁₂, S₁₁, S₁₀, Function.update_self, Function.update_of_ne,
                      ne_eq, reduceCtorEq, not_false_eq_true, hS₉_pref, hS₉_acc, hS₉_io,
                      List.reverse_reverse, List.reverse_replicate, List.append_assoc]
                    congr 1; congr 1
                    rw [List.replicate_succ']
                  · simp only [S₁₃, S₁₂, S₁₁, S₁₀, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
                    rw [hoth9 .save (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                    simp [S₈, S₇, S₆, S₅, S₄, S₃]
                  · simp only [S₁₃, S₁₂, S₁₁, S₁₀, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
                    rw [hoth9 .work (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                    simp [S₈, S₇, S₆]
                  · simp [S₁₃]
                  · simp only [S₁₃, S₁₂, S₁₁, S₁₀, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
                    rw [hoth9 .xlen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                    simp [S₈, S₇, S₆, S₅]
                  · simp [S₁₃, S₁₂, S₁₁, S₁₀]
                  · simp [S₁₃, S₁₂, S₁₁, S₁₀, hexp9]
                  · simp [S₁₃, S₁₂]
                  · simp [S₁₃, S₁₂, S₁₁, S₁₀, hnx9]
                  · simp [S₁₃, S₁₂, S₁₁, S₁₀, hbt9]
                  · simp [S₁₃, S₁₂, S₁₁, S₁₀, hat9]
                have hhd : Runs (s3PostProg e) ⟨some .emitHead, none, S₁₃⟩
                    ⟨none, none, Function.update (fun _ => []) .io (fixedAnchor e x)⟩ 1 := by
                  rw [hS₁₃_eq]
                  apply Runs.step
                  simp [step, s3PostProg, stepAux, fixedAnchor, List.append_assoc]
                refine ⟨_, (((((((hInit.trans h1).trans hpxl).trans hpx).trans hcw).trans hcio).trans
                  (hprep.trans hpow)).trans (((hcb.trans hz1).trans hea).trans hep)).trans hhd, ?_⟩
                rw [hS₈_acc, hS₈_base] at hspow
                simp only [List.length_singleton, Nat.one_mul] at hspow
                have hpow_le : (x.length + 2) ^ e ≤ (z0.length + 2) ^ e :=
                  Nat.pow_le_pow_left (by simp [z0]; omega) e
                have hmul_le : e * ((x.length + 2) * (3 * (x.length + 2) ^ e + 4) + (x.length + 2) ^ e + 5) ≤
                    e * ((z0.length + 2) * (3 * (z0.length + 2) ^ e + 4) + (z0.length + 2) ^ e + 5) :=
                  Nat.mul_le_mul_left e (Nat.add_le_add (Nat.add_le_add
                    (Nat.mul_le_mul (by simp [z0]; omega) (by omega)) hpow_le) le_rfl)
                have hS₁₁_acc : (S₁₁ .acc).length = (x.length + 2) ^ e := by simp [S₁₁, S₁₀, hS₉_acc]
                have hS₁₂_pref : (S₁₂ .prefRev).length = 2 * x.length + 1 := by
                  simp [S₁₂, S₁₁, S₁₀, hS₉_pref]; omega
                have hS₅_w : (S₅ .work).length = w.length := by simp [S₅]
                have hS₆_io : (S₆ .io).length = z0.length := by simp [S₆, S₅, S₄, S₃]
                have hw_le : w.length ≤ rest.length := by simp [w]; omega
                rw [hS₁₁_acc, hS₁₂_pref, hS₅_w, hS₆_io, hb9, hS₈_base]
                simp only [z0, List.length_cons] at hpow_le hmul_le ⊢
                omega
              · simp only [hle, ↓reduceIte] at hpx
                have hpp : parsePair rest = none := by simp [parsePair, hpu, hle]
                simp only [step3OnQuery, hpp]
                obtain ⟨sf, hf, hsf⟩ := hpx
                rw [hS₄_io] at hf
                refine ⟨_, ((hInit.trans h1).trans hpxl).trans hf, ?_⟩
                simp [S₄, S₃, z0] at hsf ⊢; omega

/-- Concrete `PurePoly` machine for the Step 3 post-processor. -/
theorem purePoly_step3Post (e : ℕ) :
    PurePoly (fun w =>
      match w with
      | true :: rest =>
          match BitEncoding.unframe rest with
          | some (ans, z) => step3OnQuery e ans z
          | none => []
      | false :: z => z
      | [] => []) := by
  let P : Polynomial ℕ :=
    Polynomial.C (13 * e + 20) * (Polynomial.X + Polynomial.C 3) ^ (e + 1) +
    Polynomial.C 20 * Polynomial.X + Polynomial.C 100
  refine ⟨mkPurePolyComputer .io .io .start (s3PostProg e) P (fun w => ?_)⟩
  have hPoly : ∀ t, t ≤ e * ((w.length + 2) * (3 * (w.length + 2) ^ e + 4) + (w.length + 2) ^ e + 5) +
      (w.length + 2) ^ e + 18 * w.length + 40 → t ≤ P.eval w.length := by
    intro t ht
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    set B := w.length + 2
    set M := (w.length + 3) ^ (e + 1)
    have hMpos : 1 ≤ M := Nat.one_le_pow (e + 1) (w.length + 3) (by omega)
    have hBe : B ^ e ≤ M :=
      le_trans (Nat.pow_le_pow_left (by omega) e)
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ e))
    have hB_pow : B * B ^ e ≤ M := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_left (by omega) (e + 1)
    have hB_le : B ≤ M :=
      le_trans (Nat.le_mul_of_pos_right B (Nat.one_le_pow e B (by omega))) hB_pow
    have hinner : B * (3 * B ^ e + 4) + B ^ e + 5 ≤ 13 * M := by
      have hm : B * (3 * B ^ e + 4) = 3 * (B * B ^ e) + 4 * B := by ring
      omega
    have he_mul : e * (B * (3 * B ^ e + 4) + B ^ e + 5) ≤ 13 * e * M := by
      calc e * _ ≤ e * (13 * M) := Nat.mul_le_mul_left e hinner
        _ = 13 * e * M := by ring
    have hdist : (13 * e + 20) * M = 13 * e * M + 20 * M := by ring
    omega
  cases w with
  | nil =>
      refine ⟨1, Runs.step ?_, hPoly _ (by simp)⟩
      simp [step, s3PostProg, stepAux]
  | cons b0 rest =>
      cases b0 with
      | false =>
          refine ⟨1, Runs.step ?_, hPoly _ (by simp)⟩
          simp [step, s3PostProg, stepAux]
      | true =>
          have h1 : Runs (s3PostProg e)
              ⟨some .start, none, Function.update (fun _ => []) .io (true :: rest)⟩
              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io rest⟩ 1 := by
            apply Runs.step; simp [step, s3PostProg, stepAux]
          cases rest with
          | nil =>
              simp only [BitEncoding.unframe]
              have h2 : Runs (s3PostProg e) ⟨some .unframeHead, some true, Function.update (fun _ => []) .io []⟩
                  ⟨none, none, Function.update (fun _ => []) .io []⟩ 1 := by
                apply Runs.step; simp [step, s3PostProg, stepAux]
              exact ⟨_, h1.trans h2, hPoly _ (by simp)⟩
          | cons b1 rest1 =>
              cases b1 with
              | false =>
                  simp only [BitEncoding.unframe, step3OnQuery]
                  have h2 : Runs (s3PostProg e)
                      ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (false :: rest1)⟩
                      ⟨none, none, Function.update (fun _ => []) .io rest1⟩ 1 := by
                    apply Runs.step; simp [step, s3PostProg, stepAux]
                  exact ⟨_, h1.trans h2, hPoly _ (by simp)⟩
              | true =>
                  cases rest1 with
                  | nil =>
                      simp only [BitEncoding.unframe]
                      have h2 : Runs (s3PostProg e)
                          ⟨some .unframeHead, some true, Function.update (fun _ => []) .io [true]⟩
                          ⟨none, none, Function.update (fun _ => []) .io []⟩ 1 := by
                        apply Runs.step; simp [step, s3PostProg, stepAux]
                      exact ⟨_, h1.trans h2, hPoly _ (by simp)⟩
                  | cons ans0 rest2 =>
                      cases ans0 with
                      | false =>
                          have h2 : Runs (s3PostProg e)
                              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (true :: false :: rest2)⟩
                              ⟨some .unframeSkipF, some false, Function.update (fun _ => []) .io rest2⟩ 1 := by
                            apply Runs.step; simp [step, s3PostProg, stepAux]
                          have huf := s3Post_unframeSkipF e (some false) rest2
                          cases hu : BitEncoding.unframe rest2 with
                          | none =>
                              simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at huf ⊢
                              obtain ⟨s₃, h3, hs₃⟩ := huf
                              exact ⟨_, (h1.trans h2).trans h3, hPoly _ (by simp; omega)⟩
                          | some p =>
                              rcases p with ⟨ansRest, z⟩
                              simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure, step3OnQuery] at huf ⊢
                              obtain ⟨s₃, h3, hs₃⟩ := huf
                              exact ⟨_, (h1.trans h2).trans h3, hPoly _ (by simp; omega)⟩
                      | true =>
                          have h2 : Runs (s3PostProg e)
                              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (true :: true :: rest2)⟩
                              ⟨some .unframeSkipT, some true, Function.update (fun _ => []) .io rest2⟩ 1 := by
                            apply Runs.step; simp [step, s3PostProg, stepAux]
                          have huf := s3Post_unframeSkipT e (some true) rest2
                          cases hu : BitEncoding.unframe rest2 with
                          | none =>
                              simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at huf ⊢
                              obtain ⟨s₃, h3, hs₃⟩ := huf
                              exact ⟨_, (h1.trans h2).trans h3, hPoly _ (by simp; omega)⟩
                          | some p =>
                              rcases p with ⟨ansRest, z⟩
                              simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure] at huf ⊢
                              obtain ⟨s₃, h3, hs₃⟩ := huf
                              obtain ⟨s₄, h4, hs₄⟩ := s3Post_qSave e (some false) z
                              have hz_le : z.length ≤ rest2.length := by
                                have hlen : ∀ (s : Bits) (a b : Bits), BitEncoding.unframe s = some (a, b) → b.length ≤ s.length := by
                                  intro s
                                  suffices ∀ m (s : Bits), s.length ≤ m → ∀ a b, BitEncoding.unframe s = some (a, b) → b.length ≤ s.length from
                                    this s.length s le_rfl
                                  intro m
                                  induction m with
                                  | zero =>
                                      intro s hs a b h
                                      cases s with
                                      | nil => simp [BitEncoding.unframe] at h
                                      | cons _ _ => simp at hs
                                  | succ m ihm =>
                                      intro s hs a b h
                                      cases s with
                                      | nil => simp [BitEncoding.unframe] at h
                                      | cons c cs =>
                                        cases c with
                                        | false =>
                                          simp [BitEncoding.unframe] at h
                                          rcases h with ⟨_, rfl⟩; simp
                                        | true =>
                                          cases cs with
                                          | nil => simp [BitEncoding.unframe] at h
                                          | cons d ds =>
                                            simp only [BitEncoding.unframe, bind, Option.bind_eq_some_iff, pure] at h
                                            rcases h with ⟨⟨w', z'⟩, h', heq⟩
                                            simp only [Option.some.injEq, Prod.mk.injEq] at heq
                                            rcases heq with ⟨_, rfl⟩
                                            have := ihm ds (by simp at hs; omega) w' z' h'
                                            simp; omega
                                exact hlen rest2 ansRest z hu
                              have hstep3_eq : step3OnQuery e (true :: ansRest) z = step3OnQuery e [true] z := by
                                cases z with | nil => rfl | cons b _ => cases b <;> rfl
                              rw [hstep3_eq]
                              refine ⟨_, ((h1.trans h2).trans h3).trans h4, hPoly _ ?_⟩
                              set N := (true :: true :: true :: rest2).length
                              have hzN : z.length ≤ N := by simp [N]; omega
                              have hpow_le : (z.length + 2) ^ e ≤ (N + 2) ^ e :=
                                Nat.pow_le_pow_left (by omega) e
                              have hmul_le : e * ((z.length + 2) * (3 * (z.length + 2) ^ e + 4) + (z.length + 2) ^ e + 5) ≤
                                  e * ((N + 2) * (3 * (N + 2) ^ e + 4) + (N + 2) ^ e + 5) :=
                                Nat.mul_le_mul_left e (Nat.add_le_add (Nat.add_le_add
                                  (Nat.mul_le_mul (by omega) (by omega)) hpow_le) le_rfl)
                              simp only [N, List.length_cons] at hpow_le hmul_le ⊢
                              omega

end Step3Post

end Mathproof.FortnowGrochow
