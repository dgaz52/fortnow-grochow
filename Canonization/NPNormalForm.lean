module

public import Canonization.Basic
public import Canonization.ArithmeticBounds
public import Canonization.OutputBounds
public import Canonization.Encodings
public import Canonization.OracleCombinators
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Relativized NP Normal Form and `P^A ⊆ NP^A`

This file proves two structural theorems for relativized complexity classes:

1. **`po_subset_npo`**: `PO A ⊆ NPO A` for every oracle `A`.
2. **`inNPO_exists_exp_verifier`**: every `L ∈ NP^A` admits an exponent `e ≥ 1`
   and a polynomial-time oracle verifier `V ∈ FP^A` whose witness length bound
   is normalized to `|w| ≤ (|x| + 2)^e`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open Turing Turing.TM2 PlanarHom.MachineComposition
open PlanarHom.Complexity hiding Bits

/-! ### Section 1: Conditional Post-Processor (`condPostFn`) -/

/-- Post-processor for `InFPO.condQuery` and `extractX`:
on `true :: rest`, extracts `ans` from `unframe rest` (or `[]` if malformed);
on `false :: _`, emits `[false]` when `emitFalse = true` and `[]` otherwise. -/
def condPostFn (emitFalse : Bool) (w : Bits) : Bits :=
  match w with
  | true :: rest =>
      match BitEncoding.unframe rest with
      | some (ans, _) => ans
      | none => []
  | false :: _ => if emitFalse then [false] else []
  | [] => []

inductive PostStack
  | inp | rev
  deriving DecidableEq, Fintype

inductive PostLabel
  | start
  | unframe
  | clearRest
  | revAns
  | clearFalse
  | failInp
  | failRev
  | halt
  deriving DecidableEq, Fintype

def postClearStmt (s : PostStack) (self next : PostLabel) :
    Stmt (fun _ : PostStack => Bool) PostLabel (Option Bool × Option Bool) :=
  .pop s (fun _ b => (b, none))
    (.branch (fun v => v.1.isSome)
      (.load (fun _ => (none, none)) (.goto (fun _ => self)))
      (.load (fun _ => (none, none)) (.goto (fun _ => next))))

def postProgram (emitFalse : Bool) : PostLabel →
    Stmt (fun _ : PostStack => Bool) PostLabel (Option Bool × Option Bool)
  | .start =>
    .pop .inp (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.load (fun _ => (none, none)) (.goto (fun _ => .unframe)))
          (.load (fun _ => (none, none)) (.goto (fun _ => .clearFalse))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .halt))))
  | .unframe =>
    .pop .inp (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.pop .inp (fun _ b => (b, none))
            (.branch (fun v => v.1.isSome)
              (.push .rev (fun v => v.1.getD false)
                (.load (fun _ => (none, none)) (.goto (fun _ => .unframe))))
              (.load (fun _ => (none, none)) (.goto (fun _ => .failInp)))))
          (.load (fun _ => (none, none)) (.goto (fun _ => .clearRest))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .failInp))))
  | .clearRest => postClearStmt .inp .clearRest .revAns
  | .revAns =>
    .pop .rev (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.push .inp (fun v => v.1.getD false)
          (.load (fun _ => (none, none)) (.goto (fun _ => .revAns))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .halt))))
  | .clearFalse =>
    .pop .inp (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.load (fun _ => (none, none)) (.goto (fun _ => .clearFalse)))
        (if emitFalse then
          .push .inp (fun _ => false)
            (.load (fun _ => (none, none)) (.goto (fun _ => .halt)))
        else
          .load (fun _ => (none, none)) (.goto (fun _ => .halt))))
  | .failInp => postClearStmt .inp .failInp .failRev
  | .failRev => postClearStmt .rev .failRev .halt
  | .halt => .halt

def postMachine (emitFalse : Bool) : OracleTM2 where
  core := {
    tm := {
      K := PostStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := PostLabel
      main := .start
      σ := Option Bool × Option Bool
      initialState := (none, none)
      Γk₀Fin := inferInstance
      m := postProgram emitFalse }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .inp
  answerStack := .inp
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun _ => none

def postStore (sInp sRev : Bits) : ∀ _ : PostStack, Bits
  | .inp => sInp
  | .rev => sRev

def postCfg (emitFalse : Bool) (l : Option PostLabel) (sInp sRev : Bits) :
    (postMachine emitFalse).Cfg :=
  ⟨l, (none, none), postStore sInp sRev⟩

private theorem postStore_ext {s₁ s₂ : ∀ _ : PostStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .rev = s₂ .rev) : s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem post_initial_eq (emitFalse : Bool) (w : Bits) :
    (postMachine emitFalse).initial w = postCfg emitFalse (some .start) w [] := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · rw [OracleTM2.initial, initList_stk]
    apply postStore_ext <;> simp [pointStack, postMachine, postCfg, postStore]

private theorem post_final_eq (emitFalse : Bool) (w : Bits) :
    (postMachine emitFalse).final w = postCfg emitFalse none w [] := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · rw [OracleTM2.final, haltList_stk]
    apply postStore_ext <;> simp [pointStack, postMachine, postCfg, postStore]

private theorem post_halt_run (emitFalse : Bool) (w : Bits) :
    (postMachine emitFalse).Run (fun _ => [])
      (postCfg emitFalse (some .halt) w []) ((postMachine emitFalse).final w) 1 1 [] := by
  rw [post_final_eq]
  exact OracleTM2.Run.ordinary rfl rfl (.refl _)

private theorem post_clear_run (emitFalse : Bool) (s : PostStack) (self next : PostLabel)
    (hprog : postProgram emitFalse self = postClearStmt s self next)
    (S : ∀ _ : PostStack, Bits) :
    (postMachine emitFalse).Run (fun _ => []) ⟨some self, (none, none), S⟩
      ⟨some next, (none, none), Function.update S s []⟩
      ((S s).length + 1) ((S s).length + 1) [] := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, postMachine, hprog, postClearStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  | cons b bs ih =>
    have hstep : (postMachine emitFalse).core.tm.step ⟨some self, (none, none), S⟩ =
        some ⟨some self, (none, none), Function.update S s bs⟩ := by
      simp only [FinTM2.step, step, postMachine, hprog, postClearStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    have hrest := ih (Function.update S s bs) (by simp)
    rw [Function.update_idem] at hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      OracleTM2.Run.ordinary (m := postMachine emitFalse) (oracle := fun _ => []) rfl hstep hrest

private theorem post_revAns_run (emitFalse : Bool) (sRev sInp : Bits) :
    (postMachine emitFalse).Run (fun _ => [])
      (postCfg emitFalse (some .revAns) sInp sRev)
      (postCfg emitFalse (some .halt) (sRev.reverse ++ sInp) [])
      (sRev.length + 1) (sRev.length + 1) [] := by
  induction sRev generalizing sInp with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : (postMachine emitFalse).Run (fun _ => [])
        (postCfg emitFalse (some .revAns) sInp (b :: bs))
        (postCfg emitFalse (some .revAns) (b :: sInp) bs) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sInp))

private theorem post_clearFalse_run (emitFalse : Bool) (rest : Bits) :
    (postMachine emitFalse).Run (fun _ => [])
      (postCfg emitFalse (some .clearFalse) rest [])
      (postCfg emitFalse (some .halt) (if emitFalse then [false] else []) [])
      (rest.length + 1) (rest.length + 1) [] := by
  induction rest with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    cases emitFalse
    · simp only [FinTM2.step, step, postMachine, postProgram, Bool.false_eq_true, ↓reduceIte,
        stepAux, postCfg, postStore, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
    · simp only [FinTM2.step, step, postMachine, postProgram, ↓reduceIte,
        stepAux, postCfg, postStore, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : (postMachine emitFalse).Run (fun _ => [])
        (postCfg emitFalse (some .clearFalse) (b :: bs) [])
        (postCfg emitFalse (some .clearFalse) bs []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans ih

private theorem post_unframe_run (emitFalse : Bool) (rest acc : Bits) :
    match BitEncoding.unframe rest with
    | some (ans, ctx) =>
      ∃ k, k ≤ rest.length + 1 ∧ ans.length ≤ rest.length ∧ ctx.length ≤ rest.length ∧
        (postMachine emitFalse).Run (fun _ => [])
          (postCfg emitFalse (some .unframe) rest acc)
          (postCfg emitFalse (some .clearRest) ctx (ans.reverse ++ acc)) k k []
    | none =>
      ∃ k revRem, k ≤ rest.length + 1 ∧ revRem.length ≤ rest.length + acc.length ∧
        (postMachine emitFalse).Run (fun _ => [])
          (postCfg emitFalse (some .unframe) rest acc)
          (postCfg emitFalse (some .failInp) [] revRem) k k [] := by
  match rest with
  | [] =>
    refine ⟨1, acc, by omega, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
  | [true] =>
    refine ⟨1, acc, by omega, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
      List.head?_cons, List.tail_cons, Function.update_self, List.head?_nil, List.tail_nil,
      Option.isSome_some, Option.isSome_none, Option.getD_some, cond_true, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
  | false :: bs =>
    refine ⟨1, by simp, by simp, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
      List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
      cond_true, cond_false, List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
  | true :: b :: bs =>
    have hstep : (postMachine emitFalse).Run (fun _ => [])
        (postCfg emitFalse (some .unframe) (true :: b :: bs) acc)
        (postCfg emitFalse (some .unframe) bs (b :: acc)) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
        List.head?_cons, List.tail_cons, Function.update_self, Option.isSome_some,
        Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
    have hrec := post_unframe_run emitFalse bs (b :: acc)
    cases hu : BitEncoding.unframe bs with
    | none =>
      simp only [BitEncoding.unframe, hu, Option.bind_none] at hrec ⊢
      obtain ⟨k, revRem, hk, hrev, hrun⟩ := hrec
      exact ⟨1 + k, revRem, by simp; omega, by simp at hrev ⊢; omega, hstep.trans hrun⟩
    | some p =>
      rcases p with ⟨ans, ctx⟩
      simp only [BitEncoding.unframe, hu, Option.bind_some] at hrec ⊢
      obtain ⟨k, hk, hans, hctx, hrun⟩ := hrec
      refine ⟨1 + k, by simp; omega, by simp; omega, by simp; omega, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hstep.trans hrun
termination_by rest.length

private theorem purePoly_condPost (emitFalse : Bool) : PurePoly (condPostFn emitFalse) := by
  refine ⟨{
    machine := postMachine emitFalse
    noQueries := fun _ => rfl
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 10
    computes := fun w => by
      rw [post_initial_eq]
      cases w with
      | nil =>
        have h1 : (postMachine emitFalse).Run (fun _ => [])
            (postCfg emitFalse (some .start) [] [])
            (postCfg emitFalse (some .halt) [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
            List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
        exact ⟨_, _, _, h1.trans (post_halt_run emitFalse []), by simp⟩
      | cons b rest =>
        cases b with
        | false =>
          have h1 : (postMachine emitFalse).Run (fun _ => [])
              (postCfg emitFalse (some .start) (false :: rest) [])
              (postCfg emitFalse (some .clearFalse) rest []) 1 1 [] := by
            apply OracleTM2.Run.ordinary rfl _ (.refl _)
            simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
              List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
              cond_true, cond_false]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
          have htot := (h1.trans (post_clearFalse_run emitFalse rest)).trans
            (post_halt_run emitFalse _)
          refine ⟨_, _, _, htot, ?_⟩
          simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          omega
        | true =>
          have h1 : (postMachine emitFalse).Run (fun _ => [])
              (postCfg emitFalse (some .start) (true :: rest) [])
              (postCfg emitFalse (some .unframe) rest []) 1 1 [] := by
            apply OracleTM2.Run.ordinary rfl _ (.refl _)
            simp only [FinTM2.step, step, postMachine, postProgram, stepAux, postCfg, postStore,
              List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply postStore_ext <;> rfl
          have hunf := post_unframe_run emitFalse rest []
          cases hu : BitEncoding.unframe rest with
          | none =>
            simp only [hu] at hunf
            obtain ⟨k, revRem, hk, hrev, hrun⟩ := hunf
            have hclr1 := post_clear_run emitFalse .inp .failInp .failRev rfl (postStore [] revRem)
            have hclr1' : Function.update (postStore [] revRem) .inp [] = postStore [] revRem := by
              apply postStore_ext <;> rfl
            rw [hclr1'] at hclr1
            have hclr2 := post_clear_run emitFalse .rev .failRev .halt rfl (postStore [] revRem)
            have hclr2' : Function.update (postStore [] revRem) .rev [] = postStore [] [] := by
              apply postStore_ext <;> rfl
            rw [hclr2'] at hclr2
            have htot := (((h1.trans hrun).trans hclr1).trans hclr2).trans
              (post_halt_run emitFalse [])
            rw [show condPostFn emitFalse (true :: rest) = [] by simp [condPostFn, hu]]
            refine ⟨_, _, _, htot, ?_⟩
            simp only [postStore, List.length_nil, List.length_cons, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hrev ⊢
            omega
          | some p =>
            rcases p with ⟨ans, ctx⟩
            simp only [hu, List.append_nil] at hunf
            obtain ⟨k, hk, hans, hctx, hrun⟩ := hunf
            have hclr := post_clear_run emitFalse .inp .clearRest .revAns rfl
              (postStore ctx ans.reverse)
            have hclr' : Function.update (postStore ctx ans.reverse) .inp [] =
                postStore [] ans.reverse := by apply postStore_ext <;> rfl
            rw [hclr'] at hclr
            have hrev := post_revAns_run emitFalse ans.reverse []
            simp only [List.reverse_reverse, List.append_nil] at hrev
            have htot := (((h1.trans hrun).trans hclr).trans hrev).trans
              (post_halt_run emitFalse ans)
            rw [show condPostFn emitFalse (true :: rest) = ans by simp [condPostFn, hu]]
            refine ⟨_, _, _, htot, ?_⟩
            simp only [postStore, List.length_reverse, List.length_cons, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            omega
  }⟩

/-! ### Section 2: Pair-Parsing Conditional Preprocessor (`pairCondPreFn`) and `extractX` -/

/-- Extract the first component `x` of `pairCode x w` (or `[]` on malformed input). -/
def extractX (z : Bits) : Bits :=
  match parsePair z with
  | some (x, _) => x
  | none => []

/-- Preprocessor for `po_subset_npo`: maps `z` to `(parsePair z).isSome :: frame (extractX z) ++ z`. -/
def pairCondPreFn (z : Bits) : Bits :=
  (parsePair z).isSome :: BitEncoding.frame (extractX z) ++ z

inductive PairPreStack
  | inp | cnt | xRev | zRev
  deriving DecidableEq, Fintype

inductive PairPreLabel
  | readUnary
  | splitX
  | restoreZOk
  | frameX
  | failCnt
  | failXRev
  | restoreZFail
  | halt
  deriving DecidableEq, Fintype

def pairPreClearStmt (s : PairPreStack) (self next : PairPreLabel) :
    Stmt (fun _ : PairPreStack => Bool) PairPreLabel (Option Bool) :=
  .pop s (fun _ b => b)
    (.branch (fun v => v.isSome)
      (.load (fun _ => none) (.goto (fun _ => self)))
      (.load (fun _ => none) (.goto (fun _ => next))))

def pairPreProgram : PairPreLabel →
    Stmt (fun _ : PairPreStack => Bool) PairPreLabel (Option Bool)
  | .readUnary =>
    .pop .inp (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (.push .zRev (fun _ => true)
            (.push .cnt (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => .readUnary)))))
          (.push .zRev (fun _ => false)
            (.load (fun _ => none) (.goto (fun _ => .splitX)))))
        (.load (fun _ => none) (.goto (fun _ => .failCnt))))
  | .splitX =>
    .pop .cnt (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.pop .inp (fun _ b => b)
          (.branch (fun v => v.isSome)
            (.push .zRev (fun v => v.getD false)
              (.push .xRev (fun v => v.getD false)
                (.load (fun _ => none) (.goto (fun _ => .splitX)))))
            (.load (fun _ => none) (.goto (fun _ => .failCnt)))))
        (.load (fun _ => none) (.goto (fun _ => .restoreZOk))))
  | .restoreZOk =>
    .pop .zRev (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun v => v.getD false)
          (.load (fun _ => none) (.goto (fun _ => .restoreZOk))))
        (.push .inp (fun _ => false)
          (.load (fun _ => none) (.goto (fun _ => .frameX)))))
  | .frameX =>
    .pop .xRev (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun v => v.getD false)
          (.push .inp (fun _ => true)
            (.load (fun _ => none) (.goto (fun _ => .frameX)))))
        (.push .inp (fun _ => true)
          (.load (fun _ => none) (.goto (fun _ => .halt)))))
  | .failCnt => pairPreClearStmt .cnt .failCnt .failXRev
  | .failXRev => pairPreClearStmt .xRev .failXRev .restoreZFail
  | .restoreZFail =>
    .pop .zRev (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun v => v.getD false)
          (.load (fun _ => none) (.goto (fun _ => .restoreZFail))))
        (.push .inp (fun _ => false)
          (.push .inp (fun _ => false)
            (.load (fun _ => none) (.goto (fun _ => .halt))))))
  | .halt => .halt

def pairPreMachine : OracleTM2 where
  core := {
    tm := {
      K := PairPreStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := PairPreLabel
      main := .readUnary
      σ := Option Bool
      initialState := none
      Γk₀Fin := inferInstance
      m := pairPreProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .inp
  answerStack := .inp
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun _ => none

def pairPreStore (sInp sCnt sXRev sZRev : Bits) : ∀ _ : PairPreStack, Bits
  | .inp => sInp
  | .cnt => sCnt
  | .xRev => sXRev
  | .zRev => sZRev

def pairPreCfg (l : Option PairPreLabel) (sInp sCnt sXRev sZRev : Bits) :
    pairPreMachine.Cfg :=
  ⟨l, none, pairPreStore sInp sCnt sXRev sZRev⟩

private theorem pairPreStore_ext {s₁ s₂ : ∀ _ : PairPreStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .cnt = s₂ .cnt)
    (h3 : s₁ .xRev = s₂ .xRev) (h4 : s₁ .zRev = s₂ .zRev) : s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem pairPre_initial_eq (z : Bits) :
    pairPreMachine.initial z = pairPreCfg (some .readUnary) z [] [] [] := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · rw [OracleTM2.initial, initList_stk]
    apply pairPreStore_ext <;> simp [pointStack, pairPreMachine, pairPreCfg, pairPreStore]

private theorem pairPre_final_eq (w : Bits) :
    pairPreMachine.final w = pairPreCfg none w [] [] [] := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · rw [OracleTM2.final, haltList_stk]
    apply pairPreStore_ext <;> simp [pointStack, pairPreMachine, pairPreCfg, pairPreStore]

private theorem pairPre_halt_run (w : Bits) :
    pairPreMachine.Run (fun _ => [])
      (pairPreCfg (some .halt) w [] [] []) (pairPreMachine.final w) 1 1 [] := by
  rw [pairPre_final_eq]
  exact OracleTM2.Run.ordinary rfl rfl (.refl _)

private theorem pairPre_clear_run (s : PairPreStack) (self next : PairPreLabel)
    (hprog : pairPreProgram self = pairPreClearStmt s self next)
    (S : ∀ _ : PairPreStack, Bits) :
    pairPreMachine.Run (fun _ => []) ⟨some self, none, S⟩
      ⟨some next, none, Function.update S s []⟩
      ((S s).length + 1) ((S s).length + 1) [] := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, pairPreMachine, hprog, pairPreClearStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  | cons b bs ih =>
    have hstep : pairPreMachine.core.tm.step ⟨some self, none, S⟩ =
        some ⟨some self, none, Function.update S s bs⟩ := by
      simp only [FinTM2.step, step, pairPreMachine, hprog, pairPreClearStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    have hrest := ih (Function.update S s bs) (by simp)
    rw [Function.update_idem] at hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      OracleTM2.Run.ordinary (m := pairPreMachine) (oracle := fun _ => []) rfl hstep hrest

private theorem pairPre_restoreZOk_run (sZRev sInp sXRev : Bits) :
    pairPreMachine.Run (fun _ => [])
      (pairPreCfg (some .restoreZOk) sInp [] sXRev sZRev)
      (pairPreCfg (some .frameX) (false :: (sZRev.reverse ++ sInp)) [] sXRev [])
      (sZRev.length + 1) (sZRev.length + 1) [] := by
  induction sZRev generalizing sInp with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : pairPreMachine.Run (fun _ => [])
        (pairPreCfg (some .restoreZOk) sInp [] sXRev (b :: bs))
        (pairPreCfg (some .restoreZOk) (b :: sInp) [] sXRev bs) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sInp))

private theorem pairPre_restoreZFail_run (sZRev sInp : Bits) :
    pairPreMachine.Run (fun _ => [])
      (pairPreCfg (some .restoreZFail) sInp [] [] sZRev)
      (pairPreCfg (some .halt) (false :: false :: (sZRev.reverse ++ sInp)) [] [] [])
      (sZRev.length + 1) (sZRev.length + 1) [] := by
  induction sZRev generalizing sInp with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : pairPreMachine.Run (fun _ => [])
        (pairPreCfg (some .restoreZFail) sInp [] [] (b :: bs))
        (pairPreCfg (some .restoreZFail) (b :: sInp) [] [] bs) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sInp))

private theorem frame_append_eq (x y : Bits) :
    BitEncoding.frame (x ++ y) = (x.flatMap fun b => [true, b]) ++ BitEncoding.frame y := by
  induction x with
  | nil => simp
  | cons b bs ih => simp [BitEncoding.frame, ih]

private theorem pairPre_frameX_run (sXRev sInp : Bits) :
    pairPreMachine.Run (fun _ => [])
      (pairPreCfg (some .frameX) sInp [] sXRev [])
      (pairPreCfg (some .halt) (true :: ((sXRev.reverse.flatMap fun b => [true, b]) ++ sInp)) [] [] [])
      (sXRev.length + 1) (sXRev.length + 1) [] := by
  induction sXRev generalizing sInp with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.flatMap_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : pairPreMachine.Run (fun _ => [])
        (pairPreCfg (some .frameX) sInp [] (b :: bs) [])
        (pairPreCfg (some .frameX) (true :: b :: sInp) [] bs []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
    have hrec := ih (true :: b :: sInp)
    have hfm : ((b :: bs).reverse.flatMap fun c => [true, c]) ++ sInp =
        (bs.reverse.flatMap fun c => [true, c]) ++ true :: b :: sInp := by
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
    rw [hfm]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

private theorem pairPre_readUnary_run (z accCnt accZ : Bits) :
    match parseUnary z with
    | some (n, rest) =>
      pairPreMachine.Run (fun _ => [])
        (pairPreCfg (some .readUnary) z accCnt [] accZ)
        (pairPreCfg (some .splitX) rest (List.replicate n true ++ accCnt) []
          ((unary n).reverse ++ accZ))
        (n + 1) (n + 1) []
    | none =>
      ∃ k, k ≤ z.length + 1 ∧
        pairPreMachine.Run (fun _ => [])
          (pairPreCfg (some .readUnary) z accCnt [] accZ)
          (pairPreCfg (some .failCnt) [] (List.replicate z.length true ++ accCnt) []
            (z.reverse ++ accZ)) k k [] := by
  induction z generalizing accCnt accZ with
  | nil =>
    refine ⟨1, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.length_nil, List.replicate_zero, List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [parseUnary, List.replicate_zero, List.nil_append, unary_zero,
        List.reverse_singleton, List.singleton_append]
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
        cond_true, cond_false]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
    | true =>
      have hstep : pairPreMachine.Run (fun _ => [])
          (pairPreCfg (some .readUnary) (true :: bs) accCnt [] accZ)
          (pairPreCfg (some .readUnary) bs (true :: accCnt) [] (true :: accZ)) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg,
          pairPreStore, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
          cond_true]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
      have hrec := ih (true :: accCnt) (true :: accZ)
      cases hp : parseUnary bs with
      | none =>
        simp only [parseUnary, hp, Option.map_none] at hrec ⊢
        obtain ⟨k, hk, hrun⟩ := hrec
        refine ⟨1 + k, by simp; omega, ?_⟩
        have hrep : List.replicate bs.length true ++ true :: accCnt =
            List.replicate (bs.length + 1) true ++ accCnt := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        have hrev : bs.reverse ++ true :: accZ = (true :: bs).reverse ++ accZ := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrep, hrev] at hrun
        simpa [List.length_cons] using hstep.trans hrun
      | some p =>
        rcases p with ⟨n, rest⟩
        simp only [parseUnary, hp, Option.map_some] at hrec ⊢
        have hrep : List.replicate n true ++ true :: accCnt =
            List.replicate (n + 1) true ++ accCnt := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        have hrev : (unary n).reverse ++ true :: accZ = (unary (n + 1)).reverse ++ accZ := by
          simp [unary_succ, List.reverse_cons, List.append_assoc]
        rw [hrep, hrev] at hrec
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

private theorem pairPre_splitX_run (n : ℕ) (rest accX accZ : Bits) :
    if n ≤ rest.length then
      pairPreMachine.Run (fun _ => [])
        (pairPreCfg (some .splitX) rest (List.replicate n true) accX accZ)
        (pairPreCfg (some .restoreZOk) (rest.drop n) []
          ((rest.take n).reverse ++ accX) ((rest.take n).reverse ++ accZ))
        (n + 1) (n + 1) []
    else
      ∃ k cntRem, k ≤ n + 1 ∧ cntRem.length ≤ n ∧
        pairPreMachine.Run (fun _ => [])
          (pairPreCfg (some .splitX) rest (List.replicate n true) accX accZ)
          (pairPreCfg (some .failCnt) [] cntRem
            (rest.reverse ++ accX) (rest.reverse ++ accZ)) k k [] := by
  induction n generalizing rest accX accZ with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, List.replicate_zero, List.drop_zero, List.take_zero,
      List.reverse_nil, List.nil_append]
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
  | succ n ih =>
    cases rest with
    | nil =>
      simp only [List.length_nil, Nat.not_succ_le_zero, ↓reduceIte, List.reverse_nil, List.nil_append]
      refine ⟨1, List.replicate n true, by omega, by simp, ?_⟩
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg, pairPreStore,
        List.replicate_succ, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Option.isSome_some, Option.isSome_none, cond_true, cond_false]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
    | cons b bs =>
      have hstep : pairPreMachine.Run (fun _ => [])
          (pairPreCfg (some .splitX) (b :: bs) (List.replicate (n + 1) true) accX accZ)
          (pairPreCfg (some .splitX) bs (List.replicate n true) (b :: accX) (b :: accZ)) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, pairPreMachine, pairPreProgram, stepAux, pairPreCfg,
          pairPreStore, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          Option.getD_some, cond_true]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply pairPreStore_ext <;> rfl
      have hrec := ih bs (b :: accX) (b :: accZ)
      by_cases hle : n ≤ bs.length
      · have hle' : n + 1 ≤ (b :: bs).length := by simp; omega
        simp only [hle, hle', ↓reduceIte, List.drop_succ_cons, List.take_succ_cons,
          List.reverse_cons, List.append_assoc, List.singleton_append] at hrec ⊢
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec
      · have hle' : ¬ n + 1 ≤ (b :: bs).length := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        obtain ⟨k, cntRem, hk, hcnt, hrun⟩ := hrec
        refine ⟨1 + k, cntRem, by omega, by omega, ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using hstep.trans hrun

private theorem purePoly_pairCondPre : PurePoly pairCondPreFn := by
  refine ⟨{
    machine := pairPreMachine
    noQueries := fun _ => rfl
    time := Polynomial.C 8 * Polynomial.X + Polynomial.C 15
    computes := fun z => by
      rw [pairPre_initial_eq]
      have hru := pairPre_readUnary_run z [] []
      cases hu : parseUnary z with
      | none =>
        simp only [hu, List.append_nil] at hru
        obtain ⟨k, hk, hrun⟩ := hru
        have hc1 := pairPre_clear_run .cnt .failCnt .failXRev rfl
          (pairPreStore [] (List.replicate z.length true) [] z.reverse)
        have hc1' : Function.update (pairPreStore [] (List.replicate z.length true) [] z.reverse)
            .cnt [] = pairPreStore [] [] [] z.reverse := by apply pairPreStore_ext <;> rfl
        rw [hc1'] at hc1
        have hc2 := pairPre_clear_run .xRev .failXRev .restoreZFail rfl
          (pairPreStore [] [] [] z.reverse)
        have hc2' : Function.update (pairPreStore [] [] [] z.reverse) .xRev [] =
            pairPreStore [] [] [] z.reverse := by apply pairPreStore_ext <;> rfl
        rw [hc2'] at hc2
        have hres := pairPre_restoreZFail_run z.reverse []
        simp only [List.reverse_reverse, List.append_nil] at hres
        have htot := (((hrun.trans hc1).trans hc2).trans hres).trans
          (pairPre_halt_run (false :: false :: z))
        have hpp : parsePair z = none := by simp [parsePair, hu]
        rw [show pairCondPreFn z = false :: false :: z by
          simp [pairCondPreFn, extractX, hpp, BitEncoding.frame]]
        refine ⟨_, _, _, htot, ?_⟩
        simp only [pairPreStore, List.length_replicate, List.length_nil, List.length_reverse,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      | some p =>
        rcases p with ⟨n, rest⟩
        simp only [hu, List.append_nil] at hru
        have hz : z = unary n ++ rest := (parseUnary_eq_some_iff z n rest).mp hu
        have hlenZ : z.length = n + 1 + rest.length := by simp [hz]
        have hsp := pairPre_splitX_run n rest [] (unary n).reverse
        by_cases hle : n ≤ rest.length
        · simp only [hle, ↓reduceIte, List.append_nil] at hsp
          set x := rest.take n
          set w := rest.drop n
          have hpp : parsePair z = some (x, w) := by
            simp [parsePair, hu, hle, x, w]
          have hres := pairPre_restoreZOk_run (x.reverse ++ (unary n).reverse) w x.reverse
          have hrevZ : (x.reverse ++ (unary n).reverse).reverse ++ w = z := by
            rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse,
              List.append_assoc, List.take_append_drop, ← hz]
          rw [hrevZ] at hres
          have hfr := pairPre_frameX_run x.reverse (false :: z)
          simp only [List.reverse_reverse] at hfr
          have hfm : true :: ((x.flatMap fun b => [true, b]) ++ false :: z) = pairCondPreFn z := by
            have := frame_append_eq x []
            simp only [List.append_nil, BitEncoding.frame] at this
            simp [pairCondPreFn, extractX, hpp, this, List.append_assoc]
          rw [hfm] at hfr
          have htot := (((hru.trans hsp).trans hres).trans hfr).trans
            (pairPre_halt_run (pairCondPreFn z))
          refine ⟨_, _, _, htot, ?_⟩
          have hxlen : x.length = n := by simp [x, hle]
          simp only [List.length_append, List.length_reverse, unary_length, hxlen,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        · simp only [hle, ↓reduceIte, List.append_nil] at hsp
          obtain ⟨k, cntRem, hk, hcnt, hrun⟩ := hsp
          have hc1 := pairPre_clear_run .cnt .failCnt .failXRev rfl
            (pairPreStore [] cntRem rest.reverse (rest.reverse ++ (unary n).reverse))
          have hc1' : Function.update
              (pairPreStore [] cntRem rest.reverse (rest.reverse ++ (unary n).reverse)) .cnt [] =
              pairPreStore [] [] rest.reverse (rest.reverse ++ (unary n).reverse) := by
            apply pairPreStore_ext <;> rfl
          rw [hc1'] at hc1
          have hc2 := pairPre_clear_run .xRev .failXRev .restoreZFail rfl
            (pairPreStore [] [] rest.reverse (rest.reverse ++ (unary n).reverse))
          have hc2' : Function.update
              (pairPreStore [] [] rest.reverse (rest.reverse ++ (unary n).reverse)) .xRev [] =
              pairPreStore [] [] [] (rest.reverse ++ (unary n).reverse) := by
            apply pairPreStore_ext <;> rfl
          rw [hc2'] at hc2
          have hres := pairPre_restoreZFail_run (rest.reverse ++ (unary n).reverse) []
          have hrevZ : (rest.reverse ++ (unary n).reverse).reverse ++ [] = z := by
            simp [List.reverse_append, hz]
          rw [hrevZ] at hres
          have htot := ((((hru.trans hrun).trans hc1).trans hc2).trans hres).trans
            (pairPre_halt_run (false :: false :: z))
          have hpp : parsePair z = none := by simp [parsePair, hu, hle]
          rw [show pairCondPreFn z = false :: false :: z by
            simp [pairCondPreFn, extractX, hpp, BitEncoding.frame]]
          refine ⟨_, _, _, htot, ?_⟩
          simp only [pairPreStore, List.length_append, List.length_reverse, unary_length,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
  }⟩

private theorem purePoly_extractX : PurePoly extractX := by
  refine PurePoly.congr (PurePoly.comp purePoly_pairCondPre (purePoly_condPost false)) (fun z => ?_)
  dsimp [Function.comp, pairCondPreFn, condPostFn]
  cases hp : parsePair z with
  | none => simp [extractX, hp]
  | some p =>
    simp [extractX, hp, BitEncoding.unframe_frame_append]

/-! ### Section 3: Theorem 1 (`po_subset_npo`) -/

/-- Every language in `P^A` lies in `NP^A`. -/
theorem po_subset_npo (A : Oracle) : PO A ⊆ NPO A := by
  intro L hL
  obtain ⟨d, hd_spec, hd_fp⟩ := hL
  let V : Bits → Bool := fun z =>
    match parsePair z with
    | some (x, _) => d x
    | none => false
  refine ⟨0, V, ?_, ?_⟩
  · have hq := InFPO.condQuery (A := A) (g := fun x => [d x])
      (branch := fun z => (parsePair z).isSome)
      (mkQuery := extractX)
      (onQuery := fun ans _ => ans)
      (onSkip := fun _ => [false])
      purePoly_pairCondPre hd_fp (purePoly_condPost true)
    refine inFPO_of_fp_eq (fun z => ?_) hq
    cases hp : parsePair z with
    | none => simp [V, hp]
    | some p => simp [V, extractX, hp]
  · intro x
    rw [hd_spec x]
    constructor
    · intro hdx
      exact ⟨[], by simp, by simp [V, hdx]⟩
    · rintro ⟨w, _, hV⟩
      simpa [V] using hV

/-! ### Section 4: Unary Polynomial Evaluation (`purePoly_unaryPolyEval`) -/

def unaryLenFn (x : Bits) : Bits := List.replicate x.length true

inductive LenStack | inp | out deriving DecidableEq, Fintype
inductive LenLabel | count | moveBack | halt deriving DecidableEq, Fintype

def lenProgram : LenLabel → Stmt (fun _ : LenStack => Bool) LenLabel (Option Bool)
  | .count =>
    .pop .inp (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .out (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .count))))
        (.load (fun _ => none) (.goto (fun _ => .moveBack))))
  | .moveBack =>
    .pop .out (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun v => v.getD false) (.load (fun _ => none) (.goto (fun _ => .moveBack))))
        (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .halt => .halt

def lenMachine : OracleTM2 where
  core := {
    tm := {
      K := LenStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := LenLabel
      main := .count
      σ := Option Bool
      initialState := none
      Γk₀Fin := inferInstance
      m := lenProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .inp
  answerStack := .inp
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun _ => none

def lenStore (sInp sOut : Bits) : ∀ _ : LenStack, Bits
  | .inp => sInp | .out => sOut

def lenCfg (l : Option LenLabel) (sInp sOut : Bits) : lenMachine.Cfg :=
  ⟨l, none, lenStore sInp sOut⟩

private theorem lenStore_ext {s₁ s₂ : ∀ _ : LenStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .out = s₂ .out) : s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem len_count_run (sInp sOut : Bits) :
    lenMachine.Run (fun _ => []) (lenCfg (some .count) sInp sOut)
      (lenCfg (some .moveBack) [] (List.replicate sInp.length true ++ sOut))
      (sInp.length + 1) (sInp.length + 1) [] := by
  induction sInp generalizing sOut with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, lenMachine, lenProgram, stepAux, lenCfg, lenStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.length_nil, List.replicate_zero, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply lenStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : lenMachine.Run (fun _ => []) (lenCfg (some .count) (b :: bs) sOut)
        (lenCfg (some .count) bs (true :: sOut)) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, lenMachine, lenProgram, stepAux, lenCfg, lenStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply lenStore_ext <;> rfl
    have hrec := ih (true :: sOut)
    have hrep : List.replicate bs.length true ++ true :: sOut =
        List.replicate (bs.length + 1) true ++ sOut := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep] at hrec
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

private theorem len_moveBack_run (sOut sInp : Bits) :
    lenMachine.Run (fun _ => []) (lenCfg (some .moveBack) sInp sOut)
      (lenCfg (some .halt) (sOut.reverse ++ sInp) []) (sOut.length + 1) (sOut.length + 1) [] := by
  induction sOut generalizing sInp with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, lenMachine, lenProgram, stepAux, lenCfg, lenStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply lenStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : lenMachine.Run (fun _ => []) (lenCfg (some .moveBack) sInp (b :: bs))
        (lenCfg (some .moveBack) (b :: sInp) bs) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, lenMachine, lenProgram, stepAux, lenCfg, lenStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply lenStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sInp))

private theorem purePoly_unaryLen : PurePoly unaryLenFn := by
  refine ⟨{
    machine := lenMachine
    noQueries := fun _ => rfl
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    computes := fun x => by
      have hinit : lenMachine.initial x = lenCfg (some .count) x [] := by
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · rw [OracleTM2.initial, initList_stk]
          apply lenStore_ext <;> simp [pointStack, lenMachine, lenCfg, lenStore]
      have hfin : lenMachine.final (unaryLenFn x) = lenCfg none (unaryLenFn x) [] := by
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · rw [OracleTM2.final, haltList_stk]
          apply lenStore_ext <;> simp [pointStack, lenMachine, lenCfg, lenStore]
      rw [hinit]
      have h1 := len_count_run x []
      simp only [List.append_nil] at h1
      have h2 := len_moveBack_run (List.replicate x.length true) []
      simp only [List.reverse_replicate, List.append_nil] at h2
      have h3 : lenMachine.Run (fun _ => []) (lenCfg (some .halt) (unaryLenFn x) [])
          (lenMachine.final (unaryLenFn x)) 1 1 [] := by
        rw [hfin]; exact OracleTM2.Run.ordinary rfl rfl (.refl _)
      have htot := (h1.trans h2).trans h3
      refine ⟨_, _, _, htot, ?_⟩
      simp only [List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
  }⟩

/-- Unframe and concatenate: `frame u ++ v ↦ u ++ v` (or `[]` if malformed). -/
def unframeAppendFn (z : Bits) : Bits :=
  match BitEncoding.unframe z with
  | some (u, v) => u ++ v
  | none => []

inductive AppStack | inp | rev deriving DecidableEq, Fintype
inductive AppLabel | unframe | revBack | failInp | failRev | halt deriving DecidableEq, Fintype

def appClearStmt (s : AppStack) (self next : AppLabel) :
    Stmt (fun _ : AppStack => Bool) AppLabel (Option Bool) :=
  .pop s (fun _ b => b)
    (.branch (fun v => v.isSome)
      (.load (fun _ => none) (.goto (fun _ => self)))
      (.load (fun _ => none) (.goto (fun _ => next))))

def appProgram : AppLabel → Stmt (fun _ : AppStack => Bool) AppLabel (Option Bool)
  | .unframe =>
    .pop .inp (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (.pop .inp (fun _ b => b)
            (.branch (fun v => v.isSome)
              (.push .rev (fun v => v.getD false) (.load (fun _ => none) (.goto (fun _ => .unframe))))
              (.load (fun _ => none) (.goto (fun _ => .failInp)))))
          (.load (fun _ => none) (.goto (fun _ => .revBack))))
        (.load (fun _ => none) (.goto (fun _ => .failInp))))
  | .revBack =>
    .pop .rev (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun v => v.getD false) (.load (fun _ => none) (.goto (fun _ => .revBack))))
        (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .failInp => appClearStmt .inp .failInp .failRev
  | .failRev => appClearStmt .rev .failRev .halt
  | .halt => .halt

def appMachine : OracleTM2 where
  core := {
    tm := {
      K := AppStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := AppLabel
      main := .unframe
      σ := Option Bool
      initialState := none
      Γk₀Fin := inferInstance
      m := appProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .inp
  answerStack := .inp
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun _ => none

def appStore (sInp sRev : Bits) : ∀ _ : AppStack, Bits
  | .inp => sInp | .rev => sRev

def appCfg (l : Option AppLabel) (sInp sRev : Bits) : appMachine.Cfg :=
  ⟨l, none, appStore sInp sRev⟩

private theorem appStore_ext {s₁ s₂ : ∀ _ : AppStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .rev = s₂ .rev) : s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem app_clear_run (s : AppStack) (self next : AppLabel)
    (hprog : appProgram self = appClearStmt s self next)
    (S : ∀ _ : AppStack, Bits) :
    appMachine.Run (fun _ => []) ⟨some self, none, S⟩
      ⟨some next, none, Function.update S s []⟩ ((S s).length + 1) ((S s).length + 1) [] := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, appMachine, hprog, appClearStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  | cons b bs ih =>
    have hstep : appMachine.core.tm.step ⟨some self, none, S⟩ =
        some ⟨some self, none, Function.update S s bs⟩ := by
      simp only [FinTM2.step, step, appMachine, hprog, appClearStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    have hrest := ih (Function.update S s bs) (by simp)
    rw [Function.update_idem] at hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      OracleTM2.Run.ordinary (m := appMachine) (oracle := fun _ => []) rfl hstep hrest

private theorem app_revBack_run (sRev sInp : Bits) :
    appMachine.Run (fun _ => []) (appCfg (some .revBack) sInp sRev)
      (appCfg (some .halt) (sRev.reverse ++ sInp) []) (sRev.length + 1) (sRev.length + 1) [] := by
  induction sRev generalizing sInp with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, appMachine, appProgram, stepAux, appCfg, appStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply appStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : appMachine.Run (fun _ => []) (appCfg (some .revBack) sInp (b :: bs))
        (appCfg (some .revBack) (b :: sInp) bs) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, appMachine, appProgram, stepAux, appCfg, appStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply appStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sInp))

private theorem app_unframe_run (rest acc : Bits) :
    match BitEncoding.unframe rest with
    | some (u, v) =>
      ∃ k, k ≤ rest.length + 1 ∧ u.length ≤ rest.length ∧
        appMachine.Run (fun _ => []) (appCfg (some .unframe) rest acc)
          (appCfg (some .revBack) v (u.reverse ++ acc)) k k []
    | none =>
      ∃ k revRem, k ≤ rest.length + 1 ∧ revRem.length ≤ rest.length + acc.length ∧
        appMachine.Run (fun _ => []) (appCfg (some .unframe) rest acc)
          (appCfg (some .failInp) [] revRem) k k [] := by
  match rest with
  | [] =>
    refine ⟨1, acc, by omega, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, appMachine, appProgram, stepAux, appCfg, appStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply appStore_ext <;> rfl
  | [true] =>
    refine ⟨1, acc, by omega, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, appMachine, appProgram, stepAux, appCfg, appStore,
      List.head?_cons, List.tail_cons, Function.update_self, List.head?_nil, List.tail_nil,
      Option.isSome_some, Option.isSome_none, Option.getD_some, cond_true, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply appStore_ext <;> rfl
  | false :: bs =>
    refine ⟨1, by simp, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, appMachine, appProgram, stepAux, appCfg, appStore,
      List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
      cond_true, cond_false, List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply appStore_ext <;> rfl
  | true :: b :: bs =>
    have hstep : appMachine.Run (fun _ => []) (appCfg (some .unframe) (true :: b :: bs) acc)
        (appCfg (some .unframe) bs (b :: acc)) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, appMachine, appProgram, stepAux, appCfg, appStore,
        List.head?_cons, List.tail_cons, Function.update_self, Option.isSome_some,
        Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply appStore_ext <;> rfl
    have hrec := app_unframe_run bs (b :: acc)
    cases hu : BitEncoding.unframe bs with
    | none =>
      simp only [BitEncoding.unframe, hu, Option.bind_none] at hrec ⊢
      obtain ⟨k, revRem, hk, hrev, hrun⟩ := hrec
      exact ⟨1 + k, revRem, by simp; omega, by simp at hrev ⊢; omega, hstep.trans hrun⟩
    | some p =>
      rcases p with ⟨u, v⟩
      simp only [BitEncoding.unframe, hu, Option.bind_some] at hrec ⊢
      obtain ⟨k, hk, huLen, hrun⟩ := hrec
      refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hstep.trans hrun
termination_by rest.length

private theorem purePoly_unframeAppend : PurePoly unframeAppendFn := by
  refine ⟨{
    machine := appMachine
    noQueries := fun _ => rfl
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 8
    computes := fun z => by
      have hinit : appMachine.initial z = appCfg (some .unframe) z [] := by
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · rw [OracleTM2.initial, initList_stk]
          apply appStore_ext <;> simp [pointStack, appMachine, appCfg, appStore]
      have hhalt : ∀ w, appMachine.Run (fun _ => []) (appCfg (some .halt) w [])
          (appMachine.final w) 1 1 [] := fun w => by
        have hfin : appMachine.final w = appCfg none w [] := by
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · rw [OracleTM2.final, haltList_stk]
            apply appStore_ext <;> simp [pointStack, appMachine, appCfg, appStore]
        rw [hfin]; exact OracleTM2.Run.ordinary rfl rfl (.refl _)
      rw [hinit]
      have hunf := app_unframe_run z []
      cases hu : BitEncoding.unframe z with
      | none =>
        simp only [hu] at hunf
        obtain ⟨k, revRem, hk, hrev, hrun⟩ := hunf
        have hc1 := app_clear_run .inp .failInp .failRev rfl (appStore [] revRem)
        have hc1' : Function.update (appStore [] revRem) .inp [] = appStore [] revRem := by
          apply appStore_ext <;> rfl
        rw [hc1'] at hc1
        have hc2 := app_clear_run .rev .failRev .halt rfl (appStore [] revRem)
        have hc2' : Function.update (appStore [] revRem) .rev [] = appStore [] [] := by
          apply appStore_ext <;> rfl
        rw [hc2'] at hc2
        have htot := ((hrun.trans hc1).trans hc2).trans (hhalt [])
        rw [show unframeAppendFn z = [] by simp [unframeAppendFn, hu]]
        refine ⟨_, _, _, htot, ?_⟩
        simp only [appStore, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] at hrev ⊢
        omega
      | some p =>
        rcases p with ⟨u, v⟩
        simp only [hu, List.append_nil] at hunf
        obtain ⟨k, hk, huLen, hrun⟩ := hunf
        have hrev := app_revBack_run u.reverse v
        simp only [List.reverse_reverse] at hrev
        have htot := (hrun.trans hrev).trans (hhalt (u ++ v))
        rw [show unframeAppendFn z = u ++ v by simp [unframeAppendFn, hu]]
        refine ⟨_, _, _, htot, ?_⟩
        simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
  }⟩

/-- Unary multiplication on framed pairs: `frame u ++ v ↦ 1^{|u| * |v|}` (or `[]` if malformed). -/
def unaryMulFn (z : Bits) : Bits :=
  match BitEncoding.unframe z with
  | some (u, v) => List.replicate (u.length * v.length) true
  | none => []

inductive MulStack | inp | uStk | vTmp | out deriving DecidableEq, Fintype
inductive MulLabel
  | unframe | outer | inner1 | inner2 | clearInp | moveOut | failInp | failU | halt
  deriving DecidableEq, Fintype

def mulClearStmt (s : MulStack) (self next : MulLabel) :
    Stmt (fun _ : MulStack => Bool) MulLabel (Option Bool) :=
  .pop s (fun _ b => b)
    (.branch (fun v => v.isSome)
      (.load (fun _ => none) (.goto (fun _ => self)))
      (.load (fun _ => none) (.goto (fun _ => next))))

def mulProgram : MulLabel → Stmt (fun _ : MulStack => Bool) MulLabel (Option Bool)
  | .unframe =>
    .pop .inp (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false)
          (.pop .inp (fun _ b => b)
            (.branch (fun v => v.isSome)
              (.push .uStk (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .unframe))))
              (.load (fun _ => none) (.goto (fun _ => .failInp)))))
          (.load (fun _ => none) (.goto (fun _ => .outer))))
        (.load (fun _ => none) (.goto (fun _ => .failInp))))
  | .outer =>
    .pop .uStk (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.load (fun _ => none) (.goto (fun _ => .inner1)))
        (.load (fun _ => none) (.goto (fun _ => .clearInp))))
  | .inner1 =>
    .pop .inp (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .vTmp (fun v => v.getD false)
          (.push .out (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .inner1)))))
        (.load (fun _ => none) (.goto (fun _ => .inner2))))
  | .inner2 =>
    .pop .vTmp (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun v => v.getD false) (.load (fun _ => none) (.goto (fun _ => .inner2))))
        (.load (fun _ => none) (.goto (fun _ => .outer))))
  | .clearInp => mulClearStmt .inp .clearInp .moveOut
  | .moveOut =>
    .pop .out (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .moveOut))))
        (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .failInp => mulClearStmt .inp .failInp .failU
  | .failU => mulClearStmt .uStk .failU .halt
  | .halt => .halt

def mulMachine : OracleTM2 where
  core := {
    tm := {
      K := MulStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := MulLabel
      main := .unframe
      σ := Option Bool
      initialState := none
      Γk₀Fin := inferInstance
      m := mulProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .inp
  answerStack := .inp
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun _ => none

def mulStore (sInp sU sV sOut : Bits) : ∀ _ : MulStack, Bits
  | .inp => sInp | .uStk => sU | .vTmp => sV | .out => sOut

def mulCfg (l : Option MulLabel) (sInp sU sV sOut : Bits) : mulMachine.Cfg :=
  ⟨l, none, mulStore sInp sU sV sOut⟩

private theorem mulStore_ext {s₁ s₂ : ∀ _ : MulStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .uStk = s₂ .uStk)
    (h3 : s₁ .vTmp = s₂ .vTmp) (h4 : s₁ .out = s₂ .out) : s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem mul_clear_run (s : MulStack) (self next : MulLabel)
    (hprog : mulProgram self = mulClearStmt s self next)
    (S : ∀ _ : MulStack, Bits) :
    mulMachine.Run (fun _ => []) ⟨some self, none, S⟩
      ⟨some next, none, Function.update S s []⟩ ((S s).length + 1) ((S s).length + 1) [] := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, mulMachine, hprog, mulClearStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  | cons b bs ih =>
    have hstep : mulMachine.core.tm.step ⟨some self, none, S⟩ =
        some ⟨some self, none, Function.update S s bs⟩ := by
      simp only [FinTM2.step, step, mulMachine, hprog, mulClearStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    have hrest := ih (Function.update S s bs) (by simp)
    rw [Function.update_idem] at hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      OracleTM2.Run.ordinary (m := mulMachine) (oracle := fun _ => []) rfl hstep hrest

private theorem mul_inner1_run (v sU sV sOut : Bits) :
    mulMachine.Run (fun _ => []) (mulCfg (some .inner1) v sU sV sOut)
      (mulCfg (some .inner2) [] sU (v.reverse ++ sV) (List.replicate v.length true ++ sOut))
      (v.length + 1) (v.length + 1) [] := by
  induction v generalizing sV sOut with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.length_nil, List.replicate_zero, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : mulMachine.Run (fun _ => []) (mulCfg (some .inner1) (b :: bs) sU sV sOut)
        (mulCfg (some .inner1) bs sU (b :: sV) (true :: sOut)) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
    have hrec := ih (b :: sV) (true :: sOut)
    have hrep : List.replicate bs.length true ++ true :: sOut =
        List.replicate (bs.length + 1) true ++ sOut := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep] at hrec
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

private theorem mul_inner2_run (sV sInp sU sOut : Bits) :
    mulMachine.Run (fun _ => []) (mulCfg (some .inner2) sInp sU sV sOut)
      (mulCfg (some .outer) (sV.reverse ++ sInp) sU [] sOut)
      (sV.length + 1) (sV.length + 1) [] := by
  induction sV generalizing sInp with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : mulMachine.Run (fun _ => []) (mulCfg (some .inner2) sInp sU (b :: bs) sOut)
        (mulCfg (some .inner2) (b :: sInp) sU bs sOut) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sInp))

private theorem mul_outer_run (u v sOut : Bits) :
    mulMachine.Run (fun _ => []) (mulCfg (some .outer) v u [] sOut)
      (mulCfg (some .clearInp) v [] [] (List.replicate (u.length * v.length) true ++ sOut))
      (u.length * (2 * v.length + 3) + 1) (u.length * (2 * v.length + 3) + 1) [] := by
  induction u generalizing sOut with
  | nil =>
    simp only [List.length_nil, zero_mul, List.replicate_zero, List.nil_append]
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : mulMachine.Run (fun _ => []) (mulCfg (some .outer) v (b :: bs) [] sOut)
        (mulCfg (some .inner1) v bs [] sOut) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
    have h1 := mul_inner1_run v bs [] sOut
    simp only [List.append_nil] at h1
    have h2 := mul_inner2_run v.reverse [] bs (List.replicate v.length true ++ sOut)
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
    have h3 := ih (List.replicate v.length true ++ sOut)
    have hrep : List.replicate (bs.length * v.length) true ++ (List.replicate v.length true ++ sOut) =
        List.replicate ((bs.length + 1) * v.length) true ++ sOut := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_mul, Nat.one_mul]
    rw [hrep] at h3
    have htot := ((hstep.trans h1).trans h2).trans h3
    have htime : 1 + (v.length + 1) + (v.length + 1) + (bs.length * (2 * v.length + 3) + 1) =
        (bs.length + 1) * (2 * v.length + 3) + 1 := by ring
    simpa [List.length_cons, htime] using htot

private theorem mul_moveOut_run (n : ℕ) (sInp : Bits) :
    mulMachine.Run (fun _ => []) (mulCfg (some .moveOut) sInp [] [] (List.replicate n true))
      (mulCfg (some .halt) (List.replicate n true ++ sInp) [] [] []) (n + 1) (n + 1) [] := by
  induction n generalizing sInp with
  | zero =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
      List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
  | succ n ih =>
    have hstep : mulMachine.Run (fun _ => [])
        (mulCfg (some .moveOut) sInp [] [] (List.replicate (n + 1) true))
        (mulCfg (some .moveOut) (true :: sInp) [] [] (List.replicate n true)) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
        List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
    have hrec := ih (true :: sInp)
    have hrep : List.replicate n true ++ true :: sInp = List.replicate (n + 1) true ++ sInp := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep] at hrec
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

private theorem mul_unframe_run (rest acc : Bits) :
    match BitEncoding.unframe rest with
    | some (u, v) =>
      ∃ k, k ≤ rest.length + 1 ∧ u.length ≤ rest.length ∧ v.length ≤ rest.length ∧
        mulMachine.Run (fun _ => []) (mulCfg (some .unframe) rest acc [] [])
          (mulCfg (some .outer) v (List.replicate u.length true ++ acc) [] []) k k []
    | none =>
      ∃ k uRem, k ≤ rest.length + 1 ∧ uRem.length ≤ rest.length + acc.length ∧
        mulMachine.Run (fun _ => []) (mulCfg (some .unframe) rest acc [] [])
          (mulCfg (some .failInp) [] uRem [] []) k k [] := by
  match rest with
  | [] =>
    refine ⟨1, acc, by omega, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
  | [true] =>
    refine ⟨1, acc, by omega, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
      List.head?_cons, List.tail_cons, Function.update_self, List.head?_nil, List.tail_nil,
      Option.isSome_some, Option.isSome_none, Option.getD_some, cond_true, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
  | false :: bs =>
    refine ⟨1, by simp, by simp, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
      List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
      cond_true, cond_false, List.length_nil, List.replicate_zero, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
  | true :: b :: bs =>
    have hstep : mulMachine.Run (fun _ => []) (mulCfg (some .unframe) (true :: b :: bs) acc [] [])
        (mulCfg (some .unframe) bs (true :: acc) [] []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, mulMachine, mulProgram, stepAux, mulCfg, mulStore,
        List.head?_cons, List.tail_cons, Function.update_self, Option.isSome_some,
        Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply mulStore_ext <;> rfl
    have hrec := mul_unframe_run bs (true :: acc)
    cases hu : BitEncoding.unframe bs with
    | none =>
      simp only [BitEncoding.unframe, hu, Option.bind_none] at hrec ⊢
      obtain ⟨k, uRem, hk, huRem, hrun⟩ := hrec
      exact ⟨1 + k, uRem, by simp; omega, by simp at huRem ⊢; omega, hstep.trans hrun⟩
    | some p =>
      rcases p with ⟨u, v⟩
      simp only [BitEncoding.unframe, hu, Option.bind_some] at hrec ⊢
      obtain ⟨k, hk, huLen, hvLen, hrun⟩ := hrec
      refine ⟨1 + k, by simp; omega, by simp; omega, by simp; omega, ?_⟩
      have hrep : List.replicate u.length true ++ true :: acc =
          List.replicate (u.length + 1) true ++ acc := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at hrun
      simpa [List.length_cons] using hstep.trans hrun
termination_by rest.length

private theorem purePoly_unaryMul : PurePoly unaryMulFn := by
  refine ⟨{
    machine := mulMachine
    noQueries := fun _ => rfl
    time := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 10
    computes := fun z => by
      have hinit : mulMachine.initial z = mulCfg (some .unframe) z [] [] [] := by
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · rw [OracleTM2.initial, initList_stk]
          apply mulStore_ext <;> simp [pointStack, mulMachine, mulCfg, mulStore]
      have hhalt : ∀ w, mulMachine.Run (fun _ => []) (mulCfg (some .halt) w [] [] [])
          (mulMachine.final w) 1 1 [] := fun w => by
        have hfin : mulMachine.final w = mulCfg none w [] [] [] := by
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · rw [OracleTM2.final, haltList_stk]
            apply mulStore_ext <;> simp [pointStack, mulMachine, mulCfg, mulStore]
        rw [hfin]; exact OracleTM2.Run.ordinary rfl rfl (.refl _)
      rw [hinit]
      have hunf := mul_unframe_run z []
      cases hu : BitEncoding.unframe z with
      | none =>
        simp only [hu] at hunf
        obtain ⟨k, uRem, hk, huRem, hrun⟩ := hunf
        have hc1 := mul_clear_run .inp .failInp .failU rfl (mulStore [] uRem [] [])
        have hc1' : Function.update (mulStore [] uRem [] []) .inp [] = mulStore [] uRem [] [] := by
          apply mulStore_ext <;> rfl
        rw [hc1'] at hc1
        have hc2 := mul_clear_run .uStk .failU .halt rfl (mulStore [] uRem [] [])
        have hc2' : Function.update (mulStore [] uRem [] []) .uStk [] = mulStore [] [] [] [] := by
          apply mulStore_ext <;> rfl
        rw [hc2'] at hc2
        have htot := ((hrun.trans hc1).trans hc2).trans (hhalt [])
        rw [show unaryMulFn z = [] by simp [unaryMulFn, hu]]
        refine ⟨_, _, _, htot, ?_⟩
        simp only [mulStore, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at huRem ⊢
        nlinarith
      | some p =>
        rcases p with ⟨u, v⟩
        simp only [hu, List.append_nil] at hunf
        obtain ⟨k, hk, huLen, hvLen, hrun⟩ := hunf
        have hout := mul_outer_run (List.replicate u.length true) v []
        simp only [List.length_replicate, List.append_nil] at hout
        have hclr := mul_clear_run .inp .clearInp .moveOut rfl
          (mulStore v [] [] (List.replicate (u.length * v.length) true))
        have hclr' : Function.update
            (mulStore v [] [] (List.replicate (u.length * v.length) true)) .inp [] =
            mulStore [] [] [] (List.replicate (u.length * v.length) true) := by
          apply mulStore_ext <;> rfl
        rw [hclr'] at hclr
        have hmov := mul_moveOut_run (u.length * v.length) []
        simp only [List.append_nil] at hmov
        have htot := (((hrun.trans hout).trans hclr).trans hmov).trans
          (hhalt (List.replicate (u.length * v.length) true))
        rw [show unaryMulFn z = List.replicate (u.length * v.length) true by simp [unaryMulFn, hu]]
        refine ⟨_, _, _, htot, ?_⟩
        simp only [mulStore, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        nlinarith
  }⟩

/-- Every polynomial `p : Polynomial ℕ` can be evaluated in unary in `PurePoly`. -/
private theorem purePoly_unaryPolyEval (p : Polynomial ℕ) :
    PurePoly (fun x => List.replicate (p.eval x.length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    refine PurePoly.congr
      (PurePoly.comp (PurePoly.pair ihp ihq) purePoly_unframeAppend) (fun x => ?_)
    simp [Function.comp, unframeAppendFn, BitEncoding.unframe_frame_append,
      Polynomial.eval_add, List.replicate_append_replicate]
  | monomial m a =>
    have hpow : PurePoly (fun x => List.replicate (x.length ^ m) true) := by
      induction m with
      | zero =>
        simpa using purePoly_const [true]
      | succ m ih =>
        refine PurePoly.congr
          (PurePoly.comp (PurePoly.pair ih purePoly_unaryLen) purePoly_unaryMul) (fun x => ?_)
        simp [Function.comp, unaryMulFn, unaryLenFn, BitEncoding.unframe_frame_append, pow_succ]
    refine PurePoly.congr
      (PurePoly.comp (PurePoly.pair (purePoly_const (List.replicate a true)) hpow) purePoly_unaryMul)
      (fun x => ?_)
    simp [Function.comp, unaryMulFn, BitEncoding.unframe_frame_append, Polynomial.eval_monomial]

/-! ### Section 5: Length-Bound Checker (`checkPairLenLeFn`) and Query-Frame Duplicator -/

/-- Given `frame bound ++ rest`, parses `rest` as `pairCode x w` and checks `w.length ≤ bound.length`. -/
def checkPairLenLeFn (z : Bits) : Bits :=
  match BitEncoding.unframe z with
  | some (bound, rest) =>
      match parsePair rest with
      | some (_, w) => [decide (w.length ≤ bound.length)]
      | none => [false]
  | none => [false]

inductive CmpStack | inp | bound | cnt deriving DecidableEq, Fintype
inductive CmpLabel
  | unframe | readUnary | skipX | cmpLen | clearBoundTrue
  | failInp | failBound | failCnt | halt
  deriving DecidableEq, Fintype

def cmpClearStmt (s : CmpStack) (self next : CmpLabel) :
    Stmt (fun _ : CmpStack => Bool) CmpLabel (Option Bool × Option Bool) :=
  .pop s (fun _ b => (b, none))
    (.branch (fun v => v.1.isSome)
      (.load (fun _ => (none, none)) (.goto (fun _ => self)))
      (.load (fun _ => (none, none)) (.goto (fun _ => next))))

def cmpProgram : CmpLabel →
    Stmt (fun _ : CmpStack => Bool) CmpLabel (Option Bool × Option Bool)
  | .unframe =>
    .pop .inp (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.pop .inp (fun _ b => (b, none))
            (.branch (fun v => v.1.isSome)
              (.push .bound (fun _ => true)
                (.load (fun _ => (none, none)) (.goto (fun _ => .unframe))))
              (.load (fun _ => (none, none)) (.goto (fun _ => .failInp)))))
          (.load (fun _ => (none, none)) (.goto (fun _ => .readUnary))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .failInp))))
  | .readUnary =>
    .pop .inp (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.push .cnt (fun _ => true)
            (.load (fun _ => (none, none)) (.goto (fun _ => .readUnary))))
          (.load (fun _ => (none, none)) (.goto (fun _ => .skipX))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .failInp))))
  | .skipX =>
    .pop .cnt (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.pop .inp (fun _ b => (b, none))
          (.branch (fun v => v.1.isSome)
            (.load (fun _ => (none, none)) (.goto (fun _ => .skipX)))
            (.load (fun _ => (none, none)) (.goto (fun _ => .failInp)))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .cmpLen))))
  | .cmpLen =>
    .pop .inp (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.pop .bound (fun _ b => (b, none))
          (.branch (fun v => v.1.isSome)
            (.load (fun _ => (none, none)) (.goto (fun _ => .cmpLen)))
            (.load (fun _ => (none, none)) (.goto (fun _ => .failInp)))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .clearBoundTrue))))
  | .clearBoundTrue =>
    .pop .bound (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.load (fun _ => (none, none)) (.goto (fun _ => .clearBoundTrue)))
        (.push .inp (fun _ => true)
          (.load (fun _ => (none, none)) (.goto (fun _ => .halt)))))
  | .failInp => cmpClearStmt .inp .failInp .failBound
  | .failBound => cmpClearStmt .bound .failBound .failCnt
  | .failCnt =>
    .pop .cnt (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.load (fun _ => (none, none)) (.goto (fun _ => .failCnt)))
        (.push .inp (fun _ => false)
          (.load (fun _ => (none, none)) (.goto (fun _ => .halt)))))
  | .halt => .halt

def cmpMachine : OracleTM2 where
  core := {
    tm := {
      K := CmpStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := CmpLabel
      main := .unframe
      σ := Option Bool × Option Bool
      initialState := (none, none)
      Γk₀Fin := inferInstance
      m := cmpProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .inp
  answerStack := .inp
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun _ => none

def cmpStore (sInp sBound sCnt : Bits) : ∀ _ : CmpStack, Bits
  | .inp => sInp | .bound => sBound | .cnt => sCnt

def cmpCfg (l : Option CmpLabel) (sInp sBound sCnt : Bits) : cmpMachine.Cfg :=
  ⟨l, (none, none), cmpStore sInp sBound sCnt⟩

private theorem cmpStore_ext {s₁ s₂ : ∀ _ : CmpStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .bound = s₂ .bound) (h3 : s₁ .cnt = s₂ .cnt) :
    s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem cmp_clear_run (s : CmpStack) (self next : CmpLabel)
    (hprog : cmpProgram self = cmpClearStmt s self next)
    (S : ∀ _ : CmpStack, Bits) :
    cmpMachine.Run (fun _ => []) ⟨some self, (none, none), S⟩
      ⟨some next, (none, none), Function.update S s []⟩ ((S s).length + 1) ((S s).length + 1) [] := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, cmpMachine, hprog, cmpClearStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  | cons b bs ih =>
    have hstep : cmpMachine.core.tm.step ⟨some self, (none, none), S⟩ =
        some ⟨some self, (none, none), Function.update S s bs⟩ := by
      simp only [FinTM2.step, step, cmpMachine, hprog, cmpClearStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    have hrest := ih (Function.update S s bs) (by simp)
    rw [Function.update_idem] at hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      OracleTM2.Run.ordinary (m := cmpMachine) (oracle := fun _ => []) rfl hstep hrest

private theorem cmp_failCnt_run (sCnt : Bits) :
    cmpMachine.Run (fun _ => []) (cmpCfg (some .failCnt) [] [] sCnt)
      (cmpCfg (some .halt) [false] [] []) (sCnt.length + 1) (sCnt.length + 1) [] := by
  induction sCnt with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : cmpMachine.Run (fun _ => []) (cmpCfg (some .failCnt) [] [] (b :: bs))
        (cmpCfg (some .failCnt) [] [] bs) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans ih

private theorem cmp_fail_run (sInp sBound sCnt : Bits) :
    ∃ k, k ≤ sInp.length + sBound.length + sCnt.length + 4 ∧
      cmpMachine.Run (fun _ => []) (cmpCfg (some .failInp) sInp sBound sCnt)
        (cmpCfg (some .halt) [false] [] []) k k [] := by
  have h1 := cmp_clear_run .inp .failInp .failBound rfl (cmpStore sInp sBound sCnt)
  have h1' : Function.update (cmpStore sInp sBound sCnt) .inp [] = cmpStore [] sBound sCnt := by
    apply cmpStore_ext <;> rfl
  rw [h1'] at h1
  have h2 := cmp_clear_run .bound .failBound .failCnt rfl (cmpStore [] sBound sCnt)
  have h2' : Function.update (cmpStore [] sBound sCnt) .bound [] = cmpStore [] [] sCnt := by
    apply cmpStore_ext <;> rfl
  rw [h2'] at h2
  have h3 := cmp_failCnt_run sCnt
  exact ⟨_, by simp only [cmpStore]; omega, (h1.trans h2).trans h3⟩

private theorem cmp_clearBoundTrue_run (sBound : Bits) :
    cmpMachine.Run (fun _ => []) (cmpCfg (some .clearBoundTrue) [] sBound [])
      (cmpCfg (some .halt) [true] [] []) (sBound.length + 1) (sBound.length + 1) [] := by
  induction sBound with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : cmpMachine.Run (fun _ => []) (cmpCfg (some .clearBoundTrue) [] (b :: bs) [])
        (cmpCfg (some .clearBoundTrue) [] bs []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans ih

private theorem cmp_cmpLen_run (w bnd : Bits) :
    ∃ k, k ≤ 2 * w.length + 2 * bnd.length + 8 ∧
      cmpMachine.Run (fun _ => []) (cmpCfg (some .cmpLen) w bnd [])
        (cmpCfg (some .halt) [decide (w.length ≤ bnd.length)] [] []) k k [] := by
  induction w generalizing bnd with
  | nil =>
    have h1 : cmpMachine.Run (fun _ => []) (cmpCfg (some .cmpLen) [] bnd [])
        (cmpCfg (some .clearBoundTrue) [] bnd []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
        List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
    exact ⟨1 + (bnd.length + 1), by simp; omega, by simpa using h1.trans (cmp_clearBoundTrue_run bnd)⟩
  | cons a ws ih =>
    cases bnd with
    | nil =>
      have h1 : cmpMachine.Run (fun _ => []) (cmpCfg (some .cmpLen) (a :: ws) [] [])
          (cmpCfg (some .failInp) ws [] []) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
          List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
          Option.isSome_some, Option.isSome_none, cond_true, cond_false]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
      obtain ⟨k, hk, hfail⟩ := cmp_fail_run ws [] []
      exact ⟨1 + k, by simp at hk ⊢; omega, by simpa using h1.trans hfail⟩
    | cons b bs =>
      have h1 : cmpMachine.Run (fun _ => []) (cmpCfg (some .cmpLen) (a :: ws) (b :: bs) [])
          (cmpCfg (some .cmpLen) ws bs []) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
      obtain ⟨k, hk, hrec⟩ := ih bs
      refine ⟨1 + k, by simp; omega, ?_⟩
      simpa [List.length_cons, Nat.succ_le_succ_iff] using h1.trans hrec

private theorem cmp_readUnary_run (z sBound accCnt : Bits) :
    match parseUnary z with
    | some (n, rest) =>
      cmpMachine.Run (fun _ => []) (cmpCfg (some .readUnary) z sBound accCnt)
        (cmpCfg (some .skipX) rest sBound (List.replicate n true ++ accCnt))
        (n + 1) (n + 1) []
    | none =>
      ∃ k, k ≤ z.length + 1 ∧
        cmpMachine.Run (fun _ => []) (cmpCfg (some .readUnary) z sBound accCnt)
          (cmpCfg (some .failInp) [] sBound (List.replicate z.length true ++ accCnt)) k k [] := by
  induction z generalizing accCnt with
  | nil =>
    refine ⟨1, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.length_nil, List.replicate_zero, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [parseUnary, List.replicate_zero, List.nil_append]
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
        cond_true, cond_false]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
    | true =>
      have hstep : cmpMachine.Run (fun _ => []) (cmpCfg (some .readUnary) (true :: bs) sBound accCnt)
          (cmpCfg (some .readUnary) bs sBound (true :: accCnt)) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
          List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
      have hrec := ih (true :: accCnt)
      cases hp : parseUnary bs with
      | none =>
        simp only [parseUnary, hp, Option.map_none] at hrec ⊢
        obtain ⟨k, hk, hrun⟩ := hrec
        refine ⟨1 + k, by simp; omega, ?_⟩
        have hrep : List.replicate bs.length true ++ true :: accCnt =
            List.replicate (bs.length + 1) true ++ accCnt := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        rw [hrep] at hrun
        simpa [List.length_cons] using hstep.trans hrun
      | some p =>
        rcases p with ⟨n, rest⟩
        simp only [parseUnary, hp, Option.map_some] at hrec ⊢
        have hrep : List.replicate n true ++ true :: accCnt =
            List.replicate (n + 1) true ++ accCnt := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        rw [hrep] at hrec
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

private theorem cmp_skipX_run (n : ℕ) (rest sBound : Bits) :
    if n ≤ rest.length then
      cmpMachine.Run (fun _ => []) (cmpCfg (some .skipX) rest sBound (List.replicate n true))
        (cmpCfg (some .cmpLen) (rest.drop n) sBound []) (n + 1) (n + 1) []
    else
      ∃ k cntRem, k ≤ n + 1 ∧ cntRem.length ≤ n ∧
        cmpMachine.Run (fun _ => []) (cmpCfg (some .skipX) rest sBound (List.replicate n true))
          (cmpCfg (some .failInp) [] sBound cntRem) k k [] := by
  induction n generalizing rest with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, List.replicate_zero, List.drop_zero]
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
  | succ n ih =>
    cases rest with
    | nil =>
      simp only [List.length_nil, Nat.not_succ_le_zero, ↓reduceIte]
      refine ⟨1, List.replicate n true, by omega, by simp, ?_⟩
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
        List.replicate_succ, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Option.isSome_some, Option.isSome_none, cond_true, cond_false]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
    | cons b bs =>
      have hstep : cmpMachine.Run (fun _ => [])
          (cmpCfg (some .skipX) (b :: bs) sBound (List.replicate (n + 1) true))
          (cmpCfg (some .skipX) bs sBound (List.replicate n true)) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
          List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
      have hrec := ih bs
      by_cases hle : n ≤ bs.length
      · have hle' : n + 1 ≤ (b :: bs).length := by simp; omega
        simp only [hle, hle', ↓reduceIte, List.drop_succ_cons] at hrec ⊢
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec
      · have hle' : ¬ n + 1 ≤ (b :: bs).length := by simp; omega
        simp only [hle, hle', ↓reduceIte] at hrec ⊢
        obtain ⟨k, cntRem, hk, hcnt, hrun⟩ := hrec
        exact ⟨1 + k, cntRem, by omega, by omega, hstep.trans hrun⟩

private theorem cmp_unframe_run (rest acc : Bits) :
    match BitEncoding.unframe rest with
    | some (bnd, ctx) =>
      ∃ k, k ≤ rest.length + 1 ∧ bnd.length ≤ rest.length ∧ ctx.length ≤ rest.length ∧
        cmpMachine.Run (fun _ => []) (cmpCfg (some .unframe) rest acc [])
          (cmpCfg (some .readUnary) ctx (List.replicate bnd.length true ++ acc) []) k k []
    | none =>
      ∃ k bRem, k ≤ rest.length + 1 ∧ bRem.length ≤ rest.length + acc.length ∧
        cmpMachine.Run (fun _ => []) (cmpCfg (some .unframe) rest acc [])
          (cmpCfg (some .failInp) [] bRem []) k k [] := by
  match rest with
  | [] =>
    refine ⟨1, acc, by omega, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
  | [true] =>
    refine ⟨1, acc, by omega, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
      List.head?_cons, List.tail_cons, Function.update_self, List.head?_nil, List.tail_nil,
      Option.isSome_some, Option.isSome_none, Option.getD_some, cond_true, cond_false]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
  | false :: bs =>
    refine ⟨1, by simp, by simp, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
      List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
      cond_true, cond_false, List.length_nil, List.replicate_zero, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
  | true :: b :: bs =>
    have hstep : cmpMachine.Run (fun _ => []) (cmpCfg (some .unframe) (true :: b :: bs) acc [])
        (cmpCfg (some .unframe) bs (true :: acc) []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, cmpMachine, cmpProgram, stepAux, cmpCfg, cmpStore,
        List.head?_cons, List.tail_cons, Function.update_self, Option.isSome_some,
        Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply cmpStore_ext <;> rfl
    have hrec := cmp_unframe_run bs (true :: acc)
    cases hu : BitEncoding.unframe bs with
    | none =>
      simp only [BitEncoding.unframe, hu, Option.bind_none] at hrec ⊢
      obtain ⟨k, bRem, hk, hbRem, hrun⟩ := hrec
      exact ⟨1 + k, bRem, by simp; omega, by simp at hbRem ⊢; omega, hstep.trans hrun⟩
    | some p =>
      rcases p with ⟨bnd, ctx⟩
      simp only [BitEncoding.unframe, hu, Option.bind_some] at hrec ⊢
      obtain ⟨k, hk, hbLen, hcLen, hrun⟩ := hrec
      refine ⟨1 + k, by simp; omega, by simp; omega, by simp; omega, ?_⟩
      have hrep : List.replicate bnd.length true ++ true :: acc =
          List.replicate (bnd.length + 1) true ++ acc := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at hrun
      simpa [List.length_cons] using hstep.trans hrun
termination_by rest.length

private theorem purePoly_checkPairLenLe : PurePoly checkPairLenLeFn := by
  refine ⟨{
    machine := cmpMachine
    noQueries := fun _ => rfl
    time := Polynomial.C 8 * Polynomial.X + Polynomial.C 20
    computes := fun z => by
      have hinit : cmpMachine.initial z = cmpCfg (some .unframe) z [] [] := by
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · rw [OracleTM2.initial, initList_stk]
          apply cmpStore_ext <;> simp [pointStack, cmpMachine, cmpCfg, cmpStore]
      have hhalt : ∀ w, cmpMachine.Run (fun _ => []) (cmpCfg (some .halt) w [] [])
          (cmpMachine.final w) 1 1 [] := fun w => by
        have hfin : cmpMachine.final w = cmpCfg none w [] [] := by
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · rw [OracleTM2.final, haltList_stk]
            apply cmpStore_ext <;> simp [pointStack, cmpMachine, cmpCfg, cmpStore]
        rw [hfin]; exact OracleTM2.Run.ordinary rfl rfl (.refl _)
      rw [hinit]
      have hunf := cmp_unframe_run z []
      cases hu : BitEncoding.unframe z with
      | none =>
        simp only [hu] at hunf
        obtain ⟨k, bRem, hk, hbRem, hrun⟩ := hunf
        obtain ⟨kf, hkf, hfail⟩ := cmp_fail_run [] bRem []
        have htot := (hrun.trans hfail).trans (hhalt [false])
        rw [show checkPairLenLeFn z = [false] by simp [checkPairLenLeFn, hu]]
        refine ⟨_, _, _, htot, ?_⟩
        simp only [List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] at hbRem hkf ⊢
        omega
      | some p =>
        rcases p with ⟨bnd, ctx⟩
        simp only [hu, List.append_nil] at hunf
        obtain ⟨k, hk, hbLen, hcLen, hrun⟩ := hunf
        have hru := cmp_readUnary_run ctx (List.replicate bnd.length true) []
        cases hpu : parseUnary ctx with
        | none =>
          simp only [hpu, List.append_nil] at hru
          obtain ⟨ku, hku, hrunU⟩ := hru
          obtain ⟨kf, hkf, hfail⟩ := cmp_fail_run [] (List.replicate bnd.length true)
            (List.replicate ctx.length true)
          have htot := ((hrun.trans hrunU).trans hfail).trans (hhalt [false])
          have hpp : parsePair ctx = none := by simp [parsePair, hpu]
          rw [show checkPairLenLeFn z = [false] by simp [checkPairLenLeFn, hu, hpp]]
          refine ⟨_, _, _, htot, ?_⟩
          simp only [List.length_nil, List.length_replicate, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hkf ⊢
          omega
        | some q =>
          rcases q with ⟨n, rest⟩
          simp only [hpu, List.append_nil] at hru
          have hctx : ctx = unary n ++ rest := (parseUnary_eq_some_iff ctx n rest).mp hpu
          have hctxLen : ctx.length = n + 1 + rest.length := by simp [hctx]
          have hsp := cmp_skipX_run n rest (List.replicate bnd.length true)
          by_cases hle : n ≤ rest.length
          · simp only [hle, ↓reduceIte] at hsp
            obtain ⟨kc, hkc, hcmp⟩ := cmp_cmpLen_run (rest.drop n) (List.replicate bnd.length true)
            simp only [List.length_replicate] at hcmp hkc
            have hpp : parsePair ctx = some (rest.take n, rest.drop n) := by
              simp [parsePair, hpu, hle]
            have htot := (((hrun.trans hru).trans hsp).trans hcmp).trans
              (hhalt [decide ((rest.drop n).length ≤ bnd.length)])
            rw [show checkPairLenLeFn z = [decide ((rest.drop n).length ≤ bnd.length)] by
              simp [checkPairLenLeFn, hu, hpp]]
            refine ⟨_, _, _, htot, ?_⟩
            have hdrop : (rest.drop n).length ≤ rest.length := by simp
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            omega
          · simp only [hle, ↓reduceIte] at hsp
            obtain ⟨ks, cntRem, hks, hcnt, hrunS⟩ := hsp
            obtain ⟨kf, hkf, hfail⟩ := cmp_fail_run [] (List.replicate bnd.length true) cntRem
            have hpp : parsePair ctx = none := by simp [parsePair, hpu, hle]
            have htot := (((hrun.trans hru).trans hrunS).trans hfail).trans (hhalt [false])
            rw [show checkPairLenLeFn z = [false] by simp [checkPairLenLeFn, hu, hpp]]
            refine ⟨_, _, _, htot, ?_⟩
            simp only [List.length_nil, List.length_replicate, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hkf ⊢
            omega
  }⟩

/-- Convert `frame [b] ++ z = true :: b :: false :: z` into `b :: frame z ++ z`. -/
def dupFramePostFn (w : Bits) : Bits :=
  match w with
  | true :: b :: false :: z => b :: BitEncoding.frame z ++ z
  | _ => []

inductive DupStack | inp | bStk | rev | copy deriving DecidableEq, Fintype
inductive DupLabel
  | readHeader | toRev | toInpCopy | copyToRev | frameZ | pushB | failInp | failB | halt
  deriving DecidableEq, Fintype

def dupClearStmt (s : DupStack) (self next : DupLabel) :
    Stmt (fun _ : DupStack => Bool) DupLabel (Option Bool) :=
  .pop s (fun _ b => b)
    (.branch (fun v => v.isSome)
      (.load (fun _ => none) (.goto (fun _ => self)))
      (.load (fun _ => none) (.goto (fun _ => next))))

def dupProgram : DupLabel → Stmt (fun _ : DupStack => Bool) DupLabel (Option Bool)
  | .readHeader =>
    .pop .inp (fun _ b => b)
      (.branch (fun v => v == some true)
        (.pop .inp (fun _ b => b)
          (.branch (fun v => v.isSome)
            (.push .bStk (fun v => v.getD false)
              (.pop .inp (fun _ b => b)
                (.branch (fun v => v == some false)
                  (.load (fun _ => none) (.goto (fun _ => .toRev)))
                  (.load (fun _ => none) (.goto (fun _ => .failInp))))))
            (.load (fun _ => none) (.goto (fun _ => .failInp)))))
        (.load (fun _ => none) (.goto (fun _ => .failInp))))
  | .toRev =>
    .pop .inp (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .rev (fun v => v.getD false) (.load (fun _ => none) (.goto (fun _ => .toRev))))
        (.load (fun _ => none) (.goto (fun _ => .toInpCopy))))
  | .toInpCopy =>
    .pop .rev (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun v => v.getD false)
          (.push .copy (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => .toInpCopy)))))
        (.load (fun _ => none) (.goto (fun _ => .copyToRev))))
  | .copyToRev =>
    .pop .copy (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .rev (fun v => v.getD false) (.load (fun _ => none) (.goto (fun _ => .copyToRev))))
        (.push .inp (fun _ => false) (.load (fun _ => none) (.goto (fun _ => .frameZ)))))
  | .frameZ =>
    .pop .rev (fun _ b => b)
      (.branch (fun v => v.isSome)
        (.push .inp (fun v => v.getD false)
          (.push .inp (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .frameZ)))))
        (.load (fun _ => none) (.goto (fun _ => .pushB))))
  | .pushB =>
    .pop .bStk (fun _ b => b)
      (.push .inp (fun v => v.getD false) (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .failInp => dupClearStmt .inp .failInp .failB
  | .failB => dupClearStmt .bStk .failB .halt
  | .halt => .halt

def dupMachine : OracleTM2 where
  core := {
    tm := {
      K := DupStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := DupLabel
      main := .readHeader
      σ := Option Bool
      initialState := none
      Γk₀Fin := inferInstance
      m := dupProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .inp
  answerStack := .inp
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun _ => none

def dupStore (sInp sB sRev sCopy : Bits) : ∀ _ : DupStack, Bits
  | .inp => sInp | .bStk => sB | .rev => sRev | .copy => sCopy

def dupCfg (l : Option DupLabel) (sInp sB sRev sCopy : Bits) : dupMachine.Cfg :=
  ⟨l, none, dupStore sInp sB sRev sCopy⟩

private theorem dupStore_ext {s₁ s₂ : ∀ _ : DupStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .bStk = s₂ .bStk)
    (h3 : s₁ .rev = s₂ .rev) (h4 : s₁ .copy = s₂ .copy) : s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem dup_clear_run (s : DupStack) (self next : DupLabel)
    (hprog : dupProgram self = dupClearStmt s self next)
    (S : ∀ _ : DupStack, Bits) :
    dupMachine.Run (fun _ => []) ⟨some self, none, S⟩
      ⟨some next, none, Function.update S s []⟩ ((S s).length + 1) ((S s).length + 1) [] := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, dupMachine, hprog, dupClearStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  | cons b bs ih =>
    have hstep : dupMachine.core.tm.step ⟨some self, none, S⟩ =
        some ⟨some self, none, Function.update S s bs⟩ := by
      simp only [FinTM2.step, step, dupMachine, hprog, dupClearStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    have hrest := ih (Function.update S s bs) (by simp)
    rw [Function.update_idem] at hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      OracleTM2.Run.ordinary (m := dupMachine) (oracle := fun _ => []) rfl hstep hrest

private theorem dup_toRev_run (sInp sB sRev : Bits) :
    dupMachine.Run (fun _ => []) (dupCfg (some .toRev) sInp sB sRev [])
      (dupCfg (some .toInpCopy) [] sB (sInp.reverse ++ sRev) [])
      (sInp.length + 1) (sInp.length + 1) [] := by
  induction sInp generalizing sRev with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : dupMachine.Run (fun _ => []) (dupCfg (some .toRev) (b :: bs) sB sRev [])
        (dupCfg (some .toRev) bs sB (b :: sRev) []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sRev))

private theorem dup_toInpCopy_run (sRev sInp sB sCopy : Bits) :
    dupMachine.Run (fun _ => []) (dupCfg (some .toInpCopy) sInp sB sRev sCopy)
      (dupCfg (some .copyToRev) (sRev.reverse ++ sInp) sB [] (sRev.reverse ++ sCopy))
      (sRev.length + 1) (sRev.length + 1) [] := by
  induction sRev generalizing sInp sCopy with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : dupMachine.Run (fun _ => []) (dupCfg (some .toInpCopy) sInp sB (b :: bs) sCopy)
        (dupCfg (some .toInpCopy) (b :: sInp) sB bs (b :: sCopy)) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sInp) (b :: sCopy))

private theorem dup_copyToRev_run (sCopy sInp sB sRev : Bits) :
    dupMachine.Run (fun _ => []) (dupCfg (some .copyToRev) sInp sB sRev sCopy)
      (dupCfg (some .frameZ) (false :: sInp) sB (sCopy.reverse ++ sRev) [])
      (sCopy.length + 1) (sCopy.length + 1) [] := by
  induction sCopy generalizing sRev with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : dupMachine.Run (fun _ => []) (dupCfg (some .copyToRev) sInp sB sRev (b :: bs))
        (dupCfg (some .copyToRev) sInp sB (b :: sRev) bs) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using hstep.trans (ih (b :: sRev))

private theorem dup_frameZ_run (sRev sInp sB : Bits) :
    dupMachine.Run (fun _ => []) (dupCfg (some .frameZ) sInp sB sRev [])
      (dupCfg (some .pushB) ((sRev.reverse.flatMap fun b => [true, b]) ++ sInp) sB [] [])
      (sRev.length + 1) (sRev.length + 1) [] := by
  induction sRev generalizing sInp with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.flatMap_nil, List.nil_append]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : dupMachine.Run (fun _ => []) (dupCfg (some .frameZ) sInp sB (b :: bs) [])
        (dupCfg (some .frameZ) (true :: b :: sInp) sB bs []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
    have hrec := ih (true :: b :: sInp)
    have hfm : ((b :: bs).reverse.flatMap fun c => [true, c]) ++ sInp =
        (bs.reverse.flatMap fun c => [true, c]) ++ true :: b :: sInp := by
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
    rw [hfm]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

private theorem dup_fail_run (sInp sB : Bits) :
    ∃ k, k ≤ sInp.length + sB.length + 3 ∧
      dupMachine.Run (fun _ => []) (dupCfg (some .failInp) sInp sB [] [])
        (dupCfg (some .halt) [] [] [] []) k k [] := by
  have h1 := dup_clear_run .inp .failInp .failB rfl (dupStore sInp sB [] [])
  have h1' : Function.update (dupStore sInp sB [] []) .inp [] = dupStore [] sB [] [] := by
    apply dupStore_ext <;> rfl
  rw [h1'] at h1
  have h2 := dup_clear_run .bStk .failB .halt rfl (dupStore [] sB [] [])
  have h2' : Function.update (dupStore [] sB [] []) .bStk [] = dupStore [] [] [] [] := by
    apply dupStore_ext <;> rfl
  rw [h2'] at h2
  exact ⟨_, by simp only [dupStore]; omega, h1.trans h2⟩

private theorem purePoly_dupFramePost : PurePoly dupFramePostFn := by
  refine ⟨{
    machine := dupMachine
    noQueries := fun _ => rfl
    time := Polynomial.C 5 * Polynomial.X + Polynomial.C 12
    computes := fun w => by
      have hinit : dupMachine.initial w = dupCfg (some .readHeader) w [] [] [] := by
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · rw [OracleTM2.initial, initList_stk]
          apply dupStore_ext <;> simp [pointStack, dupMachine, dupCfg, dupStore]
      have hhalt : ∀ out, dupMachine.Run (fun _ => []) (dupCfg (some .halt) out [] [] [])
          (dupMachine.final out) 1 1 [] := fun out => by
        have hfin : dupMachine.final out = dupCfg none out [] [] [] := by
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · rw [OracleTM2.final, haltList_stk]
            apply dupStore_ext <;> simp [pointStack, dupMachine, dupCfg, dupStore]
        rw [hfin]; exact OracleTM2.Run.ordinary rfl rfl (.refl _)
      rw [hinit]
      match w with
      | true :: b :: false :: z =>
        have h1 : dupMachine.Run (fun _ => [])
            (dupCfg (some .readHeader) (true :: b :: false :: z) [] [] [])
            (dupCfg (some .toRev) z [b] [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
            List.head?_cons, List.tail_cons, Function.update_self, Function.update_of_ne,
            ne_eq, reduceCtorEq, not_false_eq_true, Option.isSome_some, Option.getD_some,
            beq_self_eq_true, cond_true]
          congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
        have h2 := dup_toRev_run z [b] []
        simp only [List.append_nil] at h2
        have h3 := dup_toInpCopy_run z.reverse [] [b] []
        simp only [List.reverse_reverse, List.append_nil] at h3
        have h4 := dup_copyToRev_run z z [b] []
        simp only [List.append_nil] at h4
        have h5 := dup_frameZ_run z.reverse (false :: z) [b]
        simp only [List.reverse_reverse] at h5
        have h6 : dupMachine.Run (fun _ => [])
            (dupCfg (some .pushB) ((z.flatMap fun c => [true, c]) ++ false :: z) [b] [] [])
            (dupCfg (some .halt) (b :: (z.flatMap fun c => [true, c]) ++ false :: z) [] [] [])
            1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
            List.head?_cons, List.tail_cons, Option.getD_some]
          congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
        have hfm : b :: (z.flatMap fun c => [true, c]) ++ false :: z =
            dupFramePostFn (true :: b :: false :: z) := by
          have := frame_append_eq z []
          simp only [List.append_nil, BitEncoding.frame] at this
          simp [dupFramePostFn, this, List.append_assoc]
        rw [hfm] at h6
        have htot := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans
          (hhalt (dupFramePostFn (true :: b :: false :: z)))
        refine ⟨_, _, _, htot, ?_⟩
        simp only [List.length_reverse, List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      | [] =>
        have h1 : dupMachine.Run (fun _ => []) (dupCfg (some .readHeader) [] [] [] [])
            (dupCfg (some .failInp) [] [] [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
            List.head?_nil, List.tail_nil, beq_iff_eq, cond_false]
          congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
        obtain ⟨k, hk, hfail⟩ := dup_fail_run [] []
        exact ⟨_, _, _, (h1.trans hfail).trans (hhalt []), by simp at hk ⊢; omega⟩
      | false :: rest =>
        have h1 : dupMachine.Run (fun _ => []) (dupCfg (some .readHeader) (false :: rest) [] [] [])
            (dupCfg (some .failInp) rest [] [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
            List.head?_cons, List.tail_cons, beq_iff_eq, Option.some.injEq,
            Bool.false_eq_true, cond_false]
          congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
        obtain ⟨k, hk, hfail⟩ := dup_fail_run rest []
        refine ⟨_, _, _, (h1.trans hfail).trans (hhalt []), ?_⟩
        simp only [List.length_nil, List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] at hk ⊢
        omega
      | [true] =>
        have h1 : dupMachine.Run (fun _ => []) (dupCfg (some .readHeader) [true] [] [] [])
            (dupCfg (some .failInp) [] [] [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
            List.head?_cons, List.tail_cons, Function.update_self, List.head?_nil, List.tail_nil,
            beq_self_eq_true, Option.isSome_none, cond_true, cond_false]
          congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
        obtain ⟨k, hk, hfail⟩ := dup_fail_run [] []
        exact ⟨_, _, _, (h1.trans hfail).trans (hhalt []), by simp at hk ⊢; omega⟩
      | [true, b] =>
        have h1 : dupMachine.Run (fun _ => []) (dupCfg (some .readHeader) [true, b] [] [] [])
            (dupCfg (some .failInp) [] [b] [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
            List.head?_cons, List.tail_cons, Function.update_self, Function.update_of_ne,
            ne_eq, reduceCtorEq, not_false_eq_true, List.head?_nil, List.tail_nil,
            beq_self_eq_true, Option.isSome_some, Option.getD_some, beq_iff_eq,
            cond_true, cond_false]
          congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
        obtain ⟨k, hk, hfail⟩ := dup_fail_run [] [b]
        exact ⟨_, _, _, (h1.trans hfail).trans (hhalt []), by simp at hk ⊢; omega⟩
      | true :: b :: true :: rest =>
        have h1 : dupMachine.Run (fun _ => [])
            (dupCfg (some .readHeader) (true :: b :: true :: rest) [] [] [])
            (dupCfg (some .failInp) rest [b] [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, dupMachine, dupProgram, stepAux, dupCfg, dupStore,
            List.head?_cons, List.tail_cons, Function.update_self, Function.update_of_ne,
            ne_eq, reduceCtorEq, not_false_eq_true, beq_self_eq_true, Option.isSome_some,
            Option.getD_some, beq_iff_eq, Option.some.injEq, Bool.true_eq_false,
            cond_true, cond_false]
          congr 1; apply PlanarHom.OracleSubstitution.cfg_ext; rfl; rfl; apply dupStore_ext <;> rfl
        obtain ⟨k, hk, hfail⟩ := dup_fail_run rest [b]
        refine ⟨_, _, _, (h1.trans hfail).trans (hhalt []), ?_⟩
        simp only [List.length_nil, List.length_cons, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hk ⊢
        omega
  }⟩

/-! ### Section 6: Theorem 2 (`inNPO_exists_exp_verifier`) -/

/-- Branch predicate checking whether `z = pairCode x w` with `w.length ≤ p.eval x.length`. -/
def witnessLenBranch (p : Polynomial ℕ) (z : Bits) : Bool :=
  match parsePair z with
  | some (x, w) => decide (w.length ≤ p.eval x.length)
  | none => false

private theorem purePoly_witnessLenBranch (p : Polynomial ℕ) :
    PurePoly (fun z => [witnessLenBranch p z]) := by
  have h1 : PurePoly (fun z => List.replicate (p.eval (extractX z).length) true) :=
    PurePoly.comp purePoly_extractX (purePoly_unaryPolyEval p)
  refine PurePoly.congr
    (PurePoly.comp (PurePoly.pair h1 purePoly_id) purePoly_checkPairLenLe) (fun z => ?_)
  dsimp [Function.comp, checkPairLenLeFn, witnessLenBranch]
  rw [BitEncoding.unframe_frame_append]
  cases hp : parsePair z with
  | none => simp [hp]
  | some pair =>
    simp [extractX, hp]

private theorem purePoly_witnessLenCondPre (p : Polynomial ℕ) :
    PurePoly (fun z => witnessLenBranch p z :: BitEncoding.frame z ++ z) := by
  refine PurePoly.congr
    (PurePoly.comp (PurePoly.pair (purePoly_witnessLenBranch p) purePoly_id) purePoly_dupFramePost)
    (fun z => ?_)
  simp [Function.comp, BitEncoding.frame, dupFramePostFn]

/-- Normal form for `NP^A`: every `L ∈ NP^A` admits an exponent `e ≥ 1` and a
polynomial-time oracle verifier `V ∈ FP^A` with witness bound `|w| ≤ (|x| + 2)^e`. -/
theorem inNPO_exists_exp_verifier {A : Oracle} {L : Set Bits} (hL : InNPO A L) :
    ∃ (e : ℕ) (V : Bits → Bool),
      1 ≤ e ∧
      InFPO A (fun z => [V z]) ∧
      ∀ x, x ∈ L ↔ ∃ w : Bits, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true := by
  obtain ⟨p, V, hV, hspec⟩ := hL
  obtain ⟨e, he, hpe⟩ := poly_le_pow_add_two p
  let V' : Bits → Bool := fun z =>
    match parsePair z with
    | some (x, w) => decide (w.length ≤ p.eval x.length) && V z
    | none => false
  refine ⟨e, V', he, ?_, ?_⟩
  · have hq := InFPO.condQuery (A := A) (g := fun z => [V z])
      (branch := witnessLenBranch p)
      (mkQuery := id)
      (onQuery := fun ans _ => ans)
      (onSkip := fun _ => [false])
      (purePoly_witnessLenCondPre p) hV (purePoly_condPost true)
    refine inFPO_of_fp_eq (fun z => ?_) hq
    cases hp : parsePair z with
    | none => simp [V', witnessLenBranch, hp]
    | some pair =>
      rcases pair with ⟨x, w⟩
      by_cases hle : w.length ≤ p.eval x.length <;> simp [V', witnessLenBranch, hp, hle]
  · intro x
    rw [hspec x]
    constructor
    · rintro ⟨w, hw, hVw⟩
      refine ⟨w, le_trans hw (hpe x.length), ?_⟩
      simp [V', hw, hVw]
    · rintro ⟨w, _, hV'w⟩
      simp only [V', parsePair_pairCode, Bool.and_eq_true, decide_eq_true_eq] at hV'w
      exact ⟨w, hV'w.1, hV'w.2⟩

end Mathproof.FortnowGrochow
