module

public import Canonization.Basic
public import Canonization.OutputBounds
public import Canonization.Encodings
public import PlanarHom.StackTransfer
public import PlanarHom.RelationalStackTransfer

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Bounded Shortlex Prefix Search Machine (Step 4 of Theorem 2.1)

This file defines the pure mathematical specification of bounded shortlex prefix search
(`findMinLenAux`, `greedyCompleteAux`, `greedyShortlexFn`) and implements it as a
concrete finite-control bit-costed `OracleTM2` (`greedyShortlexMachine`) running in
`O((|x| + 1)^2)` charged time with oracle `fun q => [dec q]`.

Main results:
- `turingReduces_greedyShortlex`: `TuringReduces (greedyShortlexFn dec) (fun q => [dec q])`
- `inFPO_greedyShortlex`: `InFPO A (fun q => [dec q]) → InFPO A (greedyShortlexFn dec)`
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition

/-! ### Section 1: Pure Specification of Bounded Shortlex Prefix Search -/

/-- Find the least `m` in `k, k+1, ..., k + rem` such that `dec (prefixQuery x m []) = true`,
returning `none` if none holds. -/
def findMinLenAux (dec : Bits → Bool) (x : Bits) : ℕ → ℕ → Option ℕ
  | k, 0 => if dec (prefixQuery x k []) then some k else none
  | k, rem + 1 => if dec (prefixQuery x k []) then some k else findMinLenAux dec x (k + 1) rem

/-- Greedy prefix completion: starting from `p` (of length `j`), perform `rem` steps
testing `dec (prefixQuery x m (p ++ [false]))`, appending `false` if true else `true`. -/
def greedyCompleteAux (dec : Bits → Bool) (x : Bits) (m : ℕ) : ℕ → Bits → Bits
  | 0, p => p
  | rem + 1, p =>
      let b := !(dec (prefixQuery x m (p ++ [false])))
      greedyCompleteAux dec x m rem (p ++ [b])

/-- Complete bounded shortlex search using a prefix-feasibility oracle `dec`. -/
def greedyShortlexFn (dec : Bits → Bool) (x : Bits) : Bits :=
  match findMinLenAux dec x 0 x.length with
  | some m => greedyCompleteAux dec x m m []
  | none => x

/-! ### Section 2: Concrete Finite-Control `OracleTM2` -/

/-- Stacks of the greedy shortlex prefix-search machine. -/
inductive GSStack
  | io | xSave | hdrRev | mStk | rem | pStk | tmp | query | ans
  deriving DecidableEq, Fintype

/-- Control labels of the greedy shortlex prefix-search machine. -/
inductive GSLabel
  | init1 | init2 | initPush0 | init3
  | p1Push0 | p1CopyM | p1RestM | p1CopyHdr | p1RestHdr | p1Query | p1ClearQ | p1CheckAns | p1DecRem
  | failClearHdr | failClearM | failOutX
  | p2InitClearRem | p2InitClearX | p2InitCopyM | p2InitRestM
  | p2Loop | p2CopyP | p2RestP | p2Push0 | p2CopyM | p2RestM | p2CopyHdr | p2RestHdr
  | p2Query | p2ClearQ | p2CheckAns
  | p2DoneClearHdr | p2DoneClearM | p2DoneOutP
  | haltLbl
  deriving DecidableEq, Fintype

abbrev GSStmt := Stmt (fun _ : GSStack => Bool) GSLabel (Unit × Option Bool)

/-- Finite-control program for bounded shortlex prefix search. -/
def gsProgram : GSLabel → GSStmt
  -- Phase 0: save `x.reverse` in `xSave`, `1^{|x|}` in `rem`, and `(1^{|x|} 0 x).reverse` in `hdrRev`
  | .init1 => transfer₂Stmt .io .xSave .rem id id (fun _ => true) .init1 .init2
  | .init2 => transfer₂Stmt .xSave .io .hdrRev id id (fun _ => true) .init2 .initPush0
  | .initPush0 => .push .hdrRev (fun _ => false) (.goto (fun _ => .init3))
  | .init3 => transfer₂Stmt .io .xSave .hdrRev id id id .init3 .p1Push0
  -- Phase 1: find least `k ∈ {0, ..., |x|}` with `dec (prefixQuery x k []) = true`
  | .p1Push0 => .push .query (fun _ => false) (.goto (fun _ => .p1CopyM))
  | .p1CopyM => transfer₂Stmt .mStk .tmp .query id id id .p1CopyM .p1RestM
  | .p1RestM => transferStmt .tmp .mStk id id .p1RestM .p1CopyHdr
  | .p1CopyHdr => transfer₂Stmt .hdrRev .tmp .query id id id .p1CopyHdr .p1RestHdr
  | .p1RestHdr => transferStmt .tmp .hdrRev id id .p1RestHdr .p1Query
  | .p1Query => .goto (fun _ => .p1ClearQ)
  | .p1ClearQ => clearStmt .query .p1ClearQ .p1CheckAns
  | .p1CheckAns =>
      .pop .ans (fun v a => (v.1, a))
        (.branch (fun v => v.2.getD false)
          (.load (fun v => (v.1, none)) (.goto (fun _ => .p2InitClearRem)))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .p1DecRem))))
  | .p1DecRem =>
      .pop .rem (fun v a => (v.1, a))
        (.branch (fun v => v.2.isSome)
          (.push .mStk (fun _ => true)
            (.load (fun v => (v.1, none)) (.goto (fun _ => .p1Push0))))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .failClearHdr))))
  -- Failure branch (`findMinLenAux = none`): clear scratch stacks and output `x`
  | .failClearHdr => clearStmt .hdrRev .failClearHdr .failClearM
  | .failClearM => clearStmt .mStk .failClearM .failOutX
  | .failOutX => transferStmt .xSave .io id id .failOutX .haltLbl
  -- Transition to Phase 2: clear `rem` and `xSave`, copy `mStk` into `rem`
  | .p2InitClearRem => clearStmt .rem .p2InitClearRem .p2InitClearX
  | .p2InitClearX => clearStmt .xSave .p2InitClearX .p2InitCopyM
  | .p2InitCopyM => transfer₂Stmt .mStk .tmp .rem id id id .p2InitCopyM .p2InitRestM
  | .p2InitRestM => transferStmt .tmp .mStk id id .p2InitRestM .p2Loop
  -- Phase 2: greedy prefix completion for `m` steps
  | .p2Loop =>
      .pop .rem (fun v a => (v.1, a))
        (.branch (fun v => v.2.isSome)
          (.push .query (fun _ => false)
            (.load (fun v => (v.1, none)) (.goto (fun _ => .p2CopyP))))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .p2DoneClearHdr))))
  | .p2CopyP => transfer₂Stmt .pStk .tmp .query id id id .p2CopyP .p2RestP
  | .p2RestP => transferStmt .tmp .pStk id id .p2RestP .p2Push0
  | .p2Push0 => .push .query (fun _ => false) (.goto (fun _ => .p2CopyM))
  | .p2CopyM => transfer₂Stmt .mStk .tmp .query id id id .p2CopyM .p2RestM
  | .p2RestM => transferStmt .tmp .mStk id id .p2RestM .p2CopyHdr
  | .p2CopyHdr => transfer₂Stmt .hdrRev .tmp .query id id id .p2CopyHdr .p2RestHdr
  | .p2RestHdr => transferStmt .tmp .hdrRev id id .p2RestHdr .p2Query
  | .p2Query => .goto (fun _ => .p2ClearQ)
  | .p2ClearQ => clearStmt .query .p2ClearQ .p2CheckAns
  | .p2CheckAns =>
      .pop .ans (fun v a => (v.1, a))
        (.push .pStk (fun v => !(v.2.getD false))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .p2Loop))))
  -- Phase 2 completion: clear scratch stacks and output `p`
  | .p2DoneClearHdr => clearStmt .hdrRev .p2DoneClearHdr .p2DoneClearM
  | .p2DoneClearM => clearStmt .mStk .p2DoneClearM .p2DoneOutP
  | .p2DoneOutP => transferStmt .pStk .io id id .p2DoneOutP .haltLbl
  | .haltLbl => .halt

/-- Oracle request labels of `greedyShortlexMachine`. -/
def gsRequest : GSLabel → Option GSLabel
  | .p1Query => some .p1ClearQ
  | .p2Query => some .p2ClearQ
  | _ => none

/-- Concrete finite-control `OracleTM2` implementing bounded shortlex prefix search. -/
def greedyShortlexMachine : OracleTM2 where
  core := {
    tm := {
      K := GSStack
      k₀ := .io
      k₁ := .io
      Γ := fun _ => Bool
      Λ := GSLabel
      main := .init1
      σ := Unit × Option Bool
      initialState := ((), none)
      Γk₀Fin := inferInstance
      m := gsProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .query
  answerStack := .ans
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := gsRequest

/-! ### Section 3: Execution Helpers and Store Lemmas -/

private def mkStore (io xSave hdrRev mStk rem pStk tmp query ans : Bits) : GSStack → Bits
  | .io => io
  | .xSave => xSave
  | .hdrRev => hdrRev
  | .mStk => mStk
  | .rem => rem
  | .pStk => pStk
  | .tmp => tmp
  | .query => query
  | .ans => ans

private def mkCfg (l : Option GSLabel) (r : Option Bool)
    (io xSave hdrRev mStk rem pStk tmp query ans : Bits) : greedyShortlexMachine.Cfg :=
  ⟨l, ((), r), mkStore io xSave hdrRev mStk rem pStk tmp query ans⟩

/-- Exact-cost reachability in `greedyShortlexMachine` with bit-oracle `fun q => [dec q]`. -/
private def GSRun (dec : Bits → Bool) (c d : greedyShortlexMachine.Cfg) (cost : ℕ) : Prop :=
  ∃ steps qs, greedyShortlexMachine.Run (fun q => [dec q]) c d steps cost qs

/-- Upper-bounded-cost reachability in `greedyShortlexMachine`. -/
private def GSRunLe (dec : Bits → Bool) (c d : greedyShortlexMachine.Cfg) (bound : ℕ) : Prop :=
  ∃ cost, GSRun dec c d cost ∧ cost ≤ bound

private theorem GSRun.trans {dec : Bits → Bool} {c d e : greedyShortlexMachine.Cfg} {n t : ℕ}
    (h1 : GSRun dec c d n) (h2 : GSRun dec d e t) : GSRun dec c e (n + t) := by
  obtain ⟨s1, qs1, r1⟩ := h1
  obtain ⟨s2, qs2, r2⟩ := h2
  exact ⟨s1 + s2, qs1 ++ qs2, r1.trans r2⟩

private theorem GSRunLe.of_run {dec : Bits → Bool} {c d : greedyShortlexMachine.Cfg} {n : ℕ}
    (h : GSRun dec c d n) : GSRunLe dec c d n :=
  ⟨n, h, le_refl n⟩

private theorem GSRunLe.mono {dec : Bits → Bool} {c d : greedyShortlexMachine.Cfg} {b1 b2 : ℕ}
    (h : GSRunLe dec c d b1) (hle : b1 ≤ b2) : GSRunLe dec c d b2 := by
  obtain ⟨cost, hr, hc⟩ := h
  exact ⟨cost, hr, hc.trans hle⟩

private theorem GSRunLe.trans {dec : Bits → Bool} {c d e : greedyShortlexMachine.Cfg} {b1 b2 : ℕ}
    (h1 : GSRunLe dec c d b1) (h2 : GSRunLe dec d e b2) : GSRunLe dec c e (b1 + b2) := by
  obtain ⟨c1, hr1, hc1⟩ := h1
  obtain ⟨c2, hr2, hc2⟩ := h2
  exact ⟨c1 + c2, hr1.trans hr2, Nat.add_le_add hc1 hc2⟩

private theorem gs_step (dec : Bits → Bool) (l : GSLabel) (hl : gsRequest l = none)
    (v : Unit × Option Bool) (S : GSStack → Bits) :
    GSRun dec ⟨some l, v, S⟩ (stepAux (gsProgram l) v S) 1 := by
  refine ⟨1, [], OracleTM2.Run.ordinary ?_ ?_ (OracleTM2.Run.refl _)⟩
  · simp [OracleTM2.continuation, greedyShortlexMachine, hl]
  · rfl

private theorem gs_query (dec : Bits → Bool) (l next : GSLabel) (hl : gsRequest l = some next)
    (v : Unit × Option Bool) (S : GSStack → Bits) :
    GSRun dec ⟨some l, v, S⟩
      ⟨some next, v, Function.update S .ans [dec (S .query)]⟩
      (2 + (S .query).length) := by
  have hq : greedyShortlexMachine.continuation ⟨some l, v, S⟩ = some next := by
    simp [OracleTM2.continuation, greedyShortlexMachine, hl]
  have hw : greedyShortlexMachine.queryWord ⟨some l, v, S⟩ = S .query := by
    simp [OracleTM2.queryWord, greedyShortlexMachine]
  have ha : greedyShortlexMachine.answerCfg (fun q => [dec q]) ⟨some l, v, S⟩ next =
      ⟨some next, v, Function.update S .ans [dec (S .query)]⟩ := by
    simp only [OracleTM2.answerCfg, hw]
    rfl
  refine ⟨1, [(S .query, [dec (S .query)])], ?_⟩
  have hr := OracleTM2.Run.query (m := greedyShortlexMachine) (oracle := fun q => [dec q])
    next hq (OracleTM2.Run.refl _)
  rw [ha, hw] at hr
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

private theorem gs_transfer (dec : Bits → Bool) (i j : GSStack) (hij : i ≠ j)
    (decode : Bool → Bool) (loop next : GSLabel)
    (hprog : gsProgram loop = transferStmt i j id decode loop next)
    (hreq : gsRequest loop = none) (r : Option Bool) (S : GSStack → Bits) :
    GSRun dec ⟨some loop, ((), r), S⟩
      ⟨some next, ((), none), transferStore i j decode S⟩
      ((S i).length + 1) := by
  have h := transfer_rel (GSRun dec) (fun h1 h2 => h1.trans h2)
    i j hij id decode loop next
    (fun v r' S' => by rw [← hprog]; exact gs_step dec loop hreq (v, r') S')
    () r S
  simpa [Function.comp_id] using h

private theorem gs_transfer₂ (dec : Bits → Bool) (i j k : GSStack)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (decode₁ decode₂ : Bool → Bool) (loop next : GSLabel)
    (hprog : gsProgram loop = transfer₂Stmt i j k id decode₁ decode₂ loop next)
    (hreq : gsRequest loop = none) (r : Option Bool) (S : GSStack → Bits) :
    GSRun dec ⟨some loop, ((), r), S⟩
      ⟨some next, ((), none), transfer₂Store i j k decode₁ decode₂ S⟩
      ((S i).length + 1) := by
  have h := transfer₂_rel (GSRun dec) (fun h1 h2 => h1.trans h2)
    i j k hij hik hjk id decode₁ decode₂ loop next
    (fun v r' S' => by rw [← hprog]; exact gs_step dec loop hreq (v, r') S')
    () r S
  simpa [Function.comp_id] using h

private theorem gs_clear (dec : Bits → Bool) (i : GSStack) (loop next : GSLabel)
    (hprog : gsProgram loop = clearStmt i loop next)
    (hreq : gsRequest loop = none) (r : Option Bool) (S : GSStack → Bits) :
    GSRun dec ⟨some loop, ((), r), S⟩
      ⟨some next, ((), none), Function.update S i []⟩
      ((S i).length + 1) :=
  clear_rel (GSRun dec) (fun h1 h2 => h1.trans h2) i loop next
    (fun v r' S' => by rw [← hprog]; exact gs_step dec loop hreq (v, r') S')
    () r S

private theorem hdrRev_eq (x : Bits) :
    x.reverse ++ false :: List.replicate x.length true = (unary x.length ++ x).reverse := by
  simp [unary, List.reverse_append, List.append_assoc]

/-! ### Section 4: Phase-by-Phase Correctness and Cost Bounds -/

/-- Phase 0: initialization from `initial x` to the entry of Phase 1. -/
private theorem phase0_run (dec : Bits → Bool) (x : Bits) :
    GSRun dec
      (greedyShortlexMachine.initial x)
      (mkCfg (some .p1Push0) none [] x.reverse (unary x.length ++ x).reverse
        (List.replicate 0 true) (List.replicate x.length true) [] [] [] [])
      (3 * x.length + 4) := by
  have hinit : greedyShortlexMachine.initial x =
      mkCfg (some .init1) none x [] [] [] [] [] [] [] [] := by
    simp only [OracleTM2.initial, Turing.initList, greedyShortlexMachine, mkCfg,
      Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    congr 1
    funext s; cases s <;> rfl
  rw [hinit]
  have h1 := gs_transfer₂ dec .io .xSave .rem (by decide) (by decide) (by decide)
    id (fun _ => true) .init1 .init2 rfl rfl none
    (mkStore x [] [] [] [] [] [] [] [])
  have hs1 : transfer₂Store .io .xSave .rem id (fun _ => true)
      (mkStore x [] [] [] [] [] [] [] []) =
      mkStore [] x.reverse [] [] (List.replicate x.length true) [] [] [] [] := by
    funext s; cases s <;> simp [mkStore, transfer₂Store, transferStore]
  rw [hs1] at h1
  have h2 := gs_transfer₂ dec .xSave .io .hdrRev (by decide) (by decide) (by decide)
    id (fun _ => true) .init2 .initPush0 rfl rfl none
    (mkStore [] x.reverse [] [] (List.replicate x.length true) [] [] [] [])
  have hs2 : transfer₂Store .xSave .io .hdrRev id (fun _ => true)
      (mkStore [] x.reverse [] [] (List.replicate x.length true) [] [] [] []) =
      mkStore x [] (List.replicate x.length true) [] (List.replicate x.length true) [] [] [] [] := by
    funext s; cases s <;> simp [mkStore, transfer₂Store, transferStore]
  rw [hs2] at h2
  have h3 := gs_step dec .initPush0 rfl ((), none)
    (mkStore x [] (List.replicate x.length true) [] (List.replicate x.length true) [] [] [] [])
  have hs3 : stepAux (gsProgram .initPush0) ((), none)
      (mkStore x [] (List.replicate x.length true) [] (List.replicate x.length true) [] [] [] []) =
      mkCfg (some .init3) none x [] (false :: List.replicate x.length true) []
        (List.replicate x.length true) [] [] [] [] := by
    simp only [gsProgram, stepAux, mkCfg]
    congr 1
    funext s; cases s <;> simp [mkStore]
  rw [hs3] at h3
  have h4 := gs_transfer₂ dec .io .xSave .hdrRev (by decide) (by decide) (by decide)
    id id .init3 .p1Push0 rfl rfl none
    (mkStore x [] (false :: List.replicate x.length true) [] (List.replicate x.length true) [] [] [] [])
  have hs4 : transfer₂Store .io .xSave .hdrRev id id
      (mkStore x [] (false :: List.replicate x.length true) [] (List.replicate x.length true) [] [] [] []) =
      mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate 0 true) (List.replicate x.length true) [] [] [] [] := by
    funext s; cases s <;> simp [mkStore, transfer₂Store, transferStore, hdrRev_eq]
  rw [hs4] at h4
  have htot := ((h1.trans h2).trans h3).trans h4
  simp only [mkStore, List.length_reverse] at htot
  have hcost : x.length + 1 + (x.length + 1) + 1 + (x.length + 1) = 3 * x.length + 4 := by omega
  rw [hcost] at htot
  exact htot

/-- Failure branch cleanup (`findMinLenAux = none`): outputs `x` and halts. -/
private theorem fail_cleanup_run (dec : Bits → Bool) (x : Bits) (k : ℕ) (hk : k ≤ x.length) :
    GSRunLe dec
      (mkCfg (some .failClearHdr) none [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) [] [] [] [] [])
      (greedyShortlexMachine.final x)
      (4 * x.length + 5) := by
  have h1 := gs_clear dec .hdrRev .failClearHdr .failClearM rfl rfl none
    (mkStore [] x.reverse (unary x.length ++ x).reverse (List.replicate k true) [] [] [] [] [])
  have hs1 : Function.update
      (mkStore [] x.reverse (unary x.length ++ x).reverse (List.replicate k true) [] [] [] [] [])
      .hdrRev [] =
      mkStore [] x.reverse [] (List.replicate k true) [] [] [] [] [] := by
    funext s; cases s <;> simp [mkStore]
  rw [hs1] at h1
  have h2 := gs_clear dec .mStk .failClearM .failOutX rfl rfl none
    (mkStore [] x.reverse [] (List.replicate k true) [] [] [] [] [])
  have hs2 : Function.update
      (mkStore [] x.reverse [] (List.replicate k true) [] [] [] [] []) .mStk [] =
      mkStore [] x.reverse [] [] [] [] [] [] [] := by
    funext s; cases s <;> simp [mkStore]
  rw [hs2] at h2
  have h3 := gs_transfer dec .xSave .io (by decide) id .failOutX .haltLbl rfl rfl none
    (mkStore [] x.reverse [] [] [] [] [] [] [])
  have hs3 : transferStore .xSave .io id (mkStore [] x.reverse [] [] [] [] [] [] []) =
      mkStore x [] [] [] [] [] [] [] [] := by
    funext s; cases s <;> simp [mkStore, transferStore]
  rw [hs3] at h3
  have h4 := gs_step dec .haltLbl rfl ((), none) (mkStore x [] [] [] [] [] [] [] [])
  have hs4 : stepAux (gsProgram .haltLbl) ((), none) (mkStore x [] [] [] [] [] [] [] []) =
      greedyShortlexMachine.final x := by
    simp only [gsProgram, stepAux, OracleTM2.final, Turing.haltList, greedyShortlexMachine,
      Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    congr 1
    funext s; cases s <;> rfl
  rw [hs4] at h4
  refine ⟨_, ((h1.trans h2).trans h3).trans h4, ?_⟩
  simp [mkStore]
  omega

/-- Phase 1 → Phase 2 transition: clears `rem` and `xSave`, copies `mStk` into `rem`. -/
private theorem p2Init_run (dec : Bits → Bool) (x : Bits) (m r : ℕ)
    (hm : m ≤ x.length) (hr : r ≤ x.length) :
    GSRunLe dec
      (mkCfg (some .p2InitClearRem) none [] x.reverse (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) [] [] [] [])
      (mkCfg (some .p2Loop) none [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate m true) [] [] [] [])
      (4 * x.length + 4) := by
  have h1 := gs_clear dec .rem .p2InitClearRem .p2InitClearX rfl rfl none
    (mkStore [] x.reverse (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) [] [] [] [])
  have hs1 : Function.update
      (mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) [] [] [] []) .rem [] =
      mkStore [] x.reverse (unary x.length ++ x).reverse (List.replicate m true) [] [] [] [] [] := by
    funext s; cases s <;> simp [mkStore]
  rw [hs1] at h1
  have h2 := gs_clear dec .xSave .p2InitClearX .p2InitCopyM rfl rfl none
    (mkStore [] x.reverse (unary x.length ++ x).reverse (List.replicate m true) [] [] [] [] [])
  have hs2 : Function.update
      (mkStore [] x.reverse (unary x.length ++ x).reverse (List.replicate m true) [] [] [] [] [])
      .xSave [] =
      mkStore [] [] (unary x.length ++ x).reverse (List.replicate m true) [] [] [] [] [] := by
    funext s; cases s <;> simp [mkStore]
  rw [hs2] at h2
  have h3 := gs_transfer₂ dec .mStk .tmp .rem (by decide) (by decide) (by decide)
    id id .p2InitCopyM .p2InitRestM rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse (List.replicate m true) [] [] [] [] [])
  have hs3 : transfer₂Store .mStk .tmp .rem id id
      (mkStore [] [] (unary x.length ++ x).reverse (List.replicate m true) [] [] [] [] []) =
      mkStore [] [] (unary x.length ++ x).reverse [] (List.replicate m true) []
        (List.replicate m true) [] [] := by
    funext s; cases s <;> simp [mkStore, transfer₂Store, transferStore]
  rw [hs3] at h3
  have h4 := gs_transfer dec .tmp .mStk (by decide) id .p2InitRestM .p2Loop rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse [] (List.replicate m true) []
      (List.replicate m true) [] [])
  have hs4 : transferStore .tmp .mStk id
      (mkStore [] [] (unary x.length ++ x).reverse [] (List.replicate m true) []
        (List.replicate m true) [] []) =
      mkStore [] [] (unary x.length ++ x).reverse (List.replicate m true) (List.replicate m true)
        [] [] [] [] := by
    funext s; cases s <;> simp [mkStore, transferStore]
  rw [hs4] at h4
  refine ⟨_, ((h1.trans h2).trans h3).trans h4, ?_⟩
  simp [mkStore]
  omega

/-- Phase 2 completion cleanup: clears scratch stacks, outputs `p`, and halts. -/
private theorem p2Done_run (dec : Bits → Bool) (x : Bits) (m : ℕ) (p : Bits)
    (hm : m ≤ x.length) (hp : p.length ≤ x.length) :
    GSRunLe dec
      (mkCfg (some .p2DoneClearHdr) none [] [] (unary x.length ++ x).reverse
        (List.replicate m true) [] p.reverse [] [] [])
      (greedyShortlexMachine.final p)
      (4 * x.length + 5) := by
  have h1 := gs_clear dec .hdrRev .p2DoneClearHdr .p2DoneClearM rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse (List.replicate m true) [] p.reverse [] [] [])
  have hs1 : Function.update
      (mkStore [] [] (unary x.length ++ x).reverse (List.replicate m true) [] p.reverse [] [] [])
      .hdrRev [] =
      mkStore [] [] [] (List.replicate m true) [] p.reverse [] [] [] := by
    funext s; cases s <;> simp [mkStore]
  rw [hs1] at h1
  have h2 := gs_clear dec .mStk .p2DoneClearM .p2DoneOutP rfl rfl none
    (mkStore [] [] [] (List.replicate m true) [] p.reverse [] [] [])
  have hs2 : Function.update
      (mkStore [] [] [] (List.replicate m true) [] p.reverse [] [] []) .mStk [] =
      mkStore [] [] [] [] [] p.reverse [] [] [] := by
    funext s; cases s <;> simp [mkStore]
  rw [hs2] at h2
  have h3 := gs_transfer dec .pStk .io (by decide) id .p2DoneOutP .haltLbl rfl rfl none
    (mkStore [] [] [] [] [] p.reverse [] [] [])
  have hs3 : transferStore .pStk .io id
      (mkStore [] [] [] [] [] p.reverse [] [] []) =
      mkStore p [] [] [] [] [] [] [] [] := by
    funext s; cases s <;> simp [mkStore, transferStore]
  rw [hs3] at h3
  have h4 := gs_step dec .haltLbl rfl ((), none) (mkStore p [] [] [] [] [] [] [] [])
  have hs4 : stepAux (gsProgram .haltLbl) ((), none) (mkStore p [] [] [] [] [] [] [] []) =
      greedyShortlexMachine.final p := by
    simp only [gsProgram, stepAux, OracleTM2.final, Turing.haltList, greedyShortlexMachine,
      Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    congr 1
    funext s; cases s <;> rfl
  rw [hs4] at h4
  refine ⟨_, ((h1.trans h2).trans h3).trans h4, ?_⟩
  simp [mkStore]
  omega

/-- One greedy step of Phase 2: tests `dec (prefixQuery x m (p ++ [false]))` and appends the chosen bit. -/
private theorem phase2_step_run (dec : Bits → Bool) (x : Bits) (m r : ℕ) (p : Bits)
    (hm : m ≤ x.length) (hp : p.length + 1 ≤ x.length) :
    GSRunLe dec
      (mkCfg (some .p2Loop) none [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate (r + 1) true) p.reverse [] [] [])
      (mkCfg (some .p2Loop) none [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true)
        (p ++ [!(dec (prefixQuery x m (p ++ [false]))) ]).reverse [] [] [])
      (16 * x.length + 18) := by
  have h1 := gs_step dec .p2Loop rfl ((), none)
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate (r + 1) true) p.reverse [] [] [])
  have hs1 : stepAux (gsProgram .p2Loop) ((), none)
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate (r + 1) true) p.reverse [] [] []) =
      mkCfg (some .p2CopyP) none [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse [] [false] [] := by
    simp only [gsProgram, stepAux, mkCfg, mkStore, List.replicate_succ,
      List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
    congr 1
    funext s; cases s <;> simp [mkStore]
  rw [hs1] at h1
  have h2 := gs_transfer₂ dec .pStk .tmp .query (by decide) (by decide) (by decide)
    id id .p2CopyP .p2RestP rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) p.reverse [] [false] [])
  have hs2 : transfer₂Store .pStk .tmp .query id id
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse [] [false] []) =
      mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) [] p (p ++ [false]) [] := by
    funext s; cases s <;> simp [mkStore, transfer₂Store, transferStore]
  rw [hs2] at h2
  have h3 := gs_transfer dec .tmp .pStk (by decide) id .p2RestP .p2Push0 rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) [] p (p ++ [false]) [])
  have hs3 : transferStore .tmp .pStk id
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) [] p (p ++ [false]) []) =
      mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse [] (p ++ [false]) [] := by
    funext s; cases s <;> simp [mkStore, transferStore]
  rw [hs3] at h3
  have h4 := gs_step dec .p2Push0 rfl ((), none)
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) p.reverse [] (p ++ [false]) [])
  have hs4 : stepAux (gsProgram .p2Push0) ((), none)
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse [] (p ++ [false]) []) =
      mkCfg (some .p2CopyM) none [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse [] (false :: (p ++ [false])) [] := by
    simp only [gsProgram, stepAux, mkCfg]
    congr 1
    funext s; cases s <;> simp [mkStore]
  rw [hs4] at h4
  have h5 := gs_transfer₂ dec .mStk .tmp .query (by decide) (by decide) (by decide)
    id id .p2CopyM .p2RestM rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) p.reverse [] (false :: (p ++ [false])) [])
  have hs5 : transfer₂Store .mStk .tmp .query id id
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse [] (false :: (p ++ [false])) []) =
      mkStore [] [] (unary x.length ++ x).reverse
        [] (List.replicate r true) p.reverse (List.replicate m true)
        (unary m ++ (p ++ [false])) [] := by
    funext s; cases s <;> simp [mkStore, transfer₂Store, transferStore, unary, List.append_assoc]
  rw [hs5] at h5
  have h6 := gs_transfer dec .tmp .mStk (by decide) id .p2RestM .p2CopyHdr rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse
      [] (List.replicate r true) p.reverse (List.replicate m true)
      (unary m ++ (p ++ [false])) [])
  have hs6 : transferStore .tmp .mStk id
      (mkStore [] [] (unary x.length ++ x).reverse
        [] (List.replicate r true) p.reverse (List.replicate m true)
        (unary m ++ (p ++ [false])) []) =
      mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse []
        (unary m ++ (p ++ [false])) [] := by
    funext s; cases s <;> simp [mkStore, transferStore]
  rw [hs6] at h6
  have h7 := gs_transfer₂ dec .hdrRev .tmp .query (by decide) (by decide) (by decide)
    id id .p2CopyHdr .p2RestHdr rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) p.reverse []
      (unary m ++ (p ++ [false])) [])
  have hs7 : transfer₂Store .hdrRev .tmp .query id id
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse []
        (unary m ++ (p ++ [false])) []) =
      mkStore [] [] []
        (List.replicate m true) (List.replicate r true) p.reverse (unary x.length ++ x)
        (prefixQuery x m (p ++ [false])) [] := by
    funext s; cases s <;>
      simp [mkStore, transfer₂Store, transferStore, prefixQuery, header, List.append_assoc]
  rw [hs7] at h7
  have h8 := gs_transfer dec .tmp .hdrRev (by decide) id .p2RestHdr .p2Query rfl rfl none
    (mkStore [] [] []
      (List.replicate m true) (List.replicate r true) p.reverse (unary x.length ++ x)
      (prefixQuery x m (p ++ [false])) [])
  have hs8 : transferStore .tmp .hdrRev id
      (mkStore [] [] []
        (List.replicate m true) (List.replicate r true) p.reverse (unary x.length ++ x)
        (prefixQuery x m (p ++ [false])) []) =
      mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse []
        (prefixQuery x m (p ++ [false])) [] := by
    funext s; cases s <;> simp [mkStore, transferStore]
  rw [hs8] at h8
  have h9 := gs_query dec .p2Query .p2ClearQ rfl ((), none)
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) p.reverse []
      (prefixQuery x m (p ++ [false])) [])
  have hs9 : Function.update
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse []
        (prefixQuery x m (p ++ [false])) [])
      .ans [dec (prefixQuery x m (p ++ [false]))] =
      mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse []
        (prefixQuery x m (p ++ [false])) [dec (prefixQuery x m (p ++ [false]))] := by
    funext s; cases s <;> simp [mkStore]
  simp only [mkStore] at h9
  rw [hs9] at h9
  have h10 := gs_clear dec .query .p2ClearQ .p2CheckAns rfl rfl none
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) p.reverse []
      (prefixQuery x m (p ++ [false])) [dec (prefixQuery x m (p ++ [false]))])
  have hs10 : Function.update
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse []
        (prefixQuery x m (p ++ [false])) [dec (prefixQuery x m (p ++ [false]))])
      .query [] =
      mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse []
        [] [dec (prefixQuery x m (p ++ [false]))] := by
    funext s; cases s <;> simp [mkStore]
  rw [hs10] at h10
  have h11 := gs_step dec .p2CheckAns rfl ((), none)
    (mkStore [] [] (unary x.length ++ x).reverse
      (List.replicate m true) (List.replicate r true) p.reverse []
      [] [dec (prefixQuery x m (p ++ [false]))])
  have hs11 : stepAux (gsProgram .p2CheckAns) ((), none)
      (mkStore [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true) p.reverse []
        [] [dec (prefixQuery x m (p ++ [false]))]) =
      mkCfg (some .p2Loop) none [] [] (unary x.length ++ x).reverse
        (List.replicate m true) (List.replicate r true)
        (p ++ [!(dec (prefixQuery x m (p ++ [false]))) ]).reverse [] [] [] := by
    simp only [gsProgram, stepAux, mkCfg, mkStore, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append]
    congr 1
    funext s; cases s <;> simp [mkStore]
  rw [hs11] at h11
  refine ⟨_, (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11, ?_⟩
  simp [mkStore, prefixQuery_length]
  omega

/-- Full Phase 2 loop: computes `greedyCompleteAux dec x m r p` and halts. -/
private theorem phase2_run (dec : Bits → Bool) (x : Bits) (m : ℕ) (hm : m ≤ x.length) :
    ∀ (r : ℕ) (p : Bits), p.length + r ≤ m →
      GSRunLe dec
        (mkCfg (some .p2Loop) none [] [] (unary x.length ++ x).reverse
          (List.replicate m true) (List.replicate r true) p.reverse [] [] [])
        (greedyShortlexMachine.final (greedyCompleteAux dec x m r p))
        (r * (16 * x.length + 18) + (4 * x.length + 6)) := by
  intro r
  induction r with
  | zero =>
      intro p hpr
      have h1 := gs_step dec .p2Loop rfl ((), none)
        (mkStore [] [] (unary x.length ++ x).reverse
          (List.replicate m true) [] p.reverse [] [] [])
      have hs1 : stepAux (gsProgram .p2Loop) ((), none)
          (mkStore [] [] (unary x.length ++ x).reverse
            (List.replicate m true) [] p.reverse [] [] []) =
          mkCfg (some .p2DoneClearHdr) none [] [] (unary x.length ++ x).reverse
            (List.replicate m true) [] p.reverse [] [] [] := by
        simp only [gsProgram, stepAux, mkCfg, mkStore, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1
        funext s; cases s <;> simp [mkStore]
      rw [hs1] at h1
      have h2 := p2Done_run dec x m p hm (by omega)
      exact ((GSRunLe.of_run h1).trans h2).mono (by omega)
  | succ r ih =>
      intro p hpr
      have hstep := phase2_step_run dec x m r p hm (by omega)
      have hrest := ih (p ++ [!(dec (prefixQuery x m (p ++ [false]))) ]) (by simp; omega)
      exact (hstep.trans hrest).mono (by
        simp only [Nat.succ_mul]
        omega)

/-- One iteration of Phase 1 up to the oracle answer check. -/
private theorem phase1_probe_run (dec : Bits → Bool) (x : Bits) (k r : ℕ) (hk : k ≤ x.length) :
    GSRunLe dec
      (mkCfg (some .p1Push0) none [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] [] [] [])
      (mkCfg (some (if dec (prefixQuery x k []) then .p2InitClearRem else .p1DecRem)) none
        [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] [] [] [])
      (12 * x.length + 15) := by
  have h1 := gs_step dec .p1Push0 rfl ((), none)
    (mkStore [] x.reverse (unary x.length ++ x).reverse
      (List.replicate k true) (List.replicate r true) [] [] [] [])
  have hs1 : stepAux (gsProgram .p1Push0) ((), none)
      (mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] [] [] []) =
      mkCfg (some .p1CopyM) none [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] [] [false] [] := by
    simp only [gsProgram, stepAux, mkCfg]
    congr 1
    funext s; cases s <;> simp [mkStore]
  rw [hs1] at h1
  have h2 := gs_transfer₂ dec .mStk .tmp .query (by decide) (by decide) (by decide)
    id id .p1CopyM .p1RestM rfl rfl none
    (mkStore [] x.reverse (unary x.length ++ x).reverse
      (List.replicate k true) (List.replicate r true) [] [] [false] [])
  have hs2 : transfer₂Store .mStk .tmp .query id id
      (mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] [] [false] []) =
      mkStore [] x.reverse (unary x.length ++ x).reverse
        [] (List.replicate r true) [] (List.replicate k true) (unary k) [] := by
    funext s; cases s <;> simp [mkStore, transfer₂Store, transferStore, unary]
  rw [hs2] at h2
  have h3 := gs_transfer dec .tmp .mStk (by decide) id .p1RestM .p1CopyHdr rfl rfl none
    (mkStore [] x.reverse (unary x.length ++ x).reverse
      [] (List.replicate r true) [] (List.replicate k true) (unary k) [])
  have hs3 : transferStore .tmp .mStk id
      (mkStore [] x.reverse (unary x.length ++ x).reverse
        [] (List.replicate r true) [] (List.replicate k true) (unary k) []) =
      mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] [] (unary k) [] := by
    funext s; cases s <;> simp [mkStore, transferStore]
  rw [hs3] at h3
  have h4 := gs_transfer₂ dec .hdrRev .tmp .query (by decide) (by decide) (by decide)
    id id .p1CopyHdr .p1RestHdr rfl rfl none
    (mkStore [] x.reverse (unary x.length ++ x).reverse
      (List.replicate k true) (List.replicate r true) [] [] (unary k) [])
  have hs4 : transfer₂Store .hdrRev .tmp .query id id
      (mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] [] (unary k) []) =
      mkStore [] x.reverse []
        (List.replicate k true) (List.replicate r true) [] (unary x.length ++ x)
        (prefixQuery x k []) [] := by
    funext s; cases s <;>
      simp [mkStore, transfer₂Store, transferStore, prefixQuery, header, List.append_assoc]
  rw [hs4] at h4
  have h5 := gs_transfer dec .tmp .hdrRev (by decide) id .p1RestHdr .p1Query rfl rfl none
    (mkStore [] x.reverse []
      (List.replicate k true) (List.replicate r true) [] (unary x.length ++ x)
      (prefixQuery x k []) [])
  have hs5 : transferStore .tmp .hdrRev id
      (mkStore [] x.reverse []
        (List.replicate k true) (List.replicate r true) [] (unary x.length ++ x)
        (prefixQuery x k []) []) =
      mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] []
        (prefixQuery x k []) [] := by
    funext s; cases s <;> simp [mkStore, transferStore]
  rw [hs5] at h5
  have h6 := gs_query dec .p1Query .p1ClearQ rfl ((), none)
    (mkStore [] x.reverse (unary x.length ++ x).reverse
      (List.replicate k true) (List.replicate r true) [] []
      (prefixQuery x k []) [])
  have hs6 : Function.update
      (mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] []
        (prefixQuery x k []) [])
      .ans [dec (prefixQuery x k [])] =
      mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] []
        (prefixQuery x k []) [dec (prefixQuery x k [])] := by
    funext s; cases s <;> simp [mkStore]
  simp only [mkStore] at h6
  rw [hs6] at h6
  have h7 := gs_clear dec .query .p1ClearQ .p1CheckAns rfl rfl none
    (mkStore [] x.reverse (unary x.length ++ x).reverse
      (List.replicate k true) (List.replicate r true) [] []
      (prefixQuery x k []) [dec (prefixQuery x k [])])
  have hs7 : Function.update
      (mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] []
        (prefixQuery x k []) [dec (prefixQuery x k [])])
      .query [] =
      mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] []
        [] [dec (prefixQuery x k [])] := by
    funext s; cases s <;> simp [mkStore]
  rw [hs7] at h7
  have h8 := gs_step dec .p1CheckAns rfl ((), none)
    (mkStore [] x.reverse (unary x.length ++ x).reverse
      (List.replicate k true) (List.replicate r true) [] []
      [] [dec (prefixQuery x k [])])
  have hs8 : stepAux (gsProgram .p1CheckAns) ((), none)
      (mkStore [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] []
        [] [dec (prefixQuery x k [])]) =
      mkCfg (some (if dec (prefixQuery x k []) then .p2InitClearRem else .p1DecRem)) none
        [] x.reverse (unary x.length ++ x).reverse
        (List.replicate k true) (List.replicate r true) [] [] [] [] := by
    cases hd : dec (prefixQuery x k []) <;>
      · simp only [gsProgram, stepAux, mkCfg, mkStore, List.head?_cons, Option.getD_some,
          Bool.cond_true, Bool.cond_false, List.tail_cons, ↓reduceIte, Bool.false_eq_true]
        congr 1
        funext s; cases s <;> simp [mkStore]
  rw [hs8] at h8
  refine ⟨_, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8, ?_⟩
  simp [mkStore, prefixQuery_length]
  omega

/-- Full Phase 1 + Phase 2 / failure execution from `(k, r)` to halt. -/
private theorem phase1_run (dec : Bits → Bool) (x : Bits) :
    ∀ (r k : ℕ), k + r = x.length →
      GSRunLe dec
        (mkCfg (some .p1Push0) none [] x.reverse (unary x.length ++ x).reverse
          (List.replicate k true) (List.replicate r true) [] [] [] [])
        (greedyShortlexMachine.final
          (match findMinLenAux dec x k r with
           | some m => greedyCompleteAux dec x m m []
           | none => x))
        ((r + 1) * (12 * x.length + 16) + x.length * (16 * x.length + 18) + (8 * x.length + 10)) := by
  intro r
  induction r with
  | zero =>
      intro k hkr
      have hprobe := phase1_probe_run dec x k 0 (by omega)
      cases hd : dec (prefixQuery x k []) with
      | true =>
          simp only [hd, ↓reduceIte] at hprobe
          have hinit := p2Init_run dec x k 0 (by omega) (by omega)
          have hp2 := phase2_run dec x k (by omega) k [] (by simp)
          have htot := (hprobe.trans hinit).trans hp2
          simp only [findMinLenAux, hd, ↓reduceIte]
          refine htot.mono ?_
          have hmul : k * (16 * x.length + 18) ≤ x.length * (16 * x.length + 18) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      | false =>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hprobe
          have hdec := gs_step dec .p1DecRem rfl ((), none)
            (mkStore [] x.reverse (unary x.length ++ x).reverse (List.replicate k true) [] [] [] [] [])
          have hsdec : stepAux (gsProgram .p1DecRem) ((), none)
              (mkStore [] x.reverse (unary x.length ++ x).reverse (List.replicate k true) [] [] [] [] []) =
              mkCfg (some .failClearHdr) none [] x.reverse (unary x.length ++ x).reverse
                (List.replicate k true) [] [] [] [] [] := by
            simp only [gsProgram, stepAux, mkCfg, mkStore, List.head?_nil,
              Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 1
            funext s; cases s <;> simp [mkStore]
          rw [hsdec] at hdec
          have hfail := fail_cleanup_run dec x k (by omega)
          have htot := (hprobe.trans (GSRunLe.of_run hdec)).trans hfail
          simp only [findMinLenAux, hd, Bool.false_eq_true, ↓reduceIte]
          exact htot.mono (by omega)
  | succ r ih =>
      intro k hkr
      have hprobe := phase1_probe_run dec x k (r + 1) (by omega)
      cases hd : dec (prefixQuery x k []) with
      | true =>
          simp only [hd, ↓reduceIte] at hprobe
          have hinit := p2Init_run dec x k (r + 1) (by omega) (by omega)
          have hp2 := phase2_run dec x k (by omega) k [] (by simp)
          have htot := (hprobe.trans hinit).trans hp2
          simp only [findMinLenAux, hd, ↓reduceIte]
          refine htot.mono ?_
          have hmul1 : 1 * (12 * x.length + 16) ≤ (r + 1 + 1) * (12 * x.length + 16) :=
            Nat.mul_le_mul_right _ (by omega)
          have hmul2 : k * (16 * x.length + 18) ≤ x.length * (16 * x.length + 18) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      | false =>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hprobe
          have hdec := gs_step dec .p1DecRem rfl ((), none)
            (mkStore [] x.reverse (unary x.length ++ x).reverse
              (List.replicate k true) (List.replicate (r + 1) true) [] [] [] [])
          have hsdec : stepAux (gsProgram .p1DecRem) ((), none)
              (mkStore [] x.reverse (unary x.length ++ x).reverse
                (List.replicate k true) (List.replicate (r + 1) true) [] [] [] []) =
              mkCfg (some .p1Push0) none [] x.reverse (unary x.length ++ x).reverse
                (List.replicate (k + 1) true) (List.replicate r true) [] [] [] [] := by
            simp only [gsProgram, stepAux, mkCfg, mkStore, List.replicate_succ,
              List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
            congr 1
            funext s; cases s <;> simp [mkStore]
          rw [hsdec] at hdec
          have hrest := ih (k + 1) (by omega)
          have htot := (hprobe.trans (GSRunLe.of_run hdec)).trans hrest
          simp only [findMinLenAux, hd, Bool.false_eq_true, ↓reduceIte]
          refine htot.mono ?_
          have hmul : (r + 1 + 1) * (12 * x.length + 16) =
              (r + 1) * (12 * x.length + 16) + (12 * x.length + 16) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega

/-! ### Section 5: Main Reduction and `FP^A` Theorems -/

/-- Concrete polynomial-time Turing reduction computing `greedyShortlexFn dec` with
oracle `fun q => [dec q]`. -/
noncomputable def greedyShortlexReduction (dec : Bits → Bool) :
    PolyTimeTuringReduction (greedyShortlexFn dec) (fun q => [dec q]) where
  machine := greedyShortlexMachine
  time := Polynomial.C 30 * (Polynomial.X + 1) ^ 2
  computes x := by
    have h0 := GSRunLe.of_run (phase0_run dec x)
    have h1 := phase1_run dec x x.length 0 (by omega)
    obtain ⟨cost, ⟨steps, qs, hr⟩, hle⟩ := h0.trans h1
    refine ⟨steps, cost, qs, hr, ?_⟩
    have hpoly : (Polynomial.C 30 * (Polynomial.X + 1) ^ 2).eval x.length =
        30 * (x.length + 1) ^ 2 := by
      simp
    rw [hpoly]
    have hbound : 3 * x.length + 4 +
        ((x.length + 1) * (12 * x.length + 16) +
          x.length * (16 * x.length + 18) + (8 * x.length + 10)) ≤
        30 * (x.length + 1) ^ 2 := by
      have ha : (x.length + 1) * (12 * x.length + 16) =
          12 * (x.length * x.length) + 28 * x.length + 16 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_left_comm]
        omega
      have hb : x.length * (16 * x.length + 18) =
          16 * (x.length * x.length) + 18 * x.length := by
        simp only [Nat.mul_add, Nat.mul_left_comm]
        omega
      have hc : 30 * (x.length + 1) ^ 2 =
          30 * (x.length * x.length) + 60 * x.length + 30 := by
        simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    exact hle.trans hbound

/-- Bounded shortlex prefix search Turing-reduces in polynomial time to its prefix-feasibility
decision oracle. -/
theorem turingReduces_greedyShortlex (dec : Bits → Bool) :
    PlanarHom.Complexity.TuringReduces (greedyShortlexFn dec) (fun q => [dec q]) :=
  ⟨greedyShortlexReduction dec⟩

/-- If the prefix-feasibility decision oracle `dec` lies in `FP^A`, then bounded shortlex
prefix search `greedyShortlexFn dec` lies in `FP^A`. -/
theorem inFPO_greedyShortlex {A : Oracle} {dec : Bits → Bool}
    (hdec : InFPO A (fun q => [dec q])) :
    InFPO A (greedyShortlexFn dec) :=
  inFPO_trans (turingReduces_greedyShortlex dec) hdec

end Mathproof.FortnowGrochow
