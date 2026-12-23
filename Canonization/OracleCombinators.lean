module

public import Canonization.Basic
public import Canonization.OutputBounds
public import Canonization.Encodings
public import PlanarHom.MachineComposition
public import PlanarHom.MachinePairing
public import PlanarHom.OracleReductionComposition
public import PlanarHom.OracleSubstitution
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Oracle Combinators and `PurePoly` Closure Properties

This file provides reusable polynomial-time combinators for `PurePoly` and `InFPO`:

1. **`PurePoly` closure**: `PurePoly.comp`, `PurePoly.pair`, `PurePoly.congr`.
2. **Pre/post-composition (`InFPO.composePrePost`)**: composing a `PurePoly` preprocessor,
   an `InFPO A` oracle function, and a `PurePoly` postprocessor.
3. **Invariant equality (`InFPO.eqOfInvariant`)**: given `f ∈ FP^A`, the pair equality test
   `eqOfInvariantFn f` lies in `FP^A` (proving `Ker^A ⊆ PEq^A`).
4. **Conditional 0-or-1-query oracle dispatch (`InFPO.condDispatch`, `InFPO.condQuery`)**:
   conditionally querying an `FP^A` function based on a `PurePoly` branch bit and feeding
   the result into a `PurePoly` postprocessor.
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open Turing Turing.TM2 PlanarHom.MachineComposition
open PlanarHom.Complexity hiding Bits

/-! ### Section 1: `PurePoly` Closure Combinators -/

/-- Convert a `PurePolyComputer` into Mathlib's `TM2ComputableInPolyTime`. -/
noncomputable def PurePolyComputer.toComputer {f : Bits → Bits} (c : PurePolyComputer f) :
    Turing.TM2ComputableInPolyTime BitEncoding.bits.encode BitEncoding.bits.encode f :=
  (PurePoly.toReduction c (fun _ => [])).toComputerOfNoQueries c.noQueries

/-- `PurePoly` is closed under function composition. -/
theorem PurePoly.comp {f g : Bits → Bits} (hf : PurePoly f) (hg : PurePoly g) :
    PurePoly (g ∘ f) := by
  obtain ⟨cf⟩ := hf
  obtain ⟨cg⟩ := hg
  refine ⟨PurePolyComputer.ofFinAlphabetComputer
    (PlanarHom.MachineComposition.composeComputers cf.toComputer cg.toComputer) ?_⟩
  exact @PlanarHom.MachineComposition.sequentialAlphabetFintype cf.toComputer.tm cg.toComputer.tm
    (cf.toComputer.outputAlphabet.trans cg.toComputer.inputAlphabet.symm)
    cf.machine.finiteAlphabet cg.machine.finiteAlphabet

/-- `PurePoly` is closed under framed pairing `fun x => frame (f x) ++ g x`. -/
theorem PurePoly.pair {f g : Bits → Bits} (hf : PurePoly f) (hg : PurePoly g) :
    PurePoly (fun x => PlanarHom.Complexity.BitEncoding.frame (f x) ++ g x) := by
  obtain ⟨cf⟩ := hf
  obtain ⟨cg⟩ := hg
  let p := PlanarHom.MachinePairing.pairComputers cf.toComputer cg.toComputer
  let cpair : Turing.TM2ComputableInPolyTime BitEncoding.bits.encode BitEncoding.bits.encode
      (fun x => PlanarHom.Complexity.BitEncoding.frame (f x) ++ g x) :=
    { toTM2ComputableAux := p.toTM2ComputableAux
      time := p.time
      outputsFun := p.outputsFun }
  refine ⟨PurePolyComputer.ofFinAlphabetComputer cpair ?_⟩
  intro k
  cases k with
  | inl ka => exact cf.machine.finiteAlphabet ka
  | inr kb =>
    cases kb with
    | inl kb => exact cg.machine.finiteAlphabet kb
    | inr _ => exact inferInstanceAs (Fintype Bool)

/-- `PurePoly` is preserved under pointwise equality. -/
theorem PurePoly.congr {f g : Bits → Bits} (hf : PurePoly f) (h : ∀ x, f x = g x) :
    PurePoly g := by
  rwa [show g = f from (funext h).symm]

/-! ### Section 2: `InFPO.composePrePost` -/

/-- Every `InFPO A` function has a `Polynomial ℕ` output-length bound. -/
theorem inFPO_output_length_poly {A : Oracle} {f : Bits → Bits} (hf : InFPO A f) :
    ∃ p : Polynomial ℕ, ∀ x : Bits, (f x).length ≤ p.eval x.length := by
  obtain ⟨C, _, k, _, hbound⟩ := bitOracle_output_length_bound hf
  refine ⟨Polynomial.C C * (Polynomial.X + 1) ^ k, fun x => ?_⟩
  simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hbound x

/-- Pure label renaming on `TM2.Stmt`. -/
def renameLabel {K Λ Μ σ : Type} {Γ : K → Type} (f : Λ → Μ) :
    Stmt Γ Λ σ → Stmt Γ Μ σ
  | .push k g q => .push k g (renameLabel f q)
  | .peek k g q => .peek k g (renameLabel f q)
  | .pop k g q => .pop k g (renameLabel f q)
  | .load g q => .load g (renameLabel f q)
  | .branch g q r => .branch g (renameLabel f q) (renameLabel f r)
  | .goto g => .goto (f ∘ g)
  | .halt => .halt

private theorem renameLabel_correct {K Λ Μ σ : Type} {Γ : K → Type} [DecidableEq K]
    (f : Λ → Μ) (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux (renameLabel f q) v S =
      ⟨(stepAux q v S).l.map f, (stepAux q v S).var, (stepAux q v S).stk⟩ := by
  induction q generalizing v S with
  | push k g q ih => exact ih _ _
  | peek k g q ih => exact ih _ _
  | pop k g q ih => exact ih _ _
  | load g q ih => exact ih _ _
  | branch g q r iq ir => cases h : g v <;> simp [renameLabel, stepAux, h, iq, ir]
  | goto => rfl
  | halt => rfl

private theorem iterate_option_bind_none {α : Type*} (step : α → Option α) (n : ℕ) :
    (fun x : Option α => x.bind step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

inductive PreQueryLabel (Λ : Type)
  | run (l : Λ)
  | query
  | halt
  deriving DecidableEq

instance (Λ : Type) [Fintype Λ] : Fintype (PreQueryLabel Λ) :=
  Fintype.ofEquiv (Λ ⊕ Bool)
    { toFun := fun | .inl l => .run l | .inr false => .query | .inr true => .halt
      invFun := fun | .run l => .inl l | .query => .inr false | .halt => .inr true
      left_inv := fun | .inl _ => rfl | .inr false => rfl | .inr true => rfl
      right_inv := fun | .run _ => rfl | .query => rfl | .halt => rfl }

/-- `preQueryMachine c`: runs pure machine `c` (redirecting halts to `.query`),
queries the oracle on `c.k₁`, and halts with the oracle answer on `c.k₁`. -/
noncomputable def preQueryMachine {pre : Bits → Bits} (c : PurePolyComputer pre) :
    OracleTM2 := by
  let comp := c.toComputer
  letI := comp.tm.kFin; letI := comp.tm.ΛFin; letI := comp.tm.σFin
  exact {
    core := {
      tm := {
        K := comp.tm.K
        Γ := comp.tm.Γ
        k₀ := comp.tm.k₀
        k₁ := comp.tm.k₁
        Λ := PreQueryLabel comp.tm.Λ
        main := .run comp.tm.main
        σ := comp.tm.σ
        initialState := comp.tm.initialState
        Γk₀Fin := comp.tm.Γk₀Fin
        m := fun
          | .run l => redirectHalt .query (renameLabel .run (comp.tm.m l))
          | .query => .halt
          | .halt => .halt }
      inputAlphabet := comp.inputAlphabet
      outputAlphabet := comp.outputAlphabet }
    finiteAlphabet := c.machine.finiteAlphabet
    queryStack := comp.tm.k₁
    answerStack := comp.tm.k₁
    queryAlphabet := comp.outputAlphabet
    answerAlphabet := comp.outputAlphabet
    request := fun | .query => some .halt | _ => none }

noncomputable def preQueryCfg {pre : Bits → Bits} (c : PurePolyComputer pre)
    (cfg : c.toComputer.tm.Cfg) : (preQueryMachine c).Cfg :=
  ⟨(cfg.l.map .run).or (some .query), cfg.var, cfg.stk⟩

private theorem preQuery_step {pre : Bits → Bits} (c : PurePolyComputer pre)
    (g : Bits → Bits) (cfg₁ cfg₂ : c.toComputer.tm.Cfg)
    (hs : c.toComputer.tm.step cfg₁ = some cfg₂) :
    (preQueryMachine c).Run g (preQueryCfg c cfg₁) (preQueryCfg c cfg₂) 1 1 [] := by
  rcases cfg₁ with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step, step] at hs
  | some l =>
    simp only [FinTM2.step, step, Option.some.injEq] at hs
    subst cfg₂
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    change some (stepAux (redirectHalt PreQueryLabel.query
      (renameLabel PreQueryLabel.run (c.toComputer.tm.m l))) v S) = _
    rw [redirectHalt_correct, renameLabel_correct]
    rfl

private theorem preQuery_run {pre : Bits → Bits} (c : PurePolyComputer pre)
    (g : Bits → Bits) (cfg₁ cfg₂ : c.toComputer.tm.Cfg) (n : ℕ)
    (h : (fun x : Option c.toComputer.tm.Cfg => x.bind c.toComputer.tm.step)^[n] (some cfg₁) =
      some cfg₂) :
    (preQueryMachine c).Run g (preQueryCfg c cfg₁) (preQueryCfg c cfg₂) n n [] := by
  induction n generalizing cfg₁ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (fun x : Option c.toComputer.tm.Cfg => x.bind c.toComputer.tm.step)^[n]
      (c.toComputer.tm.step cfg₁) = some cfg₂ at h
    cases hs : c.toComputer.tm.step cfg₁ with
    | none =>
      rw [hs, iterate_option_bind_none] at h
      cases h
    | some cfg' =>
      rw [hs] at h
      have h1 := preQuery_step c g cfg₁ cfg' hs
      have h2 := ih cfg' h
      simpa [Nat.add_comm] using h1.trans h2

/-- `TuringReduces (g ∘ pre) g` given `PurePolyComputer pre` and a polynomial size bound on `g`. -/
noncomputable def preQueryReduction {pre g : Bits → Bits} (c : PurePolyComputer pre)
    (pg : Polynomial ℕ) (hpg : ∀ y, (g y).length ≤ pg.eval y.length) :
    PolyTimeTuringReduction (g ∘ pre) g where
  machine := preQueryMachine c
  time := c.toComputer.time + Polynomial.C 2 + outputLengthPolynomial c.toComputer +
    pg.comp (outputLengthPolynomial c.toComputer)
  computes x := by
    let out := c.toComputer.outputsFun x
    have h1 := preQuery_run c g _ _ out.steps out.evals_in_steps
    change (preQueryMachine c).Run g ((preQueryMachine c).initial x)
      (preQueryCfg c (haltList c.toComputer.tm ((pre x).map c.toComputer.outputAlphabet.symm)))
      out.steps out.steps [] at h1
    let cq := preQueryCfg c (haltList c.toComputer.tm ((pre x).map c.toComputer.outputAlphabet.symm))
    have hq : (preQueryMachine c).continuation cq = some .halt := rfl
    have hw : (preQueryMachine c).queryWord cq = pre x := by
      simp [OracleTM2.queryWord, cq, preQueryCfg, preQueryMachine, haltList,
        List.map_map, Function.comp_def]
    have hans : (preQueryMachine c).answerCfg g cq PreQueryLabel.halt =
        ⟨some PreQueryLabel.halt, c.toComputer.tm.initialState,
          pointStack c.toComputer.tm.k₁ ((g (pre x)).map c.toComputer.outputAlphabet.symm)⟩ := by
      apply PlanarHom.OracleSubstitution.cfg_ext
      · rfl
      · rfl
      · dsimp only [OracleTM2.answerCfg]
        rw [hw]
        simp only [cq, preQueryCfg, preQueryMachine]
        rw [haltList_stk]
        funext k
        simp only [pointStack]
        by_cases hk : k = c.toComputer.tm.k₁
        · subst hk; simp
        · simp [Function.update_of_ne hk]
    have hhalt : (preQueryMachine c).Run g ((preQueryMachine c).answerCfg g cq PreQueryLabel.halt)
        ((preQueryMachine c).final (g (pre x))) 1 1 [] := by
      rw [hans]
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      change some ⟨none, c.toComputer.tm.initialState,
        pointStack c.toComputer.tm.k₁ ((g (pre x)).map c.toComputer.outputAlphabet.symm)⟩ =
        some ((preQueryMachine c).final (g (pre x)))
      congr 1
      apply PlanarHom.OracleSubstitution.cfg_ext
      · rfl
      · rfl
      · exact (haltList_stk (preQueryMachine c).core.tm _).symm
    have h2 : (preQueryMachine c).Run g cq ((preQueryMachine c).final (g (pre x)))
        2 (2 + (pre x).length + (g (pre x)).length) [(pre x, g (pre x))] := by
      simpa [hw, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        OracleTM2.Run.query (m := preQueryMachine c) PreQueryLabel.halt hq hhalt
    have htot := h1.trans h2
    refine ⟨_, _, _, htot, ?_⟩
    have hlen : (pre x).length ≤ (outputLengthPolynomial c.toComputer).eval x.length :=
      encoded_output_length_le c.toComputer x
    have hglen : (g (pre x)).length ≤
        (pg.comp (outputLengthPolynomial c.toComputer)).eval x.length := by
      rw [Polynomial.eval_comp]
      exact (hpg (pre x)).trans (natPolynomial_monotone pg hlen)
    have hst : out.steps ≤ c.toComputer.time.eval x.length := out.steps_le_m
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    omega

/-- `queryPostMachine c`: queries the oracle on input `x` (landing on `c.k₀`),
then runs pure machine `c` to compute `post (g x)`. -/
noncomputable def queryPostMachine {post : Bits → Bits} (c : PurePolyComputer post) :
    OracleTM2 := by
  let comp := c.toComputer
  letI := comp.tm.kFin; letI := comp.tm.ΛFin; letI := comp.tm.σFin
  exact {
    core := {
      tm := {
        K := comp.tm.K
        Γ := comp.tm.Γ
        k₀ := comp.tm.k₀
        k₁ := comp.tm.k₁
        Λ := Option comp.tm.Λ
        main := none
        σ := comp.tm.σ
        initialState := comp.tm.initialState
        Γk₀Fin := comp.tm.Γk₀Fin
        m := fun
          | none => .halt
          | some l => renameLabel some (comp.tm.m l) }
      inputAlphabet := comp.inputAlphabet
      outputAlphabet := comp.outputAlphabet }
    finiteAlphabet := c.machine.finiteAlphabet
    queryStack := comp.tm.k₀
    answerStack := comp.tm.k₀
    queryAlphabet := comp.inputAlphabet
    answerAlphabet := comp.inputAlphabet
    request := fun | none => some (some comp.tm.main) | some _ => none }

noncomputable def queryPostCfg {post : Bits → Bits} (c : PurePolyComputer post)
    (cfg : c.toComputer.tm.Cfg) : (queryPostMachine c).Cfg :=
  ⟨cfg.l.map some, cfg.var, cfg.stk⟩

private theorem queryPost_run {post : Bits → Bits} (c : PurePolyComputer post)
    (g : Bits → Bits) (cfg₁ cfg₂ : c.toComputer.tm.Cfg) (n : ℕ)
    (h : (fun x : Option c.toComputer.tm.Cfg => x.bind c.toComputer.tm.step)^[n] (some cfg₁) =
      some cfg₂) :
    (queryPostMachine c).Run g (queryPostCfg c cfg₁) (queryPostCfg c cfg₂) n n [] := by
  induction n generalizing cfg₁ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (fun x : Option c.toComputer.tm.Cfg => x.bind c.toComputer.tm.step)^[n]
      (c.toComputer.tm.step cfg₁) = some cfg₂ at h
    cases hs : c.toComputer.tm.step cfg₁ with
    | none =>
      rw [hs, iterate_option_bind_none] at h
      cases h
    | some cfg' =>
      rw [hs] at h
      have hstep : (queryPostMachine c).Run g (queryPostCfg c cfg₁)
          (queryPostCfg c cfg') 1 1 [] := by
        rcases cfg₁ with ⟨l, v, S⟩
        cases l with
        | none => simp [FinTM2.step, step] at hs
        | some l =>
          simp only [FinTM2.step, step, Option.some.injEq] at hs
          subst cfg'
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          change some (stepAux (renameLabel some (c.toComputer.tm.m l)) v S) = _
          rw [renameLabel_correct]
          rfl
      simpa [Nat.add_comm] using hstep.trans (ih cfg' h)

/-- `TuringReduces (post ∘ g) g` given `PurePolyComputer post` and a polynomial size bound on `g`. -/
noncomputable def queryPostReduction {post g : Bits → Bits} (c : PurePolyComputer post)
    (pg : Polynomial ℕ) (hpg : ∀ x, (g x).length ≤ pg.eval x.length) :
    PolyTimeTuringReduction (post ∘ g) g where
  machine := queryPostMachine c
  time := Polynomial.C 1 + Polynomial.X + pg + c.toComputer.time.comp pg
  computes x := by
    let out := c.toComputer.outputsFun (g x)
    have hq : (queryPostMachine c).continuation ((queryPostMachine c).initial x) =
        some (some c.toComputer.tm.main) := rfl
    have hw : (queryPostMachine c).queryWord ((queryPostMachine c).initial x) = x := by
      simp [OracleTM2.queryWord, OracleTM2.initial, queryPostMachine, initList,
        List.map_map, Function.comp_def]
    have hans : (queryPostMachine c).answerCfg g ((queryPostMachine c).initial x)
        (some c.toComputer.tm.main) =
        queryPostCfg c (initList c.toComputer.tm ((g x).map c.toComputer.inputAlphabet.symm)) := by
      apply PlanarHom.OracleSubstitution.cfg_ext
      · rfl
      · rfl
      · dsimp only [OracleTM2.answerCfg]
        rw [hw]
        simp only [OracleTM2.initial, queryPostCfg, queryPostMachine]
        rw [initList_stk, initList_stk]
        funext k
        simp only [pointStack]
        by_cases hk : k = c.toComputer.tm.k₀
        · subst hk; simp
        · simp [Function.update_of_ne hk]
    have hrun := queryPost_run c g _ _ out.steps out.evals_in_steps
    change (queryPostMachine c).Run g
      (queryPostCfg c (initList c.toComputer.tm ((g x).map c.toComputer.inputAlphabet.symm)))
      ((queryPostMachine c).final (post (g x))) out.steps out.steps [] at hrun
    rw [← hans] at hrun
    have htot := OracleTM2.Run.query (m := queryPostMachine c) (some c.toComputer.tm.main) hq hrun
    refine ⟨_, _, _, htot, ?_⟩
    rw [hw]
    have hglen := hpg x
    have hst : out.steps ≤ (c.toComputer.time.comp pg).eval x.length := by
      rw [Polynomial.eval_comp]
      exact out.steps_le_m.trans (natPolynomial_monotone c.toComputer.time hglen)
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Pre- and post-composition of an `FP^A` function with `PurePoly` functions. -/
theorem InFPO.composePrePost {A : Oracle} {pre g post : Bits → Bits}
    (hpre : PurePoly pre) (hg : InFPO A g) (hpost : PurePoly post) :
    InFPO A (fun x => post (g (pre x))) := by
  obtain ⟨cpre⟩ := hpre
  obtain ⟨cpost⟩ := hpost
  obtain ⟨pg, hpg⟩ := inFPO_output_length_poly hg
  have h1 : InFPO A (g ∘ pre) := inFPO_trans ⟨preQueryReduction cpre pg hpg⟩ hg
  obtain ⟨pg1, hpg1⟩ := inFPO_output_length_poly h1
  exact inFPO_trans ⟨queryPostReduction cpost pg1 hpg1⟩ h1

/-! ### Section 3: `InFPO.eqOfInvariant` (`Ker^A ⊆ PEq^A`) -/

/-- Decidable pair equality test induced by an invariant `f : Bits → Bits`. -/
def eqOfInvariantFn (f : Bits → Bits) (z : Bits) : Bits :=
  match parsePair z with
  | some (x, y) => [decide (f x = f y)]
  | none => [false]

inductive EqStack
  | inp | cnt | xRev | qStk | aStk | fxStk
  deriving DecidableEq, Fintype

inductive EqLabel
  | readUnary
  | splitX
  | revX
  | query1
  | clearQ1
  | moveFx
  | revY1
  | revY2
  | query2
  | clearQ2
  | revFy
  | cmp
  | failInp
  | failCnt
  | failXRev
  | failQ
  | failA
  | failFx
  | pushFalse
  | halt
  deriving DecidableEq, Fintype

def eqClearStmt (s : EqStack) (self next : EqLabel) :
    Stmt (fun _ : EqStack => Bool) EqLabel (Option Bool × Option Bool) :=
  .pop s (fun _ b => (b, none))
    (.branch (fun v => v.1.isSome)
      (.load (fun _ => (none, none)) (.goto (fun _ => self)))
      (.load (fun _ => (none, none)) (.goto (fun _ => next))))

def eqMoveStmt (src dst : EqStack) (self next : EqLabel) :
    Stmt (fun _ : EqStack => Bool) EqLabel (Option Bool × Option Bool) :=
  .pop src (fun _ b => (b, none))
    (.branch (fun v => v.1.isSome)
      (.push dst (fun v => v.1.getD false)
        (.load (fun _ => (none, none)) (.goto (fun _ => self))))
      (.load (fun _ => (none, none)) (.goto (fun _ => next))))

def eqProgram : EqLabel →
    Stmt (fun _ : EqStack => Bool) EqLabel (Option Bool × Option Bool)
  | .readUnary =>
    .pop .inp (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.push .cnt (fun _ => true)
            (.load (fun _ => (none, none)) (.goto (fun _ => .readUnary))))
          (.load (fun _ => (none, none)) (.goto (fun _ => .splitX))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .failInp))))
  | .splitX =>
    .pop .cnt (fun _ b => (b, none))
      (.branch (fun v => v.1.isSome)
        (.pop .inp (fun _ b => (b, none))
          (.branch (fun v => v.1.isSome)
            (.push .xRev (fun v => v.1.getD false)
              (.load (fun _ => (none, none)) (.goto (fun _ => .splitX))))
            (.load (fun _ => (none, none)) (.goto (fun _ => .failInp)))))
        (.load (fun _ => (none, none)) (.goto (fun _ => .revX))))
  | .revX => eqMoveStmt .xRev .qStk .revX .query1
  | .query1 => .halt
  | .clearQ1 => eqClearStmt .qStk .clearQ1 .moveFx
  | .moveFx => eqMoveStmt .aStk .fxStk .moveFx .revY1
  | .revY1 => eqMoveStmt .inp .xRev .revY1 .revY2
  | .revY2 => eqMoveStmt .xRev .qStk .revY2 .query2
  | .query2 => .halt
  | .clearQ2 => eqClearStmt .qStk .clearQ2 .revFy
  | .revFy => eqMoveStmt .aStk .xRev .revFy .cmp
  | .cmp =>
    .pop .fxStk (fun _ b => (b, none))
      (.pop .xRev (fun v b => (v.1, b))
        (.branch (fun v => v.1 == v.2)
          (.branch (fun v => v.1.isSome)
            (.load (fun _ => (none, none)) (.goto (fun _ => .cmp)))
            (.push .inp (fun _ => true)
              (.load (fun _ => (none, none)) (.goto (fun _ => .halt)))))
          (.load (fun _ => (none, none)) (.goto (fun _ => .failInp)))))
  | .failInp => eqClearStmt .inp .failInp .failCnt
  | .failCnt => eqClearStmt .cnt .failCnt .failXRev
  | .failXRev => eqClearStmt .xRev .failXRev .failQ
  | .failQ => eqClearStmt .qStk .failQ .failA
  | .failA => eqClearStmt .aStk .failA .failFx
  | .failFx => eqClearStmt .fxStk .failFx .pushFalse
  | .pushFalse => .push .inp (fun _ => false) (.goto (fun _ => .halt))
  | .halt => .halt

/-- Concrete 6-stack `OracleTM2` that parses `pairCode x y`, queries `x` and `y`,
and outputs `[decide (f x = f y)]` (or `[false]` on malformed input). -/
def eqOfOracleMachine : OracleTM2 where
  core := {
    tm := {
      K := EqStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := EqLabel
      main := .readUnary
      σ := Option Bool × Option Bool
      initialState := (none, none)
      Γk₀Fin := inferInstance
      m := eqProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .qStk
  answerStack := .aStk
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun
    | .query1 => some .clearQ1
    | .query2 => some .clearQ2
    | _ => none

def eqStore (sInp sCnt sXRev sQ sA sFx : Bits) : ∀ _ : EqStack, Bits
  | .inp => sInp
  | .cnt => sCnt
  | .xRev => sXRev
  | .qStk => sQ
  | .aStk => sA
  | .fxStk => sFx

def eqCfg (l : Option EqLabel) (sInp sCnt sXRev sQ sA sFx : Bits) :
    eqOfOracleMachine.Cfg :=
  ⟨l, (none, none), eqStore sInp sCnt sXRev sQ sA sFx⟩

private theorem eqStore_ext {s₁ s₂ : ∀ _ : EqStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .cnt = s₂ .cnt) (h3 : s₁ .xRev = s₂ .xRev)
    (h4 : s₁ .qStk = s₂ .qStk) (h5 : s₁ .aStk = s₂ .aStk) (h6 : s₁ .fxStk = s₂ .fxStk) :
    s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem eq_initial_eq (z : Bits) :
    eqOfOracleMachine.initial z = eqCfg (some .readUnary) z [] [] [] [] [] := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · rw [OracleTM2.initial, initList_stk]
    apply eqStore_ext <;> simp [pointStack, eqOfOracleMachine, eqCfg, eqStore]

private theorem eq_final_eq (w : Bits) :
    eqOfOracleMachine.final w = eqCfg none w [] [] [] [] [] := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · rw [OracleTM2.final, haltList_stk]
    apply eqStore_ext <;> simp [pointStack, eqOfOracleMachine, eqCfg, eqStore]

private theorem eq_halt_run (f : Bits → Bits) (w : Bits) :
    eqOfOracleMachine.Run f (eqCfg (some .halt) w [] [] [] [] [])
      (eqOfOracleMachine.final w) 1 1 [] := by
  rw [eq_final_eq]
  apply OracleTM2.Run.ordinary rfl _ (.refl _)
  rfl

private theorem eq_clear_run (f : Bits → Bits) (s : EqStack) (self next : EqLabel)
    (hreq : eqOfOracleMachine.request self = none)
    (hprog : eqProgram self = eqClearStmt s self next)
    (S : ∀ _ : EqStack, Bits) :
    eqOfOracleMachine.Run f ⟨some self, (none, none), S⟩
      ⟨some next, (none, none), Function.update S s []⟩
      ((S s).length + 1) ((S s).length + 1) [] := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary (by simp [OracleTM2.continuation, hreq]) _ (.refl _)
    simp only [FinTM2.step, step, eqOfOracleMachine, hprog, eqClearStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  | cons b bs ih =>
    have hstep : eqOfOracleMachine.core.tm.step ⟨some self, (none, none), S⟩ =
        some ⟨some self, (none, none), Function.update S s bs⟩ := by
      simp only [FinTM2.step, step, eqOfOracleMachine, hprog, eqClearStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    have hrest := ih (Function.update S s bs) (by simp)
    rw [Function.update_idem] at hrest
    have htot := OracleTM2.Run.ordinary (m := eqOfOracleMachine) (oracle := f)
      (by simp [OracleTM2.continuation, hreq]) hstep hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

private theorem eq_move_run (f : Bits → Bits) (src dst : EqStack) (hne : src ≠ dst)
    (self next : EqLabel)
    (hreq : eqOfOracleMachine.request self = none)
    (hprog : eqProgram self = eqMoveStmt src dst self next)
    (S : ∀ _ : EqStack, Bits) :
    eqOfOracleMachine.Run f ⟨some self, (none, none), S⟩
      ⟨some next, (none, none), Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)⟩
      ((S src).length + 1) ((S src).length + 1) [] := by
  generalize hxs : S src = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary (by simp [OracleTM2.continuation, hreq]) _ (.refl _)
    simp only [FinTM2.step, step, eqOfOracleMachine, hprog, eqMoveStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · funext k
      by_cases hkd : k = dst
      · subst hkd; simp [Function.update_of_ne hne.symm]
      · by_cases hks : k = src
        · subst hks; simp [Function.update_of_ne hne, hxs]
        · simp [Function.update_of_ne hkd, Function.update_of_ne hks]
  | cons b bs ih =>
    let S' := Function.update (Function.update S src bs) dst (b :: S dst)
    have hstep : eqOfOracleMachine.core.tm.step ⟨some self, (none, none), S⟩ =
        some ⟨some self, (none, none), S'⟩ := by
      simp only [FinTM2.step, step, eqOfOracleMachine, hprog, eqMoveStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true, S',
        Function.update_of_ne hne.symm]
    have hrest := ih S' (by simp [S', Function.update_of_ne hne])
    have heq : Function.update (Function.update S' src []) dst (bs.reverse ++ S' dst) =
        Function.update (Function.update S src []) dst ((b :: bs).reverse ++ S dst) := by
      funext k
      by_cases hkd : k = dst
      · subst hkd
        simp [S', Function.update_of_ne hne, List.reverse_cons, List.append_assoc]
      · by_cases hks : k = src
        · subst hks; simp [S', Function.update_of_ne hkd]
        · simp [S', Function.update_of_ne hkd, Function.update_of_ne hks]
    rw [heq] at hrest
    have htot := OracleTM2.Run.ordinary (m := eqOfOracleMachine) (oracle := f)
      (by simp [OracleTM2.continuation, hreq]) hstep hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

private theorem eq_fail_run (f : Bits → Bits) (sInp sCnt sXRev sQ sA sFx : Bits) :
    ∃ n, n ≤ sInp.length + sCnt.length + sXRev.length + sQ.length + sA.length + sFx.length + 8 ∧
      eqOfOracleMachine.Run f (eqCfg (some .failInp) sInp sCnt sXRev sQ sA sFx)
        (eqOfOracleMachine.final [false]) n n [] := by
  have h1 := eq_clear_run f .inp .failInp .failCnt rfl rfl (eqStore sInp sCnt sXRev sQ sA sFx)
  have h1' : Function.update (eqStore sInp sCnt sXRev sQ sA sFx) .inp [] =
      eqStore [] sCnt sXRev sQ sA sFx := by apply eqStore_ext <;> rfl
  rw [h1'] at h1
  have h2 := eq_clear_run f .cnt .failCnt .failXRev rfl rfl (eqStore [] sCnt sXRev sQ sA sFx)
  have h2' : Function.update (eqStore [] sCnt sXRev sQ sA sFx) .cnt [] =
      eqStore [] [] sXRev sQ sA sFx := by apply eqStore_ext <;> rfl
  rw [h2'] at h2
  have h3 := eq_clear_run f .xRev .failXRev .failQ rfl rfl (eqStore [] [] sXRev sQ sA sFx)
  have h3' : Function.update (eqStore [] [] sXRev sQ sA sFx) .xRev [] =
      eqStore [] [] [] sQ sA sFx := by apply eqStore_ext <;> rfl
  rw [h3'] at h3
  have h4 := eq_clear_run f .qStk .failQ .failA rfl rfl (eqStore [] [] [] sQ sA sFx)
  have h4' : Function.update (eqStore [] [] [] sQ sA sFx) .qStk [] =
      eqStore [] [] [] [] sA sFx := by apply eqStore_ext <;> rfl
  rw [h4'] at h4
  have h5 := eq_clear_run f .aStk .failA .failFx rfl rfl (eqStore [] [] [] [] sA sFx)
  have h5' : Function.update (eqStore [] [] [] [] sA sFx) .aStk [] =
      eqStore [] [] [] [] [] sFx := by apply eqStore_ext <;> rfl
  rw [h5'] at h5
  have h6 := eq_clear_run f .fxStk .failFx .pushFalse rfl rfl (eqStore [] [] [] [] [] sFx)
  have h6' : Function.update (eqStore [] [] [] [] [] sFx) .fxStk [] =
      eqStore [] [] [] [] [] [] := by apply eqStore_ext <;> rfl
  rw [h6'] at h6
  have h7 : eqOfOracleMachine.Run f (eqCfg (some .pushFalse) [] [] [] [] [] [])
      (eqCfg (some .halt) [false] [] [] [] [] []) 1 1 [] := by
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply eqStore_ext <;> rfl
  have h8 := eq_halt_run f [false]
  have htot := ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8
  exact ⟨_, by simp only [eqStore]; omega, htot⟩

private theorem eq_readUnary_run (f : Bits → Bits) (z acc : Bits) :
    match parseUnary z with
    | some (n, rest) =>
      eqOfOracleMachine.Run f (eqCfg (some .readUnary) z acc [] [] [] [])
        (eqCfg (some .splitX) rest (List.replicate n true ++ acc) [] [] [] [])
        (n + 1) (n + 1) []
    | none =>
      ∃ k, k ≤ z.length + 1 ∧
        eqOfOracleMachine.Run f (eqCfg (some .readUnary) z acc [] [] [] [])
          (eqCfg (some .failInp) [] (List.replicate z.length true ++ acc) [] [] [] []) k k [] := by
  induction z generalizing acc with
  | nil =>
    refine ⟨1, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply eqStore_ext <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [parseUnary, List.replicate_zero, List.nil_append]
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
        cond_true, cond_false]
      congr 1
      apply PlanarHom.OracleSubstitution.cfg_ext
      · rfl
      · rfl
      · apply eqStore_ext <;> rfl
    | true =>
      have hstep : eqOfOracleMachine.Run f (eqCfg (some .readUnary) (true :: bs) acc [] [] [] [])
          (eqCfg (some .readUnary) bs (true :: acc) [] [] [] []) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
          List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
        congr 1
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · apply eqStore_ext <;> rfl
      have hrec := ih (true :: acc)
      cases hp : parseUnary bs with
      | none =>
        simp only [parseUnary, hp, Option.map_none] at hrec ⊢
        obtain ⟨k, hk, hrun⟩ := hrec
        refine ⟨1 + k, by simp; omega, ?_⟩
        have hrep : List.replicate bs.length true ++ true :: acc =
            List.replicate (bs.length + 1) true ++ acc := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        rw [hrep] at hrun
        simpa [List.length_cons] using hstep.trans hrun
      | some p =>
        rcases p with ⟨n, rest⟩
        simp only [parseUnary, hp, Option.map_some] at hrec ⊢
        have hrep : List.replicate n true ++ true :: acc =
            List.replicate (n + 1) true ++ acc := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        rw [hrep] at hrec
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

private theorem eq_splitX_run (f : Bits → Bits) (n : ℕ) (rest acc : Bits) :
    if n ≤ rest.length then
      eqOfOracleMachine.Run f
        (eqCfg (some .splitX) rest (List.replicate n true) acc [] [] [])
        (eqCfg (some .revX) (rest.drop n) [] ((rest.take n).reverse ++ acc) [] [] [])
        (n + 1) (n + 1) []
    else
      ∃ k cntRem, k ≤ n + 1 ∧ cntRem.length ≤ n ∧
        eqOfOracleMachine.Run f
          (eqCfg (some .splitX) rest (List.replicate n true) acc [] [] [])
          (eqCfg (some .failInp) [] cntRem (rest.reverse ++ acc) [] [] []) k k [] := by
  induction n generalizing rest acc with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, List.replicate_zero, List.drop_zero, List.take_zero,
      List.reverse_nil, List.nil_append]
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply eqStore_ext <;> rfl
  | succ n ih =>
    cases rest with
    | nil =>
      simp only [List.length_nil, Nat.not_succ_le_zero, ↓reduceIte, List.reverse_nil, List.nil_append]
      refine ⟨1, List.replicate n true, by omega, by simp, ?_⟩
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
        List.replicate_succ, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
        Option.isSome_some, Option.isSome_none, cond_true, cond_false]
      congr 1
      apply PlanarHom.OracleSubstitution.cfg_ext
      · rfl
      · rfl
      · apply eqStore_ext <;> rfl
    | cons b bs =>
      have hstep : eqOfOracleMachine.Run f
          (eqCfg (some .splitX) (b :: bs) (List.replicate (n + 1) true) acc [] [] [])
          (eqCfg (some .splitX) bs (List.replicate n true) (b :: acc) [] [] []) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
          List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          Option.getD_some, cond_true]
        congr 1
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · apply eqStore_ext <;> rfl
      have hrec := ih bs (b :: acc)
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

private theorem eq_cmp_run (f : Bits → Bits) (u v : Bits) :
    ∃ n, n ≤ 2 * u.length + 2 * v.length + 12 ∧
      eqOfOracleMachine.Run f (eqCfg (some .cmp) [] [] v [] [] u)
        (eqOfOracleMachine.final [decide (u = v)]) n n [] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      have h1 : eqOfOracleMachine.Run f (eqCfg (some .cmp) [] [] [] [] [] [])
          (eqCfg (some .halt) [true] [] [] [] [] []) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
          List.head?_nil, List.tail_nil, beq_self_eq_true, Option.isSome_none,
          cond_true, cond_false]
        congr 1
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · apply eqStore_ext <;> rfl
      refine ⟨2, by omega, ?_⟩
      simpa using h1.trans (eq_halt_run f [true])
    | cons b bs =>
      have h1 : eqOfOracleMachine.Run f (eqCfg (some .cmp) [] [] (b :: bs) [] [] [])
          (eqCfg (some .failInp) [] [] bs [] [] []) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
          show ((none : Option Bool) == some b) = false from rfl, cond_false]
        congr 1
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · apply eqStore_ext <;> rfl
      obtain ⟨k, hk, hfail⟩ := eq_fail_run f [] [] bs [] [] []
      refine ⟨1 + k, by simp at hk ⊢; omega, ?_⟩
      simpa using h1.trans hfail
  | cons a as ih =>
    cases v with
    | nil =>
      have h1 : eqOfOracleMachine.Run f (eqCfg (some .cmp) [] [] [] [] [] (a :: as))
          (eqCfg (some .failInp) [] [] [] [] [] as) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
          show ((some a : Option Bool) == none) = false from rfl, cond_false]
        congr 1
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · apply eqStore_ext <;> rfl
      obtain ⟨k, hk, hfail⟩ := eq_fail_run f [] [] [] [] [] as
      refine ⟨1 + k, by simp at hk ⊢; omega, ?_⟩
      simpa using h1.trans hfail
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        have h1 : eqOfOracleMachine.Run f (eqCfg (some .cmp) [] [] (a :: bs) [] [] (a :: as))
            (eqCfg (some .cmp) [] [] bs [] [] as) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
            Function.update_of_ne (show EqStack.xRev ≠ EqStack.fxStk by decide),
            List.head?_cons, List.tail_cons, beq_self_eq_true, Option.isSome_some, cond_true]
          congr 1
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · apply eqStore_ext <;> simp [eqStore]
        obtain ⟨k, hk, hrec⟩ := ih bs
        refine ⟨1 + k, by simp; omega, ?_⟩
        simpa using h1.trans hrec
      · have hbeq : ((some a : Option Bool) == some b) = false := by
          cases a <;> cases b <;> simp_all
        have h1 : eqOfOracleMachine.Run f (eqCfg (some .cmp) [] [] (b :: bs) [] [] (a :: as))
            (eqCfg (some .failInp) [] [] bs [] [] as) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, eqOfOracleMachine, eqProgram, stepAux, eqCfg, eqStore,
            Function.update_of_ne (show EqStack.xRev ≠ EqStack.fxStk by decide),
            List.head?_cons, List.tail_cons, hbeq, cond_false]
          congr 1
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · apply eqStore_ext <;> simp [eqStore]
        obtain ⟨k, hk, hfail⟩ := eq_fail_run f [] [] bs [] [] as
        refine ⟨1 + k, by simp at hk ⊢; omega, ?_⟩
        have hne : (a :: as = b :: bs) = False := by simp [hab]
        simpa [hne] using h1.trans hfail

/-- Concrete polynomial-time Turing reduction from `eqOfInvariantFn f` to `f`. -/
noncomputable def eqOfInvariantReduction (f : Bits → Bits) (pf : Polynomial ℕ)
    (hpf : ∀ x, (f x).length ≤ pf.eval x.length) :
    PolyTimeTuringReduction (eqOfInvariantFn f) f where
  machine := eqOfOracleMachine
  time := Polynomial.C 10 * Polynomial.X + Polynomial.C 8 * pf + Polynomial.C 25
  computes z := by
    have hinit := eq_initial_eq z
    have hread := eq_readUnary_run f z []
    cases hu : parseUnary z with
    | none =>
      simp only [hu] at hread
      obtain ⟨k, hk, hrun⟩ := hread
      obtain ⟨k2, hk2, hfail⟩ := eq_fail_run f [] (List.replicate z.length true ++ []) [] [] [] []
      rw [← hinit] at hrun
      have htot := hrun.trans hfail
      have htot' : eqOfOracleMachine.Run f (eqOfOracleMachine.initial z)
          (eqOfOracleMachine.final (eqOfInvariantFn f z)) (k + k2) (k + k2) ([] ++ []) := by
        simpa [eqOfInvariantFn, parsePair, hu] using htot
      refine ⟨_, _, _, htot', ?_⟩
      simp only [List.length_append, List.length_replicate, List.length_nil,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hk2 ⊢
      omega
    | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hu, List.append_nil] at hread
      have hzlen : z.length = n + 1 + rest.length := by
        have hz := (parseUnary_eq_some_iff z n rest).mp hu
        rw [hz, List.length_append, unary_length]
      have hsplit := eq_splitX_run f n rest []
      by_cases hle : n ≤ rest.length
      · simp only [hle, ↓reduceIte, List.append_nil] at hsplit
        let x := rest.take n
        let y := rest.drop n
        have hxlen : x.length = n := by simp [x, Nat.min_eq_left hle]
        have hylen : y.length ≤ z.length := by simp [y]; omega
        have hxlez : x.length ≤ z.length := by omega
        have hrevX := eq_move_run f .xRev .qStk (by decide) .revX .query1 rfl rfl
          (eqStore y [] x.reverse [] [] [])
        dsimp only [eqStore] at hrevX
        have hrevX' : Function.update (Function.update (eqStore y [] x.reverse [] [] []) .xRev [])
            .qStk (x.reverse.reverse ++ []) = eqStore y [] [] x [] [] := by
          apply eqStore_ext <;> simp [eqStore]
        rw [hrevX'] at hrevX
        have hq1 : eqOfOracleMachine.continuation (eqCfg (some .query1) y [] [] x [] []) =
            some .clearQ1 := rfl
        have hw1 : eqOfOracleMachine.queryWord (eqCfg (some .query1) y [] [] x [] []) = x := by
          simp [OracleTM2.queryWord, eqCfg, eqStore, eqOfOracleMachine]
        have ha1 : eqOfOracleMachine.answerCfg f (eqCfg (some .query1) y [] [] x [] []) .clearQ1 =
            eqCfg (some .clearQ1) y [] [] x (f x) [] := by
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · dsimp only [OracleTM2.answerCfg]
            rw [hw1]
            apply eqStore_ext <;> simp [eqCfg, eqStore, eqOfOracleMachine]
        have hclrQ1 := eq_clear_run f .qStk .clearQ1 .moveFx rfl rfl
          (eqStore y [] [] x (f x) [])
        dsimp only [eqStore] at hclrQ1
        have hclrQ1' : Function.update (eqStore y [] [] x (f x) []) .qStk [] =
            eqStore y [] [] [] (f x) [] := by apply eqStore_ext <;> rfl
        rw [hclrQ1'] at hclrQ1
        have hmoveFx := eq_move_run f .aStk .fxStk (by decide) .moveFx .revY1 rfl rfl
          (eqStore y [] [] [] (f x) [])
        dsimp only [eqStore] at hmoveFx
        have hmoveFx' : Function.update (Function.update (eqStore y [] [] [] (f x) []) .aStk [])
            .fxStk ((f x).reverse ++ []) = eqStore y [] [] [] [] (f x).reverse := by
          apply eqStore_ext <;> simp [eqStore]
        rw [hmoveFx'] at hmoveFx
        have hrevY1 := eq_move_run f .inp .xRev (by decide) .revY1 .revY2 rfl rfl
          (eqStore y [] [] [] [] (f x).reverse)
        dsimp only [eqStore] at hrevY1
        have hrevY1' : Function.update (Function.update (eqStore y [] [] [] [] (f x).reverse) .inp [])
            .xRev (y.reverse ++ []) = eqStore [] [] y.reverse [] [] (f x).reverse := by
          apply eqStore_ext <;> simp [eqStore]
        rw [hrevY1'] at hrevY1
        have hrevY2 := eq_move_run f .xRev .qStk (by decide) .revY2 .query2 rfl rfl
          (eqStore [] [] y.reverse [] [] (f x).reverse)
        dsimp only [eqStore] at hrevY2
        have hrevY2' : Function.update
            (Function.update (eqStore [] [] y.reverse [] [] (f x).reverse) .xRev [])
            .qStk (y.reverse.reverse ++ []) = eqStore [] [] [] y [] (f x).reverse := by
          apply eqStore_ext <;> simp [eqStore]
        rw [hrevY2'] at hrevY2
        have hq2 : eqOfOracleMachine.continuation (eqCfg (some .query2) [] [] [] y [] (f x).reverse) =
            some .clearQ2 := rfl
        have hw2 : eqOfOracleMachine.queryWord (eqCfg (some .query2) [] [] [] y [] (f x).reverse) = y := by
          simp [OracleTM2.queryWord, eqCfg, eqStore, eqOfOracleMachine]
        have ha2 : eqOfOracleMachine.answerCfg f (eqCfg (some .query2) [] [] [] y [] (f x).reverse) .clearQ2 =
            eqCfg (some .clearQ2) [] [] [] y (f y) (f x).reverse := by
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · dsimp only [OracleTM2.answerCfg]
            rw [hw2]
            apply eqStore_ext <;> simp [eqCfg, eqStore, eqOfOracleMachine]
        have hclrQ2 := eq_clear_run f .qStk .clearQ2 .revFy rfl rfl
          (eqStore [] [] [] y (f y) (f x).reverse)
        dsimp only [eqStore] at hclrQ2
        have hclrQ2' : Function.update (eqStore [] [] [] y (f y) (f x).reverse) .qStk [] =
            eqStore [] [] [] [] (f y) (f x).reverse := by apply eqStore_ext <;> rfl
        rw [hclrQ2'] at hclrQ2
        have hrevFy := eq_move_run f .aStk .xRev (by decide) .revFy .cmp rfl rfl
          (eqStore [] [] [] [] (f y) (f x).reverse)
        dsimp only [eqStore] at hrevFy
        have hrevFy' : Function.update
            (Function.update (eqStore [] [] [] [] (f y) (f x).reverse) .aStk [])
            .xRev ((f y).reverse ++ []) = eqStore [] [] (f y).reverse [] [] (f x).reverse := by
          apply eqStore_ext <;> simp [eqStore]
        rw [hrevFy'] at hrevFy
        obtain ⟨kcmp, hkcmp, hcmp⟩ := eq_cmp_run f (f x).reverse (f y).reverse
        have hrev_eq : ((f x).reverse = (f y).reverse) ↔ (f x = f y) := List.reverse_inj
        have hdec : decide ((f x).reverse = (f y).reverse) = decide (f x = f y) :=
          decide_eq_decide.mpr hrev_eq
        rw [hdec] at hcmp
        have hafterQ2 := (hclrQ2.trans hrevFy).trans hcmp
        dsimp only [eqCfg] at ha2
        rw [← ha2] at hafterQ2
        have hfromQ2 := OracleTM2.Run.query (m := eqOfOracleMachine) .clearQ2 hq2 hafterQ2
        have hafterQ1 := (((hclrQ1.trans hmoveFx).trans hrevY1).trans hrevY2).trans hfromQ2
        dsimp only [eqCfg] at ha1
        rw [← ha1] at hafterQ1
        have hfromQ1 := OracleTM2.Run.query (m := eqOfOracleMachine) .clearQ1 hq1 hafterQ1
        rw [← hinit] at hread
        have htot := ((hread.trans hsplit).trans hrevX).trans hfromQ1
        have hparse : parsePair z = some (x, y) := by
          simp [parsePair, hu, hle, x, y]
        rw [show eqOfInvariantFn f z = [decide (f x = f y)] by simp [eqOfInvariantFn, hparse]]
        refine ⟨_, _, _, htot, ?_⟩
        have hfx : (f x).length ≤ pf.eval z.length :=
          (hpf x).trans (natPolynomial_monotone pf hxlez)
        have hfy : (f y).length ≤ pf.eval z.length :=
          (hpf y).trans (natPolynomial_monotone pf hylen)
        simp only [hw1, hw2, List.length_reverse,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hkcmp ⊢
        omega
      · simp only [hle, ↓reduceIte, List.append_nil] at hsplit
        obtain ⟨k1, cntRem, hk1, hcnt, hsp⟩ := hsplit
        obtain ⟨k2, hk2, hfail⟩ := eq_fail_run f [] cntRem rest.reverse [] [] []
        rw [← hinit] at hread
        have htot := (hread.trans hsp).trans hfail
        have hparse : parsePair z = none := by simp [parsePair, hu, hle]
        rw [show eqOfInvariantFn f z = [false] by simp [eqOfInvariantFn, hparse]]
        refine ⟨_, _, _, htot, ?_⟩
        simp only [List.length_nil, List.length_reverse,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hk2 ⊢
        omega

/-- **Invariant equality combinator (`Ker^A ⊆ PEq^A`)**: if `f ∈ FP^A`, then the
pair equality test `eqOfInvariantFn f` lies in `FP^A`. -/
theorem InFPO.eqOfInvariant {A : Oracle} {f : Bits → Bits} (hf : InFPO A f) :
    InFPO A (eqOfInvariantFn f) := by
  obtain ⟨pf, hpf⟩ := inFPO_output_length_poly hf
  exact inFPO_trans ⟨eqOfInvariantReduction f pf hpf⟩ hf

/-! ### Section 4: `InFPO.condDispatch` & `InFPO.condQuery` -/

/-- Conditional 0-or-1-query oracle dispatch on framed inputs. -/
def condDispatchFn (g : Bits → Bits) (z : Bits) : Bits :=
  match z with
  | true :: rest =>
      match PlanarHom.Complexity.BitEncoding.unframe rest with
      | some (q, ctx) => true :: PlanarHom.Complexity.BitEncoding.frame (g q) ++ ctx
      | none => []
  | false :: rest =>
      match PlanarHom.Complexity.BitEncoding.unframe rest with
      | some (_, ctx) => false :: ctx
      | none => []
  | [] => []

inductive CondStack
  | inp | qRev | qStk | aStk
  deriving DecidableEq, Fintype

inductive CondLabel
  | start
  | skipUnframe
  | readUnframe
  | revQ
  | doQuery
  | clearQ
  | frameAns
  | restoreAns
  | pushTrue
  | failInp
  | failQRev
  | failQ
  | failA
  | halt
  deriving DecidableEq, Fintype

def condClearStmt (s : CondStack) (self next : CondLabel) :
    Stmt (fun _ : CondStack => Bool) CondLabel (Option Bool) :=
  .pop s (fun _ b => b)
    (.branch Option.isSome
      (.load (fun _ => none) (.goto (fun _ => self)))
      (.load (fun _ => none) (.goto (fun _ => next))))

def condMoveStmt (src dst : CondStack) (self next : CondLabel) :
    Stmt (fun _ : CondStack => Bool) CondLabel (Option Bool) :=
  .pop src (fun _ b => b)
    (.branch Option.isSome
      (.push dst (fun v => v.getD false)
        (.load (fun _ => none) (.goto (fun _ => self))))
      (.load (fun _ => none) (.goto (fun _ => next))))

def condProgram : CondLabel →
    Stmt (fun _ : CondStack => Bool) CondLabel (Option Bool)
  | .start =>
    .pop .inp (fun _ b => b)
      (.branch Option.isSome
        (.branch (fun v => v.getD false)
          (.load (fun _ => none) (.goto (fun _ => .readUnframe)))
          (.load (fun _ => none) (.goto (fun _ => .skipUnframe))))
        (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .skipUnframe =>
    .pop .inp (fun _ b => b)
      (.branch Option.isSome
        (.branch (fun v => v.getD false)
          (.pop .inp (fun _ b => b)
            (.branch Option.isSome
              (.load (fun _ => none) (.goto (fun _ => .skipUnframe)))
              (.load (fun _ => none) (.goto (fun _ => .failInp)))))
          (.push .inp (fun _ => false)
            (.load (fun _ => none) (.goto (fun _ => .halt)))))
        (.load (fun _ => none) (.goto (fun _ => .failInp))))
  | .readUnframe =>
    .pop .inp (fun _ b => b)
      (.branch Option.isSome
        (.branch (fun v => v.getD false)
          (.pop .inp (fun _ b => b)
            (.branch Option.isSome
              (.push .qRev (fun v => v.getD false)
                (.load (fun _ => none) (.goto (fun _ => .readUnframe))))
              (.load (fun _ => none) (.goto (fun _ => .failInp)))))
          (.load (fun _ => none) (.goto (fun _ => .revQ))))
        (.load (fun _ => none) (.goto (fun _ => .failInp))))
  | .revQ => condMoveStmt .qRev .qStk .revQ .doQuery
  | .doQuery => .halt
  | .clearQ => condClearStmt .qStk .clearQ .frameAns
  | .frameAns =>
    .pop .aStk (fun _ b => b)
      (.branch Option.isSome
        (.push .qRev (fun _ => true)
          (.push .qRev (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => .frameAns)))))
        (.push .qRev (fun _ => false)
          (.load (fun _ => none) (.goto (fun _ => .restoreAns)))))
  | .restoreAns => condMoveStmt .qRev .inp .restoreAns .pushTrue
  | .pushTrue => .push .inp (fun _ => true) (.goto (fun _ => .halt))
  | .failInp => condClearStmt .inp .failInp .failQRev
  | .failQRev => condClearStmt .qRev .failQRev .failQ
  | .failQ => condClearStmt .qStk .failQ .failA
  | .failA => condClearStmt .aStk .failA .halt
  | .halt => .halt

/-- Concrete 4-stack `OracleTM2` computing `condDispatchFn g` with 0 queries on `false`
and 1 query on `true`. -/
def condOracleMachine : OracleTM2 where
  core := {
    tm := {
      K := CondStack
      Γ := fun _ => Bool
      k₀ := .inp
      k₁ := .inp
      Λ := CondLabel
      main := .start
      σ := Option Bool
      initialState := none
      Γk₀Fin := inferInstance
      m := condProgram }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool }
  finiteAlphabet := fun _ => inferInstance
  queryStack := .qStk
  answerStack := .aStk
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  request := fun
    | .doQuery => some .clearQ
    | _ => none

def condStore (sInp sQRev sQ sA : Bits) : ∀ _ : CondStack, Bits
  | .inp => sInp
  | .qRev => sQRev
  | .qStk => sQ
  | .aStk => sA

def condCfg (l : Option CondLabel) (sInp sQRev sQ sA : Bits) :
    condOracleMachine.Cfg :=
  ⟨l, none, condStore sInp sQRev sQ sA⟩

private theorem condStore_ext {s₁ s₂ : ∀ _ : CondStack, Bits}
    (h1 : s₁ .inp = s₂ .inp) (h2 : s₁ .qRev = s₂ .qRev)
    (h3 : s₁ .qStk = s₂ .qStk) (h4 : s₁ .aStk = s₂ .aStk) :
    s₁ = s₂ := by
  funext k; cases k <;> assumption

private theorem cond_initial_eq (z : Bits) :
    condOracleMachine.initial z = condCfg (some .start) z [] [] [] := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · rw [OracleTM2.initial, initList_stk]
    apply condStore_ext <;> simp [pointStack, condOracleMachine, condCfg, condStore]

private theorem cond_final_eq (w : Bits) :
    condOracleMachine.final w = condCfg none w [] [] [] := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · rw [OracleTM2.final, haltList_stk]
    apply condStore_ext <;> simp [pointStack, condOracleMachine, condCfg, condStore]

private theorem cond_halt_run (g : Bits → Bits) (w : Bits) :
    condOracleMachine.Run g (condCfg (some .halt) w [] [] [])
      (condOracleMachine.final w) 1 1 [] := by
  rw [cond_final_eq]
  apply OracleTM2.Run.ordinary rfl _ (.refl _)
  rfl

private theorem cond_clear_run (g : Bits → Bits) (s : CondStack) (self next : CondLabel)
    (hreq : condOracleMachine.request self = none)
    (hprog : condProgram self = condClearStmt s self next)
    (S : ∀ _ : CondStack, Bits) :
    condOracleMachine.Run g ⟨some self, none, S⟩
      ⟨some next, none, Function.update S s []⟩
      ((S s).length + 1) ((S s).length + 1) [] := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary (by simp [OracleTM2.continuation, hreq]) _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, hprog, condClearStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
  | cons b bs ih =>
    have hstep : condOracleMachine.core.tm.step ⟨some self, none, S⟩ =
        some ⟨some self, none, Function.update S s bs⟩ := by
      simp only [FinTM2.step, step, condOracleMachine, hprog, condClearStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    have hrest := ih (Function.update S s bs) (by simp)
    rw [Function.update_idem] at hrest
    have htot := OracleTM2.Run.ordinary (m := condOracleMachine) (oracle := g)
      (by simp [OracleTM2.continuation, hreq]) hstep hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

private theorem cond_move_run (g : Bits → Bits) (src dst : CondStack) (hne : src ≠ dst)
    (self next : CondLabel)
    (hreq : condOracleMachine.request self = none)
    (hprog : condProgram self = condMoveStmt src dst self next)
    (S : ∀ _ : CondStack, Bits) :
    condOracleMachine.Run g ⟨some self, none, S⟩
      ⟨some next, none, Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)⟩
      ((S src).length + 1) ((S src).length + 1) [] := by
  generalize hxs : S src = xs
  induction xs generalizing S with
  | nil =>
    apply OracleTM2.Run.ordinary (by simp [OracleTM2.continuation, hreq]) _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, hprog, condMoveStmt, stepAux, hxs,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      List.reverse_nil, List.nil_append]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · funext k
      by_cases hkd : k = dst
      · subst hkd; simp [Function.update_of_ne hne.symm]
      · by_cases hks : k = src
        · subst hks; simp [Function.update_of_ne hne, hxs]
        · simp [Function.update_of_ne hkd, Function.update_of_ne hks]
  | cons b bs ih =>
    let S' := Function.update (Function.update S src bs) dst (b :: S dst)
    have hstep : condOracleMachine.core.tm.step ⟨some self, none, S⟩ =
        some ⟨some self, none, S'⟩ := by
      simp only [FinTM2.step, step, condOracleMachine, hprog, condMoveStmt, stepAux, hxs,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true, S',
        Function.update_of_ne hne.symm]
    have hrest := ih S' (by simp [S', Function.update_of_ne hne])
    have heq : Function.update (Function.update S' src []) dst (bs.reverse ++ S' dst) =
        Function.update (Function.update S src []) dst ((b :: bs).reverse ++ S dst) := by
      funext k
      by_cases hkd : k = dst
      · subst hkd
        simp [S', Function.update_of_ne hne, List.reverse_cons, List.append_assoc]
      · by_cases hks : k = src
        · subst hks; simp [S', Function.update_of_ne hkd]
        · simp [S', Function.update_of_ne hkd, Function.update_of_ne hks]
    rw [heq] at hrest
    have htot := OracleTM2.Run.ordinary (m := condOracleMachine) (oracle := g)
      (by simp [OracleTM2.continuation, hreq]) hstep hrest
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

private theorem cond_fail_run (g : Bits → Bits) (sInp sQRev sQ sA : Bits) :
    ∃ n, n ≤ sInp.length + sQRev.length + sQ.length + sA.length + 5 ∧
      condOracleMachine.Run g (condCfg (some .failInp) sInp sQRev sQ sA)
        (condOracleMachine.final []) n n [] := by
  have h1 := cond_clear_run g .inp .failInp .failQRev rfl rfl (condStore sInp sQRev sQ sA)
  have h1' : Function.update (condStore sInp sQRev sQ sA) .inp [] =
      condStore [] sQRev sQ sA := by apply condStore_ext <;> rfl
  rw [h1'] at h1
  have h2 := cond_clear_run g .qRev .failQRev .failQ rfl rfl (condStore [] sQRev sQ sA)
  have h2' : Function.update (condStore [] sQRev sQ sA) .qRev [] =
      condStore [] [] sQ sA := by apply condStore_ext <;> rfl
  rw [h2'] at h2
  have h3 := cond_clear_run g .qStk .failQ .failA rfl rfl (condStore [] [] sQ sA)
  have h3' : Function.update (condStore [] [] sQ sA) .qStk [] =
      condStore [] [] [] sA := by apply condStore_ext <;> rfl
  rw [h3'] at h3
  have h4 := cond_clear_run g .aStk .failA .halt rfl rfl (condStore [] [] [] sA)
  have h4' : Function.update (condStore [] [] [] sA) .aStk [] =
      condStore [] [] [] [] := by apply condStore_ext <;> rfl
  rw [h4'] at h4
  have h5 := cond_halt_run g []
  have htot := (((h1.trans h2).trans h3).trans h4).trans h5
  exact ⟨_, by simp only [condStore]; omega, htot⟩

private theorem cond_frameAns_run (g : Bits → Bits) (ans ctx acc : Bits) :
    condOracleMachine.Run g (condCfg (some .frameAns) ctx acc [] ans)
      (condCfg (some .restoreAns) ctx ((BitEncoding.frame ans).reverse ++ acc) [] [])
      (ans.length + 1) (ans.length + 1) [] := by
  induction ans generalizing acc with
  | nil =>
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false,
      BitEncoding.frame, List.reverse_singleton, List.singleton_append]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply condStore_ext <;> rfl
  | cons b bs ih =>
    have hstep : condOracleMachine.Run g (condCfg (some .frameAns) ctx acc [] (b :: bs))
        (condCfg (some .frameAns) ctx (b :: true :: acc) [] bs) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1
      apply PlanarHom.OracleSubstitution.cfg_ext
      · rfl
      · rfl
      · apply condStore_ext <;> rfl
    have hrec := ih (b :: true :: acc)
    have htot := hstep.trans hrec
    simpa [BitEncoding.frame, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using htot

private theorem cond_skipUnframe_run (g : Bits → Bits) (rest : Bits) :
    match BitEncoding.unframe rest with
    | some (_, ctx) =>
      ∃ k, k ≤ rest.length + 1 ∧
        condOracleMachine.Run g (condCfg (some .skipUnframe) rest [] [] [])
          (condCfg (some .halt) (false :: ctx) [] [] []) k k []
    | none =>
      ∃ k, k ≤ rest.length + 1 ∧
        condOracleMachine.Run g (condCfg (some .skipUnframe) rest [] [] [])
          (condCfg (some .failInp) [] [] [] []) k k [] := by
  match rest with
  | [] =>
    refine ⟨1, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply condStore_ext <;> rfl
  | [true] =>
    refine ⟨1, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
      List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
      Option.isSome_some, Option.isSome_none, Option.getD_some, cond_true, cond_false]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply condStore_ext <;> rfl
  | false :: bs =>
    refine ⟨1, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
      List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
      cond_true, cond_false]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply condStore_ext <;> rfl
  | true :: b :: bs =>
    have hstep : condOracleMachine.Run g (condCfg (some .skipUnframe) (true :: b :: bs) [] [] [])
        (condCfg (some .skipUnframe) bs [] [] []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1
      apply PlanarHom.OracleSubstitution.cfg_ext
      · rfl
      · rfl
      · apply condStore_ext <;> rfl
    have hrec := cond_skipUnframe_run g bs
    cases hu : BitEncoding.unframe bs with
    | none =>
      simp only [BitEncoding.unframe, hu, Option.bind_none] at hrec ⊢
      obtain ⟨k, hk, hrun⟩ := hrec
      exact ⟨1 + k, by simp; omega, hstep.trans hrun⟩
    | some p =>
      rcases p with ⟨q, ctx⟩
      simp only [BitEncoding.unframe, hu, Option.bind_some] at hrec ⊢
      obtain ⟨k, hk, hrun⟩ := hrec
      exact ⟨1 + k, by simp; omega, hstep.trans hrun⟩
termination_by rest.length

private theorem cond_readUnframe_run (g : Bits → Bits) (rest acc : Bits) :
    match BitEncoding.unframe rest with
    | some (q, ctx) =>
      ∃ k, k ≤ rest.length + 1 ∧ q.length ≤ rest.length ∧
        condOracleMachine.Run g (condCfg (some .readUnframe) rest acc [] [])
          (condCfg (some .revQ) ctx (q.reverse ++ acc) [] []) k k []
    | none =>
      ∃ k qRem, k ≤ rest.length + 1 ∧ qRem.length ≤ rest.length + acc.length ∧
        condOracleMachine.Run g (condCfg (some .readUnframe) rest acc [] [])
          (condCfg (some .failInp) [] qRem [] []) k k [] := by
  match rest with
  | [] =>
    refine ⟨1, acc, by omega, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
      List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply condStore_ext <;> rfl
  | [true] =>
    refine ⟨1, acc, by omega, by omega, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
      List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
      Option.isSome_some, Option.isSome_none, Option.getD_some, cond_true, cond_false]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply condStore_ext <;> rfl
  | false :: bs =>
    refine ⟨1, by simp, by simp, ?_⟩
    apply OracleTM2.Run.ordinary rfl _ (.refl _)
    simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
      List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
      cond_true, cond_false, List.reverse_nil, List.nil_append]
    congr 1
    apply PlanarHom.OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · apply condStore_ext <;> rfl
  | true :: b :: bs =>
    have hstep : condOracleMachine.Run g (condCfg (some .readUnframe) (true :: b :: bs) acc [] [])
        (condCfg (some .readUnframe) bs (b :: acc) [] []) 1 1 [] := by
      apply OracleTM2.Run.ordinary rfl _ (.refl _)
      simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
      congr 1
      apply PlanarHom.OracleSubstitution.cfg_ext
      · rfl
      · rfl
      · apply condStore_ext <;> rfl
    have hrec := cond_readUnframe_run g bs (b :: acc)
    cases hu : BitEncoding.unframe bs with
    | none =>
      simp only [BitEncoding.unframe, hu, Option.bind_none] at hrec ⊢
      obtain ⟨k, qRem, hk, hq, hrun⟩ := hrec
      exact ⟨1 + k, qRem, by simp; omega, by simp at hq ⊢; omega, hstep.trans hrun⟩
    | some p =>
      rcases p with ⟨q, ctx⟩
      simp only [BitEncoding.unframe, hu, Option.bind_some] at hrec ⊢
      obtain ⟨k, hk, hq, hrun⟩ := hrec
      refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hstep.trans hrun
termination_by rest.length

/-- Concrete polynomial-time Turing reduction from `condDispatchFn g` to `g`. -/
noncomputable def condDispatchReduction (g : Bits → Bits) (pg : Polynomial ℕ)
    (hpg : ∀ q, (g q).length ≤ pg.eval q.length) :
    PolyTimeTuringReduction (condDispatchFn g) g where
  machine := condOracleMachine
  time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * pg + Polynomial.C 12
  computes z := by
    have hinit := cond_initial_eq z
    cases z with
    | nil =>
      have h1 : condOracleMachine.Run g (condCfg (some .start) [] [] [] [])
          (condCfg (some .halt) [] [] [] []) 1 1 [] := by
        apply OracleTM2.Run.ordinary rfl _ (.refl _)
        simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
          List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
        congr 1
        apply PlanarHom.OracleSubstitution.cfg_ext
        · rfl
        · rfl
        · apply condStore_ext <;> rfl
      rw [← hinit] at h1
      refine ⟨_, _, _, h1.trans (cond_halt_run g []), ?_⟩
      simp only [List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    | cons b rest =>
      cases b with
      | false =>
        have hstart : condOracleMachine.Run g (condCfg (some .start) (false :: rest) [] [] [])
            (condCfg (some .skipUnframe) rest [] [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
            List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
            cond_true, cond_false]
          congr 1
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · apply condStore_ext <;> rfl
        rw [← hinit] at hstart
        have hskip := cond_skipUnframe_run g rest
        cases hu : BitEncoding.unframe rest with
        | none =>
          simp only [hu] at hskip
          obtain ⟨k1, hk1, hrun⟩ := hskip
          obtain ⟨k2, hk2, hfail⟩ := cond_fail_run g [] [] [] []
          rw [show condDispatchFn g (false :: rest) = [] by simp [condDispatchFn, hu]]
          refine ⟨_, _, _, (hstart.trans hrun).trans hfail, ?_⟩
          simp only [List.length_nil, List.length_cons, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hk2 ⊢
          omega
        | some p =>
          rcases p with ⟨q, ctx⟩
          simp only [hu] at hskip
          obtain ⟨k1, hk1, hrun⟩ := hskip
          rw [show condDispatchFn g (false :: rest) = false :: ctx by simp [condDispatchFn, hu]]
          refine ⟨_, _, _, (hstart.trans hrun).trans (cond_halt_run g (false :: ctx)), ?_⟩
          simp only [List.length_cons, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
      | true =>
        have hstart : condOracleMachine.Run g (condCfg (some .start) (true :: rest) [] [] [])
            (condCfg (some .readUnframe) rest [] [] []) 1 1 [] := by
          apply OracleTM2.Run.ordinary rfl _ (.refl _)
          simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore,
            List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true]
          congr 1
          apply PlanarHom.OracleSubstitution.cfg_ext
          · rfl
          · rfl
          · apply condStore_ext <;> rfl
        rw [← hinit] at hstart
        have hread := cond_readUnframe_run g rest []
        cases hu : BitEncoding.unframe rest with
        | none =>
          simp only [hu] at hread
          obtain ⟨k1, qRem, hk1, hqRem, hrun⟩ := hread
          obtain ⟨k2, hk2, hfail⟩ := cond_fail_run g [] qRem [] []
          rw [show condDispatchFn g (true :: rest) = [] by simp [condDispatchFn, hu]]
          refine ⟨_, _, _, (hstart.trans hrun).trans hfail, ?_⟩
          simp only [List.length_nil, List.length_cons, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hqRem hk2 ⊢
          omega
        | some p =>
          rcases p with ⟨q, ctx⟩
          simp only [hu, List.append_nil] at hread
          obtain ⟨k1, hk1, hqle, hrun⟩ := hread
          have hrevQ := cond_move_run g .qRev .qStk (by decide) .revQ .doQuery rfl rfl
            (condStore ctx q.reverse [] [])
          dsimp only [condStore] at hrevQ
          have hrevQ' : Function.update (Function.update (condStore ctx q.reverse [] []) .qRev [])
              .qStk (q.reverse.reverse ++ []) = condStore ctx [] q [] := by
            apply condStore_ext <;> simp [condStore]
          rw [hrevQ'] at hrevQ
          have hq : condOracleMachine.continuation (condCfg (some .doQuery) ctx [] q []) =
              some .clearQ := rfl
          have hw : condOracleMachine.queryWord (condCfg (some .doQuery) ctx [] q []) = q := by
            simp [OracleTM2.queryWord, condCfg, condStore, condOracleMachine]
          have ha : condOracleMachine.answerCfg g (condCfg (some .doQuery) ctx [] q []) .clearQ =
              condCfg (some .clearQ) ctx [] q (g q) := by
            apply PlanarHom.OracleSubstitution.cfg_ext
            · rfl
            · rfl
            · dsimp only [OracleTM2.answerCfg]
              rw [hw]
              apply condStore_ext <;> simp [condCfg, condStore, condOracleMachine]
          have hclrQ := cond_clear_run g .qStk .clearQ .frameAns rfl rfl
            (condStore ctx [] q (g q))
          dsimp only [condStore] at hclrQ
          have hclrQ' : Function.update (condStore ctx [] q (g q)) .qStk [] =
              condStore ctx [] [] (g q) := by apply condStore_ext <;> rfl
          rw [hclrQ'] at hclrQ
          have hframe := cond_frameAns_run g (g q) ctx []
          simp only [List.append_nil] at hframe
          have hrest := cond_move_run g .qRev .inp (by decide) .restoreAns .pushTrue rfl rfl
            (condStore ctx (BitEncoding.frame (g q)).reverse [] [])
          dsimp only [condStore] at hrest
          have hrest' : Function.update
              (Function.update (condStore ctx (BitEncoding.frame (g q)).reverse [] []) .qRev [])
              .inp ((BitEncoding.frame (g q)).reverse.reverse ++ ctx) =
              condStore (BitEncoding.frame (g q) ++ ctx) [] [] [] := by
            apply condStore_ext <;> simp [condStore]
          rw [hrest'] at hrest
          have hpushT : condOracleMachine.Run g
              (condCfg (some .pushTrue) (BitEncoding.frame (g q) ++ ctx) [] [] [])
              (condCfg (some .halt) (true :: BitEncoding.frame (g q) ++ ctx) [] [] []) 1 1 [] := by
            apply OracleTM2.Run.ordinary rfl _ (.refl _)
            simp only [FinTM2.step, step, condOracleMachine, condProgram, stepAux, condCfg, condStore]
            congr 1
            apply PlanarHom.OracleSubstitution.cfg_ext
            · rfl
            · rfl
            · apply condStore_ext <;> rfl
          have hafterQ := (((hclrQ.trans hframe).trans hrest).trans hpushT).trans
            (cond_halt_run g (true :: BitEncoding.frame (g q) ++ ctx))
          dsimp only [condCfg] at ha
          rw [← ha] at hafterQ
          have hfromQ := OracleTM2.Run.query (m := condOracleMachine) .clearQ hq hafterQ
          have htot := ((hstart.trans hrun).trans hrevQ).trans hfromQ
          rw [show condDispatchFn g (true :: rest) = true :: BitEncoding.frame (g q) ++ ctx by
            simp [condDispatchFn, hu]]
          refine ⟨_, _, _, htot, ?_⟩
          have hgq : (g q).length ≤ pg.eval (true :: rest).length :=
            (hpg q).trans (natPolynomial_monotone pg (by simp; omega))
          simp only [hw, List.length_reverse, BitEncoding.frame_length,
            List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X] at hgq ⊢
          omega

/-- Conditional 0-or-1-query dispatch preserves `InFPO A`. -/
theorem InFPO.condDispatch {A : Oracle} {g : Bits → Bits} (hg : InFPO A g) :
    InFPO A (condDispatchFn g) := by
  obtain ⟨pg, hpg⟩ := inFPO_output_length_poly hg
  exact inFPO_trans ⟨condDispatchReduction g pg hpg⟩ hg

/-- High-level conditional query combinator: if `branch z` is `true`, query `g (mkQuery z)`
and pass the answer and `z` to `onQuery`; otherwise skip the query and compute `onSkip z`. -/
theorem InFPO.condQuery {A : Oracle} {g : Bits → Bits}
    {branch : Bits → Bool} {mkQuery : Bits → Bits}
    {onQuery : Bits → Bits → Bits} {onSkip : Bits → Bits}
    (hpre : PurePoly (fun z => branch z :: PlanarHom.Complexity.BitEncoding.frame (mkQuery z) ++ z))
    (hg : InFPO A g)
    (hpost : PurePoly (fun w =>
      match w with
      | true :: rest =>
          match PlanarHom.Complexity.BitEncoding.unframe rest with
          | some (ans, z) => onQuery ans z
          | none => []
      | false :: z => onSkip z
      | [] => [])) :
    InFPO A (fun z => if branch z then onQuery (g (mkQuery z)) z else onSkip z) := by
  have hcomp := InFPO.composePrePost hpre (InFPO.condDispatch hg) hpost
  refine inFPO_of_fp_eq (fun z => ?_) hcomp
  cases hb : branch z <;>
    simp [condDispatchFn, PlanarHom.Complexity.BitEncoding.unframe_frame_append]

end Mathproof.FortnowGrochow
