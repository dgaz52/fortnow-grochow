module

public import Canonization.Basic
public import Canonization.Encodings
public import Canonization.OutputBounds
public import Canonization.ArithmeticBounds
public import Mathlib.Data.Nat.Log

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Deterministic Logarithmic Space (`FL`) and DLOGTIME-Uniform `AC^0`

This file provides concrete, bitstring-level formalizations of:

1. **Deterministic Logarithmic Space (`FL`)** on `Bits → Bits`:
   - `LogSpaceTransducer`: a standard 3-tape deterministic Turing transducer with a
     read-only input tape (`0 ≤ inPos ≤ input.length`), a read/write work tape over a
     finite alphabet `Γ` with explicit space accounting `max work.length workPos`, and a
     write-only append-only binary output tape.
   - `InFL`: computable by a `LogSpaceTransducer` within work-tape space
     `C * (Nat.clog 2 (x.length + 2) + 1)`.
   - Configuration-counting bound proving that every halting logspace run terminates in
     polynomially many steps and produces polynomially bounded output.

2. **DLOGTIME-Uniform `AC^0`** on `Bits → Bits`:
   - `LayeredCircuit N D`: an unbounded fan-in Boolean circuit of depth at most `D`
     (`const`, `input`, `notGate`, `andGate`, `orGate`), with wires strictly increasing
     in layer, and masked variable-length output `(valGate, maskGate)`.
   - `DLogTimeMachine`: a concrete bit-costed register machine operating on `O(log N)`-bit
     binary indices in time `O(log(N + 2))` (Direct Connection Language uniformity).
   - `InDLOGTIMEUniformAC0`: constant-depth, polynomial-size, DLOGTIME-uniform circuit
     families computing `f : Bits → Bits`.
-/

namespace Mathproof.FortnowGrochow

/-! ## 1. Logarithmic Bounds and Bit-Length Helpers -/

/-- Logarithmic space/time budget `C * (Nat.clog 2 (n + 2) + 1)`. -/
def logSpaceBound (C n : ℕ) : ℕ :=
  C * (Nat.clog 2 (n + 2) + 1)

theorem log2_le_clog2 (n : ℕ) : Nat.log2 n ≤ Nat.clog 2 (n + 2) := by
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [Nat.log2_eq_log_two]
    exact (Nat.log_le_clog 2 n).trans (Nat.clog_mono_right 2 (by omega))

theorem log2_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

theorem clog2_pos (n : ℕ) : 1 ≤ Nat.clog 2 (n + 2) := by
  have h : 1 < n + 2 := by omega
  have h0 : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by omega) h
  omega

theorem two_pow_clog2_le (n : ℕ) : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by
  have hpos : 1 ≤ Nat.clog 2 (n + 2) := clog2_pos n
  have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
    have := (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mp (Nat.sub_lt hpos Nat.zero_lt_one)
    exact this
  have heq : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  omega

/-! ## 2. Deterministic Logarithmic Space (`FL`) -/

/-- Tape head movement direction. -/
inductive TapeMove : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Apply a head movement on a read-only tape of length `len`, clamping to `[0, len]`. -/
def TapeMove.applyClamped (pos len : ℕ) : TapeMove → ℕ
  | .left => pos - 1
  | .stay => pos
  | .right => min len (pos + 1)

theorem TapeMove.applyClamped_le {pos len : ℕ} (h : pos ≤ len) (m : TapeMove) :
    m.applyClamped pos len ≤ len := by
  cases m <;> simp [TapeMove.applyClamped] <;> omega

/-- Apply a head movement on a one-way infinite work tape (`ℕ`-indexed). -/
def TapeMove.apply (pos : ℕ) : TapeMove → ℕ
  | .left => pos - 1
  | .stay => pos
  | .right => pos + 1

/-- Read cell `j` of a work tape, returning `blank` past the stored prefix. -/
def readWork {Γ : Type} (blank : Γ) (tape : List Γ) (j : ℕ) : Γ :=
  tape.getD j blank

/-- Write symbol `sym` to cell `j` of a work tape, padding with `blank` if `j ≥ tape.length`. -/
def writeWork {Γ : Type} (blank : Γ) (tape : List Γ) (j : ℕ) (sym : Γ) : List Γ :=
  if j < tape.length then
    tape.set j sym
  else
    tape ++ List.replicate (j - tape.length) blank ++ [sym]

theorem writeWork_length {Γ : Type} (blank : Γ) (tape : List Γ) (j : ℕ) (sym : Γ) :
    (writeWork blank tape j sym).length = max tape.length (j + 1) := by
  unfold writeWork
  split_ifs with h
  · simp [List.length_set]
    omega
  · simp
    omega

theorem readWork_writeWork_self {Γ : Type} (blank : Γ) (tape : List Γ) (j : ℕ) (sym : Γ) :
    readWork blank (writeWork blank tape j sym) j = sym := by
  unfold readWork writeWork
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]
  · have hlen : (tape ++ List.replicate (j - tape.length) blank).length = j := by
      simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (tape ++ List.replicate (j - tape.length) blank).length ≤ j),
      hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

theorem readWork_writeWork_ne {Γ : Type} (blank : Γ) (tape : List Γ) {i j : ℕ}
    (hne : i ≠ j) (sym : Γ) :
    readWork blank (writeWork blank tape j sym) i = readWork blank tape i := by
  unfold readWork writeWork
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  · simp only [List.getD_eq_getElem?_getD]
    by_cases hi : i < tape.length
    · rw [List.append_assoc, List.getElem?_append_left hi]
    · by_cases hij : i < j
      · have h1 : i < (tape ++ List.replicate (j - tape.length) blank).length := by
          simp; omega
        rw [List.getElem?_append_left h1, List.getElem?_append_right (by omega : tape.length ≤ i)]
        rw [List.getElem?_replicate]
        have hlt : i - tape.length < j - tape.length := by omega
        simp [hlt, List.getElem?_eq_none (by omega : tape.length ≤ i)]
      · have hgt : j < i := by omega
        have hlen : (tape ++ List.replicate (j - tape.length) blank ++ [sym]).length ≤ i := by
          simp; omega
        rw [List.getElem?_eq_none hlen, List.getElem?_eq_none (by omega : tape.length ≤ i)]

/-- A deterministic 3-tape Turing transducer:
- read-only input tape (head in `[0, input.length]`, reading `input[inPos]?`),
- read/write work tape over a finite alphabet `Γ` with blank symbol `blank`,
- write-only append-only binary output tape.
Returning `none` from `delta` halts the machine. -/
structure LogSpaceTransducer where
  Q : Type
  [finQ : Fintype Q]
  [decQ : DecidableEq Q]
  Γ : Type
  [finΓ : Fintype Γ]
  [decΓ : DecidableEq Γ]
  blank : Γ
  q0 : Q
  /-- Transition function `(q, inSym?, workSym) ↦
      none` (halt) or `some (q', inMove, writeSym, workMove, outEmit?)`. -/
  delta : Q → Option Bool → Γ → Option (Q × TapeMove × Γ × TapeMove × Option Bool)

attribute [instance] LogSpaceTransducer.finQ LogSpaceTransducer.decQ
  LogSpaceTransducer.finΓ LogSpaceTransducer.decΓ

/-- Full configuration of a `LogSpaceTransducer`. -/
structure LogSpaceTransducer.Cfg (M : LogSpaceTransducer) where
  state : M.Q
  inPos : ℕ
  work : List M.Γ
  workPos : ℕ
  output : Bits

/-- Initial configuration: state `q0`, input head at `0`, empty work tape at `0`, empty output. -/
def LogSpaceTransducer.initCfg (M : LogSpaceTransducer) : M.Cfg :=
  ⟨M.q0, 0, [], 0, []⟩

/-- Work-tape space used by configuration `c`: covers both the allocated work tape and
the work-head position (preventing unbounded head-position counters). -/
def LogSpaceTransducer.workSpace (M : LogSpaceTransducer) (c : M.Cfg) : ℕ :=
  max c.work.length c.workPos

@[simp] theorem LogSpaceTransducer.workSpace_initCfg (M : LogSpaceTransducer) :
    M.workSpace M.initCfg = 0 := rfl

/-- Single deterministic step of `M` on `input`. Returns `none` iff `M` halts. -/
def LogSpaceTransducer.step (M : LogSpaceTransducer) (input : Bits) (c : M.Cfg) : Option M.Cfg :=
  match M.delta c.state input[c.inPos]? (readWork M.blank c.work c.workPos) with
  | none => none
  | some (q', inMove, wSym, workMove, outEmit) =>
      let work' := writeWork M.blank c.work c.workPos wSym
      let out' := match outEmit with
        | none => c.output
        | some b => c.output ++ [b]
      some ⟨q', inMove.applyClamped c.inPos input.length, work', workMove.apply c.workPos, out'⟩

/-- `M.RunSpace input S t c₁ c₂` holds when `M` transitions from `c₁` to `c₂` on `input`
in `t` steps, with every visited configuration using work-tape space at most `S`. -/
inductive LogSpaceTransducer.RunSpace (M : LogSpaceTransducer) (input : Bits) (S : ℕ) :
    ℕ → M.Cfg → M.Cfg → Prop
  | refl (c : M.Cfg) (hS : M.workSpace c ≤ S) :
      RunSpace M input S 0 c c
  | step {c₁ c₂ c₃ : M.Cfg} {t : ℕ}
      (hS : M.workSpace c₁ ≤ S)
      (hstep : M.step input c₁ = some c₂)
      (hrest : RunSpace M input S t c₂ c₃) :
      RunSpace M input S (t + 1) c₁ c₃

theorem LogSpaceTransducer.RunSpace.trans {M : LogSpaceTransducer} {input : Bits} {S t₁ t₂ : ℕ}
    {c₁ c₂ c₃ : M.Cfg}
    (h1 : M.RunSpace input S t₁ c₁ c₂) (h2 : M.RunSpace input S t₂ c₂ c₃) :
    M.RunSpace input S (t₁ + t₂) c₁ c₃ := by
  induction h1 with
  | refl _ _ => simpa using h2
  | step hS hstep _ ih =>
      rw [Nat.add_right_comm]
      exact RunSpace.step hS hstep (ih h2)

theorem LogSpaceTransducer.RunSpace.mono {M : LogSpaceTransducer} {input : Bits} {S₁ S₂ t : ℕ}
    {c₁ c₂ : M.Cfg} (hS : S₁ ≤ S₂) (h : M.RunSpace input S₁ t c₁ c₂) :
    M.RunSpace input S₂ t c₁ c₂ := by
  induction h with
  | refl c h => exact RunSpace.refl c (h.trans hS)
  | step h hstep _ ih => exact RunSpace.step (h.trans hS) hstep ih

theorem LogSpaceTransducer.RunSpace.single {M : LogSpaceTransducer} {input : Bits} {S : ℕ}
    {c₁ c₂ : M.Cfg} (hS₁ : M.workSpace c₁ ≤ S) (hS₂ : M.workSpace c₂ ≤ S)
    (hstep : M.step input c₁ = some c₂) :
    M.RunSpace input S 1 c₁ c₂ :=
  RunSpace.step hS₁ hstep (RunSpace.refl c₂ hS₂)

theorem LogSpaceTransducer.RunSpace.workSpace_end {M : LogSpaceTransducer} {input : Bits}
    {S t : ℕ} {c₁ c₂ : M.Cfg} (h : M.RunSpace input S t c₁ c₂) :
    M.workSpace c₂ ≤ S := by
  induction h with
  | refl _ hS => exact hS
  | step _ _ _ ih => exact ih

theorem LogSpaceTransducer.RunSpace.inPos_le {M : LogSpaceTransducer} {input : Bits}
    {S t : ℕ} {c₁ c₂ : M.Cfg} (h : M.RunSpace input S t c₁ c₂) (h1 : c₁.inPos ≤ input.length) :
    c₂.inPos ≤ input.length := by
  induction h with
  | refl _ _ => exact h1
  | @step c₁ c₂ c₃ t hS hstep hrest ih =>
      apply ih
      unfold LogSpaceTransducer.step at hstep
      cases hd : M.delta c₁.state input[c₁.inPos]? (readWork M.blank c₁.work c₁.workPos) with
      | none => simp [hd] at hstep
      | some res =>
          rcases res with ⟨q', inMove, wSym, workMove, outEmit⟩
          simp only [hd, Option.some.injEq] at hstep
          rw [← hstep]
          exact inMove.applyClamped_le h1

theorem LogSpaceTransducer.RunSpace.output_length_le {M : LogSpaceTransducer} {input : Bits}
    {S t : ℕ} {c₁ c₂ : M.Cfg} (h : M.RunSpace input S t c₁ c₂) :
    c₂.output.length ≤ c₁.output.length + t := by
  induction h with
  | refl _ _ => simp
  | @step c₁ c₂ c₃ t hS hstep hrest ih =>
      unfold LogSpaceTransducer.step at hstep
      cases hd : M.delta c₁.state input[c₁.inPos]? (readWork M.blank c₁.work c₁.workPos) with
      | none => simp [hd] at hstep
      | some res =>
          rcases res with ⟨q', inMove, wSym, workMove, outEmit⟩
          simp only [hd, Option.some.injEq] at hstep
          have hout : c₂.output.length ≤ c₁.output.length + 1 := by
            rw [← hstep]
            cases outEmit <;> simp
          omega

/-- Deterministic logarithmic space (`FL`): `f : Bits → Bits` is computed by a deterministic
3-tape `LogSpaceTransducer` whose work-tape space on input `x` is bounded by
`C * (Nat.clog 2 (x.length + 2) + 1)`. -/
def InFL (f : Bits → Bits) : Prop :=
  ∃ (M : LogSpaceTransducer) (C : ℕ),
    ∀ x : Bits, ∃ (t : ℕ) (cHalt : M.Cfg),
      M.RunSpace x (logSpaceBound C x.length) t M.initCfg cHalt ∧
      M.step x cHalt = none ∧
      cHalt.output = f x

/-! ### Configuration-Counting Time Bound for Halting LogSpace Runs -/

/-- Observable (output-independent) core of a `LogSpaceTransducer` configuration. -/
structure LogSpaceTransducer.CoreCfg (M : LogSpaceTransducer) where
  state : M.Q
  inPos : ℕ
  work : List M.Γ
  workPos : ℕ
  deriving DecidableEq

/-- Project a full configuration to its observable core. -/
def LogSpaceTransducer.Cfg.core {M : LogSpaceTransducer} (c : M.Cfg) : M.CoreCfg :=
  ⟨c.state, c.inPos, c.work, c.workPos⟩

/-- Single step on the observable core (independent of the write-only output tape). -/
def LogSpaceTransducer.stepCore (M : LogSpaceTransducer) (input : Bits) (c : M.CoreCfg) :
    Option M.CoreCfg :=
  match M.delta c.state input[c.inPos]? (readWork M.blank c.work c.workPos) with
  | none => none
  | some (q', inMove, wSym, workMove, _) =>
      some ⟨q', inMove.applyClamped c.inPos input.length,
        writeWork M.blank c.work c.workPos wSym, workMove.apply c.workPos⟩

theorem LogSpaceTransducer.step_core {M : LogSpaceTransducer} {input : Bits} {c₁ c₂ : M.Cfg}
    (h : M.step input c₁ = some c₂) :
    M.stepCore input c₁.core = some c₂.core := by
  unfold LogSpaceTransducer.step at h
  unfold LogSpaceTransducer.stepCore LogSpaceTransducer.Cfg.core
  cases hd : M.delta c₁.state input[c₁.inPos]? (readWork M.blank c₁.work c₁.workPos) with
  | none => simp [hd] at h
  | some res =>
      rcases res with ⟨q', inMove, wSym, workMove, outEmit⟩
      simp only [hd, Option.some.injEq] at h
      rw [← h]

theorem LogSpaceTransducer.step_none_iff_stepCore_none {M : LogSpaceTransducer} {input : Bits}
    (c : M.Cfg) :
    M.step input c = none ↔ M.stepCore input c.core = none := by
  unfold LogSpaceTransducer.step LogSpaceTransducer.stepCore LogSpaceTransducer.Cfg.core
  cases M.delta c.state input[c.inPos]? (readWork M.blank c.work c.workPos) <;> simp

/-- Bounded observable configuration for input length `n` and work space `S`. -/
def LogSpaceTransducer.BoundedCore (M : LogSpaceTransducer) (n S : ℕ) : Type :=
  M.Q × Fin (n + 1) × (Fin S → Option M.Γ) × Fin (S + 1)

instance (M : LogSpaceTransducer) (n S : ℕ) : Fintype (M.BoundedCore n S) := by
  unfold LogSpaceTransducer.BoundedCore
  infer_instance

/-- Inject a core configuration satisfying `inPos ≤ n` and `max work.length workPos ≤ S`
into `M.BoundedCore n S`. -/
def LogSpaceTransducer.toBoundedCore {M : LogSpaceTransducer} {n S : ℕ}
    (c : M.CoreCfg) (hin : c.inPos ≤ n) (_hw : c.work.length ≤ S) (hp : c.workPos ≤ S) :
    M.BoundedCore n S :=
  ⟨c.state, ⟨c.inPos, Nat.lt_succ_of_le hin⟩,
   fun i : Fin S => c.work[i.val]?,
   ⟨c.workPos, Nat.lt_succ_of_le hp⟩⟩

theorem LogSpaceTransducer.toBoundedCore_injective {M : LogSpaceTransducer} {n S : ℕ}
    {c₁ c₂ : M.CoreCfg}
    {hin₁ : c₁.inPos ≤ n} {hw₁ : c₁.work.length ≤ S} {hp₁ : c₁.workPos ≤ S}
    {hin₂ : c₂.inPos ≤ n} {hw₂ : c₂.work.length ≤ S} {hp₂ : c₂.workPos ≤ S}
    (h : M.toBoundedCore c₁ hin₁ hw₁ hp₁ = M.toBoundedCore c₂ hin₂ hw₂ hp₂) :
    c₁ = c₂ := by
  rcases c₁ with ⟨q₁, i₁, w₁, p₁⟩
  rcases c₂ with ⟨q₂, i₂, w₂, p₂⟩
  dsimp only at hw₁ hw₂
  have hq : q₁ = q₂ := congrArg Prod.fst h
  have hi : i₁ = i₂ := congrArg (fun p => p.2.1.val) h
  have hfn : (fun i : Fin S => w₁[i.val]?) = (fun i : Fin S => w₂[i.val]?) :=
    congrArg (fun p => p.2.2.1) h
  have hp : p₁ = p₂ := congrArg (fun p => p.2.2.2.val) h
  have hw : w₁ = w₂ := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < S
    · exact congrFun hfn ⟨k, hk⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst hq; subst hi; subst hw; subst hp
  rfl

/-- Iterate `stepCore` `k` times from `c`. -/
def LogSpaceTransducer.iterCore (M : LogSpaceTransducer) (input : Bits) :
    ℕ → M.CoreCfg → Option M.CoreCfg
  | 0, c => some c
  | k + 1, c => (M.stepCore input c).bind (M.iterCore input k)

theorem LogSpaceTransducer.iterCore_add (M : LogSpaceTransducer) (input : Bits)
    (a b : ℕ) (c : M.CoreCfg) :
    M.iterCore input (a + b) c = (M.iterCore input a c).bind (M.iterCore input b) := by
  induction a generalizing c with
  | zero => simp [iterCore]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [iterCore]
      cases h : M.stepCore input c with
      | none => simp
      | some c' => exact ih c'

theorem LogSpaceTransducer.iterCore_none_of_stepCore_none (M : LogSpaceTransducer) (input : Bits)
    {c : M.CoreCfg} (h : M.stepCore input c = none) (k : ℕ) (hk : 0 < k) :
    M.iterCore input k c = none := by
  cases k with
  | zero => omega
  | succ k => simp [iterCore, h]

theorem LogSpaceTransducer.RunSpace.iterCore_eq {M : LogSpaceTransducer} {input : Bits}
    {S t : ℕ} {c₁ c₂ : M.Cfg} (h : M.RunSpace input S t c₁ c₂) :
    M.iterCore input t c₁.core = some c₂.core := by
  induction h with
  | refl _ _ => rfl
  | step _ hstep _ ih =>
      simp only [iterCore, M.step_core hstep, Option.bind_some, ih]

theorem LogSpaceTransducer.RunSpace.prefix_cfg {M : LogSpaceTransducer} {input : Bits}
    {S t : ℕ} {c₁ c₂ : M.Cfg} (h : M.RunSpace input S t c₁ c₂) (i : ℕ) (hi : i ≤ t) :
    ∃ ci : M.Cfg, M.RunSpace input S i c₁ ci ∧ M.RunSpace input S (t - i) ci c₂ := by
  induction h generalizing i with
  | refl c hS =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨c, RunSpace.refl c hS, RunSpace.refl c hS⟩
  | @step c₁ c₂' c₃ t' hS hstep hrest ih =>
      cases i with
      | zero =>
          exact ⟨c₁, RunSpace.refl c₁ hS, RunSpace.step hS hstep hrest⟩
      | succ i =>
          obtain ⟨ci, h1, h2⟩ := ih i (by omega)
          exact ⟨ci, RunSpace.step hS hstep h1, by simpa [Nat.succ_sub_succ] using h2⟩

/-- In any halting deterministic run of `M` within work space `S`, the number of steps is
strictly less than `Fintype.card (M.BoundedCore input.length S)`. -/
theorem LogSpaceTransducer.RunSpace.halts_steps_lt_card {M : LogSpaceTransducer} {input : Bits}
    {S t : ℕ} {cHalt : M.Cfg}
    (hrun : M.RunSpace input S t M.initCfg cHalt)
    (hhalt : M.step input cHalt = none) :
    t < Fintype.card (M.BoundedCore input.length S) := by
  by_contra hge
  have hle : Fintype.card (M.BoundedCore input.length S) < t + 1 := by omega
  let cfgAt : Fin (t + 1) → M.Cfg := fun i =>
    (hrun.prefix_cfg i.val (Nat.le_of_lt_succ i.isLt)).choose
  have hcfgAt : ∀ i : Fin (t + 1),
      M.RunSpace input S i.val M.initCfg (cfgAt i) ∧
      M.RunSpace input S (t - i.val) (cfgAt i) cHalt := fun i =>
    (hrun.prefix_cfg i.val (Nat.le_of_lt_succ i.isLt)).choose_spec
  let f : Fin (t + 1) → M.BoundedCore input.length S := fun i =>
    let hi := (hcfgAt i).1
    M.toBoundedCore (cfgAt i).core
      (hi.inPos_le (Nat.zero_le _))
      (le_trans (le_max_left _ _) hi.workSpace_end)
      (le_trans (le_max_right _ _) hi.workSpace_end)
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hfij, hne⟩ := hnotinj
  have hcore : (cfgAt i).core = (cfgAt j).core := M.toBoundedCore_injective hfij
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hfij.symm hne.symm hcore.symm (by omega)
  -- Since `iterCore (t - i) (cfgAt i).core = some cHalt.core` and `(cfgAt i).core = (cfgAt j).core`,
  -- we reach `cHalt.core` in `t - j` steps AND still have `j - i > 0` steps left, contradiction!
  have hi_end : M.iterCore input (t - i.val) (cfgAt i).core = some cHalt.core :=
    (hcfgAt i).2.iterCore_eq
  have hj_end : M.iterCore input (t - j.val) (cfgAt j).core = some cHalt.core :=
    (hcfgAt j).2.iterCore_eq
  rw [← hcore] at hj_end
  have hsplit : t - i.val = (t - j.val) + (j.val - i.val) := by omega
  rw [hsplit, M.iterCore_add, hj_end, Option.bind_some] at hi_end
  have hnone := M.iterCore_none_of_stepCore_none input
    ((M.step_none_iff_stepCore_none cHalt).mp hhalt) (j.val - i.val) (by omega)
  rw [hnone] at hi_end
  cases hi_end

theorem LogSpaceTransducer.card_boundedCore_eq (M : LogSpaceTransducer) (n S : ℕ) :
    Fintype.card (M.BoundedCore n S) =
      Fintype.card M.Q * (n + 1) * (S + 1) * (Fintype.card M.Γ + 1) ^ S := by
  unfold LogSpaceTransducer.BoundedCore
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_option, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  ring

/-- Every `FL` function has polynomially bounded halting time and output length. -/
theorem InFL.exists_poly_output_bound {f : Bits → Bits} (hf : InFL f) :
    ∃ C k : ℕ, 1 ≤ C ∧ 1 ≤ k ∧ ∀ x : Bits, (f x).length ≤ C * (x.length + 2) ^ k := by
  obtain ⟨M, C₀, hM⟩ := hf
  set b := Fintype.card M.Γ + 1
  set r := Nat.clog 2 b + 1
  have hb : b ≤ 2 ^ r := (Nat.le_pow_clog (by omega) b).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  set k := 1 + 1 + r * C₀
  set C := (Fintype.card M.Q + 1) * (3 * C₀ + 1) * 2 ^ (2 * r * C₀) + 1
  refine ⟨C, k, by omega, by omega, fun x => ?_⟩
  obtain ⟨t, cHalt, hrun, hhalt, hout⟩ := hM x
  have hlen : (f x).length ≤ t := by
    rw [← hout]
    simpa [LogSpaceTransducer.initCfg] using hrun.output_length_le
  have ht : t < Fintype.card (M.BoundedCore x.length (logSpaceBound C₀ x.length)) :=
    hrun.halts_steps_lt_card hhalt
  have hcard : Fintype.card (M.BoundedCore x.length (logSpaceBound C₀ x.length)) =
      Fintype.card M.Q * (x.length + 1) * (logSpaceBound C₀ x.length + 1) *
        b ^ logSpaceBound C₀ x.length :=
    M.card_boundedCore_eq x.length (logSpaceBound C₀ x.length)
  set L := Nat.clog 2 (x.length + 2)
  have hL_le : L ≤ 2 * (x.length + 2) := by
    have hlt : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ 2 * (x.length + 2) := two_pow_clog2_le x.length
    omega
  have hS_le : logSpaceBound C₀ x.length + 1 ≤ (3 * C₀ + 1) * (x.length + 2) := by
    unfold logSpaceBound
    have : C₀ * (L + 1) + 1 ≤ (3 * C₀ + 1) * (x.length + 2) := by nlinarith
    exact this
  have hpow : b ^ logSpaceBound C₀ x.length ≤ 2 ^ (2 * r * C₀) * (x.length + 2) ^ (r * C₀) := by
    unfold logSpaceBound
    calc b ^ (C₀ * (L + 1))
        ≤ (2 ^ r) ^ (C₀ * (L + 1)) := Nat.pow_le_pow_left hb _
      _ = 2 ^ (r * C₀ * L + r * C₀) := by rw [← pow_mul]; congr 1; ring
      _ = (2 ^ L) ^ (r * C₀) * 2 ^ (r * C₀) := by rw [pow_add, ← pow_mul]; ring
      _ ≤ (2 * (x.length + 2)) ^ (r * C₀) * 2 ^ (r * C₀) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (two_pow_clog2_le x.length) _)
      _ = 2 ^ (2 * r * C₀) * (x.length + 2) ^ (r * C₀) := by
          rw [mul_pow]
          have : 2 ^ (r * C₀) * 2 ^ (r * C₀) = 2 ^ (2 * r * C₀) := by
            rw [← pow_add]; congr 1; ring
          calc 2 ^ (r * C₀) * (x.length + 2) ^ (r * C₀) * 2 ^ (r * C₀)
              = (2 ^ (r * C₀) * 2 ^ (r * C₀)) * (x.length + 2) ^ (r * C₀) := by ring
            _ = 2 ^ (2 * r * C₀) * (x.length + 2) ^ (r * C₀) := by rw [this]
  have h1 : Fintype.card M.Q * (x.length + 1) ≤ (Fintype.card M.Q + 1) * (x.length + 2) :=
    Nat.mul_le_mul (Nat.le_succ _) (by omega)
  have h2 : Fintype.card M.Q * (x.length + 1) * (logSpaceBound C₀ x.length + 1) *
      b ^ logSpaceBound C₀ x.length ≤ C * (x.length + 2) ^ k := by
    calc Fintype.card M.Q * (x.length + 1) * (logSpaceBound C₀ x.length + 1) *
            b ^ logSpaceBound C₀ x.length
        ≤ ((Fintype.card M.Q + 1) * (x.length + 2)) *
            ((3 * C₀ + 1) * (x.length + 2)) *
            (2 ^ (2 * r * C₀) * (x.length + 2) ^ (r * C₀)) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 hS_le) hpow
      _ = ((Fintype.card M.Q + 1) * (3 * C₀ + 1) * 2 ^ (2 * r * C₀)) *
            (x.length + 2) ^ k := by
          simp only [k, pow_add, pow_one]; ring
      _ ≤ C * (x.length + 2) ^ k := Nat.mul_le_mul_right _ (Nat.le_succ _)
  calc (f x).length ≤ t := hlen
    _ ≤ Fintype.card (M.BoundedCore x.length (logSpaceBound C₀ x.length)) := Nat.le_of_lt ht
    _ = Fintype.card M.Q * (x.length + 1) * (logSpaceBound C₀ x.length + 1) *
          b ^ logSpaceBound C₀ x.length := hcard
    _ ≤ C * (x.length + 2) ^ k := h2

/-- Pointwise equality preserves `InFL`. -/
theorem inFL_of_eq {f g : Bits → Bits} (h : ∀ x, f x = g x) (hg : InFL g) : InFL f := by
  rwa [show f = g from funext h]

/-- Sanity check: the identity function `id : Bits → Bits` is in `FL`. -/
theorem inFL_id : InFL id := by
  let M : LogSpaceTransducer := {
    Q := Unit
    Γ := Unit
    blank := ()
    q0 := ()
    delta := fun _ inSym _ =>
      match inSym with
      | none => none
      | some b => some ((), .right, (), .stay, some b)
  }
  refine ⟨M, 1, fun x => ?_⟩
  have hloop : ∀ d : ℕ, d ≤ x.length → ∀ w : List Unit, w.length ≤ 1 →
      ∃ w' : List Unit, w'.length ≤ 1 ∧
        M.RunSpace x 1 d
          ⟨(), x.length - d, w, 0, x.take (x.length - d)⟩
          ⟨(), x.length, w', 0, x⟩ := by
    intro d hd
    induction d with
    | zero =>
        intro w hw
        refine ⟨w, hw, ?_⟩
        simp only [Nat.sub_zero, List.take_length]
        exact LogSpaceTransducer.RunSpace.refl _ (by simp [LogSpaceTransducer.workSpace]; omega)
    | succ d ih =>
        intro w hw
        have hlt : x.length - (d + 1) < x.length := by omega
        set w1 := writeWork () w 0 ()
        have hw1 : w1.length ≤ 1 := by
          rw [writeWork_length]; omega
        have hstep : M.step x ⟨(), x.length - (d + 1), w, 0, x.take (x.length - (d + 1))⟩ =
            some ⟨(), x.length - d, w1, 0, x.take (x.length - d)⟩ := by
          simp only [LogSpaceTransducer.step, M, List.getElem?_eq_getElem hlt,
            TapeMove.applyClamped, TapeMove.apply, Option.some.injEq,
            LogSpaceTransducer.Cfg.mk.injEq, true_and]
          refine ⟨by omega, rfl, ?_⟩
          have hsucc : x.length - d = (x.length - (d + 1)) + 1 := by omega
          rw [hsucc, List.take_succ_eq_append_getElem hlt]
        obtain ⟨w', hw', hrest⟩ := ih (by omega) w1 hw1
        refine ⟨w', hw', LogSpaceTransducer.RunSpace.step
          (by simp [LogSpaceTransducer.workSpace]; omega) hstep hrest⟩
  obtain ⟨w', hw', hrun⟩ := hloop x.length le_rfl [] (by simp)
  have hS : 1 ≤ logSpaceBound 1 x.length := by
    simp only [logSpaceBound, one_mul]
    omega
  refine ⟨x.length, ⟨(), x.length, w', 0, x⟩, ?_, ?_, rfl⟩
  · simpa [LogSpaceTransducer.initCfg] using hrun.mono hS
  · simp [LogSpaceTransducer.step, M]

/-! ## 3. Layered Unbounded Fan-In Boolean Circuits (`AC^0`) -/

/-- Gate kinds for unbounded fan-in Boolean circuits. -/
inductive GateKind (N : ℕ) : Type
  | const (b : Bool)
  | input (pos : Fin N)
  | notGate
  | andGate
  | orGate
  deriving DecidableEq, Repr

/-- Numeric tag encoding of `GateKind` for DLOGTIME Direct Connection Language queries. -/
def GateKind.tag {N : ℕ} : GateKind N → ℕ
  | .const false => 0
  | .const true => 1
  | .input _ => 2
  | .notGate => 3
  | .andGate => 4
  | .orGate => 5

/-- Input position argument of `GateKind` (`pos.val` for `input pos`, `0` otherwise). -/
def GateKind.inputPos {N : ℕ} : GateKind N → ℕ
  | .input pos => pos.val
  | _ => 0

/-- A layered unbounded fan-in Boolean circuit on `N` input bits with depth bound `D`.
Wires go strictly from lower layers to higher layers (`layer h < layer g`), ensuring
acyclicity and depth at most `D`. Variable-length outputs up to `maxOut` bits are
represented by pairs `(valGate i, maskGate i)`. -/
structure LayeredCircuit (N D : ℕ) where
  size : ℕ
  maxOut : ℕ
  kind : Fin size → GateKind N
  layer : Fin size → Fin (D + 1)
  wire : Fin size → Fin size → Bool
  wire_layer : ∀ g h : Fin size, wire h g = true → (layer h).val < (layer g).val
  valGate : Fin maxOut → Fin size
  maskGate : Fin maxOut → Fin size

/-- Structural recursion by layer upper bound `l` to evaluate gate `g` on input `x`. -/
def LayeredCircuit.evalGateAux {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool) :
    (l : ℕ) → (g : Fin C.size) → (C.layer g).val ≤ l → Bool
  | 0, g, _ =>
      match C.kind g with
      | .const b => b
      | .input pos => x pos
      | .notGate => true
      | .andGate => true
      | .orGate => false
  | l + 1, g, hl =>
      match C.kind g with
      | .const b => b
      | .input pos => x pos
      | .notGate =>
          !(List.finRange C.size).any fun h =>
            if hw : C.wire h g = true then
              C.evalGateAux x l h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le hl))
            else false
      | .andGate =>
          (List.finRange C.size).all fun h =>
            if hw : C.wire h g = true then
              C.evalGateAux x l h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le hl))
            else true
      | .orGate =>
          (List.finRange C.size).any fun h =>
            if hw : C.wire h g = true then
              C.evalGateAux x l h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le hl))
            else false

theorem LayeredCircuit.evalGateAux_irrel {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool) :
    ∀ (l₁ l₂ : ℕ) (g : Fin C.size) (h₁ : (C.layer g).val ≤ l₁) (h₂ : (C.layer g).val ≤ l₂),
      C.evalGateAux x l₁ g h₁ = C.evalGateAux x l₂ g h₂ := by
  intro l₁
  induction l₁ with
  | zero =>
      intro l₂ g h₁ h₂
      cases l₂ with
      | zero => rfl
      | succ l₂ =>
          have hno : ∀ h : Fin C.size, C.wire h g ≠ true := fun h hw => by
            have := C.wire_layer g h hw
            omega
          simp only [evalGateAux]
          cases C.kind g with
          | const b => rfl
          | input pos => rfl
          | notGate =>
              have : (List.finRange C.size).any (fun h =>
                  if hw : C.wire h g = true then
                    C.evalGateAux x l₂ h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le h₂))
                  else false) = false := by
                simp only [List.any_eq_false]
                intro h _
                simp [hno h]
              simp [this]
          | andGate =>
              symm
              simp only [List.all_eq_true]
              intro h _
              simp [hno h]
          | orGate =>
              symm
              simp only [List.any_eq_false]
              intro h _
              simp [hno h]
  | succ l₁ ih =>
      intro l₂ g h₁ h₂
      cases l₂ with
      | zero =>
          have hno : ∀ h : Fin C.size, C.wire h g ≠ true := fun h hw => by
            have := C.wire_layer g h hw
            omega
          simp only [evalGateAux]
          cases C.kind g with
          | const b => rfl
          | input pos => rfl
          | notGate =>
              have : (List.finRange C.size).any (fun h =>
                  if hw : C.wire h g = true then
                    C.evalGateAux x l₁ h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le h₁))
                  else false) = false := by
                simp only [List.any_eq_false]
                intro h _
                simp [hno h]
              simp [this]
          | andGate =>
              simp only [List.all_eq_true]
              intro h _
              simp [hno h]
          | orGate =>
              simp only [List.any_eq_false]
              intro h _
              simp [hno h]
      | succ l₂ =>
          simp only [evalGateAux]
          cases C.kind g with
          | const b => rfl
          | input pos => rfl
          | notGate =>
              dsimp only
              congr 1
              apply List.any_congr rfl
              intro h
              split_ifs with hw
              · exact ih l₂ h _ _
              · rfl
          | andGate =>
              dsimp only
              apply List.all_congr rfl
              intro h
              split_ifs with hw
              · exact ih l₂ h _ _
              · rfl
          | orGate =>
              dsimp only
              apply List.any_congr rfl
              intro h
              split_ifs with hw
              · exact ih l₂ h _ _
              · rfl

/-- Evaluate gate `g` of layered circuit `C` on input `x : Fin N → Bool`. -/
def LayeredCircuit.evalGate {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool)
    (g : Fin C.size) : Bool :=
  C.evalGateAux x (C.layer g).val g le_rfl

theorem LayeredCircuit.evalGate_eq_evalGateAux {N D : ℕ} (C : LayeredCircuit N D)
    (x : Fin N → Bool) (g : Fin C.size) {l : ℕ} (hl : (C.layer g).val ≤ l) :
    C.evalGate x g = C.evalGateAux x l g hl :=
  C.evalGateAux_irrel x (C.layer g).val l g le_rfl hl

theorem LayeredCircuit.evalGate_const {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool)
    {g : Fin C.size} {b : Bool} (hk : C.kind g = .const b) :
    C.evalGate x g = b := by
  rw [C.evalGate_eq_evalGateAux x g (Nat.le_succ _)]
  simp [evalGateAux, hk]

theorem LayeredCircuit.evalGate_input {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool)
    {g : Fin C.size} {pos : Fin N} (hk : C.kind g = .input pos) :
    C.evalGate x g = x pos := by
  rw [C.evalGate_eq_evalGateAux x g (Nat.le_succ _)]
  simp [evalGateAux, hk]

theorem LayeredCircuit.evalGate_andGate {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool)
    {g : Fin C.size} (hk : C.kind g = .andGate) :
    C.evalGate x g = true ↔ ∀ h : Fin C.size, C.wire h g = true → C.evalGate x h = true := by
  rw [C.evalGate_eq_evalGateAux x g (Nat.le_succ _)]
  simp only [evalGateAux, hk, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro hall h hw
    have hh := hall h
    simp only [hw, ↓reduceDIte] at hh
    rw [C.evalGate_eq_evalGateAux x h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le (Nat.le_succ _)))]
    exact hh
  · intro hall h
    split_ifs with hw
    · rw [← C.evalGate_eq_evalGateAux x h]
      exact hall h hw
    · rfl

theorem LayeredCircuit.evalGate_orGate {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool)
    {g : Fin C.size} (hk : C.kind g = .orGate) :
    C.evalGate x g = true ↔ ∃ h : Fin C.size, C.wire h g = true ∧ C.evalGate x h = true := by
  rw [C.evalGate_eq_evalGateAux x g (Nat.le_succ _)]
  simp only [evalGateAux, hk, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨h, hh⟩
    split_ifs at hh with hw
    refine ⟨h, hw, ?_⟩
    rw [C.evalGate_eq_evalGateAux x h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le (Nat.le_succ _)))]
    exact hh
  · rintro ⟨h, hw, heval⟩
    refine ⟨h, ?_⟩
    simp only [hw, ↓reduceDIte]
    rw [← C.evalGate_eq_evalGateAux x h]
    exact heval

theorem LayeredCircuit.evalGate_notGate {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool)
    {g : Fin C.size} (hk : C.kind g = .notGate) :
    C.evalGate x g = true ↔ ∀ h : Fin C.size, C.wire h g = true → C.evalGate x h = false := by
  rw [C.evalGate_eq_evalGateAux x g (Nat.le_succ _)]
  simp only [evalGateAux, hk, Bool.not_eq_true', List.any_eq_false, List.mem_finRange, true_implies]
  constructor
  · intro hall h hw
    have hh := hall h
    simp only [hw, ↓reduceDIte, Bool.not_eq_true] at hh
    rw [C.evalGate_eq_evalGateAux x h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le (Nat.le_succ _)))]
    exact hh
  · intro hall h
    split_ifs with hw
    · rw [← C.evalGate_eq_evalGateAux x h, hall h hw]
      decide
    · decide

theorem LayeredCircuit.evalGate_notGate_unique {N D : ℕ} (C : LayeredCircuit N D)
    (x : Fin N → Bool) {g h₀ : Fin C.size}
    (hk : C.kind g = .notGate) (huniq : ∀ h : Fin C.size, C.wire h g = true ↔ h = h₀) :
    C.evalGate x g = !(C.evalGate x h₀) := by
  cases hb : C.evalGate x h₀ with
  | false =>
      simp only [Bool.not_false]
      rw [C.evalGate_notGate x hk]
      intro h hw
      rw [(huniq h).mp hw]
      exact hb
  | true =>
      simp only [Bool.not_true]
      by_contra hne
      have htrue : C.evalGate x g = true := by cases h : C.evalGate x g <;> simp_all
      have hfalse := (C.evalGate_notGate x hk).mp htrue h₀ ((huniq h₀).mpr rfl)
      rw [hb] at hfalse
      cases hfalse

/-- Assemble a variable-length bitstring from masked output bits `(val i, mask i)`. -/
def evalMaskedOutput (maxOut : ℕ) (val mask : Fin maxOut → Bool) : Bits :=
  (List.finRange maxOut).filterMap fun i => if mask i then some (val i) else none

/-- View a bitstring `z : Bits` as a Boolean vector `Fin z.length → Bool`. -/
def bitsToInput (z : Bits) : Fin z.length → Bool := fun i => z[i.val]'i.isLt

/-- Evaluate a layered circuit `C` on input `x : Fin N → Bool` to obtain its bitstring output. -/
def LayeredCircuit.evalCircuit {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool) : Bits :=
  evalMaskedOutput C.maxOut (fun i => C.evalGate x (C.valGate i))
    (fun i => C.evalGate x (C.maskGate i))

private theorem filterMap_finRange_prefix (M L : ℕ) (hLM : L ≤ M)
    (val mask : Fin M → Bool) (out : Bits)
    (houtLen : out.length = L)
    (hmask : ∀ i : Fin M, mask i = decide (i.val < L))
    (hval : ∀ i : Fin M, (hi : i.val < out.length) → val i = out[i.val]) :
    evalMaskedOutput M val mask = out := by
  unfold evalMaskedOutput
  have hgen : ∀ k : ℕ, (hk : k ≤ M) →
      ((List.finRange M).take k).filterMap (fun i => if mask i then some (val i) else none) =
      out.take (min k L) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hklt : k < M := by omega
        have htake : (List.finRange M).take (k + 1) =
            (List.finRange M).take k ++ [⟨k, hklt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; exact hklt)]
          simp
        rw [htake, List.filterMap_append, ih (by omega)]
        simp only [List.filterMap_cons, List.filterMap_nil, hmask ⟨k, hklt⟩]
        by_cases hkL : k < L
        · have hkout : k < out.length := by omega
          have hmin1 : min (k + 1) L = k + 1 := by omega
          have hmin0 : min k L = k := by omega
          rw [hmin1, hmin0, decide_eq_true hkL]
          simp only [↓reduceIte, hval ⟨k, hklt⟩ hkout]
          rw [List.take_succ_eq_append_getElem hkout]
        · have hmin1 : min (k + 1) L = L := by omega
          have hmin0 : min k L = L := by omega
          rw [hmin1, hmin0, decide_eq_false hkL]
          simp
  have hM := hgen M le_rfl
  rw [List.take_of_length_le (by simp), Nat.min_eq_right hLM, ← houtLen, List.take_length] at hM
  exact hM

/-- Clean specification lemma for `LayeredCircuit.evalCircuit`: to prove `C.evalCircuit x = out`,
it suffices to show `out.length ≤ C.maxOut`, `maskGate i` evaluates to `decide (i < out.length)`,
and `valGate i` evaluates to `out[i]` for `i < out.length`. -/
theorem LayeredCircuit.evalCircuit_eq_of_spec {N D : ℕ} (C : LayeredCircuit N D)
    (x : Fin N → Bool) (out : Bits)
    (hlen : out.length ≤ C.maxOut)
    (hmask : ∀ i : Fin C.maxOut, C.evalGate x (C.maskGate i) = decide (i.val < out.length))
    (hval : ∀ i : Fin C.maxOut, (hi : i.val < out.length) →
      C.evalGate x (C.valGate i) = out[i.val]) :
    C.evalCircuit x = out :=
  filterMap_finRange_prefix C.maxOut out.length hlen _ _ out rfl hmask hval

/-! ## 4. DLOGTIME Register Machine and DLOGTIME-Uniform `AC^0` -/

/-- Reverse the low `width` bits of `x` (linear-time single tape scan on a multitape TM). -/
def bitRevNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | w + 1, x, acc => bitRevNat w (x / 2) (2 * acc + x % 2)

/-- Binary popcount of `x` (linear-time scan + amortized `O(1)` binary counter on a multitape TM). -/
def popcountNat : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcountNat ((n + 1) / 2)

/-- Instructions of a bit-costed DLOGTIME register machine with `R` registers.
Every instruction that reads a register is charged (at least) the bit-length of every
register it reads, plus one; shifts and `bitRev` are additionally charged the shift/width
amount, `popcount` is charged `2 * (log2 src + 1)` (matching amortized binary counting),
and `loadConst` is charged the bit-length of the constant. Only `jmp` (cost 1) and `halt`
(cost 0) read no register. With this charging, a multitape Turing machine holding each
register on its own tape simulates a run in time linear in its total cost plus input length.
Hence a `K * log N` cost budget corresponds to genuine multitape-TM DLOGTIME. -/
inductive DLogInstr (R : ℕ) : Type
  | loadConst (dst : Fin R) (val : ℕ)
  | copy (dst src : Fin R)
  | inc (dst : Fin R)
  | dec (dst : Fin R)
  | shl1 (dst src : Fin R)
  | shr1 (dst src : Fin R)
  | lsb (dst src : Fin R)
  | log2 (dst src : Fin R)
  | add (dst a b : Fin R)
  | sub (dst a b : Fin R)
  | eq (dst a b : Fin R)
  | lt (dst a b : Fin R)
  | bitAnd (dst a b : Fin R)
  | bitOr (dst a b : Fin R)
  | bitXor (dst a b : Fin R)
  | shl (dst src amt : Fin R)
  | shr (dst src amt : Fin R)
  | bitRev (dst src width : Fin R)
  | popcount (dst src : Fin R)
  | jz (cond : Fin R) (target : ℕ)
  | jnz (cond : Fin R) (target : ℕ)
  | jmp (target : ℕ)
  | halt
  deriving DecidableEq, Repr

/-- Bit-operation cost of executing an instruction `instr` in register state `regs`. -/
def DLogInstr.cost {R : ℕ} (regs : Fin R → ℕ) : DLogInstr R → ℕ
  | .loadConst _ val => Nat.log2 val + 1
  | .copy _ src => Nat.log2 (regs src) + 1
  | .inc dst => Nat.log2 (regs dst) + 1
  | .dec dst => Nat.log2 (regs dst) + 1
  | .shl1 _ src => Nat.log2 (regs src) + 1
  | .shr1 _ src => Nat.log2 (regs src) + 1
  | .lsb _ src => Nat.log2 (regs src) + 1
  | .log2 _ src => Nat.log2 (regs src) + 1
  | .add _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .sub _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .eq _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .lt _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .bitAnd _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .bitOr _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .bitXor _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .shl _ src amt => regs amt + Nat.log2 (regs src) + 1
  | .shr _ src amt => regs amt + Nat.log2 (regs src) + 1
  | .bitRev _ src width => regs width + Nat.log2 (regs src) + 1
  | .popcount _ src => 2 * (Nat.log2 (regs src) + 1)
  | .jz cond _ => Nat.log2 (regs cond) + 1
  | .jnz cond _ => Nat.log2 (regs cond) + 1
  | .jmp _ => 1
  | .halt => 0

/-- A deterministic bit-costed DLOGTIME register machine with at least 3 registers
(registers `0, 1, 2` receive inputs `(N, a, b)`; register `0` holds the output on halt). -/
structure DLogTimeMachine where
  numRegs : ℕ
  hRegs : 3 ≤ numRegs
  prog : List (DLogInstr numRegs)

/-- Execution state of a `DLogTimeMachine`. -/
structure DLogTimeMachine.State (M : DLogTimeMachine) where
  pc : ℕ
  regs : Fin M.numRegs → ℕ

/-- Initial state with inputs `(a₀, a₁, a₂)` loaded into registers `0, 1, 2`. -/
def DLogTimeMachine.initState (M : DLogTimeMachine) (a₀ a₁ a₂ : ℕ) : M.State where
  pc := 0
  regs := fun r =>
    if r.val = 0 then a₀
    else if r.val = 1 then a₁
    else if r.val = 2 then a₂
    else 0

/-- Execute a single instruction of `M`, returning `none` on halt or `some (nextState, bitCost)`. -/
def DLogTimeMachine.step (M : DLogTimeMachine) (s : M.State) : Option (M.State × ℕ) :=
  match M.prog[s.pc]? with
  | none => none
  | some instr =>
      let c := instr.cost s.regs
      match instr with
      | .halt => none
      | .loadConst dst val => some (⟨s.pc + 1, Function.update s.regs dst val⟩, c)
      | .copy dst src => some (⟨s.pc + 1, Function.update s.regs dst (s.regs src)⟩, c)
      | .inc dst => some (⟨s.pc + 1, Function.update s.regs dst (s.regs dst + 1)⟩, c)
      | .dec dst => some (⟨s.pc + 1, Function.update s.regs dst (s.regs dst - 1)⟩, c)
      | .shl1 dst src => some (⟨s.pc + 1, Function.update s.regs dst (2 * s.regs src)⟩, c)
      | .shr1 dst src => some (⟨s.pc + 1, Function.update s.regs dst (s.regs src / 2)⟩, c)
      | .lsb dst src => some (⟨s.pc + 1, Function.update s.regs dst (s.regs src % 2)⟩, c)
      | .log2 dst src => some (⟨s.pc + 1, Function.update s.regs dst (Nat.log2 (s.regs src))⟩, c)
      | .add dst a b => some (⟨s.pc + 1, Function.update s.regs dst (s.regs a + s.regs b)⟩, c)
      | .sub dst a b => some (⟨s.pc + 1, Function.update s.regs dst (s.regs a - s.regs b)⟩, c)
      | .eq dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (if s.regs a = s.regs b then 1 else 0)⟩, c)
      | .lt dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (if s.regs a < s.regs b then 1 else 0)⟩, c)
      | .bitAnd dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs a &&& s.regs b)⟩, c)
      | .bitOr dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs a ||| s.regs b)⟩, c)
      | .bitXor dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs a ^^^ s.regs b)⟩, c)
      | .shl dst src amt =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs src <<< s.regs amt)⟩, c)
      | .shr dst src amt =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs src >>> s.regs amt)⟩, c)
      | .bitRev dst src width =>
          some (⟨s.pc + 1, Function.update s.regs dst (bitRevNat (s.regs width) (s.regs src) 0)⟩, c)
      | .popcount dst src =>
          some (⟨s.pc + 1, Function.update s.regs dst (popcountNat (s.regs src))⟩, c)
      | .jz cond target =>
          some (⟨if s.regs cond = 0 then target else s.pc + 1, s.regs⟩, c)
      | .jnz cond target =>
          some (⟨if s.regs cond ≠ 0 then target else s.pc + 1, s.regs⟩, c)
      | .jmp target => some (⟨target, s.regs⟩, c)

/-- Multi-step execution of `M` accumulating total bit-operation cost `cost`. -/
inductive DLogTimeMachine.Run (M : DLogTimeMachine) : ℕ → M.State → M.State → Prop
  | refl (s : M.State) : Run M 0 s s
  | step {s₁ s₂ s₃ : M.State} {c rest : ℕ}
      (hstep : M.step s₁ = some (s₂, c))
      (hrest : Run M rest s₂ s₃) :
      Run M (c + rest) s₁ s₃

theorem DLogTimeMachine.Run.trans {M : DLogTimeMachine} {c₁ c₂ : ℕ} {s₁ s₂ s₃ : M.State}
    (h1 : M.Run c₁ s₁ s₂) (h2 : M.Run c₂ s₂ s₃) : M.Run (c₁ + c₂) s₁ s₃ := by
  induction h1 with
  | refl _ => simpa using h2
  | step hstep _ ih =>
      rw [Nat.add_assoc]
      exact Run.step hstep (ih h2)

/-- Bounded-step computable executor for `DLogTimeMachine`, returning `(finalState, totalCost)`. -/
def DLogTimeMachine.exec (M : DLogTimeMachine) : ℕ → M.State → M.State × ℕ
  | 0, s => (s, 0)
  | n + 1, s =>
      match M.step s with
      | none => (s, 0)
      | some (s', c) =>
          let res := M.exec n s'
          (res.1, c + res.2)

theorem DLogTimeMachine.exec_sound (M : DLogTimeMachine) (n : ℕ) (s : M.State) :
    M.Run (M.exec n s).2 s (M.exec n s).1 := by
  induction n generalizing s with
  | zero => exact Run.refl s
  | succ n ih =>
      simp only [exec]
      cases h : M.step s with
      | none => exact Run.refl s
      | some p =>
          rcases p with ⟨s', c⟩
          exact Run.step h (ih s')

/-- `M` computes `out` from inputs `(a₀, a₁, a₂)` within bit-operation budget `budget`. -/
def DLogTimeMachine.ComputesWithin (M : DLogTimeMachine) (a₀ a₁ a₂ out budget : ℕ) : Prop :=
  ∃ (cost : ℕ) (sHalt : M.State),
    M.Run cost (M.initState a₀ a₁ a₂) sHalt ∧
    M.step sHalt = none ∧
    sHalt.regs ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 2) M.hRegs⟩ = out ∧
    cost ≤ budget

/-- Prove `M.ComputesWithin` by symbolically executing `n` steps via `M.exec`. -/
theorem DLogTimeMachine.computesWithin_of_exec {M : DLogTimeMachine} (n : ℕ)
    {a₀ a₁ a₂ out budget : ℕ}
    (hhalt : M.step (M.exec n (M.initState a₀ a₁ a₂)).1 = none)
    (hout : (M.exec n (M.initState a₀ a₁ a₂)).1.regs ⟨0, by have := M.hRegs; omega⟩ = out)
    (hcost : (M.exec n (M.initState a₀ a₁ a₂)).2 ≤ budget) :
    M.ComputesWithin a₀ a₁ a₂ out budget :=
  ⟨_, _, M.exec_sound n (M.initState a₀ a₁ a₂), hhalt, hout, hcost⟩

theorem DLogTimeMachine.ComputesWithin.mono {M : DLogTimeMachine} {a₀ a₁ a₂ out b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (h : M.ComputesWithin a₀ a₁ a₂ out b₁) :
    M.ComputesWithin a₀ a₁ a₂ out b₂ := by
  rcases h with ⟨cost, sHalt, hrun, hhalt, hout, hcost⟩
  exact ⟨cost, sHalt, hrun, hhalt, hout, hcost.trans hb⟩

/-- A DLOGTIME-uniform `AC^0` circuit family: constant depth `D`, polynomial size and output
width, with all Direct Connection Language queries (`size`, `maxOut`, `gateKind.tag`,
`gateKind.inputPos`, `layer`, `wire`, `valGate`, `maskGate`) computable in bit-time
`K * (Nat.clog 2 (N + 2) + 1)`. -/
structure DLOGTIMEUniformAC0Family where
  D : ℕ
  circuits : (N : ℕ) → LayeredCircuit N D
  sizeC : ℕ
  sizeK : ℕ
  size_le : ∀ N, (circuits N).size ≤ sizeC * (N + 1) ^ sizeK
  outC : ℕ
  outK : ℕ
  maxOut_le : ∀ N, (circuits N).maxOut ≤ outC * (N + 1) ^ outK
  K : ℕ
  sizeMachine : DLogTimeMachine
  maxOutMachine : DLogTimeMachine
  kindTagMachine : DLogTimeMachine
  inputPosMachine : DLogTimeMachine
  layerMachine : DLogTimeMachine
  wireMachine : DLogTimeMachine
  valGateMachine : DLogTimeMachine
  maskGateMachine : DLogTimeMachine
  size_uniform : ∀ N,
    sizeMachine.ComputesWithin N 0 0 (circuits N).size (logSpaceBound K N)
  maxOut_uniform : ∀ N,
    maxOutMachine.ComputesWithin N 0 0 (circuits N).maxOut (logSpaceBound K N)
  kindTag_uniform : ∀ N (g : Fin (circuits N).size),
    kindTagMachine.ComputesWithin N g.val 0 ((circuits N).kind g).tag (logSpaceBound K N)
  inputPos_uniform : ∀ N (g : Fin (circuits N).size),
    inputPosMachine.ComputesWithin N g.val 0 ((circuits N).kind g).inputPos (logSpaceBound K N)
  layer_uniform : ∀ N (g : Fin (circuits N).size),
    layerMachine.ComputesWithin N g.val 0 ((circuits N).layer g).val (logSpaceBound K N)
  wire_uniform : ∀ N (h g : Fin (circuits N).size),
    wireMachine.ComputesWithin N h.val g.val
      (if (circuits N).wire h g then 1 else 0) (logSpaceBound K N)
  valGate_uniform : ∀ N (i : Fin (circuits N).maxOut),
    valGateMachine.ComputesWithin N i.val 0 ((circuits N).valGate i).val (logSpaceBound K N)
  maskGate_uniform : ∀ N (i : Fin (circuits N).maxOut),
    maskGateMachine.ComputesWithin N i.val 0 ((circuits N).maskGate i).val (logSpaceBound K N)

/-- DLOGTIME-uniform `AC^0` on `Bits → Bits`. -/
def InDLOGTIMEUniformAC0 (f : Bits → Bits) : Prop :=
  ∃ F : DLOGTIMEUniformAC0Family,
    ∀ z : Bits, (F.circuits z.length).evalCircuit (bitsToInput z) = f z

/-- Pointwise equality preserves `InDLOGTIMEUniformAC0`. -/
theorem inDLOGTIMEUniformAC0_of_eq {f g : Bits → Bits} (h : ∀ x, f x = g x)
    (hg : InDLOGTIMEUniformAC0 g) : InDLOGTIMEUniformAC0 f := by
  rwa [show f = g from funext h]

private def idCircuit (N : ℕ) : LayeredCircuit N 0 where
  size := N + 1
  maxOut := N
  kind := fun g =>
    if hg : g.val < N then .input ⟨g.val, hg⟩ else .const true
  layer := fun _ => ⟨0, Nat.zero_lt_one⟩
  wire := fun _ _ => false
  wire_layer := fun _ _ h => by cases h
  valGate := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  maskGate := fun _ => ⟨N, Nat.lt_succ_self N⟩

private def idKindTagM : DLogTimeMachine :=
  ⟨3, le_rfl,
    [.lt ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩,
     .jnz ⟨2, by omega⟩ 4,
     .loadConst ⟨0, by omega⟩ 1,
     .halt,
     .loadConst ⟨0, by omega⟩ 2,
     .halt]⟩

private def idInputPosM : DLogTimeMachine :=
  ⟨3, le_rfl,
    [.lt ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩,
     .jnz ⟨2, by omega⟩ 4,
     .loadConst ⟨0, by omega⟩ 0,
     .halt,
     .copy ⟨0, by omega⟩ ⟨1, by omega⟩,
     .halt]⟩

/-- Sanity check: the identity function `id : Bits → Bits` is in DLOGTIME-uniform `AC^0`. -/
theorem inDLOGTIMEUniformAC0_id : InDLOGTIMEUniformAC0 id := by
  let sizeM : DLogTimeMachine := ⟨3, le_rfl, [.inc ⟨0, by omega⟩, .halt]⟩
  let maxOutM : DLogTimeMachine := ⟨3, le_rfl, [.halt]⟩
  let zeroM : DLogTimeMachine := ⟨3, le_rfl, [.loadConst ⟨0, by omega⟩ 0, .halt]⟩
  let copy1M : DLogTimeMachine := ⟨3, le_rfl, [.copy ⟨0, by omega⟩ ⟨1, by omega⟩, .halt]⟩
  refine ⟨{
    D := 0
    circuits := idCircuit
    sizeC := 1
    sizeK := 1
    size_le := fun N => by simp [idCircuit]
    outC := 1
    outK := 1
    maxOut_le := fun N => by simp [idCircuit]
    K := 10
    sizeMachine := sizeM
    maxOutMachine := maxOutM
    kindTagMachine := idKindTagM
    inputPosMachine := idInputPosM
    layerMachine := zeroM
    wireMachine := zeroM
    valGateMachine := copy1M
    maskGateMachine := maxOutM
    size_uniform := fun N => by
      refine ⟨_, _, DLogTimeMachine.Run.step rfl (DLogTimeMachine.Run.refl _), rfl, ?_, ?_⟩
      · simp [DLogTimeMachine.initState, sizeM, idCircuit]
      · have := log2_le_clog2 N
        simp [logSpaceBound, DLogInstr.cost, DLogTimeMachine.initState]; omega
    maxOut_uniform := fun N => by
      refine ⟨0, _, DLogTimeMachine.Run.refl _, rfl, ?_, Nat.zero_le _⟩
      simp [DLogTimeMachine.initState, maxOutM, idCircuit]
    kindTag_uniform := fun N g => by
      have hgN : g.val ≤ N := Nat.le_of_lt_succ g.isLt
      have hlog : max (Nat.log2 g.val) (Nat.log2 N) ≤ Nat.clog 2 (N + 2) :=
        max_le ((log2_le_of_le hgN).trans (log2_le_clog2 N)) (log2_le_clog2 N)
      let s0 := idKindTagM.initState N g.val 0
      let r1 := Function.update s0.regs ⟨2, by decide⟩ (if g.val < N then 1 else 0)
      let s1 : idKindTagM.State := ⟨1, r1⟩
      have hstep0 : idKindTagM.step s0 = some (s1, max (Nat.log2 g.val) (Nat.log2 N) + 1) := rfl
      by_cases hlt : g.val < N
      · let s2 : idKindTagM.State := ⟨4, r1⟩
        let s3 : idKindTagM.State := ⟨5, Function.update r1 ⟨0, by decide⟩ 2⟩
        have hr2 : Nat.log2 (r1 ⟨2, by decide⟩) = 0 := by
          simp only [r1, Function.update_self]; split_ifs <;> decide
        have hstep1 : idKindTagM.step s1 = some (s2, 1) := by
          change some (⟨if r1 ⟨2, by decide⟩ ≠ 0 then 4 else 2, r1⟩, Nat.log2 (r1 ⟨2, by decide⟩) + 1) = some (s2, 1)
          rw [hr2]; simp [s2, r1, hlt]
        have hstep2 : idKindTagM.step s2 = some (s3, Nat.log2 2 + 1) := rfl
        have hhalt : idKindTagM.step s3 = none := rfl
        refine ⟨_, s3,
          DLogTimeMachine.Run.step hstep0
            (DLogTimeMachine.Run.step hstep1
              (DLogTimeMachine.Run.step hstep2 (DLogTimeMachine.Run.refl s3))),
          hhalt, ?_, ?_⟩
        · simp [s3, idCircuit, hlt, GateKind.tag]
        · have : Nat.log2 2 = 1 := by decide
          simp only [logSpaceBound]; omega
      · let s2 : idKindTagM.State := ⟨2, r1⟩
        let s3 : idKindTagM.State := ⟨3, Function.update r1 ⟨0, by decide⟩ 1⟩
        have hr2 : Nat.log2 (r1 ⟨2, by decide⟩) = 0 := by
          simp only [r1, Function.update_self]; split_ifs <;> decide
        have hstep1 : idKindTagM.step s1 = some (s2, 1) := by
          change some (⟨if r1 ⟨2, by decide⟩ ≠ 0 then 4 else 2, r1⟩, Nat.log2 (r1 ⟨2, by decide⟩) + 1) = some (s2, 1)
          rw [hr2]; simp [s2, r1, hlt]
        have hstep2 : idKindTagM.step s2 = some (s3, Nat.log2 1 + 1) := rfl
        have hhalt : idKindTagM.step s3 = none := rfl
        refine ⟨_, s3,
          DLogTimeMachine.Run.step hstep0
            (DLogTimeMachine.Run.step hstep1
              (DLogTimeMachine.Run.step hstep2 (DLogTimeMachine.Run.refl s3))),
          hhalt, ?_, ?_⟩
        · simp [s3, idCircuit, hlt, GateKind.tag]
        · have : Nat.log2 1 = 0 := by decide
          simp only [logSpaceBound]; omega
    inputPos_uniform := fun N g => by
      have hgN : g.val ≤ N := Nat.le_of_lt_succ g.isLt
      have hlog : max (Nat.log2 g.val) (Nat.log2 N) ≤ Nat.clog 2 (N + 2) :=
        max_le ((log2_le_of_le hgN).trans (log2_le_clog2 N)) (log2_le_clog2 N)
      let s0 := idInputPosM.initState N g.val 0
      let r1 := Function.update s0.regs ⟨2, by decide⟩ (if g.val < N then 1 else 0)
      let s1 : idInputPosM.State := ⟨1, r1⟩
      have hstep0 : idInputPosM.step s0 = some (s1, max (Nat.log2 g.val) (Nat.log2 N) + 1) := rfl
      by_cases hlt : g.val < N
      · let s2 : idInputPosM.State := ⟨4, r1⟩
        let s3 : idInputPosM.State := ⟨5, Function.update r1 ⟨0, by decide⟩ (r1 ⟨1, by decide⟩)⟩
        have hr2 : Nat.log2 (r1 ⟨2, by decide⟩) = 0 := by
          simp only [r1, Function.update_self]; split_ifs <;> decide
        have hstep1 : idInputPosM.step s1 = some (s2, 1) := by
          change some (⟨if r1 ⟨2, by decide⟩ ≠ 0 then 4 else 2, r1⟩, Nat.log2 (r1 ⟨2, by decide⟩) + 1) = some (s2, 1)
          rw [hr2]; simp [s2, r1, hlt]
        have hstep2 : idInputPosM.step s2 = some (s3, Nat.log2 (r1 ⟨1, by decide⟩) + 1) := rfl
        have hr1 : r1 ⟨1, by decide⟩ = g.val := by simp [idInputPosM, r1, s0, DLogTimeMachine.initState]
        have hhalt : idInputPosM.step s3 = none := rfl
        refine ⟨_, s3,
          DLogTimeMachine.Run.step hstep0
            (DLogTimeMachine.Run.step hstep1
              (DLogTimeMachine.Run.step hstep2 (DLogTimeMachine.Run.refl s3))),
          hhalt, ?_, ?_⟩
        · simp [idInputPosM, s3, r1, s0, DLogTimeMachine.initState, idCircuit, hlt, GateKind.inputPos]
        · rw [hr1]; have := le_max_left (Nat.log2 g.val) (Nat.log2 N)
          simp only [logSpaceBound]; omega
      · let s2 : idInputPosM.State := ⟨2, r1⟩
        let s3 : idInputPosM.State := ⟨3, Function.update r1 ⟨0, by decide⟩ 0⟩
        have hr2 : Nat.log2 (r1 ⟨2, by decide⟩) = 0 := by
          simp only [r1, Function.update_self]; split_ifs <;> decide
        have hstep1 : idInputPosM.step s1 = some (s2, 1) := by
          change some (⟨if r1 ⟨2, by decide⟩ ≠ 0 then 4 else 2, r1⟩, Nat.log2 (r1 ⟨2, by decide⟩) + 1) = some (s2, 1)
          rw [hr2]; simp [s2, r1, hlt]
        have hstep2 : idInputPosM.step s2 = some (s3, Nat.log2 0 + 1) := rfl
        have hhalt : idInputPosM.step s3 = none := rfl
        refine ⟨_, s3,
          DLogTimeMachine.Run.step hstep0
            (DLogTimeMachine.Run.step hstep1
              (DLogTimeMachine.Run.step hstep2 (DLogTimeMachine.Run.refl s3))),
          hhalt, ?_, ?_⟩
        · simp [s3, idCircuit, hlt, GateKind.inputPos]
        · have : Nat.log2 0 = 0 := by decide
          simp only [logSpaceBound]; omega
    layer_uniform := fun N g => by
      refine ⟨1, _, DLogTimeMachine.Run.step rfl (DLogTimeMachine.Run.refl _), rfl, ?_, ?_⟩
      · simp [zeroM, idCircuit]
      · simp [logSpaceBound]; omega
    wire_uniform := fun N h g => by
      refine ⟨1, _, DLogTimeMachine.Run.step rfl (DLogTimeMachine.Run.refl _), rfl, ?_, ?_⟩
      · simp [zeroM, idCircuit]
      · simp [logSpaceBound]; omega
    valGate_uniform := fun N i => by
      refine ⟨_, _, DLogTimeMachine.Run.step rfl (DLogTimeMachine.Run.refl _), rfl, ?_, ?_⟩
      · simp [DLogTimeMachine.initState, copy1M, idCircuit]
      · have hi : i.val ≤ N := le_of_lt (by simpa [idCircuit] using i.isLt)
        have := (log2_le_of_le hi).trans (log2_le_clog2 N)
        show Nat.log2 i.val + 1 + 0 ≤ 10 * (Nat.clog 2 (N + 2) + 1)
        omega
    maskGate_uniform := fun N i => by
      refine ⟨0, _, DLogTimeMachine.Run.refl _, rfl, ?_, Nat.zero_le _⟩
      simp [DLogTimeMachine.initState, maxOutM, idCircuit]
  }, fun z => ?_⟩
  apply LayeredCircuit.evalCircuit_eq_of_spec
  · simp [idCircuit]
  · intro i
    have hconst : (idCircuit z.length).kind ((idCircuit z.length).maskGate i) = .const true := by
      simp [idCircuit]
    rw [(idCircuit z.length).evalGate_const _ hconst]
    have hi : i.val < z.length := i.isLt
    simp [hi]
  · intro i hi
    have hi' : i.val < z.length := hi
    have hin : (idCircuit z.length).kind ((idCircuit z.length).valGate i) = .input ⟨i.val, hi'⟩ := by
      simp [idCircuit, hi']
    rw [(idCircuit z.length).evalGate_input _ hin]
    rfl

end Mathproof.FortnowGrochow
