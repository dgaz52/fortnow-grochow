module

public import Canonization.CircuitCore

@[expose] public section

set_option maxHeartbeats 1500000
namespace Mathproof.FortnowGrochow

/-! ## Section 5: DLOGTIME Uniformity Witnesses and `f_SAT_in_DLOGTIMEUniformAC0` -/

/-! ### Section 5a: Structured `SProg` Compiler and Bit-Cost Bounds -/

theorem log2_le_of_lt_pow {x k : ℕ} (hx : x < 2 ^ k) : Nat.log2 x ≤ k := by
  by_cases h0 : x = 0
  · subst h0; simp
  · rw [Nat.log2_eq_log_two]
    have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 h0
    have h2 : 2 ^ Nat.log 2 x < 2 ^ k := lt_of_le_of_lt h1 hx
    have h3 : Nat.log 2 x < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    omega

theorem satW_le_three_L (N : ℕ) : satW N ≤ 3 * (Nat.clog 2 (N + 2) + 1) := by
  have h1 := satW_le_clog N
  have h2 := clog2_pos N
  omega

theorem log2_gate_le {N : ℕ} (g : Fin (satCircuit N).size) :
    Nat.log2 g.val ≤ 14 * satW N + 5 := by
  apply log2_le_of_lt_pow
  have hlt : g.val < satNumTags * 2 ^ satPayBits (satW N) := g.isLt
  have hpow : 2 ^ (14 * satW N + 5) = 32 * 2 ^ (14 * satW N) := by rw [pow_add]; ring
  unfold satNumTags satPayBits at hlt
  omega

theorem log2_and_le_left (a b : ℕ) : Nat.log2 (a &&& b) ≤ Nat.log2 a :=
  log2_le_of_le Nat.and_le_left

theorem log2_and_le_right (a b : ℕ) : Nat.log2 (a &&& b) ≤ Nat.log2 b :=
  log2_le_of_le Nat.and_le_right

theorem log2_sub_le (a b : ℕ) : Nat.log2 (a - b) ≤ Nat.log2 a :=
  log2_le_of_le (Nat.sub_le a b)

theorem log2_shr_le (a k : ℕ) : Nat.log2 (a >>> k) ≤ Nat.log2 a := by
  rw [Nat.shiftRight_eq_div_pow]
  exact log2_le_of_le (Nat.div_le_self a _)

theorem log2_shl_le (a k : ℕ) : Nat.log2 (a <<< k) ≤ Nat.log2 a + k + 1 := by
  apply log2_le_of_lt_pow
  rw [Nat.shiftLeft_eq, show Nat.log2 a + k + 1 = (Nat.log2 a + 1) + k by omega, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (self_lt_two_pow_log2_succ a) (Nat.two_pow_pos k)

theorem log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ max (Nat.log2 a) (Nat.log2 b) + 2 := by
  apply log2_le_of_lt_pow
  have ha := self_lt_two_pow_log2_succ a
  have hb := self_lt_two_pow_log2_succ b
  have hm1 : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hm2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [show max (Nat.log2 a) (Nat.log2 b) + 2 = (max (Nat.log2 a) (Nat.log2 b) + 1) + 1 by omega, pow_succ']
  omega

theorem log2_ite_01 (P : Prop) [Decidable P] : Nat.log2 (if P then 1 else 0) = 0 := by
  split_ifs <;> decide

theorem log2_one_shl (k : ℕ) : Nat.log2 (1 <<< k) = k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.log2_two_pow]

theorem satL_le_W {W : ℕ} (hW : 5 ≤ W) : satL W ≤ W := by
  have h1 : Nat.log2 W < W := by
    have := Nat.lt_two_pow_self (n := Nat.log2 W)
    have := two_pow_log2_le_self (by omega : 1 ≤ W)
    omega
  unfold satL; omega

theorem satShB_le_W {W : ℕ} (hW : 5 ≤ W) : satShB W ≤ W := by
  unfold satShB; have := satL_le_W hW; omega

theorem satShM_le_W {W : ℕ} (hW : 5 ≤ W) : satShM W ≤ W := by
  have hL := satL_le_W hW
  have h1 : Nat.log2 (satL W) ≤ Nat.log2 W := log2_le_of_le hL
  unfold satShM satL at *; omega

theorem satB_le_ten_W {W : ℕ} (hW : 5 ≤ W) : satB W ≤ 10 * W := by
  have h1 := satCarryBits_le hW
  have hM : 1 ≤ satM W := by rw [satM_eq_pow]; exact Nat.one_le_two_pow
  have : satB W + 1 ≤ (satB W + 1) * satM W := Nat.le_mul_of_pos_right _ hM
  omega

theorem satPadLen_clog_eq (n : ℕ) : Nat.clog 2 (n + 2) = Nat.log2 (n + 1) + 1 := by
  rw [Nat.log2_eq_log_two]
  have h1 : 2 ^ Nat.log 2 (n + 1) < n + 2 :=
    lt_of_le_of_lt (Nat.pow_log_le_self 2 (by omega)) (by omega)
  have h2 : n + 2 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have hle : Nat.clog 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h2
  have hgt : Nat.log 2 (n + 1) < Nat.clog 2 (n + 2) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h1
  omega

theorem bitRevNat_eq_bitRevAux (w x acc : ℕ) :
    bitRevNat w x acc = bitRevAux w x acc := by
  induction w generalizing x acc with
  | zero => rfl
  | succ w ih => simp only [bitRevNat, bitRevAux, ih]

theorem popcountNat_eq_popcount (n : ℕ) : popcountNat n = popcount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [popcountNat, popcount_zero]
    | succ m =>
      rw [popcountNat, popcount, ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]

/-- Non-control-flow instruction semantics on a register bank. -/
def execNonCtrl {R : ℕ} (r : Fin R → ℕ) : DLogInstr R → Fin R → ℕ
  | .loadConst dst val => Function.update r dst val
  | .copy dst src => Function.update r dst (r src)
  | .inc dst => Function.update r dst (r dst + 1)
  | .dec dst => Function.update r dst (r dst - 1)
  | .shl1 dst src => Function.update r dst (2 * r src)
  | .shr1 dst src => Function.update r dst (r src / 2)
  | .lsb dst src => Function.update r dst (r src % 2)
  | .log2 dst src => Function.update r dst (Nat.log2 (r src))
  | .add dst a b => Function.update r dst (r a + r b)
  | .sub dst a b => Function.update r dst (r a - r b)
  | .eq dst a b => Function.update r dst (if r a = r b then 1 else 0)
  | .lt dst a b => Function.update r dst (if r a < r b then 1 else 0)
  | .bitAnd dst a b => Function.update r dst (r a &&& r b)
  | .bitOr dst a b => Function.update r dst (r a ||| r b)
  | .bitXor dst a b => Function.update r dst (r a ^^^ r b)
  | .shl dst src amt => Function.update r dst (r src <<< r amt)
  | .shr dst src amt => Function.update r dst (r src >>> r amt)
  | .bitRev dst src width => Function.update r dst (bitRevNat (r width) (r src) 0)
  | .popcount dst src => Function.update r dst (popcountNat (r src))
  | _ => r

def DLogInstr.isNonCtrl {R : ℕ} : DLogInstr R → Bool
  | .jz _ _ => false
  | .jnz _ _ => false
  | .jmp _ => false
  | .halt => false
  | _ => true

/-- Structured DLOGTIME register-machine program. -/
inductive SProg (R : ℕ) : Type
  | nop
  | instr (i : DLogInstr R)
  | seq (p q : SProg R)
  | ite (cond : Fin R) (t f : SProg R)
  | whileNZ (cond : Fin R) (body : SProg R)

def SProg.compile {R : ℕ} (base : ℕ) : SProg R → List (DLogInstr R)
  | .nop => []
  | .instr i => [i]
  | .seq p q =>
      let cp := p.compile base
      cp ++ q.compile (base + cp.length)
  | .ite cond t f =>
      let ct := t.compile (base + 1)
      let cf := f.compile (base + 1 + ct.length + 1)
      [.jz cond (base + 1 + ct.length + 1)] ++ ct ++ [.jmp (base + 1 + ct.length + 1 + cf.length)] ++ cf
  | .whileNZ cond body =>
      let cb := body.compile (base + 1)
      [.jz cond (base + 1 + cb.length + 1)] ++ cb ++ [.jmp base]

abbrev SProg.toMachine {R : ℕ} (hR : 3 ≤ R) (p : SProg R) : DLogTimeMachine :=
  ⟨R, hR, p.compile 0 ++ [.halt]⟩

def SProg.seqList {R : ℕ} : List (SProg R) → SProg R
  | [] => .nop
  | [p] => p
  | p :: ps => .seq p (seqList ps)

def SProg.instrs {R : ℕ} (is : List (DLogInstr R)) : SProg R :=
  seqList (is.map .instr)

def SliceAt (M : DLogTimeMachine) (base : ℕ) (code : List (DLogInstr M.numRegs)) : Prop :=
  ∀ i (hi : i < code.length), M.prog[base + i]? = some code[i]

theorem SliceAt.at_zero {M : DLogTimeMachine} {base : ℕ} {i : DLogInstr M.numRegs}
    {rest : List (DLogInstr M.numRegs)} (h : SliceAt M base (i :: rest)) :
    M.prog[base]? = some i := by
  have := h 0 (Nat.zero_lt_succ _)
  simpa using this

theorem SliceAt.append_left {M : DLogTimeMachine} {base : ℕ}
    {a b : List (DLogInstr M.numRegs)} (h : SliceAt M base (a ++ b)) :
    SliceAt M base a := by
  intro i hi
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

theorem SliceAt.append_right {M : DLogTimeMachine} {base : ℕ}
    {a b : List (DLogInstr M.numRegs)} (h : SliceAt M base (a ++ b)) :
    SliceAt M (base + a.length) b := by
  intro i hi
  have := h (a.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  have hget : (a ++ b)[a.length + i]'(by simp; omega) = b[i] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  rwa [hget] at this

theorem SliceAt.of_toMachine {R : ℕ} (hR : 3 ≤ R) (p : SProg R) :
    SliceAt (p.toMachine hR) 0 (p.compile 0) := by
  unfold SliceAt SProg.toMachine
  intro i hi
  rw [Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem toMachine_halt_step {R : ℕ} (hR : 3 ≤ R) (p : SProg R) (r : Fin R → ℕ) :
    (p.toMachine hR).step ⟨(p.compile 0).length, r⟩ = none := by
  unfold DLogTimeMachine.step SProg.toMachine
  simp

/-- Relocatable execution of `SProg` at code offset `base`. -/
abbrev SRun (M : DLogTimeMachine) (base : ℕ) (p : SProg M.numRegs)
    (r r' : Fin M.numRegs → ℕ) (cost : ℕ) : Prop :=
  M.Run cost ⟨base, r⟩ ⟨base + (p.compile base).length, r'⟩

theorem srun_nop {M : DLogTimeMachine} {base : ℕ} (r : Fin M.numRegs → ℕ) :
    SRun M base .nop r r 0 := by
  simpa [SRun, SProg.compile] using DLogTimeMachine.Run.refl (M := M) ⟨base, r⟩

theorem srun_instr {M : DLogTimeMachine} {base : ℕ} (i : DLogInstr M.numRegs)
    (hnc : i.isNonCtrl = true) (hSlice : SliceAt M base [i]) (r : Fin M.numRegs → ℕ) :
    SRun M base (.instr i) r (execNonCtrl r i) (i.cost r) := by
  have hprog : M.prog[base]? = some i := hSlice.at_zero
  have hstep : M.step ⟨base, r⟩ = some (⟨base + 1, execNonCtrl r i⟩, i.cost r) := by
    unfold DLogTimeMachine.step
    rw [hprog]
    cases i <;> simp [DLogInstr.isNonCtrl] at hnc <;> rfl
  simpa [SRun, SProg.compile] using
    DLogTimeMachine.Run.step hstep (DLogTimeMachine.Run.refl _)

theorem srun_seq {M : DLogTimeMachine} {base : ℕ} {p q : SProg M.numRegs}
    {r r1 r2 : Fin M.numRegs → ℕ} {c1 c2 : ℕ}
    (hp : SRun M base p r r1 c1)
    (hq : SRun M (base + (p.compile base).length) q r1 r2 c2) :
    SRun M base (.seq p q) r r2 (c1 + c2) := by
  unfold SRun at hp hq ⊢
  simp only [SProg.compile, List.length_append]
  rw [← Nat.add_assoc]
  exact hp.trans hq

theorem srun_ite_true {M : DLogTimeMachine} {base : ℕ} {cond : Fin M.numRegs}
    {t f : SProg M.numRegs} {r r' : Fin M.numRegs → ℕ} {c : ℕ}
    (hSlice : SliceAt M base ((SProg.ite cond t f).compile base))
    (hcond : r cond ≠ 0)
    (ht : SRun M (base + 1) t r r' c) :
    SRun M base (.ite cond t f) r r' ((Nat.log2 (r cond) + 1) + (c + 1)) := by
  simp only [SProg.compile, List.append_assoc] at hSlice
  set ct := t.compile (base + 1)
  set cf := f.compile (base + 1 + ct.length + 1)
  have h_jz : M.prog[base]? = some (.jz cond (base + 1 + ct.length + 1)) :=
    (hSlice.append_left).at_zero
  have h_after_t : SliceAt M (base + 1 + ct.length)
      ([.jmp (base + 1 + ct.length + 1 + cf.length)] ++ cf) := by
    have h1 := hSlice.append_right
    simp only [List.length_singleton] at h1
    exact h1.append_right
  have h_jmp : M.prog[base + 1 + ct.length]? =
      some (.jmp (base + 1 + ct.length + 1 + cf.length)) :=
    (h_after_t.append_left).at_zero
  have hstep1 : M.step ⟨base, r⟩ = some (⟨base + 1, r⟩, Nat.log2 (r cond) + 1) := by
    unfold DLogTimeMachine.step; rw [h_jz]; simp [DLogInstr.cost, hcond]
  have hstep2 : M.step ⟨base + 1 + ct.length, r'⟩ =
      some (⟨base + 1 + ct.length + 1 + cf.length, r'⟩, 1) := by
    unfold DLogTimeMachine.step; rw [h_jmp]; rfl
  have hrun2 : M.Run 1 ⟨base + 1 + ct.length, r'⟩
      ⟨base + 1 + ct.length + 1 + cf.length, r'⟩ :=
    DLogTimeMachine.Run.step hstep2 (DLogTimeMachine.Run.refl _)
  have hlen : base + ((SProg.ite cond t f).compile base).length =
      base + 1 + ct.length + 1 + cf.length := by
    simp only [SProg.compile, List.length_append, List.length_singleton, ct, cf]; omega
  unfold SRun; rw [hlen]
  exact DLogTimeMachine.Run.step hstep1 (ht.trans hrun2)

theorem srun_ite_false {M : DLogTimeMachine} {base : ℕ} {cond : Fin M.numRegs}
    {t f : SProg M.numRegs} {r r' : Fin M.numRegs → ℕ} {c : ℕ}
    (hSlice : SliceAt M base ((SProg.ite cond t f).compile base))
    (hcond : r cond = 0)
    (hf : SRun M (base + 1 + (t.compile (base + 1)).length + 1) f r r' c) :
    SRun M base (.ite cond t f) r r' (1 + c) := by
  simp only [SProg.compile, List.append_assoc] at hSlice
  set ct := t.compile (base + 1)
  set cf := f.compile (base + 1 + ct.length + 1)
  have h_jz : M.prog[base]? = some (.jz cond (base + 1 + ct.length + 1)) :=
    (hSlice.append_left).at_zero
  have hstep1 : M.step ⟨base, r⟩ = some (⟨base + 1 + ct.length + 1, r⟩, 1) := by
    unfold DLogTimeMachine.step; rw [h_jz]; simp [DLogInstr.cost, hcond]
  have hlen : base + ((SProg.ite cond t f).compile base).length =
      base + 1 + ct.length + 1 + cf.length := by
    simp only [SProg.compile, List.length_append, List.length_singleton, ct, cf]; omega
  unfold SRun; rw [hlen]
  exact DLogTimeMachine.Run.step hstep1 hf

theorem srun_whileNZ_false {M : DLogTimeMachine} {base : ℕ} {cond : Fin M.numRegs}
    {body : SProg M.numRegs} {r : Fin M.numRegs → ℕ}
    (hSlice : SliceAt M base ((SProg.whileNZ cond body).compile base))
    (hcond : r cond = 0) :
    SRun M base (.whileNZ cond body) r r 1 := by
  simp only [SProg.compile, List.append_assoc] at hSlice
  set cb := body.compile (base + 1)
  have h_jz : M.prog[base]? = some (.jz cond (base + 1 + cb.length + 1)) :=
    (hSlice.append_left).at_zero
  have hstep : M.step ⟨base, r⟩ = some (⟨base + 1 + cb.length + 1, r⟩, 1) := by
    unfold DLogTimeMachine.step; rw [h_jz]; simp [DLogInstr.cost, hcond]
  have hlen : base + ((SProg.whileNZ cond body).compile base).length =
      base + 1 + cb.length + 1 := by
    simp only [SProg.compile, List.length_append, List.length_singleton, cb]; omega
  unfold SRun; rw [hlen]
  exact DLogTimeMachine.Run.step hstep (DLogTimeMachine.Run.refl _)

theorem srun_whileNZ_step {M : DLogTimeMachine} {base : ℕ} {cond : Fin M.numRegs}
    {body : SProg M.numRegs} {r r1 r2 : Fin M.numRegs → ℕ} {c1 c2 : ℕ}
    (hSlice : SliceAt M base ((SProg.whileNZ cond body).compile base))
    (hcond : r cond ≠ 0)
    (hbody : SRun M (base + 1) body r r1 c1)
    (hrest : SRun M base (.whileNZ cond body) r1 r2 c2) :
    SRun M base (.whileNZ cond body) r r2 ((Nat.log2 (r cond) + 1) + (c1 + (1 + c2))) := by
  simp only [SProg.compile, List.append_assoc] at hSlice
  set cb := body.compile (base + 1)
  have h_jz : M.prog[base]? = some (.jz cond (base + 1 + cb.length + 1)) :=
    (hSlice.append_left).at_zero
  have h_jmp : M.prog[base + 1 + cb.length]? = some (.jmp base) := by
    have h1 := hSlice.append_right
    simp only [List.length_singleton] at h1
    exact (h1.append_right).at_zero
  have hstep1 : M.step ⟨base, r⟩ = some (⟨base + 1, r⟩, Nat.log2 (r cond) + 1) := by
    unfold DLogTimeMachine.step; rw [h_jz]; simp [DLogInstr.cost, hcond]
  have hstep2 : M.step ⟨base + 1 + cb.length, r1⟩ = some (⟨base, r1⟩, 1) := by
    unfold DLogTimeMachine.step; rw [h_jmp]; rfl
  exact DLogTimeMachine.Run.step hstep1 (hbody.trans (DLogTimeMachine.Run.step hstep2 hrest))

theorem slice_ite_then {M : DLogTimeMachine} {base : ℕ} {cond : Fin M.numRegs}
    {t f : SProg M.numRegs} (h : SliceAt M base ((SProg.ite cond t f).compile base)) :
    SliceAt M (base + 1) (t.compile (base + 1)) := by
  simp only [SProg.compile, List.append_assoc] at h
  have h1 := h.append_right; simp only [List.length_singleton] at h1
  exact h1.append_left

theorem slice_ite_else {M : DLogTimeMachine} {base : ℕ} {cond : Fin M.numRegs}
    {t f : SProg M.numRegs} (h : SliceAt M base ((SProg.ite cond t f).compile base)) :
    SliceAt M (base + 1 + (t.compile (base + 1)).length + 1)
      (f.compile (base + 1 + (t.compile (base + 1)).length + 1)) := by
  simp only [SProg.compile, List.append_assoc] at h
  have h1 := h.append_right; simp only [List.length_singleton] at h1
  have h2 := h1.append_right
  have h3 := h2.append_right; simp only [List.length_singleton] at h3
  exact h3

theorem slice_while_body {M : DLogTimeMachine} {base : ℕ} {cond : Fin M.numRegs}
    {body : SProg M.numRegs} (h : SliceAt M base ((SProg.whileNZ cond body).compile base)) :
    SliceAt M (base + 1) (body.compile (base + 1)) := by
  simp only [SProg.compile, List.append_assoc] at h
  have h1 := h.append_right; simp only [List.length_singleton] at h1
  exact h1.append_left

/-- Pure straight-line + branching evaluator for loop-free `SProg`. -/
def SProg.isSL {R : ℕ} : SProg R → Bool
  | .nop => true
  | .instr i => i.isNonCtrl
  | .seq p q => p.isSL && q.isSL
  | .ite _ t f => t.isSL && f.isSL
  | .whileNZ _ _ => false

def SProg.evalSL {R : ℕ} : SProg R → (Fin R → ℕ) → (Fin R → ℕ) × ℕ
  | .nop, r => (r, 0)
  | .instr i, r => (execNonCtrl r i, i.cost r)
  | .seq p q, r =>
      let res1 := p.evalSL r
      let res2 := q.evalSL res1.1
      (res2.1, res1.2 + res2.2)
  | .ite cond t f, r =>
      if r cond ≠ 0 then
        let res := t.evalSL r
        (res.1, (Nat.log2 (r cond) + 1) + (res.2 + 1))
      else
        let res := f.evalSL r
        (res.1, 1 + res.2)
  | .whileNZ _ _, r => (r, 0)

theorem evalSL_seq {R : ℕ} (p q : SProg R) (r : Fin R → ℕ) :
    (SProg.seq p q).evalSL r = ((q.evalSL (p.evalSL r).1).1, (p.evalSL r).2 + (q.evalSL (p.evalSL r).1).2) := rfl

theorem extractStep_cost_le {x y c W A : ℕ}
    (hc : c = max x y + 1 + (W + x + 1)) (hx : x ≤ A) (hy : y ≤ A) :
    c ≤ 2 * A + W + 2 := by omega

theorem srun_evalSL {M : DLogTimeMachine} {base : ℕ} (p : SProg M.numRegs)
    (hsl : p.isSL = true) (hSlice : SliceAt M base (p.compile base)) (r : Fin M.numRegs → ℕ) :
    SRun M base p r (p.evalSL r).1 (p.evalSL r).2 := by
  induction p generalizing base r with
  | nop => exact srun_nop r
  | instr i => exact srun_instr i hsl hSlice r
  | seq p q ihp ihq =>
      simp only [SProg.isSL, Bool.and_eq_true] at hsl
      simp only [SProg.compile] at hSlice
      have hp := ihp hsl.1 hSlice.append_left r
      have hq := ihq hsl.2 hSlice.append_right (p.evalSL r).1
      exact srun_seq hp hq
  | ite cond t f iht ihf =>
      simp only [SProg.isSL, Bool.and_eq_true] at hsl
      simp only [SProg.evalSL]
      by_cases hc : r cond ≠ 0
      · rw [if_pos hc]
        exact srun_ite_true hSlice hc (iht hsl.1 (slice_ite_then hSlice) r)
      · rw [if_neg hc]
        have hc0 : r cond = 0 := Classical.byContradiction hc
        exact srun_ite_false hSlice hc0 (ihf hsl.2 (slice_ite_else hSlice) r)
  | whileNZ _ _ => simp [SProg.isSL] at hsl

def initRegs (R : ℕ) (a₀ a₁ a₂ : ℕ) : Fin R → ℕ :=
  fun r => if r.val = 0 then a₀ else if r.val = 1 then a₁ else if r.val = 2 then a₂ else 0

theorem toMachine_computesWithin {R : ℕ} (hR : 3 ≤ R) (p : SProg R)
    {a₀ a₁ a₂ out budget cost : ℕ} {rFinal : Fin R → ℕ}
    (hrun : SRun (p.toMachine hR) 0 p (initRegs R a₀ a₁ a₂) rFinal cost)
    (hout : rFinal ⟨0, by omega⟩ = out)
    (hcost : cost ≤ budget) :
    (p.toMachine hR).ComputesWithin a₀ a₁ a₂ out budget := by
  refine ⟨cost, ⟨(p.compile 0).length, rFinal⟩, ?_, toMachine_halt_step hR p rFinal, hout, hcost⟩
  unfold SRun at hrun
  rw [Nat.zero_add] at hrun
  exact hrun

theorem toMachine_computesWithin_evalSL {R : ℕ} (hR : 3 ≤ R) (p : SProg R)
    (hsl : p.isSL = true) {a₀ a₁ a₂ out budget : ℕ}
    (hout : (p.evalSL (initRegs R a₀ a₁ a₂)).1 ⟨0, by omega⟩ = out)
    (hcost : (p.evalSL (initRegs R a₀ a₁ a₂)).2 ≤ budget) :
    (p.toMachine hR).ComputesWithin a₀ a₁ a₂ out budget :=
  toMachine_computesWithin hR p (srun_evalSL (M := p.toMachine hR) p hsl (SliceAt.of_toMachine hR p) _) hout hcost

/-! ### Section 5b: Uniformity Machines for `maxOut`, `size`, `valGate`, `maskGate`, `layer`, `inputPos` -/

/-- Helper subroutine: given `r[0] = N`, sets `r[rW] = satW N` and `r[rP14] = 14 * satW N`
using scratch register `rTmp`. Preserves all other registers. -/
def progComputeWP14 {R : ℕ} (r0 rW rP14 rTmp : Fin R) : SProg R :=
  SProg.instrs [
    .copy rW r0,
    .inc rW,
    .log2 rW rW,
    .loadConst rTmp 5,
    .add rW rW rTmp,        -- rW = satW N
    .shl1 rP14 rW,          -- 2 * W
    .shl1 rTmp rP14,        -- 4 * W
    .add rP14 rP14 rTmp,    -- 6 * W
    .shl1 rTmp rTmp,        -- 8 * W
    .add rP14 rP14 rTmp     -- 14 * W
  ]

theorem progComputeWP14_eval {R : ℕ} {r0 rW rP14 rTmp : Fin R}
    (h0W : r0 ≠ rW) (h0P : r0 ≠ rP14) (h0T : r0 ≠ rTmp)
    (hWP : rW ≠ rP14) (hWT : rW ≠ rTmp) (hPT : rP14 ≠ rTmp)
    (r : Fin R → ℕ) :
    let res := (progComputeWP14 r0 rW rP14 rTmp).evalSL r
    let W := satW (r r0)
    res.1 rW = W ∧
    res.1 rP14 = satPayBits W ∧
    (∀ k, k ≠ rW → k ≠ rP14 → k ≠ rTmp → res.1 k = r k) ∧
    res.2 ≤ 30 * (Nat.clog 2 (r r0 + 2) + 1) := by
  have hW_le := satW_le_three_L (r r0)
  have hlogN0 : Nat.log2 (r r0) ≤ Nat.clog 2 (r r0 + 2) := log2_le_clog2 (r r0)
  have hlogN : Nat.log2 (r r0 + 1) ≤ Nat.clog 2 (r r0 + 2) := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_le_clog 2 (r r0 + 1)).trans (Nat.clog_mono_right 2 (by omega))
  have hlogW : Nat.log2 (satW (r r0)) ≤ satW (r r0) := by
    have := Nat.lt_two_pow_self (n := Nat.log2 (satW (r r0)))
    have hW5 := satW_ge_five (r r0)
    have := two_pow_log2_le_self (show 1 ≤ satW (r r0) by omega)
    omega
  have hlog6W : Nat.log2 (2 * satW (r r0) + 2 * (2 * satW (r r0))) ≤ satW (r r0) := by
    apply log2_le_of_lt_pow
    have hW5 := satW_ge_five (r r0)
    have h6 : ∀ k, 5 ≤ k → 6 * k < 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk5 : k = 4
        · subst hk5; decide
        · have := ih (by omega); rw [pow_succ']; omega
    have := h6 (satW (r r0)) hW5; omega
  have hlog8W : Nat.log2 (2 * (2 * (2 * satW (r r0)))) ≤ satW (r r0) + 1 := by
    apply log2_le_of_lt_pow
    have hW5 := satW_ge_five (r r0)
    have h8 : ∀ k, 5 ≤ k → 8 * k < 2 ^ (k + 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk5 : k = 4
        · subst hk5; decide
        · have := ih (by omega); rw [pow_succ']; omega
    have := h8 (satW (r r0)) hW5; omega
  have hlog2W : Nat.log2 (2 * satW (r r0)) ≤ satW (r r0) :=
    (log2_le_of_le (by omega : 2 * satW (r r0) ≤ 2 * satW (r r0) + 2 * (2 * satW (r r0)))).trans hlog6W
  have hlog4W : Nat.log2 (2 * (2 * satW (r r0))) ≤ satW (r r0) :=
    (log2_le_of_le (by omega : 2 * (2 * satW (r r0)) ≤ 2 * satW (r r0) + 2 * (2 * satW (r r0)))).trans hlog6W
  have hlog5 : Nat.log2 5 = 2 := by decide
  have hloglog : Nat.log2 (Nat.log2 (r r0 + 1)) ≤ Nat.log2 (r r0 + 1) := by
    by_cases h0 : Nat.log2 (r r0 + 1) = 0
    · simp [h0]
    · have := Nat.lt_two_pow_self (n := Nat.log2 (Nat.log2 (r r0 + 1)))
      have := two_pow_log2_le_self (show 1 ≤ Nat.log2 (r r0 + 1) by omega)
      omega
  simp only [progComputeWP14, SProg.instrs, SProg.seqList, List.map, SProg.evalSL,
    execNonCtrl, DLogInstr.cost, Function.update_self,
    Function.update_of_ne hWP, Function.update_of_ne hWP.symm,
    Function.update_of_ne hWT, Function.update_of_ne hWT.symm,
    Function.update_of_ne hPT, Function.update_of_ne hPT.symm]
  refine ⟨rfl, ?_, fun k hkW hkP hkT => ?_, ?_⟩
  · unfold satPayBits satW; omega
  · simp [Function.update_of_ne hkW, Function.update_of_ne hkP, Function.update_of_ne hkT]
  · change _ ≤ 30 * (Nat.clog 2 (r r0 + 2) + 1)
    unfold satW at hW_le hlogW hlog6W hlog8W hlog2W hlog4W
    omega

/-- `maxOutMachine`: computes `N + 1`. -/
def satMaxOutMachine : DLogTimeMachine :=
  ⟨3, le_rfl, [.inc ⟨0, by omega⟩, .halt]⟩

theorem satMaxOut_uniform (N : ℕ) :
    satMaxOutMachine.ComputesWithin N 0 0 (satCircuit N).maxOut (logSpaceBound 1 N) := by
  refine ⟨_, _, DLogTimeMachine.Run.step rfl (DLogTimeMachine.Run.refl _), rfl, ?_, ?_⟩
  · simp [satMaxOutMachine, DLogTimeMachine.initState, satCircuit]
  · have := log2_le_clog2 N
    simp [logSpaceBound, DLogInstr.cost, DLogTimeMachine.initState]; omega

/-- `sizeMachine`: computes `satNumTags * 2 ^ satPayBits (satW N) = 26 <<< (14 * satW N)`. -/
def satSizeProg : SProg 5 :=
  .seq (progComputeWP14 ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩)
    (SProg.instrs [.loadConst ⟨0, by decide⟩ 26, .shl ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩])

def satSizeMachine : DLogTimeMachine := satSizeProg.toMachine (by decide)

theorem satSize_uniform (N : ℕ) :
    satSizeMachine.ComputesWithin N 0 0 (satCircuit N).size (logSpaceBound 100 N) := by
  let r0 : Fin 5 → ℕ := initRegs 5 N 0 0
  apply toMachine_computesWithin_evalSL (by decide) satSizeProg (by decide)
  · have hp := progComputeWP14_eval (r0 := ⟨0, by decide⟩) (rW := ⟨3, by decide⟩)
      (rP14 := ⟨4, by decide⟩) (rTmp := ⟨2, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r0
    have hr0 : r0 ⟨0, by decide⟩ = N := rfl
    simp only [satSizeProg, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      Function.update_self, Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 5) ≠ ⟨0, by decide⟩)]
    rw [hp.2.1, hr0]
    simp [satCircuit, satNumTags, Nat.shiftLeft_eq]
  · have hp := progComputeWP14_eval (r0 := ⟨0, by decide⟩) (rW := ⟨3, by decide⟩)
      (rP14 := ⟨4, by decide⟩) (rTmp := ⟨2, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r0
    have hr0 : r0 ⟨0, by decide⟩ = N := rfl
    simp only [satSizeProg, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 5) ≠ ⟨0, by decide⟩)]
    rw [hp.2.1, hr0]
    have hW := satW_le_three_L N
    have h26 : Nat.log2 26 = 4 := by decide
    have hc := hp.2.2.2; rw [hr0] at hc; dsimp only [r0] at hc
    unfold logSpaceBound satPayBits
    omega

/-- `valGateMachine` / `maskGateMachine`: computes `mkGate (satW N) tag i = (tag <<< (14 * W)) + i`. -/
def satOutGateProg (tag : ℕ) : SProg 5 :=
  .seq (progComputeWP14 ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩)
    (SProg.instrs [
      .loadConst ⟨0, by decide⟩ tag,
      .shl ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩,
      .add ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    ])

def satValGateMachine : DLogTimeMachine := (satOutGateProg 24).toMachine (by decide)
def satMaskGateMachine : DLogTimeMachine := (satOutGateProg 25).toMachine (by decide)

theorem satOutGate_uniform (tag : ℕ) (htag : tag ≤ 25) (N : ℕ) (i : Fin (satCircuit N).maxOut) :
    ((satOutGateProg tag).toMachine (by decide)).ComputesWithin N i.val 0
      (mkGate (satW N) tag i.val) (logSpaceBound 180 N) := by
  let r0 : Fin 5 → ℕ := initRegs 5 N i.val 0
  have hsl : (satOutGateProg tag).isSL = true := by
    simp [satOutGateProg, progComputeWP14, SProg.isSL, SProg.instrs, SProg.seqList, DLogInstr.isNonCtrl]
  apply toMachine_computesWithin_evalSL (by decide) (satOutGateProg tag) hsl
  · have hp := progComputeWP14_eval (r0 := ⟨0, by decide⟩) (rW := ⟨3, by decide⟩)
      (rP14 := ⟨4, by decide⟩) (rTmp := ⟨2, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r0
    have hr0 : r0 ⟨0, by decide⟩ = N := rfl
    have hr1 : r0 ⟨1, by decide⟩ = i.val := rfl
    have h1 := hp.2.2.1 ⟨1, by decide⟩ (by decide) (by decide) (by decide)
    simp only [satOutGateProg, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      Function.update_self,
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 5) ≠ ⟨0, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 5) ≠ ⟨0, by decide⟩)]
    rw [hp.2.1, h1, hr0, hr1]; rfl
  · have hp := progComputeWP14_eval (r0 := ⟨0, by decide⟩) (rW := ⟨3, by decide⟩)
      (rP14 := ⟨4, by decide⟩) (rTmp := ⟨2, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r0
    have hr0 : r0 ⟨0, by decide⟩ = N := rfl
    have hr1 : r0 ⟨1, by decide⟩ = i.val := rfl
    have h1 := hp.2.2.1 ⟨1, by decide⟩ (by decide) (by decide) (by decide)
    simp only [satOutGateProg, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 5) ≠ ⟨0, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 5) ≠ ⟨0, by decide⟩)]
    rw [hp.2.1, h1, hr0, hr1]
    have hW := satW_le_three_L N
    have hlogT : Nat.log2 tag ≤ 5 := log2_le_of_lt_pow (by omega : tag < 2 ^ 5)
    have hlogShl : Nat.log2 (tag <<< (14 * satW N)) ≤ 14 * satW N + 6 := by
      have := log2_shl_le tag (14 * satW N); omega
    have hlogI : Nat.log2 i.val ≤ satW N := log2_le_of_lt_pow (lt_two_pow_satW i.isLt)
    have hc := hp.2.2.2; rw [hr0] at hc; dsimp only [r0] at hc
    unfold logSpaceBound satPayBits
    omega

/-- `inputPosMachine`: computes `((satCircuit N).kind g).inputPos`. -/
def satInputPosProg : SProg 7 :=
  -- r0=N, r1=g, r2=tmp, r3=W, r4=14*W, r5=tag, r6=g0
  .seq (progComputeWP14 ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩)
    (.seq (SProg.instrs [
        .shr ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩,     -- tag = g >>> (14*W)
        .loadConst ⟨2, by decide⟩ 1,
        .shl ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,     -- 1 <<< W
        .dec ⟨6, by decide⟩,                                   -- (1 <<< W) - 1
        .bitAnd ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩,  -- g0 = g &&& ((1<<<W)-1)
        .loadConst ⟨2, by decide⟩ 2,
        .eq ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩,      -- tag == 2
        .lt ⟨2, by decide⟩ ⟨6, by decide⟩ ⟨0, by decide⟩,      -- g0 < N
        .bitAnd ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩   -- (tag == 2) && (g0 < N)
      ])
      (.ite ⟨5, by decide⟩
        (.instr (.copy ⟨0, by decide⟩ ⟨6, by decide⟩))
        (.instr (.loadConst ⟨0, by decide⟩ 0))))

def satInputPosMachine : DLogTimeMachine := satInputPosProg.toMachine (by decide)

theorem getField_gatePay_zero {W g : ℕ} :
    getField W (gatePay W g) 0 = g &&& ((1 <<< W) - 1) := by
  unfold getField gatePay satPayBits
  simp only [Nat.zero_mul, Nat.shiftRight_zero, and_pow_two_sub_one]
  exact Nat.mod_mod_of_dvd g (Nat.pow_dvd_pow 2 (by omega))

theorem satInputPos_uniform (N : ℕ) (g : Fin (satCircuit N).size) :
    satInputPosMachine.ComputesWithin N g.val 0 ((satCircuit N).kind g).inputPos (logSpaceBound 350 N) := by
  obtain ⟨hpW, hpP, hpOther, hpCost⟩ := progComputeWP14_eval (r0 := ⟨0, by decide⟩) (rW := ⟨3, by decide⟩)
    (rP14 := ⟨4, by decide⟩) (rTmp := ⟨2, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (initRegs 7 N g.val 0)
  have hr0 : initRegs 7 N g.val 0 ⟨0, by decide⟩ = N := rfl
  have hr1 : initRegs 7 N g.val 0 ⟨1, by decide⟩ = g.val := rfl
  have h0' : ((progComputeWP14 (R := 7) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩).evalSL
      (initRegs 7 N g.val 0)).1 ⟨0, by decide⟩ = N :=
    (hpOther ⟨0, by decide⟩ (by decide) (by decide) (by decide)).trans hr0
  have h1' : ((progComputeWP14 (R := 7) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩).evalSL
      (initRegs 7 N g.val 0)).1 ⟨1, by decide⟩ = g.val :=
    (hpOther ⟨1, by decide⟩ (by decide) (by decide) (by decide)).trans hr1
  rw [hr0] at hpW hpP hpCost
  apply toMachine_computesWithin_evalSL (by decide) satInputPosProg (by decide)
  · simp only [satInputPosProg, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      Function.update_self,
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 7) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 7) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 7) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 7) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 7) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 7) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨6, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨6, by decide⟩ : Fin 7) ≠ ⟨5, by decide⟩),
      hpW, hpP, h0', h1']
    rw [satCircuit_kind]; unfold satKind; dsimp only
    rw [getField_gatePay_zero]; unfold gateTag
    cases hgt : g.val >>> satPayBits (satW N) with
    | zero => simp [GateKind.inputPos]
    | succ t1 =>
      cases t1 with
      | zero => simp [GateKind.inputPos]
      | succ t2 =>
        cases t2 with
        | zero =>
          by_cases hlt : g.val &&& ((1 <<< satW N) - 1) < N
          · simp [hlt, GateKind.inputPos]
          · simp [hlt, GateKind.inputPos]
        | succ t3 =>
          match t3 with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | _ + 23 =>
            simp [GateKind.inputPos]
  · simp only [satInputPosProg, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 7) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 7) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 7) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 7) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 7) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 7) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨6, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩),
      Function.update_of_ne (by decide : (⟨6, by decide⟩ : Fin 7) ≠ ⟨5, by decide⟩),
      hpW, hpP, h0', h1']
    have hW := satW_le_three_L N
    have hlg := log2_gate_le g
    have hlN : Nat.log2 N ≤ satW N := log2_le_of_lt_pow (lt_two_pow_satW (Nat.lt_succ_self N))
    have hlTag : Nat.log2 (g.val >>> satPayBits (satW N)) ≤ 5 :=
      log2_le_of_lt_pow (lt_trans (gateTag_lt g.isLt) (by decide : satNumTags < 2 ^ 5))
    have hlMask : Nat.log2 ((1 <<< satW N) - 1) ≤ satW N :=
      log2_le_of_lt_pow (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
    have hlG0 : Nat.log2 (g.val &&& ((1 <<< satW N) - 1)) ≤ satW N :=
      (log2_and_le_right _ _).trans hlMask
    have hlShl1W : Nat.log2 (1 <<< satW N) = satW N := log2_one_shl (satW N)
    have h1 : Nat.log2 1 = 0 := by decide
    have h2 : Nat.log2 2 = 1 := by decide
    have h0l : Nat.log2 0 = 0 := by decide
    have hite1 : Nat.log2 (if g.val >>> satPayBits (satW N) = 2 then 1 else 0) = 0 := log2_ite_01 _
    have hite2 : Nat.log2 (if g.val &&& ((1 <<< satW N) - 1) < N then 1 else 0) = 0 := log2_ite_01 _
    unfold logSpaceBound satPayBits at *
    split_ifs <;> simp only [Nat.and_zero, Nat.zero_and, Nat.and_self, h0l, h1] <;> omega

/-- Helper: lookup table `if r[rKey] = k then r[rOut] := v` chain for small constants. -/
def progLookup {R : ℕ} (rKey rOut rTmp : Fin R) (default : ℕ) :
    List (ℕ × ℕ) → SProg R
  | [] => .instr (.loadConst rOut default)
  | (k, v) :: rest =>
      .seq (SProg.instrs [.loadConst rTmp k, .eq rTmp rKey rTmp])
        (.ite rTmp (.instr (.loadConst rOut v)) (progLookup rKey rOut rTmp default rest))

theorem progLookup_isSL {R : ℕ} (rKey rOut rTmp : Fin R) (default : ℕ)
    (tbl : List (ℕ × ℕ)) : (progLookup rKey rOut rTmp default tbl).isSL = true := by
  induction tbl with
  | nil => rfl
  | cons kv rest ih => simp [progLookup, SProg.isSL, SProg.instrs, SProg.seqList, DLogInstr.isNonCtrl, ih]

theorem progLookup_eval {R : ℕ} {rKey rOut rTmp : Fin R}
    (hKO : rKey ≠ rOut) (hKT : rKey ≠ rTmp) (hOT : rOut ≠ rTmp)
    (default : ℕ) (tbl : List (ℕ × ℕ)) (r : Fin R → ℕ)
    (hKey : Nat.log2 (r rKey) ≤ 5) (hTbl : ∀ kv ∈ tbl, kv.1 < 32 ∧ kv.2 < 32) (hDef : default < 32) :
    let res := (progLookup rKey rOut rTmp default tbl).evalSL r
    res.1 rOut = (tbl.lookup (r rKey)).getD default ∧
    res.2 ≤ 25 * (tbl.length + 1) := by
  induction tbl generalizing r with
  | nil =>
    simp only [progLookup, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self,
      List.lookup, Option.getD_none, List.length_nil]
    have := log2_le_of_lt_pow (show default < 2 ^ 5 by omega)
    exact ⟨trivial, by omega⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    have hkv := hTbl (k, v) (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ x ∈ rest, x.1 < 32 ∧ x.2 < 32 := fun x hx => hTbl x (List.mem_cons.mpr (Or.inr hx))
    simp only [progLookup, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self, Function.update_of_ne hKT,
      List.lookup, List.length_cons]
    have hlk : Nat.log2 k ≤ 5 := log2_le_of_lt_pow (show k < 2 ^ 5 by omega)
    have hlv : Nat.log2 v ≤ 5 := log2_le_of_lt_pow (show v < 2 ^ 5 by omega)
    have h1l : Nat.log2 1 = 0 := by decide
    by_cases heq : r rKey = k
    · simp only [heq, ↓reduceIte, beq_self_eq_true, Option.getD_some, ne_eq, one_ne_zero,
        not_false_eq_true, Function.update_self]
      exact ⟨trivial, by omega⟩
    · simp only [heq, ↓reduceIte, not_true_eq_false, ne_eq]
      have hbeq : (r rKey == k) = false := beq_false_of_ne heq
      rw [hbeq]
      let r1 := Function.update (Function.update r rTmp k) rTmp 0
      have hr1Key : r1 rKey = r rKey := by simp [r1, Function.update_of_ne hKT]
      have hih := ih r1 (by rw [hr1Key]; exact hKey) hrest
      rw [hr1Key] at hih
      exact ⟨hih.1, by have := hih.2; dsimp only [r1] at this; omega⟩

/-- `layerMachine`: computes `(satLayerTag (gateTag (satW N) g.val)).val`. -/
def satLayerTable : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (5, 1), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2),
   (11, 3), (12, 3), (13, 3), (14, 4), (15, 5), (16, 5), (17, 6), (18, 7), (19, 8),
   (20, 9), (21, 9), (22, 10), (23, 11), (24, 12), (25, 12)]

def satLayerProg : SProg 6 :=
  .seq (progComputeWP14 ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩)
    (.seq (.instr (.shr ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩))
      (progLookup ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 0 satLayerTable))

def satLayerMachine : DLogTimeMachine := satLayerProg.toMachine (by decide)

theorem satLayerTable_eq (t : ℕ) (ht : t < 26) :
    (satLayerTable.lookup t).getD 0 = (satLayerTag t).val := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 => rfl
  | _ + 26 => omega

theorem satLayer_uniform (N : ℕ) (g : Fin (satCircuit N).size) :
    satLayerMachine.ComputesWithin N g.val 0 ((satCircuit N).layer g).val (logSpaceBound 950 N) := by
  let r0 : Fin 6 → ℕ := initRegs 6 N g.val 0
  have hsl : satLayerProg.isSL = true := by
    simp [satLayerProg, progComputeWP14, SProg.isSL, SProg.instrs, SProg.seqList,
      DLogInstr.isNonCtrl, progLookup_isSL]
  have hp := progComputeWP14_eval (r0 := ⟨0, by decide⟩) (rW := ⟨3, by decide⟩)
    (rP14 := ⟨4, by decide⟩) (rTmp := ⟨2, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r0
  have hr0 : r0 ⟨0, by decide⟩ = N := rfl
  have hr1 : r0 ⟨1, by decide⟩ = g.val := rfl
  have h1' := hp.2.2.1 ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  let r1 := (progComputeWP14 (R := 6) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩).evalSL r0
  let r2 := Function.update r1.1 ⟨5, by decide⟩ (r1.1 ⟨1, by decide⟩ >>> r1.1 ⟨4, by decide⟩)
  have hr2Key : r2 ⟨5, by decide⟩ = gateTag (satW N) g.val := by
    simp only [r2, Function.update_self, r1]
    rw [hp.2.1, h1', hr0, hr1]; rfl
  have hgt : gateTag (satW N) g.val < 26 := gateTag_lt g.isLt
  have hlk := progLookup_eval (rKey := ⟨5, by decide⟩) (rOut := ⟨0, by decide⟩)
    (rTmp := ⟨2, by decide⟩) (by decide) (by decide) (by decide) 0 satLayerTable r2
    (by rw [hr2Key]; exact log2_le_of_lt_pow (by omega : gateTag (satW N) g.val < 2 ^ 5))
    (by decide) (by decide)
  apply toMachine_computesWithin_evalSL (by decide) satLayerProg hsl
  · simp only [satLayerProg, SProg.evalSL, execNonCtrl]
    exact hlk.1.trans (by rw [hr2Key, satLayerTable_eq _ hgt]; rfl)
  · simp only [satLayerProg, SProg.evalSL, execNonCtrl]
    have hc1 := hp.2.2.2; rw [hr0] at hc1
    have hW := satW_le_three_L N
    have hlg := log2_gate_le g
    have hsh : DLogInstr.cost r1.1 (.shr ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩) =
        satPayBits (satW N) + Nat.log2 g.val + 1 := by
      simp only [DLogInstr.cost, r1]; rw [hp.2.1, h1', hr0, hr1]
    have hc2 := hlk.2
    have hlen : satLayerTable.length = 26 := rfl
    unfold logSpaceBound satPayBits at *
    have hLpos := clog2_pos N
    dsimp only [r1, r2, r0] at hc1 hsh hc2 ⊢
    rw [hsh]
    omega


end Mathproof.FortnowGrochow
