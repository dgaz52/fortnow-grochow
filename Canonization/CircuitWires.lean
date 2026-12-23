module

public import Canonization.CircuitKinds

@[expose] public section

set_option maxHeartbeats 1500000
namespace Mathproof.FortnowGrochow

/-! ### Section 5d: `wireMachine` (`NExpr`/`BExpr` DSL + `satPadLen` Loop) -/

/-- Register layout for `satWireMachine` (`R = 48`):
  0=N, 1=h, 2=g, 3=W, 4=14*W, 5=maskW, 6=hTag, 7=hPay, 8=gTag, 9=gPay,
  10..15=h0..h5, 16..21=g0..g5, 22=B, 23=shB, 24=shM, 25=maskL, 26=hCar, 27=gCar,
  28..47=scratch stack. -/
def WireEnvOK (N : ℕ) (h g : Fin (satCircuit N).size) (r : Fin 48 → ℕ) : Prop :=
  let W := satW N
  let hPay := gatePay W h.val
  let gPay := gatePay W g.val
  r ⟨0, by decide⟩ = N ∧
  r ⟨1, by decide⟩ = h.val ∧
  r ⟨2, by decide⟩ = g.val ∧
  r ⟨3, by decide⟩ = W ∧
  r ⟨4, by decide⟩ = satPayBits W ∧
  r ⟨5, by decide⟩ = (1 <<< W) - 1 ∧
  r ⟨6, by decide⟩ = gateTag W h.val ∧
  r ⟨7, by decide⟩ = hPay ∧
  r ⟨8, by decide⟩ = gateTag W g.val ∧
  r ⟨9, by decide⟩ = gPay ∧
  r ⟨10, by decide⟩ = getField W hPay 0 ∧
  r ⟨11, by decide⟩ = getField W hPay 1 ∧
  r ⟨12, by decide⟩ = getField W hPay 2 ∧
  r ⟨13, by decide⟩ = getField W hPay 3 ∧
  r ⟨14, by decide⟩ = getField W hPay 4 ∧
  r ⟨15, by decide⟩ = getField W hPay 5 ∧
  r ⟨16, by decide⟩ = getField W gPay 0 ∧
  r ⟨17, by decide⟩ = getField W gPay 1 ∧
  r ⟨18, by decide⟩ = getField W gPay 2 ∧
  r ⟨19, by decide⟩ = getField W gPay 3 ∧
  r ⟨20, by decide⟩ = getField W gPay 4 ∧
  r ⟨21, by decide⟩ = getField W gPay 5 ∧
  r ⟨22, by decide⟩ = satB W ∧
  r ⟨23, by decide⟩ = satShB W ∧
  r ⟨24, by decide⟩ = satShM W ∧
  r ⟨25, by decide⟩ = (1 <<< satL W) - 1 ∧
  r ⟨26, by decide⟩ = hPay >>> (4 * W) ∧
  r ⟨27, by decide⟩ = gPay >>> (4 * W)

/-- Arithmetic expression over the read-only `WireEnv` registers `0..27`. -/
inductive NExpr : Type
  | reg (k : Fin 28)
  | const (c : ℕ)
  | add (a b : NExpr)
  | sub (a b : NExpr)
  | bitAnd (a b : NExpr)
  | shl1 (a : NExpr)
  | shr1 (a : NExpr)
  | lsb (a : NExpr)
  | mul3 (a : NExpr)
  | shrMulW (a : NExpr) (k : ℕ)
  | shrShB (a : NExpr)
  | shrSafe (a amt : NExpr)
  | extCarry (car j : NExpr)
  | mulR (rExpr a : NExpr)

def NExpr.denote (r : Fin 48 → ℕ) : NExpr → ℕ
  | .reg k => r ⟨k.val, by omega⟩
  | .const c => c
  | .add a b => a.denote r + b.denote r
  | .sub a b => a.denote r - b.denote r
  | .bitAnd a b => a.denote r &&& b.denote r
  | .shl1 a => 2 * a.denote r
  | .shr1 a => a.denote r / 2
  | .lsb a => a.denote r % 2
  | .mul3 a => 3 * a.denote r
  | .shrMulW a k => a.denote r >>> (k * r ⟨3, by decide⟩)
  | .shrShB a => a.denote r >>> r ⟨23, by decide⟩
  | .shrSafe a amt => if amt.denote r < r ⟨3, by decide⟩ then a.denote r >>> amt.denote r else 0
  | .extCarry car j =>
      if r ⟨22, by decide⟩ < j.denote r then 0
      else (car.denote r >>> (j.denote r <<< r ⟨24, by decide⟩)) &&& r ⟨25, by decide⟩
  | .mulR rExpr a =>
      if rExpr.denote r = 0 then 0
      else if rExpr.denote r = 1 then a.denote r
      else 2 * a.denote r

def NExpr.depth : NExpr → ℕ
  | .reg _ => 1
  | .const _ => 1
  | .add a b => max a.depth (b.depth + 1)
  | .sub a b => max a.depth (b.depth + 1)
  | .bitAnd a b => max a.depth (b.depth + 1)
  | .shl1 a => a.depth
  | .shr1 a => a.depth
  | .lsb a => a.depth
  | .mul3 a => max a.depth 2
  | .shrMulW a _ => a.depth
  | .shrShB a => a.depth
  | .shrSafe a amt => max a.depth (max (amt.depth + 1) 3)
  | .extCarry car j => max car.depth (max (j.depth + 1) 3)
  | .mulR rExpr a => max rExpr.depth (max (a.depth + 1) 3)

def NExpr.size : NExpr → ℕ
  | .reg _ => 1
  | .const _ => 1
  | .add a b => a.size + b.size + 1
  | .sub a b => a.size + b.size + 1
  | .bitAnd a b => a.size + b.size + 1
  | .shl1 a => a.size + 1
  | .shr1 a => a.size + 1
  | .lsb a => a.size + 1
  | .mul3 a => a.size + 2
  | .shrMulW a k => a.size + k + 1
  | .shrShB a => a.size + 1
  | .shrSafe a amt => a.size + amt.size + 3
  | .extCarry car j => car.size + j.size + 5
  | .mulR rExpr a => rExpr.size + a.size + 4

def NExpr.constOK : NExpr → Bool
  | .reg _ => true
  | .const c => decide (c < 32)
  | .add a b => a.constOK && b.constOK
  | .sub a b => a.constOK && b.constOK
  | .bitAnd a b => a.constOK && b.constOK
  | .shl1 a => a.constOK
  | .shr1 a => a.constOK
  | .lsb a => a.constOK
  | .mul3 a => a.constOK
  | .shrMulW a k => a.constOK && decide (k ≤ 6)
  | .shrShB a => a.constOK
  | .shrSafe a amt => a.constOK && amt.constOK
  | .extCarry car j => car.constOK && j.constOK
  | .mulR rExpr a => rExpr.constOK && a.constOK

def shrWRepeat (dst : Fin 48) : ℕ → SProg 48
  | 0 => .nop
  | k + 1 => .seq (shrWRepeat dst k) (.instr (.shr dst dst ⟨3, by decide⟩))

def NExpr.compile (dst : ℕ) (hdst : dst + 3 ≤ 48) : NExpr → SProg 48
  | .reg k => .instr (.copy ⟨dst, by omega⟩ ⟨k.val, by omega⟩)
  | .const c => .instr (.loadConst ⟨dst, by omega⟩ c)
  | .add a b =>
      if h : dst + 1 + 3 ≤ 48 then
        .seq (a.compile dst hdst)
          (.seq (b.compile (dst + 1) h)
            (.instr (.add ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨dst + 1, by omega⟩)))
      else .nop
  | .sub a b =>
      if h : dst + 1 + 3 ≤ 48 then
        .seq (a.compile dst hdst)
          (.seq (b.compile (dst + 1) h)
            (.instr (.sub ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨dst + 1, by omega⟩)))
      else .nop
  | .bitAnd a b =>
      if h : dst + 1 + 3 ≤ 48 then
        .seq (a.compile dst hdst)
          (.seq (b.compile (dst + 1) h)
            (.instr (.bitAnd ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨dst + 1, by omega⟩)))
      else .nop
  | .shl1 a => .seq (a.compile dst hdst) (.instr (.shl1 ⟨dst, by omega⟩ ⟨dst, by omega⟩))
  | .shr1 a => .seq (a.compile dst hdst) (.instr (.shr1 ⟨dst, by omega⟩ ⟨dst, by omega⟩))
  | .lsb a => .seq (a.compile dst hdst) (.instr (.lsb ⟨dst, by omega⟩ ⟨dst, by omega⟩))
  | .mul3 a =>
      .seq (a.compile dst hdst)
        (.seq (.instr (.shl1 ⟨dst + 1, by omega⟩ ⟨dst, by omega⟩))
          (.instr (.add ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨dst + 1, by omega⟩)))
  | .shrMulW a k => .seq (a.compile dst hdst) (shrWRepeat ⟨dst, by omega⟩ k)
  | .shrShB a => .seq (a.compile dst hdst) (.instr (.shr ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨23, by decide⟩))
  | .shrSafe a amt =>
      if h : dst + 1 + 3 ≤ 48 then
        .seq (a.compile dst hdst)
          (.seq (amt.compile (dst + 1) h)
            (.seq (.instr (.lt ⟨dst + 2, by omega⟩ ⟨dst + 1, by omega⟩ ⟨3, by decide⟩))
              (.ite ⟨dst + 2, by omega⟩
                (.instr (.shr ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨dst + 1, by omega⟩))
                (.instr (.loadConst ⟨dst, by omega⟩ 0)))))
      else .nop
  | .extCarry car j =>
      if h : dst + 1 + 3 ≤ 48 then
        .seq (car.compile dst hdst)
          (.seq (j.compile (dst + 1) h)
            (.seq (.instr (.lt ⟨dst + 2, by omega⟩ ⟨22, by decide⟩ ⟨dst + 1, by omega⟩))
              (.ite ⟨dst + 2, by omega⟩
                (.instr (.loadConst ⟨dst, by omega⟩ 0))
                (SProg.instrs [
                  .shl ⟨dst + 1, by omega⟩ ⟨dst + 1, by omega⟩ ⟨24, by decide⟩,
                  .shr ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨dst + 1, by omega⟩,
                  .bitAnd ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨25, by decide⟩
                ]))))
      else .nop
  | .mulR rExpr a =>
      if h : dst + 1 + 3 ≤ 48 then
        .seq (rExpr.compile dst hdst)
          (.seq (a.compile (dst + 1) h)
            (.ite ⟨dst, by omega⟩
              (.seq (SProg.instrs [.loadConst ⟨dst + 2, by omega⟩ 1,
                  .eq ⟨dst + 2, by omega⟩ ⟨dst, by omega⟩ ⟨dst + 2, by omega⟩])
                (.ite ⟨dst + 2, by omega⟩
                  (.instr (.copy ⟨dst, by omega⟩ ⟨dst + 1, by omega⟩))
                  (.instr (.shl1 ⟨dst, by omega⟩ ⟨dst + 1, by omega⟩))))
              (.instr (.loadConst ⟨dst, by omega⟩ 0))))
      else .nop

theorem shrWRepeat_isSL (dst : Fin 48) (k : ℕ) : (shrWRepeat dst k).isSL = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shrWRepeat, SProg.isSL, DLogInstr.isNonCtrl, ih]

theorem NExpr.compile_isSL (e : NExpr) :
    ∀ dst (hdst : dst + 3 ≤ 48), (e.compile dst hdst).isSL = true := by
  induction e with
  | reg _ | const _ => intros; rfl
  | add a b iha ihb | sub a b iha ihb | bitAnd a b iha ihb =>
      intro dst hdst; unfold NExpr.compile
      split_ifs with h
      · simp [SProg.isSL, DLogInstr.isNonCtrl, iha, ihb]
      · rfl
  | shl1 a iha | shr1 a iha | lsb a iha | mul3 a iha | shrShB a iha =>
      intro dst hdst; simp [NExpr.compile, SProg.isSL, DLogInstr.isNonCtrl, iha]
  | shrMulW a k iha =>
      intro dst hdst; simp [NExpr.compile, SProg.isSL, iha, shrWRepeat_isSL]
  | shrSafe a b iha ihb | extCarry a b iha ihb | mulR a b iha ihb =>
      intro dst hdst; unfold NExpr.compile
      split_ifs with h
      · simp [SProg.isSL, SProg.instrs, SProg.seqList, DLogInstr.isNonCtrl, iha, ihb]
      · rfl

theorem WireEnvOK.log2_le {N : ℕ} {h g : Fin (satCircuit N).size} {r : Fin 48 → ℕ}
    (hEnv : WireEnvOK N h g r) (k : Fin 28) :
    Nat.log2 (r ⟨k.val, by omega⟩) ≤ 14 * satW N + 5 := by
  rcases hEnv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
  have hW5 := satW_ge_five N
  have hN : Nat.log2 N ≤ satW N := log2_le_of_lt_pow (lt_two_pow_satW (Nat.lt_succ_self N))
  have hW : Nat.log2 (satW N) ≤ satW N := log2_le_of_lt_pow (satW_lt_two_pow _)
  have hP14 : Nat.log2 (satPayBits (satW N)) ≤ 14 * satW N :=
    log2_le_of_lt_pow (Nat.lt_two_pow_self)
  have hPayH : Nat.log2 (gatePay (satW N) h.val) ≤ 14 * satW N :=
    log2_le_of_lt_pow (gatePay_lt (satW N) h.val)
  have hPayG : Nat.log2 (gatePay (satW N) g.val) ≤ 14 * satW N :=
    log2_le_of_lt_pow (gatePay_lt (satW N) g.val)
  have hF : ∀ pay idx, Nat.log2 (getField (satW N) pay idx) ≤ satW N := fun pay idx =>
    log2_le_of_lt_pow (getField_lt (satW N) pay idx)
  match k with
  | ⟨0, _⟩ => rw [h0]; omega
  | ⟨1, _⟩ => rw [h1]; exact log2_gate_le h
  | ⟨2, _⟩ => rw [h2]; exact log2_gate_le g
  | ⟨3, _⟩ => rw [h3]; omega
  | ⟨4, _⟩ => rw [h4]; omega
  | ⟨5, _⟩ => rw [h5]; have := log2_le_of_lt_pow (show (1 <<< satW N) - 1 < 2 ^ satW N by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one); omega
  | ⟨6, _⟩ => rw [h6]; have := log2_le_of_lt_pow (lt_trans (gateTag_lt h.isLt) (by decide : satNumTags < 2 ^ 5)); omega
  | ⟨7, _⟩ => rw [h7]; omega
  | ⟨8, _⟩ => rw [h8]; have := log2_le_of_lt_pow (lt_trans (gateTag_lt g.isLt) (by decide : satNumTags < 2 ^ 5)); omega
  | ⟨9, _⟩ => rw [h9]; omega
  | ⟨10, _⟩ => rw [h10]; have := hF (gatePay (satW N) h.val) 0; omega
  | ⟨11, _⟩ => rw [h11]; have := hF (gatePay (satW N) h.val) 1; omega
  | ⟨12, _⟩ => rw [h12]; have := hF (gatePay (satW N) h.val) 2; omega
  | ⟨13, _⟩ => rw [h13]; have := hF (gatePay (satW N) h.val) 3; omega
  | ⟨14, _⟩ => rw [h14]; have := hF (gatePay (satW N) h.val) 4; omega
  | ⟨15, _⟩ => rw [h15]; have := hF (gatePay (satW N) h.val) 5; omega
  | ⟨16, _⟩ => rw [h16]; have := hF (gatePay (satW N) g.val) 0; omega
  | ⟨17, _⟩ => rw [h17]; have := hF (gatePay (satW N) g.val) 1; omega
  | ⟨18, _⟩ => rw [h18]; have := hF (gatePay (satW N) g.val) 2; omega
  | ⟨19, _⟩ => rw [h19]; have := hF (gatePay (satW N) g.val) 3; omega
  | ⟨20, _⟩ => rw [h20]; have := hF (gatePay (satW N) g.val) 4; omega
  | ⟨21, _⟩ => rw [h21]; have := hF (gatePay (satW N) g.val) 5; omega
  | ⟨22, _⟩ =>
      rw [h22]
      have hBlt : satB (satW N) < 2 ^ satW N := by
        have hsq := satB_sq_lt_two_pow hW5
        have hB1 : 1 ≤ satB (satW N) := by rw [satB_eq_pow]; exact Nat.one_le_two_pow
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hB1) hsq
      have := log2_le_of_lt_pow hBlt; omega
  | ⟨23, _⟩ => rw [h23]; have := log2_le_of_lt_pow (lt_of_le_of_lt (satShB_le_W hW5) (satW_lt_two_pow _)); omega
  | ⟨24, _⟩ => rw [h24]; have := log2_le_of_lt_pow (lt_of_le_of_lt (satShM_le_W hW5) (satW_lt_two_pow _)); omega
  | ⟨25, _⟩ =>
      rw [h25]
      have hMlt : (1 <<< satL (satW N)) - 1 < 2 ^ satW N := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact lt_trans (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one) (two_pow_satL_lt_two_pow hW5)
      have := log2_le_of_lt_pow hMlt; omega
  | ⟨26, _⟩ => rw [h26]; have := (log2_shr_le (gatePay (satW N) h.val) (4 * satW N)).trans hPayH; omega
  | ⟨27, _⟩ => rw [h27]; have := (log2_shr_le (gatePay (satW N) g.val) (4 * satW N)).trans hPayG; omega
  | ⟨_ + 28, hk⟩ => omega

theorem WireEnvOK.congr {N : ℕ} {h g : Fin (satCircuit N).size} {r1 r2 : Fin 48 → ℕ}
    (hEnv : WireEnvOK N h g r1) (heq : ∀ k : Fin 48, k.val < 28 → r2 k = r1 k) :
    WireEnvOK N h g r2 := by
  unfold WireEnvOK at hEnv ⊢
  refine ⟨(heq ⟨0, by decide⟩ (by decide)).trans hEnv.1,
    (heq ⟨1, by decide⟩ (by decide)).trans hEnv.2.1,
    (heq ⟨2, by decide⟩ (by decide)).trans hEnv.2.2.1,
    (heq ⟨3, by decide⟩ (by decide)).trans hEnv.2.2.2.1,
    (heq ⟨4, by decide⟩ (by decide)).trans hEnv.2.2.2.2.1,
    (heq ⟨5, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.1,
    (heq ⟨6, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.1,
    (heq ⟨7, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.1,
    (heq ⟨8, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.1,
    (heq ⟨9, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨10, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨11, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨12, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨13, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨14, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨15, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨16, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨17, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨18, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨19, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨20, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨21, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨22, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨23, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨24, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨25, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨26, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq ⟨27, by decide⟩ (by decide)).trans hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem WireEnvOK.rW {N : ℕ} {h g : Fin (satCircuit N).size} {r : Fin 48 → ℕ}
    (hEnv : WireEnvOK N h g r) : r ⟨3, by decide⟩ = satW N := hEnv.2.2.2.1

theorem WireEnvOK.rB {N : ℕ} {h g : Fin (satCircuit N).size} {r : Fin 48 → ℕ}
    (hEnv : WireEnvOK N h g r) : r ⟨22, by decide⟩ = satB (satW N) :=
  hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem WireEnvOK.rShB {N : ℕ} {h g : Fin (satCircuit N).size} {r : Fin 48 → ℕ}
    (hEnv : WireEnvOK N h g r) : r ⟨23, by decide⟩ = satShB (satW N) :=
  hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem WireEnvOK.rShM {N : ℕ} {h g : Fin (satCircuit N).size} {r : Fin 48 → ℕ}
    (hEnv : WireEnvOK N h g r) : r ⟨24, by decide⟩ = satShM (satW N) :=
  hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem WireEnvOK.rMaskL {N : ℕ} {h g : Fin (satCircuit N).size} {r : Fin 48 → ℕ}
    (hEnv : WireEnvOK N h g r) : r ⟨25, by decide⟩ = (1 <<< satL (satW N)) - 1 :=
  hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem NExpr.depth_pos (e : NExpr) : 1 ≤ e.depth := by
  induction e <;> simp [NExpr.depth] <;> omega

theorem NExpr.denote_congr {r1 r2 : Fin 48 → ℕ}
    (h : ∀ k : Fin 48, k.val < 28 → r1 k = r2 k) (e : NExpr) :
    e.denote r1 = e.denote r2 := by
  induction e with
  | reg k => exact h ⟨k.val, by omega⟩ k.isLt
  | const c => rfl
  | add a b iha ihb => simp [NExpr.denote, iha, ihb]
  | sub a b iha ihb => simp [NExpr.denote, iha, ihb]
  | bitAnd a b iha ihb => simp [NExpr.denote, iha, ihb]
  | shl1 a iha => simp [NExpr.denote, iha]
  | shr1 a iha => simp [NExpr.denote, iha]
  | lsb a iha => simp [NExpr.denote, iha]
  | mul3 a iha => simp [NExpr.denote, iha]
  | shrMulW a k iha => simp only [NExpr.denote, iha]; rw [h ⟨3, by decide⟩ (by decide)]
  | shrShB a iha => simp only [NExpr.denote, iha]; rw [h ⟨23, by decide⟩ (by decide)]
  | shrSafe a amt iha ihb => simp only [NExpr.denote, iha, ihb]; rw [h ⟨3, by decide⟩ (by decide)]
  | extCarry car j iha ihb =>
      simp only [NExpr.denote, iha, ihb]
      rw [h ⟨22, by decide⟩ (by decide), h ⟨24, by decide⟩ (by decide), h ⟨25, by decide⟩ (by decide)]
  | mulR rE a iha ihb => simp [NExpr.denote, iha, ihb]

theorem NExpr.log2_denote_le {N : ℕ} {h g : Fin (satCircuit N).size} {r : Fin 48 → ℕ}
    (hEnv : WireEnvOK N h g r) (e : NExpr) (hc : e.constOK = true) :
    Nat.log2 (e.denote r) ≤ 14 * satW N + 5 + 2 * e.size := by
  induction e with
  | reg k => have := hEnv.log2_le k; simp [NExpr.denote, NExpr.size]; omega
  | const c =>
      simp [NExpr.constOK] at hc
      have := log2_le_of_lt_pow (show c < 2 ^ 5 by omega)
      simp [NExpr.denote, NExpr.size]; omega
  | add a b iha ihb =>
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have ha := iha hc.1; have hb := ihb hc.2
      have := log2_add_le (a.denote r) (b.denote r)
      simp [NExpr.denote, NExpr.size]; omega
  | sub a b iha ihb =>
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have ha := iha hc.1
      have := log2_sub_le (a.denote r) (b.denote r)
      simp [NExpr.denote, NExpr.size]; omega
  | bitAnd a b iha ihb =>
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have ha := iha hc.1
      have := log2_and_le_left (a.denote r) (b.denote r)
      simp [NExpr.denote, NExpr.size]; omega
  | shl1 a iha =>
      have ha := iha hc
      have : Nat.log2 (2 * a.denote r) ≤ Nat.log2 (a.denote r) + 2 := by
        apply log2_le_of_lt_pow
        have := self_lt_two_pow_log2_succ (a.denote r)
        rw [pow_succ']; omega
      simp only [NExpr.denote, NExpr.size]; omega
  | shr1 a iha =>
      have ha := iha hc
      have := log2_le_of_le (Nat.div_le_self (a.denote r) 2)
      simp only [NExpr.denote, NExpr.size]; omega
  | lsb a iha =>
      have : a.denote r % 2 < 2 ^ 1 := by omega
      have := log2_le_of_lt_pow this
      simp only [NExpr.denote, NExpr.size]; omega
  | mul3 a iha =>
      have ha := iha hc
      have : 3 * a.denote r < 2 ^ (Nat.log2 (a.denote r) + 3) := by
        have := self_lt_two_pow_log2_succ (a.denote r)
        rw [show Nat.log2 (a.denote r) + 3 = (Nat.log2 (a.denote r) + 1) + 2 by omega, pow_add]
        omega
      have := log2_le_of_lt_pow this
      simp only [NExpr.denote, NExpr.size]; omega
  | shrMulW a k iha =>
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have ha := iha hc.1
      have := log2_shr_le (a.denote r) (k * r ⟨3, by decide⟩)
      simp only [NExpr.denote, NExpr.size]; omega
  | shrShB a iha =>
      have ha := iha hc
      have := log2_shr_le (a.denote r) (r ⟨23, by decide⟩)
      simp only [NExpr.denote, NExpr.size]; omega
  | shrSafe a amt iha ihb =>
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have ha := iha hc.1
      simp only [NExpr.denote, NExpr.size]
      split_ifs
      · have := log2_shr_le (a.denote r) (amt.denote r); omega
      · have : Nat.log2 0 = 0 := by decide
        omega
  | extCarry car j iha ihb =>
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have ha := iha hc.1
      simp only [NExpr.denote, NExpr.size]
      split_ifs
      · have : Nat.log2 0 = 0 := by decide
        omega
      · have := (log2_and_le_left (car.denote r >>> (j.denote r <<< r ⟨24, by decide⟩)) (r ⟨25, by decide⟩)).trans
            (log2_shr_le (car.denote r) (j.denote r <<< r ⟨24, by decide⟩))
        omega
  | mulR rE a iha ihb =>
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have ha := ihb hc.2
      simp only [NExpr.denote, NExpr.size]
      split_ifs
      · have : Nat.log2 0 = 0 := by decide
        omega
      · omega
      · have : 2 * a.denote r < 2 ^ (Nat.log2 (a.denote r) + 2) := by
          have := self_lt_two_pow_log2_succ (a.denote r)
          rw [pow_succ']; omega
        have := log2_le_of_lt_pow this; omega

theorem shrWRepeat_eval (dst : Fin 48) (hdst : 28 ≤ dst.val) (k : ℕ) (r : Fin 48 → ℕ) :
    let res := (shrWRepeat dst k).evalSL r
    res.1 dst = r dst >>> (k * r ⟨3, by decide⟩) ∧
    (∀ reg : Fin 48, reg ≠ dst → res.1 reg = r reg) ∧
    res.2 ≤ k * (r ⟨3, by decide⟩ + Nat.log2 (r dst) + 1) := by
  induction k with
  | zero => simp [shrWRepeat, SProg.evalSL]
  | succ k ih =>
      have hne : (⟨3, by decide⟩ : Fin 48) ≠ dst := fun heq => by
        have := congrArg Fin.val heq; simp at this; omega
      simp only [shrWRepeat, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self]
      have h3 : ((shrWRepeat dst k).evalSL r).1 ⟨3, by decide⟩ = r ⟨3, by decide⟩ := ih.2.1 _ hne
      rw [ih.1, h3, shr_iter_eq]
      refine ⟨rfl, fun reg hreg => by rw [Function.update_of_ne hreg, ih.2.1 reg hreg], ?_⟩
      have hl := log2_shr_le (r dst) (k * r ⟨3, by decide⟩)
      have hc := ih.2.2
      rw [Nat.succ_mul]; omega

theorem cost_comb {ca cb sa sb W k e : ℕ}
    (hca : ca ≤ sa * (30 * W + 2 * sa + 40)) (hcb : cb ≤ sb * (30 * W + 2 * sb + 40))
    (he : e ≤ k * (30 * W + 40) + 4 * k * (sa + sb)) :
    ca + (cb + e) ≤ (sa + sb + k) * (30 * W + 2 * (sa + sb + k) + 40) := by
  nlinarith [Nat.zero_le (sa * sb), Nat.zero_le (k * k), Nat.zero_le (k * sa), Nat.zero_le (k * sb)]

/-- Master soundness & cost theorem for `NExpr.compile`. -/
theorem NExpr.evalSL_spec {N : ℕ} {h g : Fin (satCircuit N).size}
    (e : NExpr) (hc : e.constOK = true) :
    ∀ (dst : ℕ) (hdst : dst + 3 ≤ 48) (h28 : 28 ≤ dst) (hdep : dst + e.depth + 2 ≤ 48)
      (r : Fin 48 → ℕ) (hEnv : WireEnvOK N h g r),
      let res := (e.compile dst hdst).evalSL r
      res.1 ⟨dst, by omega⟩ = e.denote r ∧
      (∀ reg : Fin 48, reg.val < dst → res.1 reg = r reg) ∧
      res.2 ≤ e.size * (30 * satW N + 2 * e.size + 40) := by
  induction e with
  | reg k =>
      intro dst hdst h28 _ r hEnv
      have hlk := hEnv.log2_le k
      simp only [NExpr.compile, NExpr.denote, NExpr.size, SProg.evalSL, execNonCtrl, DLogInstr.cost,
        Function.update_self]
      refine ⟨trivial, fun reg hreg => by rw [Function.update_of_ne (by intro heq; have := congrArg Fin.val heq; simp at this; omega)], by omega⟩
  | const c =>
      intro dst hdst h28 _ r _
      simp only [NExpr.constOK, decide_eq_true_eq] at hc
      have hlc : Nat.log2 c ≤ 5 := log2_le_of_lt_pow (by omega : c < 2 ^ 5)
      simp only [NExpr.compile, NExpr.denote, NExpr.size, SProg.evalSL, execNonCtrl, DLogInstr.cost,
        Function.update_self]
      refine ⟨trivial, fun reg hreg => by rw [Function.update_of_ne (by intro heq; have := congrArg Fin.val heq; simp at this; omega)], by omega⟩
  | add a b iha ihb =>
      intro dst hdst h28 hdep r hEnv
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have hbp := b.depth_pos
      have hdst1 : dst + 1 + 3 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hda : dst + a.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hdb : (dst + 1) + b.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have ha := iha hc.1 dst hdst h28 hda r hEnv
      set r1 := (a.compile dst hdst).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k (by omega))
      have hb := ihb hc.2 (dst + 1) hdst1 (by omega) hdb r1.1 hEnv1
      set r2 := (b.compile (dst + 1) hdst1).evalSL r1.1
      have hr2_dst : r2.1 ⟨dst, by omega⟩ = a.denote r := by
        rw [hb.2.1 ⟨dst, by omega⟩ (by change dst < dst + 1; omega), ha.1]
      have hbd : b.denote r1.1 = b.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k (by omega)) b
      have hla := NExpr.log2_denote_le hEnv a hc.1
      have hlb := NExpr.log2_denote_le hEnv b hc.2
      have hmax : max (Nat.log2 (a.denote r)) (Nat.log2 (b.denote r)) ≤ 14 * satW N + 5 + 2 * (a.size + b.size) :=
        max_le (by omega) (by omega)
      unfold NExpr.compile; rw [dif_pos hdst1]
      simp only [SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      dsimp only [r1, r2] at hr2_dst ha hb ⊢
      rw [hr2_dst, hb.1, hbd]
      refine ⟨rfl, fun reg hreg => ?_, ?_⟩
      · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          hb.2.1 reg (by omega), ha.2.1 reg hreg]
      · have hca := ha.2.2; have hcb := hb.2.2
        nlinarith only [hca, hcb, hmax]
  | sub a b iha ihb =>
      intro dst hdst h28 hdep r hEnv
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have hbp := b.depth_pos
      have hdst1 : dst + 1 + 3 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hda : dst + a.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hdb : (dst + 1) + b.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have ha := iha hc.1 dst hdst h28 hda r hEnv
      set r1 := (a.compile dst hdst).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k (by omega))
      have hb := ihb hc.2 (dst + 1) hdst1 (by omega) hdb r1.1 hEnv1
      set r2 := (b.compile (dst + 1) hdst1).evalSL r1.1
      have hr2_dst : r2.1 ⟨dst, by omega⟩ = a.denote r := by rw [hb.2.1 ⟨dst, by omega⟩ (by change dst < dst + 1; omega), ha.1]
      have hbd : b.denote r1.1 = b.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k (by omega)) b
      have hla := NExpr.log2_denote_le hEnv a hc.1
      have hlb := NExpr.log2_denote_le hEnv b hc.2
      have hmax : max (Nat.log2 (a.denote r)) (Nat.log2 (b.denote r)) ≤ 14 * satW N + 5 + 2 * (a.size + b.size) :=
        max_le (by omega) (by omega)
      unfold NExpr.compile; rw [dif_pos hdst1]
      simp only [SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      dsimp only [r1, r2] at hr2_dst ha hb ⊢
      rw [hr2_dst, hb.1, hbd]
      refine ⟨rfl, fun reg hreg => ?_, ?_⟩
      · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          hb.2.1 reg (by omega), ha.2.1 reg hreg]
      · have hca := ha.2.2; have hcb := hb.2.2
        nlinarith only [hca, hcb, hmax]
  | bitAnd a b iha ihb =>
      intro dst hdst h28 hdep r hEnv
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have hbp := b.depth_pos
      have hdst1 : dst + 1 + 3 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hda : dst + a.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hdb : (dst + 1) + b.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have ha := iha hc.1 dst hdst h28 hda r hEnv
      set r1 := (a.compile dst hdst).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k (by omega))
      have hb := ihb hc.2 (dst + 1) hdst1 (by omega) hdb r1.1 hEnv1
      set r2 := (b.compile (dst + 1) hdst1).evalSL r1.1
      have hr2_dst : r2.1 ⟨dst, by omega⟩ = a.denote r := by rw [hb.2.1 ⟨dst, by omega⟩ (by change dst < dst + 1; omega), ha.1]
      have hbd : b.denote r1.1 = b.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k (by omega)) b
      have hla := NExpr.log2_denote_le hEnv a hc.1
      have hlb := NExpr.log2_denote_le hEnv b hc.2
      have hmax : max (Nat.log2 (a.denote r)) (Nat.log2 (b.denote r)) ≤ 14 * satW N + 5 + 2 * (a.size + b.size) :=
        max_le (by omega) (by omega)
      unfold NExpr.compile; rw [dif_pos hdst1]
      simp only [SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      dsimp only [r1, r2] at hr2_dst ha hb ⊢
      rw [hr2_dst, hb.1, hbd]
      refine ⟨rfl, fun reg hreg => ?_, ?_⟩
      · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          hb.2.1 reg (by omega), ha.2.1 reg hreg]
      · have hca := ha.2.2; have hcb := hb.2.2
        nlinarith only [hca, hcb, hmax]
  | shl1 a iha =>
      intro dst hdst h28 hdep r hEnv
      have ha := iha hc dst hdst h28 hdep r hEnv
      have hla := NExpr.log2_denote_le hEnv a hc
      simp only [NExpr.compile, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      rw [ha.1]
      refine ⟨rfl, fun reg hreg => by rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega), ha.2.1 reg hreg], ?_⟩
      have hca := ha.2.2; nlinarith only [hca, hla]
  | shr1 a iha =>
      intro dst hdst h28 hdep r hEnv
      have ha := iha hc dst hdst h28 hdep r hEnv
      have hla := NExpr.log2_denote_le hEnv a hc
      simp only [NExpr.compile, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      rw [ha.1]
      refine ⟨rfl, fun reg hreg => by rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega), ha.2.1 reg hreg], ?_⟩
      have hca := ha.2.2; nlinarith only [hca, hla]
  | lsb a iha =>
      intro dst hdst h28 hdep r hEnv
      have ha := iha hc dst hdst h28 hdep r hEnv
      have hla := NExpr.log2_denote_le hEnv a hc
      simp only [NExpr.compile, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      rw [ha.1]
      refine ⟨rfl, fun reg hreg => by rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega), ha.2.1 reg hreg], ?_⟩
      have hca := ha.2.2; nlinarith only [hca, hla]
  | mul3 a iha =>
      intro dst hdst h28 hdep r hEnv
      have hda : dst + a.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have ha := iha hc dst hdst h28 hda r hEnv
      have hla := NExpr.log2_denote_le hEnv a hc
      have hl2a : Nat.log2 (2 * a.denote r) ≤ Nat.log2 (a.denote r) + 2 := by
        apply log2_le_of_lt_pow
        have := self_lt_two_pow_log2_succ (a.denote r)
        rw [pow_succ']; omega
      have hmax : max (Nat.log2 (a.denote r)) (Nat.log2 (2 * a.denote r)) ≤ 14 * satW N + 7 + 2 * a.size :=
        max_le (by omega) (by omega)
      simp only [NExpr.compile, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      have hne : (⟨dst, by omega⟩ : Fin 48) ≠ ⟨dst + 1, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
      rw [Function.update_of_ne hne, ha.1]
      refine ⟨by omega, fun reg hreg => ?_, ?_⟩
      · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          ha.2.1 reg hreg]
      · have hca := ha.2.2; nlinarith only [hca, hmax, hla]
  | shrMulW a k iha =>
      intro dst hdst h28 hdep r hEnv
      simp only [NExpr.constOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      have ha := iha hc.1 dst hdst h28 hdep r hEnv
      set r1 := (a.compile dst hdst).evalSL r
      have hsh := shrWRepeat_eval ⟨dst, by omega⟩ h28 k r1.1
      have hr1_3 : r1.1 ⟨3, by decide⟩ = r ⟨3, by decide⟩ := ha.2.1 ⟨3, by decide⟩ (by change 3 < dst; omega)
      have hW_eq : r ⟨3, by decide⟩ = satW N := hEnv.rW
      have hla := NExpr.log2_denote_le hEnv a hc.1
      simp only [NExpr.compile, SProg.evalSL, NExpr.denote, NExpr.size]
      dsimp only [r1] at ha hsh hr1_3 ⊢
      refine ⟨by rw [hsh.1, ha.1, hr1_3], fun reg hreg => ?_, ?_⟩
      · rw [hsh.2.1 reg (fun heq => by have := congrArg Fin.val heq; simp at this; omega), ha.2.1 reg hreg]
      · have hca := ha.2.2; have hcs := hsh.2.2; rw [ha.1, hr1_3, hW_eq] at hcs; nlinarith only [hca, hcs, hla]
  | shrShB a iha =>
      intro dst hdst h28 hdep r hEnv
      have ha := iha hc dst hdst h28 hdep r hEnv
      have hshB : r ⟨23, by decide⟩ = satShB (satW N) := hEnv.rShB
      have hshBle : satShB (satW N) ≤ satW N := satShB_le_W (satW_ge_five N)
      have hla := NExpr.log2_denote_le hEnv a hc
      simp only [NExpr.compile, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      rw [ha.1, ha.2.1 ⟨23, by decide⟩ (by change 23 < dst; omega)]
      refine ⟨rfl, fun reg hreg => by rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega), ha.2.1 reg hreg], ?_⟩
      have hca := ha.2.2; nlinarith only [hca, hla, hshB, hshBle]
  | shrSafe a amt iha ihb =>
      intro dst hdst h28 hdep r hEnv
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have hbp := amt.depth_pos
      have hdst1 : dst + 1 + 3 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hda : dst + a.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hdb : (dst + 1) + amt.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have ha := iha hc.1 dst hdst h28 hda r hEnv
      set r1 := (a.compile dst hdst).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k (by omega))
      have hb := ihb hc.2 (dst + 1) hdst1 (by omega) hdb r1.1 hEnv1
      set r2 := (amt.compile (dst + 1) hdst1).evalSL r1.1
      have hr2_dst : r2.1 ⟨dst, by omega⟩ = a.denote r := by rw [hb.2.1 ⟨dst, by omega⟩ (by change dst < dst + 1; omega), ha.1]
      have hr2_3 : r2.1 ⟨3, by decide⟩ = satW N := by
        rw [hb.2.1 ⟨3, by decide⟩ (by change 3 < dst + 1; omega), ha.2.1 ⟨3, by decide⟩ (by change 3 < dst; omega), hEnv.rW]
      have hamtd : amt.denote r1.1 = amt.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k (by omega)) amt
      have hla := NExpr.log2_denote_le hEnv a hc.1
      have hlb := NExpr.log2_denote_le hEnv amt hc.2
      have hlW : Nat.log2 (satW N) ≤ satW N := log2_le_of_lt_pow (satW_lt_two_pow _)
      have hmax : max (Nat.log2 (amt.denote r)) (Nat.log2 (satW N)) ≤ 14 * satW N + 5 + 2 * amt.size :=
        max_le (by omega) (by omega)
      have h0l : Nat.log2 0 = 0 := by decide
      have h1l : Nat.log2 1 = 0 := by decide
      unfold NExpr.compile; rw [dif_pos hdst1]
      simp only [SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, NExpr.denote, NExpr.size]
      dsimp only [r1, r2] at hr2_dst hr2_3 hamtd ha hb ⊢
      rw [hb.1, hamtd, hr2_3, hEnv.rW]
      have hne02 : (⟨dst, by omega⟩ : Fin 48) ≠ ⟨dst + 2, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
      have hne12 : (⟨dst + 1, by omega⟩ : Fin 48) ≠ ⟨dst + 2, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
      by_cases hlt : amt.denote r < satW N
      · simp only [hlt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Function.update_self,
          Function.update_of_ne hne02, Function.update_of_ne hne12, hr2_dst, hb.1, hamtd]
        refine ⟨(by first | trivial | rfl), fun reg hreg => ?_, ?_⟩
        · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            hb.2.1 reg (by omega), ha.2.1 reg hreg]
        · have hca := ha.2.2; have hcb := hb.2.2
          exact cost_comb hca hcb (by omega)
      · simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false, Function.update_self]
        refine ⟨(by first | trivial | rfl), fun reg hreg => ?_, ?_⟩
        · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            hb.2.1 reg (by omega), ha.2.1 reg hreg]
        · have hca := ha.2.2; have hcb := hb.2.2
          exact cost_comb hca hcb (by omega)
  | extCarry car j iha ihb =>
      intro dst hdst h28 hdep r hEnv
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have hbp := j.depth_pos
      have hdst1 : dst + 1 + 3 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hda : dst + car.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hdb : (dst + 1) + j.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have ha := iha hc.1 dst hdst h28 hda r hEnv
      set r1 := (car.compile dst hdst).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k (by omega))
      have hb := ihb hc.2 (dst + 1) hdst1 (by omega) hdb r1.1 hEnv1
      set r2 := (j.compile (dst + 1) hdst1).evalSL r1.1
      have hr2_dst : r2.1 ⟨dst, by omega⟩ = car.denote r := by rw [hb.2.1 ⟨dst, by omega⟩ (by change dst < dst + 1; omega), ha.1]
      have hr2_env : ∀ k : Fin 48, k.val < 28 → r2.1 k = r k := fun k hk => by
        rw [hb.2.1 k (by omega), ha.2.1 k (by omega)]
      have hjd : j.denote r1.1 = j.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k (by omega)) j
      have hB_eq : r ⟨22, by decide⟩ = satB (satW N) := hEnv.rB
      have hShM_eq : r ⟨24, by decide⟩ = satShM (satW N) := hEnv.rShM
      have hW5 := satW_ge_five N
      have hla := NExpr.log2_denote_le hEnv car hc.1
      have hlb := NExpr.log2_denote_le hEnv j hc.2
      have hlB : Nat.log2 (r ⟨22, by decide⟩) ≤ 14 * satW N + 5 := hEnv.log2_le ⟨22, by decide⟩
      have hlML : Nat.log2 (r ⟨25, by decide⟩) ≤ 14 * satW N + 5 := hEnv.log2_le ⟨25, by decide⟩
      have hmaxB : max (Nat.log2 (r ⟨22, by decide⟩)) (Nat.log2 (j.denote r)) ≤ 14 * satW N + 5 + 2 * j.size :=
        max_le (by omega) (by omega)
      have h0l : Nat.log2 0 = 0 := by decide
      have h1l : Nat.log2 1 = 0 := by decide
      unfold NExpr.compile; rw [dif_pos hdst1]
      simp only [SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl, DLogInstr.cost,
        Function.update_self, NExpr.denote, NExpr.size]
      dsimp only [r1, r2] at hr2_dst hr2_env hjd ha hb ⊢
      rw [hb.1, hjd, hr2_env ⟨22, by decide⟩ (by decide)]
      have hne01 : (⟨dst, by omega⟩ : Fin 48) ≠ ⟨dst + 1, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
      have hne02 : (⟨dst, by omega⟩ : Fin 48) ≠ ⟨dst + 2, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
      have hne12 : (⟨dst + 1, by omega⟩ : Fin 48) ≠ ⟨dst + 2, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
      have hne24_2 : (⟨24, by decide⟩ : Fin 48) ≠ ⟨dst + 2, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
      have hne25_0 : (⟨25, by decide⟩ : Fin 48) ≠ ⟨dst, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
      have hne25_1 : (⟨25, by decide⟩ : Fin 48) ≠ ⟨dst + 1, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
      have hne25_2 : (⟨25, by decide⟩ : Fin 48) ≠ ⟨dst + 2, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
      by_cases hgt : r ⟨22, by decide⟩ < j.denote r
      · simp only [hgt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Function.update_self]
        refine ⟨(by first | trivial | rfl), fun reg hreg => ?_, ?_⟩
        · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            hb.2.1 reg (by omega), ha.2.1 reg hreg]
        · have hca := ha.2.2; have hcb := hb.2.2
          exact cost_comb hca hcb (by omega)
      · simp only [hgt, ↓reduceIte, ne_eq, not_true_eq_false, Function.update_self,
          Function.update_of_ne hne01, Function.update_of_ne hne02, Function.update_of_ne hne12,
          Function.update_of_ne hne24_2, Function.update_of_ne hne25_0, Function.update_of_ne hne25_1,
          Function.update_of_ne hne25_2, hr2_dst, hb.1, hjd,
          hr2_env ⟨24, by decide⟩ (by decide), hr2_env ⟨25, by decide⟩ (by decide)]
        refine ⟨(by first | trivial | rfl), fun reg hreg => ?_, ?_⟩
        · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            hb.2.1 reg (by omega), ha.2.1 reg hreg]
        · have hshM_le : r ⟨24, by decide⟩ ≤ satW N := by rw [hShM_eq]; exact satShM_le_W hW5
          have hshift_le : j.denote r <<< r ⟨24, by decide⟩ ≤ 10 * satW N := by
            rw [hShM_eq, Nat.shiftLeft_eq, ← satM_eq_pow]
            have hjle : j.denote r ≤ satB (satW N) := by rw [hB_eq] at hgt; omega
            have h1 := Nat.mul_le_mul_right (satM (satW N)) hjle
            have h2 := satCarryBits_le hW5
            have h3 : satB (satW N) * satM (satW N) ≤ (satB (satW N) + 1) * satM (satW N) :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            omega
          have hlShr := log2_shr_le (car.denote r) (j.denote r <<< r ⟨24, by decide⟩)
          have hmaxML : max (Nat.log2 (car.denote r >>> (j.denote r <<< r ⟨24, by decide⟩)))
              (Nat.log2 (r ⟨25, by decide⟩)) ≤ 14 * satW N + 5 + 2 * car.size :=
            max_le (by omega) (by omega)
          have hca := ha.2.2; have hcb := hb.2.2
          exact cost_comb hca hcb (by omega)
  | mulR rE a iha ihb =>
      intro dst hdst h28 hdep r hEnv
      simp only [NExpr.constOK, Bool.and_eq_true] at hc
      have hbp := a.depth_pos
      have hdst1 : dst + 1 + 3 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hda : dst + rE.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have hdb : (dst + 1) + a.depth + 2 ≤ 48 := by simp [NExpr.depth] at hdep; omega
      have ha := iha hc.1 dst hdst h28 hda r hEnv
      set r1 := (rE.compile dst hdst).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k (by omega))
      have hb := ihb hc.2 (dst + 1) hdst1 (by omega) hdb r1.1 hEnv1
      set r2 := (a.compile (dst + 1) hdst1).evalSL r1.1
      have hr2_dst : r2.1 ⟨dst, by omega⟩ = rE.denote r := by rw [hb.2.1 ⟨dst, by omega⟩ (by change dst < dst + 1; omega), ha.1]
      have had : a.denote r1.1 = a.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k (by omega)) a
      have hla := NExpr.log2_denote_le hEnv rE hc.1
      have hlb := NExpr.log2_denote_le hEnv a hc.2
      have h0l : Nat.log2 0 = 0 := by decide
      have h1l : Nat.log2 1 = 0 := by decide
      have hmax1 : max (Nat.log2 (rE.denote r)) (Nat.log2 1) ≤ 14 * satW N + 5 + 2 * rE.size :=
        max_le (by omega) (by omega)
      unfold NExpr.compile; rw [dif_pos hdst1]
      simp only [SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl, DLogInstr.cost,
        Function.update_self, NExpr.denote, NExpr.size]
      dsimp only [r1, r2] at hr2_dst had ha hb ⊢
      rw [hr2_dst]
      have hne02 : (⟨dst, by omega⟩ : Fin 48) ≠ ⟨dst + 2, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
      have hne12 : (⟨dst + 1, by omega⟩ : Fin 48) ≠ ⟨dst + 2, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this
      have hm11 : max (Nat.log2 1) (Nat.log2 1) = 0 := by decide
      by_cases hr0 : rE.denote r = 0
      · simp only [hr0, ↓reduceIte, ne_eq, not_true_eq_false, Function.update_self]
        refine ⟨(by first | trivial | rfl), fun reg hreg => ?_, ?_⟩
        · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
            hb.2.1 reg (by omega), ha.2.1 reg hreg]
        · have hca := ha.2.2; have hcb := hb.2.2
          exact cost_comb hca hcb (by omega)
      · simp only [hr0, ↓reduceIte, ne_eq, not_false_eq_true, Function.update_self,
          Function.update_of_ne hne02, Function.update_of_ne hne12, hr2_dst, hb.1, had]
        by_cases hr1 : rE.denote r = 1
        · simp only [hr1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Function.update_self]
          refine ⟨(by first | trivial | rfl), fun reg hreg => ?_, ?_⟩
          · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
              Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
              Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
              hb.2.1 reg (by omega), ha.2.1 reg hreg]
          · have hca := ha.2.2; have hcb := hb.2.2
            exact cost_comb hca hcb (by omega)
        · simp only [hr1, ↓reduceIte, ne_eq, not_true_eq_false, Function.update_self]
          refine ⟨(by first | trivial | rfl), fun reg hreg => ?_, ?_⟩
          · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
              Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
              Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
              hb.2.1 reg (by omega), ha.2.1 reg hreg]
          · have hca := ha.2.2; have hcb := hb.2.2
            exact cost_comb hca hcb (by omega)

/-- Boolean expression over `NExpr`, compiled to `SProg 48` writing `0/1` to register `28`. -/
inductive BExpr : Type
  | eq (a b : NExpr)
  | lt (a b : NExpr)
  | le (a b : NExpr)
  | bAnd (p q : BExpr)
  | bOr (p q : BExpr)
  | bIte (c t f : BExpr)

def BExpr.denote (r : Fin 48 → ℕ) : BExpr → Bool
  | .eq a b => decide (a.denote r = b.denote r)
  | .lt a b => decide (a.denote r < b.denote r)
  | .le a b => decide (a.denote r ≤ b.denote r)
  | .bAnd p q => p.denote r && q.denote r
  | .bOr p q => p.denote r || q.denote r
  | .bIte c t f => if c.denote r then t.denote r else f.denote r

def BExpr.size : BExpr → ℕ
  | .eq a b => a.size + b.size + 1
  | .lt a b => a.size + b.size + 1
  | .le a b => a.size + b.size + 3
  | .bAnd p q => p.size + q.size + 1
  | .bOr p q => p.size + q.size + 1
  | .bIte c t f => c.size + max t.size f.size + 1

def BExpr.ok : BExpr → Bool
  | .eq a b => a.constOK && b.constOK && decide (28 + a.depth + 2 ≤ 48 ∧ 29 + b.depth + 2 ≤ 48)
  | .lt a b => a.constOK && b.constOK && decide (28 + a.depth + 2 ≤ 48 ∧ 29 + b.depth + 2 ≤ 48)
  | .le a b => a.constOK && b.constOK && decide (28 + a.depth + 2 ≤ 48 ∧ 29 + b.depth + 2 ≤ 48)
  | .bAnd p q => p.ok && q.ok
  | .bOr p q => p.ok && q.ok
  | .bIte c t f => c.ok && t.ok && f.ok

def BExpr.compile : BExpr → SProg 48
  | .eq a b =>
      .seq (a.compile 28 (by decide))
        (.seq (b.compile 29 (by decide))
          (.instr (.eq ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨29, by decide⟩)))
  | .lt a b =>
      .seq (a.compile 28 (by decide))
        (.seq (b.compile 29 (by decide))
          (.instr (.lt ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨29, by decide⟩)))
  | .le a b =>
      .seq (a.compile 28 (by decide))
        (.seq (b.compile 29 (by decide))
          (SProg.instrs [
            .lt ⟨28, by decide⟩ ⟨29, by decide⟩ ⟨28, by decide⟩,
            .loadConst ⟨29, by decide⟩ 1,
            .sub ⟨28, by decide⟩ ⟨29, by decide⟩ ⟨28, by decide⟩
          ]))
  | .bAnd p q => .seq p.compile (.ite ⟨28, by decide⟩ q.compile .nop)
  | .bOr p q => .seq p.compile (.ite ⟨28, by decide⟩ .nop q.compile)
  | .bIte c t f => .seq c.compile (.ite ⟨28, by decide⟩ t.compile f.compile)

theorem BExpr.compile_isSL (e : BExpr) : e.compile.isSL = true := by
  induction e with
  | eq a b | lt a b | le a b =>
      simp [BExpr.compile, SProg.isSL, SProg.instrs, SProg.seqList, DLogInstr.isNonCtrl, NExpr.compile_isSL]
  | bAnd p q ihp ihq | bOr p q ihp ihq => simp [BExpr.compile, SProg.isSL, ihp, ihq]
  | bIte c t f ihc iht ihf => simp [BExpr.compile, SProg.isSL, ihc, iht, ihf]

theorem BExpr.denote_congr {r1 r2 : Fin 48 → ℕ}
    (h : ∀ k : Fin 48, k.val < 28 → r1 k = r2 k) (e : BExpr) :
    e.denote r1 = e.denote r2 := by
  induction e with
  | eq a b | lt a b | le a b => simp [BExpr.denote, NExpr.denote_congr h]
  | bAnd p q ihp ihq | bOr p q ihp ihq => simp [BExpr.denote, ihp, ihq]
  | bIte c t f ihc iht ihf => simp [BExpr.denote, ihc, iht, ihf]

/-- Master soundness & cost theorem for `BExpr.compile`. -/
theorem BExpr.evalSL_spec {N : ℕ} {h g : Fin (satCircuit N).size}
    (e : BExpr) (hok : e.ok = true) (r : Fin 48 → ℕ) (hEnv : WireEnvOK N h g r) :
    let res := e.compile.evalSL r
    res.1 ⟨28, by decide⟩ = (if e.denote r then 1 else 0) ∧
    (∀ reg : Fin 48, reg.val < 28 → res.1 reg = r reg) ∧
    res.2 ≤ e.size * (30 * satW N + 2 * e.size + 40) := by
  induction e generalizing r with
  | eq a b =>
      simp only [BExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      have ha := NExpr.evalSL_spec a hok.1.1 28 (by decide) (by decide) hok.2.1 r hEnv
      set r1 := (a.compile 28 (by decide)).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k hk)
      have hb := NExpr.evalSL_spec b hok.1.2 29 (by decide) (by decide) hok.2.2 r1.1 hEnv1
      set r2 := (b.compile 29 (by decide)).evalSL r1.1
      have hr2_28 : r2.1 ⟨28, by decide⟩ = a.denote r := by rw [hb.2.1 ⟨28, by decide⟩ (by decide), ha.1]
      have hbd : b.denote r1.1 = b.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k hk) b
      have hla := NExpr.log2_denote_le hEnv a hok.1.1
      have hlb := NExpr.log2_denote_le hEnv b hok.1.2
      have hmax : max (Nat.log2 (a.denote r)) (Nat.log2 (b.denote r)) ≤ 14 * satW N + 5 + 2 * (a.size + b.size) :=
        max_le (by omega) (by omega)
      simp only [BExpr.compile, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, BExpr.denote, BExpr.size]
      dsimp only [r1, r2] at hr2_28 ha hb ⊢
      rw [hr2_28, hb.1, hbd]
      refine ⟨by by_cases heq : a.denote r = b.denote r <;> simp [heq], fun reg hreg => ?_, ?_⟩
      · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          hb.2.1 reg (by omega), ha.2.1 reg hreg]
      · have hca := ha.2.2; have hcb := hb.2.2
        nlinarith only [hca, hcb, hmax]
  | lt a b =>
      simp only [BExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      have ha := NExpr.evalSL_spec a hok.1.1 28 (by decide) (by decide) hok.2.1 r hEnv
      set r1 := (a.compile 28 (by decide)).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k hk)
      have hb := NExpr.evalSL_spec b hok.1.2 29 (by decide) (by decide) hok.2.2 r1.1 hEnv1
      set r2 := (b.compile 29 (by decide)).evalSL r1.1
      have hr2_28 : r2.1 ⟨28, by decide⟩ = a.denote r := by rw [hb.2.1 ⟨28, by decide⟩ (by decide), ha.1]
      have hbd : b.denote r1.1 = b.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k hk) b
      have hla := NExpr.log2_denote_le hEnv a hok.1.1
      have hlb := NExpr.log2_denote_le hEnv b hok.1.2
      have hmax : max (Nat.log2 (a.denote r)) (Nat.log2 (b.denote r)) ≤ 14 * satW N + 5 + 2 * (a.size + b.size) :=
        max_le (by omega) (by omega)
      simp only [BExpr.compile, SProg.evalSL, execNonCtrl, DLogInstr.cost, Function.update_self, BExpr.denote, BExpr.size]
      dsimp only [r1, r2] at hr2_28 ha hb ⊢
      rw [hr2_28, hb.1, hbd]
      refine ⟨by by_cases hlt : a.denote r < b.denote r <;> simp [hlt], fun reg hreg => ?_, ?_⟩
      · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          hb.2.1 reg (by omega), ha.2.1 reg hreg]
      · have hca := ha.2.2; have hcb := hb.2.2
        nlinarith only [hca, hcb, hmax]
  | le a b =>
      simp only [BExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      have ha := NExpr.evalSL_spec a hok.1.1 28 (by decide) (by decide) hok.2.1 r hEnv
      set r1 := (a.compile 28 (by decide)).evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => ha.2.1 k hk)
      have hb := NExpr.evalSL_spec b hok.1.2 29 (by decide) (by decide) hok.2.2 r1.1 hEnv1
      set r2 := (b.compile 29 (by decide)).evalSL r1.1
      have hr2_28 : r2.1 ⟨28, by decide⟩ = a.denote r := by rw [hb.2.1 ⟨28, by decide⟩ (by decide), ha.1]
      have hbd : b.denote r1.1 = b.denote r := NExpr.denote_congr (fun k hk => ha.2.1 k hk) b
      have hla := NExpr.log2_denote_le hEnv a hok.1.1
      have hlb := NExpr.log2_denote_le hEnv b hok.1.2
      have hmax : max (Nat.log2 (b.denote r)) (Nat.log2 (a.denote r)) ≤ 14 * satW N + 5 + 2 * (a.size + b.size) :=
        max_le (by omega) (by omega)
      have h1l : Nat.log2 1 = 0 := by decide
      have hite : Nat.log2 (if b.denote r < a.denote r then 1 else 0) = 0 := log2_ite_01 _
      simp only [BExpr.compile, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
        DLogInstr.cost, Function.update_self,
        Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨29, by decide⟩),
        BExpr.denote, BExpr.size]
      dsimp only [r1, r2] at hr2_28 ha hb ⊢
      rw [hr2_28, hb.1, hbd]
      refine ⟨?_, fun reg hreg => ?_, ?_⟩
      · by_cases hle : a.denote r ≤ b.denote r
        · have hnot : ¬(b.denote r < a.denote r) := by omega
          simp [hle, hnot]
        · have hlt : b.denote r < a.denote r := by omega
          simp [hle, hlt]
      · rw [Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega),
          hb.2.1 reg (by omega), ha.2.1 reg hreg]
      · have hca := ha.2.2; have hcb := hb.2.2
        rw [h1l, hite, max_self]
        nlinarith only [hca, hcb, hmax]
  | bAnd p q ihp ihq =>
      simp only [BExpr.ok, Bool.and_eq_true] at hok
      have hp := ihp hok.1 r hEnv
      set r1 := p.compile.evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => hp.2.1 k hk)
      have hq := ihq hok.2 r1.1 hEnv1
      have hqd : q.denote r1.1 = q.denote r := BExpr.denote_congr (fun k hk => hp.2.1 k hk) q
      simp only [BExpr.compile, SProg.evalSL, BExpr.denote, BExpr.size]
      dsimp only [r1] at hp hq hqd ⊢
      rw [hp.1]
      by_cases hpd : p.denote r = true
      · simp only [hpd, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Bool.true_and]
        refine ⟨by rw [hq.1, hqd], fun reg hreg => by rw [hq.2.1 reg hreg, hp.2.1 reg hreg], ?_⟩
        have h1l : Nat.log2 1 = 0 := by decide
        have hcp := hp.2.2; have hcq := hq.2.2; nlinarith
      · have hpf : p.denote r = false := Bool.eq_false_iff.mpr hpd
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, Bool.false_and]
        refine ⟨by rw [hp.1, hpf]; rfl, hp.2.1, ?_⟩
        have hcp := hp.2.2; nlinarith
  | bOr p q ihp ihq =>
      simp only [BExpr.ok, Bool.and_eq_true] at hok
      have hp := ihp hok.1 r hEnv
      set r1 := p.compile.evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => hp.2.1 k hk)
      have hq := ihq hok.2 r1.1 hEnv1
      have hqd : q.denote r1.1 = q.denote r := BExpr.denote_congr (fun k hk => hp.2.1 k hk) q
      simp only [BExpr.compile, SProg.evalSL, BExpr.denote, BExpr.size]
      dsimp only [r1] at hp hq hqd ⊢
      rw [hp.1]
      by_cases hpd : p.denote r = true
      · simp only [hpd, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Bool.true_or]
        refine ⟨by rw [hp.1, hpd]; rfl, hp.2.1, ?_⟩
        have h1l : Nat.log2 1 = 0 := by decide
        have hcp := hp.2.2; nlinarith
      · have hpf : p.denote r = false := Bool.eq_false_iff.mpr hpd
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, Bool.false_or]
        refine ⟨by rw [hq.1, hqd], fun reg hreg => by rw [hq.2.1 reg hreg, hp.2.1 reg hreg], ?_⟩
        have hcp := hp.2.2; have hcq := hq.2.2; nlinarith
  | bIte c t f ihc iht ihf =>
      simp only [BExpr.ok, Bool.and_eq_true] at hok
      have hc := ihc hok.1.1 r hEnv
      set r1 := c.compile.evalSL r
      have hEnv1 : WireEnvOK N h g r1.1 := hEnv.congr (fun k hk => hc.2.1 k hk)
      have ht := iht hok.1.2 r1.1 hEnv1
      have hf := ihf hok.2 r1.1 hEnv1
      have htd : t.denote r1.1 = t.denote r := BExpr.denote_congr (fun k hk => hc.2.1 k hk) t
      have hfd : f.denote r1.1 = f.denote r := BExpr.denote_congr (fun k hk => hc.2.1 k hk) f
      simp only [BExpr.compile, SProg.evalSL, BExpr.denote, BExpr.size]
      dsimp only [r1] at hc ht hf htd hfd ⊢
      rw [hc.1]
      by_cases hcd : c.denote r = true
      · simp only [hcd, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
        refine ⟨by rw [ht.1, htd], fun reg hreg => by rw [ht.2.1 reg hreg, hc.2.1 reg hreg], ?_⟩
        have h1l : Nat.log2 1 = 0 := by decide
        have hcc := hc.2.2; have hct := ht.2.2
        have hle : t.size ≤ max t.size f.size := le_max_left _ _
        nlinarith
      · have hcf' : c.denote r = false := Bool.eq_false_iff.mpr hcd
        simp only [hcf', Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        refine ⟨by rw [hf.1, hfd], fun reg hreg => by rw [hf.2.1 reg hreg, hc.2.1 reg hreg], ?_⟩
        have hcc := hc.2.2; have hcf := hf.2.2
        have hle : f.size ≤ max t.size f.size := le_max_right _ _
        nlinarith

/-! #### `wireInitProg`: Populate `WireEnvOK` in `O(W)` Bit-Ops -/

theorem gatePay_eq_and (W x : ℕ) : gatePay W x = x &&& ((1 <<< satPayBits W) - 1) := by
  unfold gatePay
  rw [and_pow_two_sub_one]

theorem getField_eq_and (W pay idx : ℕ) :
    getField W pay idx = (pay >>> (idx * W)) &&& ((1 <<< W) - 1) := by
  unfold getField
  rw [and_pow_two_sub_one]

/-- Stage 1a: computes `maskW` (reg 5), `hTag` (reg 6), `gTag` (reg 8), leaving `1` in reg 28. -/
def wireInit1a : SProg 48 :=
  SProg.instrs [
    .loadConst ⟨28, by decide⟩ 1,
    .shl ⟨5, by decide⟩ ⟨28, by decide⟩ ⟨3, by decide⟩,
    .dec ⟨5, by decide⟩,
    .shr ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩,
    .shr ⟨8, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩
  ]

/-- Stage 1b: computes `hPay` (reg 7) and `gPay` (reg 9) from `r28 = 1`. -/
def wireInit1b : SProg 48 :=
  SProg.instrs [
    .shl ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨4, by decide⟩,
    .dec ⟨28, by decide⟩,
    .bitAnd ⟨7, by decide⟩ ⟨1, by decide⟩ ⟨28, by decide⟩,
    .bitAnd ⟨9, by decide⟩ ⟨2, by decide⟩ ⟨28, by decide⟩
  ]

/-- Stage 1 of `wireInitProg`: computes `W, 14*W, maskW, hTag, hPay, gTag, gPay` (regs 3..9). -/
def wireInit1 : SProg 48 :=
  .seq (progComputeWP14 ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨28, by decide⟩)
    (.seq wireInit1a wireInit1b)

/-- Unpack 6 `W`-bit fields and the `>>> (4*W)` carry word from `rSrc` using `r28` as cursor. -/
def unpack6Car (rSrc r0 r1 r2 r3 r4 r5 rCar : Fin 48) : SProg 48 :=
  .seq (.instr (.copy ⟨28, by decide⟩ rSrc))
  (.seq (extractStep ⟨28, by decide⟩ r0 ⟨5, by decide⟩ ⟨3, by decide⟩)
  (.seq (extractStep ⟨28, by decide⟩ r1 ⟨5, by decide⟩ ⟨3, by decide⟩)
  (.seq (extractStep ⟨28, by decide⟩ r2 ⟨5, by decide⟩ ⟨3, by decide⟩)
  (.seq (extractStep ⟨28, by decide⟩ r3 ⟨5, by decide⟩ ⟨3, by decide⟩)
  (.seq (.instr (.copy rCar ⟨28, by decide⟩))
  (.seq (extractStep ⟨28, by decide⟩ r4 ⟨5, by decide⟩ ⟨3, by decide⟩)
    (.instr (.bitAnd r5 ⟨28, by decide⟩ ⟨5, by decide⟩))))))))

/-- Stage 2 of `wireInitProg`: unpacks `h0..h5` (regs 10..15) and `hCar` (reg 26). -/
def wireInit2 : SProg 48 :=
  unpack6Car ⟨7, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩
    ⟨13, by decide⟩ ⟨14, by decide⟩ ⟨15, by decide⟩ ⟨26, by decide⟩

/-- Stage 3 of `wireInitProg`: unpacks `g0..g5` (regs 16..21) and `gCar` (reg 27). -/
def wireInit3 : SProg 48 :=
  unpack6Car ⟨9, by decide⟩ ⟨16, by decide⟩ ⟨17, by decide⟩ ⟨18, by decide⟩
    ⟨19, by decide⟩ ⟨20, by decide⟩ ⟨21, by decide⟩ ⟨27, by decide⟩

/-- Stage 4 of `wireInitProg`: computes `B, shB, shM, maskL` (regs 22..25). -/
def wireInit4a : SProg 48 :=
  SProg.instrs [
    .log2 ⟨28, by decide⟩ ⟨3, by decide⟩,
    .inc ⟨28, by decide⟩,
    .loadConst ⟨29, by decide⟩ 1,
    .shl ⟨25, by decide⟩ ⟨29, by decide⟩ ⟨28, by decide⟩,
    .dec ⟨25, by decide⟩
  ]

def wireInit4b : SProg 48 :=
  SProg.instrs [
    .log2 ⟨24, by decide⟩ ⟨28, by decide⟩,
    .inc ⟨24, by decide⟩,
    .inc ⟨28, by decide⟩,
    .inc ⟨28, by decide⟩,
    .shr1 ⟨23, by decide⟩ ⟨28, by decide⟩,
    .shl ⟨22, by decide⟩ ⟨29, by decide⟩ ⟨23, by decide⟩
  ]

def wireInit4 : SProg 48 := .seq wireInit4a wireInit4b

def wireInitProg : SProg 48 :=
  .seq wireInit1 (.seq wireInit2 (.seq wireInit3 wireInit4))

theorem wireInitProg_isSL : wireInitProg.isSL = true := by decide

theorem wireInit1_eval (N : ℕ) (h g : Fin (satCircuit N).size) :
    let r := (wireInit1.evalSL (initRegs 48 N h.val g.val)).1
    let c := (wireInit1.evalSL (initRegs 48 N h.val g.val)).2
    let W := satW N
    r ⟨0, by decide⟩ = N ∧ r ⟨1, by decide⟩ = h.val ∧ r ⟨2, by decide⟩ = g.val ∧
    r ⟨3, by decide⟩ = W ∧ r ⟨4, by decide⟩ = satPayBits W ∧
    r ⟨5, by decide⟩ = (1 <<< W) - 1 ∧
    r ⟨6, by decide⟩ = gateTag W h.val ∧ r ⟨7, by decide⟩ = gatePay W h.val ∧
    r ⟨8, by decide⟩ = gateTag W g.val ∧ r ⟨9, by decide⟩ = gatePay W g.val ∧
    c ≤ 600 * (Nat.clog 2 (N + 2) + 1) := by
  let r0 := initRegs 48 N h.val g.val
  have hp := progComputeWP14_eval (r0 := ⟨0, by decide⟩) (rW := ⟨3, by decide⟩)
    (rP14 := ⟨4, by decide⟩) (rTmp := ⟨28, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r0
  set ra := (progComputeWP14 (R := 48) ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨28, by decide⟩).evalSL r0
  have ha0 : ra.1 ⟨0, by decide⟩ = N := hp.2.2.1 ⟨0, by decide⟩ (by decide) (by decide) (by decide)
  have ha1 : ra.1 ⟨1, by decide⟩ = h.val := hp.2.2.1 ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  have ha2 : ra.1 ⟨2, by decide⟩ = g.val := hp.2.2.1 ⟨2, by decide⟩ (by decide) (by decide) (by decide)
  have ha3 : ra.1 ⟨3, by decide⟩ = satW N := hp.1
  have ha4 : ra.1 ⟨4, by decide⟩ = satPayBits (satW N) := hp.2.1
  have hca : ra.2 ≤ 30 * (Nat.clog 2 (N + 2) + 1) := hp.2.2.2
  have hW_le := satW_le_three_L N
  have hlh := log2_gate_le h
  have hlg := log2_gate_le g
  have h1l : Nat.log2 1 = 0 := by decide
  have hlShlW : Nat.log2 (1 <<< satW N) = satW N := log2_one_shl (satW N)
  have hlShl14 : Nat.log2 (1 <<< satPayBits (satW N)) = satPayBits (satW N) := log2_one_shl _
  have hlMask14 : Nat.log2 ((1 <<< satPayBits (satW N)) - 1) ≤ satPayBits (satW N) :=
    log2_le_of_lt_pow (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
  set rb := wireInit1a.evalSL ra.1
  have hrb : rb.1 ⟨0, by decide⟩ = N ∧ rb.1 ⟨1, by decide⟩ = h.val ∧ rb.1 ⟨2, by decide⟩ = g.val ∧
      rb.1 ⟨3, by decide⟩ = satW N ∧ rb.1 ⟨4, by decide⟩ = satPayBits (satW N) ∧
      rb.1 ⟨5, by decide⟩ = (1 <<< satW N) - 1 ∧
      rb.1 ⟨6, by decide⟩ = gateTag (satW N) h.val ∧
      rb.1 ⟨8, by decide⟩ = gateTag (satW N) g.val ∧
      rb.1 ⟨28, by decide⟩ = 1 ∧ rb.2 ≤ 65 * satW N + 30 := by
    simp only [rb, wireInit1a, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨8, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 48) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 48) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 48) ≠ ⟨8, by decide⟩),
      Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin 48) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin 48) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin 48) ≠ ⟨8, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨8, by decide⟩),
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 48) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 48) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 48) ≠ ⟨8, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 48) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 48) ≠ ⟨8, by decide⟩),
      Function.update_of_ne (by decide : (⟨6, by decide⟩ : Fin 48) ≠ ⟨8, by decide⟩),
      Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨5, by decide⟩),
      Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨6, by decide⟩),
      Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨8, by decide⟩),
      ha0, ha1, ha2, ha3, ha4]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, rfl, trivial, by unfold satPayBits at *; omega⟩
  set rc := wireInit1b.evalSL rb.1
  have hrc : rc.1 ⟨0, by decide⟩ = N ∧ rc.1 ⟨1, by decide⟩ = h.val ∧ rc.1 ⟨2, by decide⟩ = g.val ∧
      rc.1 ⟨3, by decide⟩ = satW N ∧ rc.1 ⟨4, by decide⟩ = satPayBits (satW N) ∧
      rc.1 ⟨5, by decide⟩ = (1 <<< satW N) - 1 ∧
      rc.1 ⟨6, by decide⟩ = gateTag (satW N) h.val ∧ rc.1 ⟨7, by decide⟩ = gatePay (satW N) h.val ∧
      rc.1 ⟨8, by decide⟩ = gateTag (satW N) g.val ∧ rc.1 ⟨9, by decide⟩ = gatePay (satW N) g.val ∧
      rc.2 ≤ 65 * satW N + 30 := by
    simp only [rc, wireInit1b, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨4, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨6, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨6, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨6, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨7, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨8, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨8, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨8, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨7, by decide⟩),
      Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨9, by decide⟩),
      hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2.1, hrb.2.2.2.2.1, hrb.2.2.2.2.2.1,
      hrb.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.1, hrb.2.2.2.2.2.2.2.2.1]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, (gatePay_eq_and _ _).symm, trivial, (gatePay_eq_and _ _).symm,
      by unfold satPayBits at *; omega⟩
  have hrb_c := hrb.2.2.2.2.2.2.2.2.2
  have hrc_c := hrc.2.2.2.2.2.2.2.2.2.2
  have htot : ra.2 + (rb.2 + rc.2) ≤ 600 * (Nat.clog 2 (N + 2) + 1) := by omega
  have hw1_unfold : wireInit1.evalSL r0 = (rc.1, ra.2 + (rb.2 + rc.2)) := by
    simp only [wireInit1, evalSL_seq, ra, rb, rc]
  dsimp only
  rw [show wireInit1.evalSL (initRegs 48 N h.val g.val) = (rc.1, ra.2 + (rb.2 + rc.2)) from hw1_unfold]
  exact ⟨hrc.1, hrc.2.1, hrc.2.2.1, hrc.2.2.2.1, hrc.2.2.2.2.1, hrc.2.2.2.2.2.1, hrc.2.2.2.2.2.2.1,
    hrc.2.2.2.2.2.2.2.1, hrc.2.2.2.2.2.2.2.2.1, hrc.2.2.2.2.2.2.2.2.2.1, htot⟩

set_option maxHeartbeats 600000 in
theorem unpack6Car_eval {rSrc r0 r1 r2 r3 r4 r5 rCar : Fin 48}
    (h0 : r0.val ≠ 3 ∧ r0.val ≠ 5 ∧ r0.val ≠ 28)
    (h1 : r1.val ≠ 3 ∧ r1.val ≠ 5 ∧ r1.val ≠ 28 ∧ r1 ≠ r0)
    (h2 : r2.val ≠ 3 ∧ r2.val ≠ 5 ∧ r2.val ≠ 28 ∧ r2 ≠ r0 ∧ r2 ≠ r1)
    (h3 : r3.val ≠ 3 ∧ r3.val ≠ 5 ∧ r3.val ≠ 28 ∧ r3 ≠ r0 ∧ r3 ≠ r1 ∧ r3 ≠ r2)
    (hC : rCar.val ≠ 3 ∧ rCar.val ≠ 5 ∧ rCar.val ≠ 28 ∧ rCar ≠ r0 ∧ rCar ≠ r1 ∧ rCar ≠ r2 ∧ rCar ≠ r3)
    (h4 : r4.val ≠ 3 ∧ r4.val ≠ 5 ∧ r4.val ≠ 28 ∧ r4 ≠ r0 ∧ r4 ≠ r1 ∧ r4 ≠ r2 ∧ r4 ≠ r3 ∧ r4 ≠ rCar)
    (h5 : r5.val ≠ 3 ∧ r5.val ≠ 5 ∧ r5.val ≠ 28 ∧ r5 ≠ r0 ∧ r5 ≠ r1 ∧ r5 ≠ r2 ∧ r5 ≠ r3 ∧ r5 ≠ rCar ∧ r5 ≠ r4)
    (W pay : ℕ) (hpay : pay < 2 ^ satPayBits W) (r : Fin 48 → ℕ)
    (hW : r ⟨3, by decide⟩ = W)
    (hMask : r ⟨5, by decide⟩ = (1 <<< W) - 1)
    (hSrc : r rSrc = pay) :
    let res := (unpack6Car rSrc r0 r1 r2 r3 r4 r5 rCar).evalSL r
    res.1 r0 = getField W pay 0 ∧
    res.1 r1 = getField W pay 1 ∧
    res.1 r2 = getField W pay 2 ∧
    res.1 r3 = getField W pay 3 ∧
    res.1 r4 = getField W pay 4 ∧
    res.1 r5 = getField W pay 5 ∧
    res.1 rCar = pay >>> (4 * W) ∧
    (∀ k : Fin 48, k ≠ ⟨28, by decide⟩ → k ≠ r0 → k ≠ r1 → k ≠ r2 → k ≠ r3 → k ≠ r4 → k ≠ r5 → k ≠ rCar → res.1 k = r k) ∧
    res.2 ≤ 220 * W + 100 := by
  have finNe : ∀ {a b : Fin 48}, a.val ≠ b.val → a ≠ b := fun h heq => h (congrArg Fin.val heq)
  have hlhp : Nat.log2 pay ≤ 14 * W := log2_le_of_lt_pow hpay
  have hlMask : Nat.log2 ((1 <<< W) - 1) ≤ W :=
    log2_le_of_lt_pow (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
  have hl1 := (log2_shr_le pay W).trans hlhp
  have hl2 := (log2_shr_le (pay >>> W) W).trans hl1
  have hl3 := (log2_shr_le ((pay >>> W) >>> W) W).trans hl2
  have hl4 := (log2_shr_le (((pay >>> W) >>> W) >>> W) W).trans hl3
  have hl5 := (log2_shr_le ((((pay >>> W) >>> W) >>> W) >>> W) W).trans hl4
  have hsh2 : (pay >>> W) >>> W = pay >>> (2 * W) := by
    rw [show pay >>> W = pay >>> (1 * W) by rw [one_mul], shr_iter_eq]
  have hsh3 : ((pay >>> W) >>> W) >>> W = pay >>> (3 * W) := by rw [hsh2, shr_iter_eq]
  have hsh4 : (((pay >>> W) >>> W) >>> W) >>> W = pay >>> (4 * W) := by rw [hsh3, shr_iter_eq]
  have hsh5 : ((((pay >>> W) >>> W) >>> W) >>> W) >>> W = pay >>> (5 * W) := by rw [hsh4, shr_iter_eq]
  set q0 := Function.update r ⟨28, by decide⟩ (r rSrc)
  have hq0_3 : q0 ⟨3, by decide⟩ = W := by dsimp only [q0]; rw [Function.update_of_ne (by decide), hW]
  have hq0_5 : q0 ⟨5, by decide⟩ = (1 <<< W) - 1 := by dsimp only [q0]; rw [Function.update_of_ne (by decide), hMask]
  have hq0_28 : q0 ⟨28, by decide⟩ = pay := by dsimp only [q0]; rw [Function.update_self, hSrc]
  have he0 := extractStep_eval (rCur := ⟨28, by decide⟩) (rDst := r0) (rMask := ⟨5, by decide⟩) (rW := ⟨3, by decide⟩)
    (finNe h0.2.2.symm) (finNe h0.2.1) (finNe h0.1) q0
  set q1 := (extractStep ⟨28, by decide⟩ r0 ⟨5, by decide⟩ ⟨3, by decide⟩).evalSL q0
  have hq1_3 : q1.1 ⟨3, by decide⟩ = W := (he0.2.2.1 _ (by decide) (finNe h0.1.symm)).trans hq0_3
  have hq1_5 : q1.1 ⟨5, by decide⟩ = (1 <<< W) - 1 := (he0.2.2.1 _ (by decide) (finNe h0.2.1.symm)).trans hq0_5
  have hq1_0 : q1.1 r0 = getField W pay 0 := by rw [he0.1, hq0_28, hq0_5]; simpa using (getField_eq_and W pay 0).symm
  have hq1_28 : q1.1 ⟨28, by decide⟩ = pay >>> W := by rw [he0.2.1, hq0_28, hq0_3]
  have he1 := extractStep_eval (rCur := ⟨28, by decide⟩) (rDst := r1) (rMask := ⟨5, by decide⟩) (rW := ⟨3, by decide⟩)
    (finNe h1.2.2.1.symm) (finNe h1.2.1) (finNe h1.1) q1.1
  set q2 := (extractStep ⟨28, by decide⟩ r1 ⟨5, by decide⟩ ⟨3, by decide⟩).evalSL q1.1
  have hq2_3 : q2.1 ⟨3, by decide⟩ = W := (he1.2.2.1 _ (by decide) (finNe h1.1.symm)).trans hq1_3
  have hq2_5 : q2.1 ⟨5, by decide⟩ = (1 <<< W) - 1 := (he1.2.2.1 _ (by decide) (finNe h1.2.1.symm)).trans hq1_5
  have hq2_0 : q2.1 r0 = getField W pay 0 := (he1.2.2.1 _ (finNe h0.2.2) h1.2.2.2.symm).trans hq1_0
  have hq2_1 : q2.1 r1 = getField W pay 1 := by rw [he1.1, hq1_28, hq1_5]; simpa [one_mul] using (getField_eq_and W pay 1).symm
  have hq2_28 : q2.1 ⟨28, by decide⟩ = (pay >>> W) >>> W := by rw [he1.2.1, hq1_28, hq1_3]
  have he2 := extractStep_eval (rCur := ⟨28, by decide⟩) (rDst := r2) (rMask := ⟨5, by decide⟩) (rW := ⟨3, by decide⟩)
    (finNe h2.2.2.1.symm) (finNe h2.2.1) (finNe h2.1) q2.1
  set q3 := (extractStep ⟨28, by decide⟩ r2 ⟨5, by decide⟩ ⟨3, by decide⟩).evalSL q2.1
  have hq3_3 : q3.1 ⟨3, by decide⟩ = W := (he2.2.2.1 _ (by decide) (finNe h2.1.symm)).trans hq2_3
  have hq3_5 : q3.1 ⟨5, by decide⟩ = (1 <<< W) - 1 := (he2.2.2.1 _ (by decide) (finNe h2.2.1.symm)).trans hq2_5
  have hq3_0 : q3.1 r0 = getField W pay 0 := (he2.2.2.1 _ (finNe h0.2.2) h2.2.2.2.1.symm).trans hq2_0
  have hq3_1 : q3.1 r1 = getField W pay 1 := (he2.2.2.1 _ (finNe h1.2.2.1) h2.2.2.2.2.symm).trans hq2_1
  have hq3_2 : q3.1 r2 = getField W pay 2 := by rw [he2.1, hq2_28, hq2_5, hsh2]; exact (getField_eq_and W pay 2).symm
  have hq3_28 : q3.1 ⟨28, by decide⟩ = ((pay >>> W) >>> W) >>> W := by rw [he2.2.1, hq2_28, hq2_3]
  have he3 := extractStep_eval (rCur := ⟨28, by decide⟩) (rDst := r3) (rMask := ⟨5, by decide⟩) (rW := ⟨3, by decide⟩)
    (finNe h3.2.2.1.symm) (finNe h3.2.1) (finNe h3.1) q3.1
  set q4 := (extractStep ⟨28, by decide⟩ r3 ⟨5, by decide⟩ ⟨3, by decide⟩).evalSL q3.1
  have hq4_3 : q4.1 ⟨3, by decide⟩ = W := (he3.2.2.1 _ (by decide) (finNe h3.1.symm)).trans hq3_3
  have hq4_5 : q4.1 ⟨5, by decide⟩ = (1 <<< W) - 1 := (he3.2.2.1 _ (by decide) (finNe h3.2.1.symm)).trans hq3_5
  have hq4_0 : q4.1 r0 = getField W pay 0 := (he3.2.2.1 _ (finNe h0.2.2) h3.2.2.2.1.symm).trans hq3_0
  have hq4_1 : q4.1 r1 = getField W pay 1 := (he3.2.2.1 _ (finNe h1.2.2.1) h3.2.2.2.2.1.symm).trans hq3_1
  have hq4_2 : q4.1 r2 = getField W pay 2 := (he3.2.2.1 _ (finNe h2.2.2.1) h3.2.2.2.2.2.symm).trans hq3_2
  have hq4_3r : q4.1 r3 = getField W pay 3 := by rw [he3.1, hq3_28, hq3_5, hsh3]; exact (getField_eq_and W pay 3).symm
  have hq4_28 : q4.1 ⟨28, by decide⟩ = (((pay >>> W) >>> W) >>> W) >>> W := by rw [he3.2.1, hq3_28, hq3_3]
  set q4c := Function.update q4.1 rCar (q4.1 ⟨28, by decide⟩)
  have hq4c_3 : q4c ⟨3, by decide⟩ = W := by dsimp only [q4c]; rw [Function.update_of_ne (finNe (a := ⟨3, by decide⟩) hC.1.symm), hq4_3]
  have hq4c_5 : q4c ⟨5, by decide⟩ = (1 <<< W) - 1 := by dsimp only [q4c]; rw [Function.update_of_ne (finNe (a := ⟨5, by decide⟩) hC.2.1.symm), hq4_5]
  have hq4c_28 : q4c ⟨28, by decide⟩ = (((pay >>> W) >>> W) >>> W) >>> W := by dsimp only [q4c]; rw [Function.update_of_ne (finNe (a := ⟨28, by decide⟩) hC.2.2.1.symm), hq4_28]
  have he4 := extractStep_eval (rCur := ⟨28, by decide⟩) (rDst := r4) (rMask := ⟨5, by decide⟩) (rW := ⟨3, by decide⟩)
    (finNe h4.2.2.1.symm) (finNe h4.2.1) (finNe h4.1) q4c
  set q5 := (extractStep ⟨28, by decide⟩ r4 ⟨5, by decide⟩ ⟨3, by decide⟩).evalSL q4c
  have hq5_5 : q5.1 ⟨5, by decide⟩ = (1 <<< W) - 1 := (he4.2.2.1 _ (by decide) (finNe h4.2.1.symm)).trans hq4c_5
  have hq5_28 : q5.1 ⟨28, by decide⟩ = ((((pay >>> W) >>> W) >>> W) >>> W) >>> W := by rw [he4.2.1, hq4c_28, hq4c_3]
  have hc0 := he0.2.2.2; rw [hq0_28, hq0_5, hq0_3] at hc0
  have hc1 := he1.2.2.2; rw [hq1_28, hq1_5, hq1_3] at hc1
  have hc2 := he2.2.2.2; rw [hq2_28, hq2_5, hq2_3] at hc2
  have hc3 := he3.2.2.2; rw [hq3_28, hq3_5, hq3_3] at hc3
  have hc4 := he4.2.2.2; rw [hq4c_28, hq4c_5, hq4c_3] at hc4
  simp only [unpack6Car, SProg.evalSL, execNonCtrl, DLogInstr.cost]
  change Function.update q5.1 r5 (q5.1 ⟨28, by decide⟩ &&& q5.1 ⟨5, by decide⟩) r0 = _ ∧
    Function.update q5.1 r5 (q5.1 ⟨28, by decide⟩ &&& q5.1 ⟨5, by decide⟩) r1 = _ ∧
    Function.update q5.1 r5 (q5.1 ⟨28, by decide⟩ &&& q5.1 ⟨5, by decide⟩) r2 = _ ∧
    Function.update q5.1 r5 (q5.1 ⟨28, by decide⟩ &&& q5.1 ⟨5, by decide⟩) r3 = _ ∧
    Function.update q5.1 r5 (q5.1 ⟨28, by decide⟩ &&& q5.1 ⟨5, by decide⟩) r4 = _ ∧
    Function.update q5.1 r5 (q5.1 ⟨28, by decide⟩ &&& q5.1 ⟨5, by decide⟩) r5 = _ ∧
    Function.update q5.1 r5 (q5.1 ⟨28, by decide⟩ &&& q5.1 ⟨5, by decide⟩) rCar = _ ∧
    (∀ k : Fin 48, k ≠ ⟨28, by decide⟩ → k ≠ r0 → k ≠ r1 → k ≠ r2 → k ≠ r3 → k ≠ r4 → k ≠ r5 → k ≠ rCar →
      Function.update q5.1 r5 (q5.1 ⟨28, by decide⟩ &&& q5.1 ⟨5, by decide⟩) k = r k) ∧
    (Nat.log2 (r rSrc) + 1) + (q1.2 + (q2.2 + (q3.2 + (q4.2 + ((Nat.log2 (q4.1 ⟨28, by decide⟩) + 1) +
      (q5.2 + (max (Nat.log2 (q5.1 ⟨28, by decide⟩)) (Nat.log2 (q5.1 ⟨5, by decide⟩)) + 1))))))) ≤ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne h5.2.2.2.1.symm, he4.2.2.1 _ (finNe h0.2.2) h4.2.2.2.1.symm]
    dsimp only [q4c]; rw [Function.update_of_ne hC.2.2.2.1.symm, hq4_0]
  · rw [Function.update_of_ne h5.2.2.2.2.1.symm, he4.2.2.1 _ (finNe h1.2.2.1) h4.2.2.2.2.1.symm]
    dsimp only [q4c]; rw [Function.update_of_ne hC.2.2.2.2.1.symm, hq4_1]
  · rw [Function.update_of_ne h5.2.2.2.2.2.1.symm, he4.2.2.1 _ (finNe h2.2.2.1) h4.2.2.2.2.2.1.symm]
    dsimp only [q4c]; rw [Function.update_of_ne hC.2.2.2.2.2.1.symm, hq4_2]
  · rw [Function.update_of_ne h5.2.2.2.2.2.2.1.symm, he4.2.2.1 _ (finNe h3.2.2.1) h4.2.2.2.2.2.2.1.symm]
    dsimp only [q4c]; rw [Function.update_of_ne hC.2.2.2.2.2.2.symm, hq4_3r]
  · rw [Function.update_of_ne h5.2.2.2.2.2.2.2.2.symm, he4.1, hq4c_28, hq4c_5, hsh4]; exact (getField_eq_and W pay 4).symm
  · rw [Function.update_self, hq5_28, hq5_5, hsh5]; exact (getField_eq_and W pay 5).symm
  · rw [Function.update_of_ne h5.2.2.2.2.2.2.2.1.symm, he4.2.2.1 _ (finNe hC.2.2.1) h4.2.2.2.2.2.2.2.symm]
    dsimp only [q4c]; rw [Function.update_self, hq4_28, hsh4]
  · intro k hk28 hk0 hk1 hk2 hk3 hk4 hk5 hkC
    rw [Function.update_of_ne hk5, he4.2.2.1 k hk28 hk4]
    dsimp only [q4c]
    rw [Function.update_of_ne hkC, he3.2.2.1 k hk28 hk3, he2.2.2.1 k hk28 hk2,
      he1.2.2.1 k hk28 hk1, he0.2.2.1 k hk28 hk0]
    dsimp only [q0]
    rw [Function.update_of_ne hk28]
  · rw [hSrc, hq4_28, hq5_28, hq5_5]
    have hmaskA : (1 <<< W - 1).log2 ≤ 14 * W := hlMask.trans (by omega)
    have hq1c : q1.2 ≤ 2 * (14 * W) + W + 2 := extractStep_cost_le hc0 hlhp hmaskA
    have hq2c : q2.2 ≤ 2 * (14 * W) + W + 2 := extractStep_cost_le hc1 hl1 hmaskA
    have hq3c : q3.2 ≤ 2 * (14 * W) + W + 2 := extractStep_cost_le hc2 hl2 hmaskA
    have hq4c_c : q4.2 ≤ 2 * (14 * W) + W + 2 := extractStep_cost_le hc3 hl3 hmaskA
    have hq5c : q5.2 ≤ 2 * (14 * W) + W + 2 := extractStep_cost_le hc4 hl4 hmaskA
    have hlast : max (pay >>> W >>> W >>> W >>> W >>> W).log2 (1 <<< W - 1).log2 + 1 ≤ 14 * W + 1 :=
      Nat.add_le_add_right (Nat.max_le.mpr ⟨hl5, hmaskA⟩) 1
    exact (Nat.add_le_add (Nat.add_le_add_right hlhp 1)
      (Nat.add_le_add hq1c (Nat.add_le_add hq2c (Nat.add_le_add hq3c
        (Nat.add_le_add hq4c_c (Nat.add_le_add (Nat.add_le_add_right hl4 1)
          (Nat.add_le_add hq5c hlast))))))).trans (by omega)

theorem wireInit2_eval (N : ℕ) (h : Fin (satCircuit N).size) (r : Fin 48 → ℕ)
    (hW : r ⟨3, by decide⟩ = satW N)
    (hMask : r ⟨5, by decide⟩ = (1 <<< satW N) - 1)
    (hPay : r ⟨7, by decide⟩ = gatePay (satW N) h.val) :
    let res := wireInit2.evalSL r
    let W := satW N
    let hp := gatePay W h.val
    res.1 ⟨10, by decide⟩ = getField W hp 0 ∧
    res.1 ⟨11, by decide⟩ = getField W hp 1 ∧
    res.1 ⟨12, by decide⟩ = getField W hp 2 ∧
    res.1 ⟨13, by decide⟩ = getField W hp 3 ∧
    res.1 ⟨14, by decide⟩ = getField W hp 4 ∧
    res.1 ⟨15, by decide⟩ = getField W hp 5 ∧
    res.1 ⟨26, by decide⟩ = hp >>> (4 * W) ∧
    (∀ k : Fin 48, k.val < 10 ∨ (16 ≤ k.val ∧ k.val < 26) ∨ k.val = 27 → res.1 k = r k) ∧
    res.2 ≤ 220 * W + 100 := by
  have hu := unpack6Car_eval (rSrc := ⟨7, by decide⟩) (r0 := ⟨10, by decide⟩) (r1 := ⟨11, by decide⟩)
    (r2 := ⟨12, by decide⟩) (r3 := ⟨13, by decide⟩) (r4 := ⟨14, by decide⟩) (r5 := ⟨15, by decide⟩)
    (rCar := ⟨26, by decide⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (satW N) (gatePay (satW N) h.val) (gatePay_lt _ _) r hW hMask hPay
  refine ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1,
    fun k hk => hu.2.2.2.2.2.2.2.1 k
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega),
    hu.2.2.2.2.2.2.2.2⟩

theorem wireInit3_eval (N : ℕ) (g : Fin (satCircuit N).size) (r : Fin 48 → ℕ)
    (hW : r ⟨3, by decide⟩ = satW N)
    (hMask : r ⟨5, by decide⟩ = (1 <<< satW N) - 1)
    (gPay : r ⟨9, by decide⟩ = gatePay (satW N) g.val) :
    let res := wireInit3.evalSL r
    let W := satW N
    let gp := gatePay W g.val
    res.1 ⟨16, by decide⟩ = getField W gp 0 ∧
    res.1 ⟨17, by decide⟩ = getField W gp 1 ∧
    res.1 ⟨18, by decide⟩ = getField W gp 2 ∧
    res.1 ⟨19, by decide⟩ = getField W gp 3 ∧
    res.1 ⟨20, by decide⟩ = getField W gp 4 ∧
    res.1 ⟨21, by decide⟩ = getField W gp 5 ∧
    res.1 ⟨27, by decide⟩ = gp >>> (4 * W) ∧
    (∀ k : Fin 48, k.val < 16 ∨ (22 ≤ k.val ∧ k.val ≤ 26) → res.1 k = r k) ∧
    res.2 ≤ 220 * W + 100 := by
  have hu := unpack6Car_eval (rSrc := ⟨9, by decide⟩) (r0 := ⟨16, by decide⟩) (r1 := ⟨17, by decide⟩)
    (r2 := ⟨18, by decide⟩) (r3 := ⟨19, by decide⟩) (r4 := ⟨20, by decide⟩) (r5 := ⟨21, by decide⟩)
    (rCar := ⟨27, by decide⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (satW N) (gatePay (satW N) g.val) (gatePay_lt _ _) r hW hMask gPay
  refine ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1,
    fun k hk => hu.2.2.2.2.2.2.2.1 k
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
      (by intro heq; have := congrArg Fin.val heq; simp at this; omega),
    hu.2.2.2.2.2.2.2.2⟩

theorem wireInit4_eval (N : ℕ) (r : Fin 48 → ℕ)
    (hW : r ⟨3, by decide⟩ = satW N) :
    let res := wireInit4.evalSL r
    let W := satW N
    res.1 ⟨22, by decide⟩ = satB W ∧
    res.1 ⟨23, by decide⟩ = satShB W ∧
    res.1 ⟨24, by decide⟩ = satShM W ∧
    res.1 ⟨25, by decide⟩ = (1 <<< satL W) - 1 ∧
    (∀ k : Fin 48, k.val < 22 ∨ k.val = 26 ∨ k.val = 27 → res.1 k = r k) ∧
    res.2 ≤ 20 * W + 50 := by
  set W := satW N
  have hW5 := satW_ge_five N
  have hLle := satL_le_W hW5
  have hShBle := satShB_le_W hW5
  have hlW : Nat.log2 W ≤ W := log2_le_of_lt_pow (satW_lt_two_pow W)
  have h1l : Nat.log2 1 = 0 := by decide
  have hlL : Nat.log2 (satL W) ≤ W := (log2_le_of_le hLle).trans hlW
  have hlL1 : Nat.log2 (satL W + 1) ≤ W + 2 := by have := log2_add_le (satL W) 1; omega
  have hlL2 : Nat.log2 (satL W + 1 + 1) ≤ W + 4 := by have := log2_add_le (satL W + 1) 1; omega
  have hlShlL : Nat.log2 (1 <<< satL W) = satL W := log2_one_shl (satL W)
  have hlLogW : Nat.log2 (Nat.log2 W) ≤ W := (log2_le_of_le hlW).trans hlW
  have hlLogL : Nat.log2 (Nat.log2 (satL W)) ≤ W := (log2_le_of_le hlL).trans hlW
  set ra := wireInit4a.evalSL r
  have hra : ra.1 ⟨25, by decide⟩ = (1 <<< satL W) - 1 ∧
      ra.1 ⟨28, by decide⟩ = satL W ∧ ra.1 ⟨29, by decide⟩ = 1 ∧
      (∀ k : Fin 48, k.val < 25 ∨ k.val = 26 ∨ k.val = 27 → ra.1 k = r k) ∧
      ra.2 ≤ 6 * W + 20 := by
    simp only [ra, wireInit4a, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨29, by decide⟩),
      Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨25, by decide⟩),
      Function.update_of_ne (by decide : (⟨29, by decide⟩ : Fin 48) ≠ ⟨25, by decide⟩), hW]
    refine ⟨rfl, rfl, trivial, fun k hk => ?_, ?_⟩
    · repeat rw [Function.update_of_ne (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]
    · unfold satL at hlShlL hLle; omega
  set rb := wireInit4b.evalSL ra.1
  have hrb : rb.1 ⟨22, by decide⟩ = satB W ∧ rb.1 ⟨23, by decide⟩ = satShB W ∧
      rb.1 ⟨24, by decide⟩ = satShM W ∧ rb.1 ⟨25, by decide⟩ = (1 <<< satL W) - 1 ∧
      (∀ k : Fin 48, k.val < 22 ∨ k.val = 26 ∨ k.val = 27 → rb.1 k = r k) ∧
      rb.2 ≤ 12 * W + 30 := by
    simp only [rb, wireInit4b, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨24, by decide⟩),
      Function.update_of_ne (by decide : (⟨29, by decide⟩ : Fin 48) ≠ ⟨24, by decide⟩),
      Function.update_of_ne (by decide : (⟨29, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨29, by decide⟩ : Fin 48) ≠ ⟨23, by decide⟩),
      Function.update_of_ne (by decide : (⟨23, by decide⟩ : Fin 48) ≠ ⟨22, by decide⟩),
      Function.update_of_ne (by decide : (⟨24, by decide⟩ : Fin 48) ≠ ⟨22, by decide⟩),
      Function.update_of_ne (by decide : (⟨24, by decide⟩ : Fin 48) ≠ ⟨23, by decide⟩),
      Function.update_of_ne (by decide : (⟨24, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      Function.update_of_ne (by decide : (⟨25, by decide⟩ : Fin 48) ≠ ⟨22, by decide⟩),
      Function.update_of_ne (by decide : (⟨25, by decide⟩ : Fin 48) ≠ ⟨23, by decide⟩),
      Function.update_of_ne (by decide : (⟨25, by decide⟩ : Fin 48) ≠ ⟨24, by decide⟩),
      Function.update_of_ne (by decide : (⟨25, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      hra.1, hra.2.1, hra.2.2.1]
    refine ⟨?_, ?_, ?_, trivial, fun k hk => ?_, ?_⟩
    · unfold satB satShB; rfl
    · unfold satShB; rfl
    · unfold satShM; rfl
    · repeat rw [Function.update_of_ne (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]
      exact hra.2.2.2.1 k (by omega)
    · have hShBle' : (satL W + 2) / 2 ≤ W := hShBle
      omega
  have hw4_unfold : wireInit4.evalSL r = (rb.1, ra.2 + rb.2) := by
    simp only [wireInit4, evalSL_seq, ra, rb]
  dsimp only
  rw [hw4_unfold]
  have hra_c := hra.2.2.2.2
  have hrb_c := hrb.2.2.2.2.2
  exact ⟨hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2.1, hrb.2.2.2.2.1, by omega⟩

theorem wireInitProg_eval (N : ℕ) (h g : Fin (satCircuit N).size) :
    let res := wireInitProg.evalSL (initRegs 48 N h.val g.val)
    WireEnvOK N h g res.1 ∧
    res.2 ≤ 2500 * (Nat.clog 2 (N + 2) + 1) := by
  have h1 := wireInit1_eval N h g
  set r1 := (wireInit1.evalSL (initRegs 48 N h.val g.val)).1
  have h2 := wireInit2_eval N h r1 h1.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1
  set r2 := (wireInit2.evalSL r1).1
  have hr2_3 : r2 ⟨3, by decide⟩ = satW N := (h2.2.2.2.2.2.2.2.1 ⟨3, by decide⟩ (by decide)).trans h1.2.2.2.1
  have hr2_5 : r2 ⟨5, by decide⟩ = (1 <<< satW N) - 1 := (h2.2.2.2.2.2.2.2.1 ⟨5, by decide⟩ (by decide)).trans h1.2.2.2.2.2.1
  have hr2_9 : r2 ⟨9, by decide⟩ = gatePay (satW N) g.val := (h2.2.2.2.2.2.2.2.1 ⟨9, by decide⟩ (by decide)).trans h1.2.2.2.2.2.2.2.2.2.1
  have h3 := wireInit3_eval N g r2 hr2_3 hr2_5 hr2_9
  set r3 := (wireInit3.evalSL r2).1
  have hr3_3 : r3 ⟨3, by decide⟩ = satW N := (h3.2.2.2.2.2.2.2.1 ⟨3, by decide⟩ (by decide)).trans hr2_3
  have h4 := wireInit4_eval N r3 hr3_3
  set r4 := (wireInit4.evalSL r3).1
  have hp4 := h4.2.2.2.2.1
  have hp3 := h3.2.2.2.2.2.2.2.1
  have hp2 := h2.2.2.2.2.2.2.2.1
  have hW_le := satW_le_three_L N
  refine ⟨?_, ?_⟩
  · change WireEnvOK N h g r4
    unfold WireEnvOK
    refine ⟨
      (hp4 ⟨0, by decide⟩ (by decide)).trans ((hp3 ⟨0, by decide⟩ (by decide)).trans ((hp2 ⟨0, by decide⟩ (by decide)).trans h1.1)),
      (hp4 ⟨1, by decide⟩ (by decide)).trans ((hp3 ⟨1, by decide⟩ (by decide)).trans ((hp2 ⟨1, by decide⟩ (by decide)).trans h1.2.1)),
      (hp4 ⟨2, by decide⟩ (by decide)).trans ((hp3 ⟨2, by decide⟩ (by decide)).trans ((hp2 ⟨2, by decide⟩ (by decide)).trans h1.2.2.1)),
      (hp4 ⟨3, by decide⟩ (by decide)).trans hr3_3,
      (hp4 ⟨4, by decide⟩ (by decide)).trans ((hp3 ⟨4, by decide⟩ (by decide)).trans ((hp2 ⟨4, by decide⟩ (by decide)).trans h1.2.2.2.2.1)),
      (hp4 ⟨5, by decide⟩ (by decide)).trans ((hp3 ⟨5, by decide⟩ (by decide)).trans hr2_5),
      (hp4 ⟨6, by decide⟩ (by decide)).trans ((hp3 ⟨6, by decide⟩ (by decide)).trans ((hp2 ⟨6, by decide⟩ (by decide)).trans h1.2.2.2.2.2.2.1)),
      (hp4 ⟨7, by decide⟩ (by decide)).trans ((hp3 ⟨7, by decide⟩ (by decide)).trans ((hp2 ⟨7, by decide⟩ (by decide)).trans h1.2.2.2.2.2.2.2.1)),
      (hp4 ⟨8, by decide⟩ (by decide)).trans ((hp3 ⟨8, by decide⟩ (by decide)).trans ((hp2 ⟨8, by decide⟩ (by decide)).trans h1.2.2.2.2.2.2.2.2.1)),
      (hp4 ⟨9, by decide⟩ (by decide)).trans ((hp3 ⟨9, by decide⟩ (by decide)).trans hr2_9),
      (hp4 ⟨10, by decide⟩ (by decide)).trans ((hp3 ⟨10, by decide⟩ (by decide)).trans h2.1),
      (hp4 ⟨11, by decide⟩ (by decide)).trans ((hp3 ⟨11, by decide⟩ (by decide)).trans h2.2.1),
      (hp4 ⟨12, by decide⟩ (by decide)).trans ((hp3 ⟨12, by decide⟩ (by decide)).trans h2.2.2.1),
      (hp4 ⟨13, by decide⟩ (by decide)).trans ((hp3 ⟨13, by decide⟩ (by decide)).trans h2.2.2.2.1),
      (hp4 ⟨14, by decide⟩ (by decide)).trans ((hp3 ⟨14, by decide⟩ (by decide)).trans h2.2.2.2.2.1),
      (hp4 ⟨15, by decide⟩ (by decide)).trans ((hp3 ⟨15, by decide⟩ (by decide)).trans h2.2.2.2.2.2.1),
      (hp4 ⟨16, by decide⟩ (by decide)).trans h3.1,
      (hp4 ⟨17, by decide⟩ (by decide)).trans h3.2.1,
      (hp4 ⟨18, by decide⟩ (by decide)).trans h3.2.2.1,
      (hp4 ⟨19, by decide⟩ (by decide)).trans h3.2.2.2.1,
      (hp4 ⟨20, by decide⟩ (by decide)).trans h3.2.2.2.2.1,
      (hp4 ⟨21, by decide⟩ (by decide)).trans h3.2.2.2.2.2.1,
      h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1,
      (hp4 ⟨26, by decide⟩ (by decide)).trans ((hp3 ⟨26, by decide⟩ (by decide)).trans h2.2.2.2.2.2.2.1),
      (hp4 ⟨27, by decide⟩ (by decide)).trans h3.2.2.2.2.2.2.1⟩
  · change (wireInit1.evalSL _).2 + ((wireInit2.evalSL r1).2 + ((wireInit3.evalSL r2).2 + (wireInit4.evalSL r3).2)) ≤ _
    have hc1 := h1.2.2.2.2.2.2.2.2.2.2
    have hc2 := h2.2.2.2.2.2.2.2.2
    have hc3 := h3.2.2.2.2.2.2.2.2
    have hc4 := h4.2.2.2.2.2
    omega

/-! #### Binary Shift-and-Add Multiplication Loop for `satPadLen` (Tag 13) -/

/-- Binary shift-and-add multiplication: `rAcc := rAcc + rA * rB`. -/
def progMulLoop {R : ℕ} (rA rB rAcc rBit : Fin R) : SProg R :=
  .whileNZ rA
    (.seq (.instr (.lsb rBit rA))
      (.seq (.ite rBit (.instr (.add rAcc rAcc rB)) .nop)
        (SProg.instrs [.shr1 rA rA, .shl1 rB rB])))

theorem progMulLoop_run {M : DLogTimeMachine} {base : ℕ}
    {rA rB rAcc rBit : Fin M.numRegs}
    (hAB : rA ≠ rB) (hAAc : rA ≠ rAcc) (hABi : rA ≠ rBit)
    (hBAc : rB ≠ rAcc) (hBBi : rB ≠ rBit) (hAcBi : rAcc ≠ rBit)
    (hSlice : SliceAt M base ((progMulLoop rA rB rAcc rBit).compile base)) :
    ∀ (K M_bits : ℕ) (r : Fin M.numRegs → ℕ),
      r rA < 2 ^ K → r rB < 2 ^ M_bits → r rAcc + r rA * r rB < 2 ^ (K + M_bits) →
      ∃ r' cost, SRun M base (progMulLoop rA rB rAcc rBit) r r' cost ∧
        r' rAcc = r rAcc + r rA * r rB ∧
        r' rA = 0 ∧
        (∀ k, k ≠ rA → k ≠ rB → k ≠ rAcc → k ≠ rBit → r' k = r k) ∧
        cost ≤ K * (8 * (K + M_bits) + 20) + 1 := by
  intro K
  induction K with
  | zero =>
    intro M_bits r hA _ _
    have h0 : r rA = 0 := by simp at hA; exact hA
    refine ⟨r, 1, srun_whileNZ_false hSlice h0, by simp [h0], h0, fun _ _ _ _ _ => rfl, by omega⟩
  | succ K ih =>
    intro M_bits r hA hB hSum
    by_cases h0 : r rA = 0
    · refine ⟨r, 1, srun_whileNZ_false hSlice h0, by simp [h0], h0, fun _ _ _ _ _ => rfl, by omega⟩
    · set body : SProg M.numRegs :=
        .seq (.instr (.lsb rBit rA))
          (.seq (.ite rBit (.instr (.add rAcc rAcc rB)) .nop)
            (SProg.instrs [.shr1 rA rA, .shl1 rB rB]))
      have hsl : body.isSL = true := by
        simp [body, SProg.isSL, SProg.instrs, SProg.seqList, DLogInstr.isNonCtrl]
      have hbody := srun_evalSL body hsl (slice_while_body hSlice) r
      set r1 := (body.evalSL r).1
      set c1 := (body.evalSL r).2
      have hlA : Nat.log2 (r rA) ≤ K + 1 := log2_le_of_lt_pow hA
      have hlB : Nat.log2 (r rB) ≤ M_bits := log2_le_of_lt_pow hB
      have hlAcc : Nat.log2 (r rAcc) ≤ K + 1 + M_bits :=
        log2_le_of_lt_pow (lt_of_le_of_lt (Nat.le_add_right _ _) hSum)
      have h1l : Nat.log2 1 = 0 := by decide
      have hr1_vals : r1 rA = r rA / 2 ∧ r1 rB = 2 * r rB ∧
          r1 rAcc = r rAcc + (r rA % 2) * r rB ∧
          (∀ k, k ≠ rA → k ≠ rB → k ≠ rAcc → k ≠ rBit → r1 k = r k) ∧
          c1 ≤ 4 * (K + 1 + M_bits) + 12 := by
        simp only [r1, c1, body, SProg.evalSL, SProg.instrs, SProg.seqList, List.map,
          execNonCtrl, DLogInstr.cost, Function.update_self,
          Function.update_of_ne hAB, Function.update_of_ne hAB.symm,
          Function.update_of_ne hAAc, Function.update_of_ne hAAc.symm,
          Function.update_of_ne hABi, Function.update_of_ne hABi.symm,
          Function.update_of_ne hBAc, Function.update_of_ne hBAc.symm,
          Function.update_of_ne hBBi, Function.update_of_ne hBBi.symm,
          Function.update_of_ne hAcBi, Function.update_of_ne hAcBi.symm]
        rcases Nat.mod_two_eq_zero_or_one (r rA) with hm | hm
        · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, Function.update_self,
            Function.update_of_ne hAB, Function.update_of_ne hAB.symm,
            Function.update_of_ne hAAc, Function.update_of_ne hAAc.symm,
            Function.update_of_ne hABi, Function.update_of_ne hABi.symm,
            Function.update_of_ne hBAc, Function.update_of_ne hBAc.symm,
            Function.update_of_ne hBBi, Function.update_of_ne hBBi.symm,
            Function.update_of_ne hAcBi, Function.update_of_ne hAcBi.symm]
          refine ⟨trivial, trivial, by omega, fun k hk1 hk2 hk3 hk4 => by
            simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk4], by omega⟩
        · simp only [hm, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, Function.update_self,
            Function.update_of_ne hAB, Function.update_of_ne hAB.symm,
            Function.update_of_ne hAAc, Function.update_of_ne hAAc.symm,
            Function.update_of_ne hABi, Function.update_of_ne hABi.symm,
            Function.update_of_ne hBAc, Function.update_of_ne hBAc.symm,
            Function.update_of_ne hBBi, Function.update_of_ne hBBi.symm,
            Function.update_of_ne hAcBi, Function.update_of_ne hAcBi.symm]
          refine ⟨trivial, trivial, by simp, fun k hk1 hk2 hk3 hk4 => by
            simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3, Function.update_of_ne hk4], by omega⟩
      have hA1 : r1 rA < 2 ^ K := by rw [hr1_vals.1]; rw [pow_succ'] at hA; omega
      have hB1 : r1 rB < 2 ^ (M_bits + 1) := by rw [hr1_vals.2.1, pow_succ']; omega
      have hInv : r1 rAcc + r1 rA * r1 rB = r rAcc + r rA * r rB := by
        rw [hr1_vals.1, hr1_vals.2.1, hr1_vals.2.2.1]
        have hdiv : r rA = 2 * (r rA / 2) + r rA % 2 := (Nat.div_add_mod (r rA) 2).symm
        calc r rAcc + r rA % 2 * r rB + r rA / 2 * (2 * r rB)
            = r rAcc + (2 * (r rA / 2) + r rA % 2) * r rB := by ring
          _ = r rAcc + r rA * r rB := by rw [← hdiv]
      have hSum1 : r1 rAcc + r1 rA * r1 rB < 2 ^ (K + (M_bits + 1)) := by
        rw [hInv, show K + (M_bits + 1) = K + 1 + M_bits by omega]; exact hSum
      obtain ⟨r2, c2, hrest, hacc2, ha2, hpres2, hc2⟩ := ih (M_bits + 1) r1 hA1 hB1 hSum1
      refine ⟨r2, (Nat.log2 (r rA) + 1) + (c1 + (1 + c2)),
        srun_whileNZ_step hSlice h0 hbody hrest, ?_, ha2, ?_, ?_⟩
      · rw [hacc2, hInv]
      · intro k hk1 hk2 hk3 hk4
        rw [hpres2 k hk1 hk2 hk3 hk4, hr1_vals.2.2.2.1 k hk1 hk2 hk3 hk4]
      · have hKM : K + (M_bits + 1) = K + 1 + M_bits := by omega
        rw [hKM] at hc2
        have hstep : (K + 1) * (8 * (K + 1 + M_bits) + 20) + 1 =
            (8 * (K + 1 + M_bits) + 20) + (K * (8 * (K + 1 + M_bits) + 20) + 1) := by ring
        omega

theorem mulLoop_cost_le (k : ℕ) : (k + 1) * (16 * k + 44) ≤ 100 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 3
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num
    · have h1 : (k + 1 + 1) * (16 * (k + 1) + 44) ≤ 2 * ((k + 1) * (16 * k + 44)) := by
        nlinarith
      rw [pow_succ']
      linarith

/-! #### `BExpr` Definitions for Every `satWire` Case -/

abbrev nN : NExpr := .reg ⟨0, by decide⟩
abbrev nW : NExpr := .reg ⟨3, by decide⟩
abbrev nHTag : NExpr := .reg ⟨6, by decide⟩
abbrev nHPay : NExpr := .reg ⟨7, by decide⟩
abbrev nGTag : NExpr := .reg ⟨8, by decide⟩
abbrev nH0 : NExpr := .reg ⟨10, by decide⟩
abbrev nH1 : NExpr := .reg ⟨11, by decide⟩
abbrev nH2 : NExpr := .reg ⟨12, by decide⟩
abbrev nH3 : NExpr := .reg ⟨13, by decide⟩
abbrev nH4 : NExpr := .reg ⟨14, by decide⟩
abbrev nH5 : NExpr := .reg ⟨15, by decide⟩
abbrev nG0 : NExpr := .reg ⟨16, by decide⟩
abbrev nG1 : NExpr := .reg ⟨17, by decide⟩
abbrev nG2 : NExpr := .reg ⟨18, by decide⟩
abbrev nG3 : NExpr := .reg ⟨19, by decide⟩
abbrev nG4 : NExpr := .reg ⟨20, by decide⟩
abbrev nG5 : NExpr := .reg ⟨21, by decide⟩
abbrev nB : NExpr := .reg ⟨22, by decide⟩
abbrev nHCar : NExpr := .reg ⟨26, by decide⟩
abbrev nGCar : NExpr := .reg ⟨27, by decide⟩

abbrev bFalse : BExpr := .lt (.const 0) (.const 0)
abbrev bZero : BExpr := .bAnd (.eq nHTag (.const 0)) (.eq nHPay (.const 0))
abbrev bHShr (k : ℕ) : BExpr := .eq (.shrMulW nHPay k) (.const 0)

def wireCase4 : BExpr :=
  .bAnd (.eq nHTag (.const 2)) (.eq nHPay nG0)

def wireCase5 : BExpr :=
  let j := NExpr.bitAnd nH3 (.sub nB (.const 1))
  .bIte (.lt nG3 nB)
    (.bAnd (.eq nHTag (.const 3))
    (.bAnd (bHShr 6)
    (.bAnd (.eq nH0 nG0)
    (.bAnd (.eq nH1 nG1)
    (.bAnd (.eq nH2 nG2)
    (.bAnd (.eq (.shrShB nH3) nG3)
    (.bAnd (.eq nH4 (.extCarry nGCar j))
           (.eq nH5 (.extCarry nGCar (.add j (.const 1)))))))))))
    bZero

def wireCase6 : BExpr :=
  .bAnd (.lt nG3 nB)
  (.bAnd (.eq nHTag (.const 5))
  (.bAnd (.eq nH0 nG0)
  (.bAnd (.eq nH1 nG1)
  (.bAnd (.eq nH2 nG2)
  (.bAnd (.eq nH3 nG3)
  (.bAnd (.eq (.extCarry nHCar (.const 0)) nG4)
         (.eq (.extCarry nHCar nB) nG5)))))))

def wireCase7 : BExpr :=
  let twoG0 := NExpr.shl1 nG0
  let posTail := NExpr.add (.add twoG0 nG1) (.const 3)
  .bIte (.bAnd (.le (.const 1) nG1) (.le posTail nN))
    (.bOr
      (.bAnd (.eq nHTag (.const 2))
      (.bAnd (bHShr 1)
        (.bOr (.bAnd (.le (.const 1) nH0) (.le nH0 nG0))
              (.bAnd (.le (.add twoG0 (.const 2)) nH0)
                     (.le nH0 (.add (.add twoG0 nG1) (.const 1)))))))
      (.bAnd (.eq nHTag (.const 4))
      (.bAnd (bHShr 1)
        (.bOr (.eq nH0 (.add nG0 (.const 1)))
              (.eq nH0 (.add (.add twoG0 nG1) (.const 2)))))))
    bZero

def wireCase8 : BExpr :=
  let posTail := NExpr.add (.add (.shl1 nG0) nG1) (.const 3)
  .bAnd (.eq nHTag (.const 4))
  (.bAnd (bHShr 1)
  (.bAnd (.le posTail nH0) (.lt nH0 nN)))

def wireCase9 : BExpr :=
  let g0p2 := NExpr.add nG0 (.const 2)
  .bIte (.bAnd (.le (.const 1) nG1) (.bAnd (.lt nG1 nG0) (.le (.add (.shl1 nG0) (.const 2)) nN)))
    (.bOr
      (.bAnd (.eq nHTag (.const 2))
      (.bAnd (bHShr 1)
      (.bAnd (.le g0p2 nH0) (.lt nH0 (.add g0p2 nG1)))))
      (.bAnd (.eq nHTag (.const 4))
      (.bAnd (bHShr 1) (.eq nH0 (.add g0p2 nG1)))))
    bZero

def wireCase10 : BExpr :=
  let rE := NExpr.shr1 nG4
  let sE := NExpr.lsb nG4
  let posTail := NExpr.add (.add (.shl1 nG0) nG1) (.const 3)
  let g2p1 := NExpr.add nG2 (.const 1)
  let posLit := NExpr.add (.add (.add (.add nG0 (.const 2)) g2p1) nG3) (.mulR rE g2p1)
  let bitPos := NExpr.sub (.sub nG2 (.const 1)) (.sub nH0 (.add posLit (.const 1)))
  let cond :=
    .bAnd (.le (.const 1) nG1)
    (.bAnd (.le posTail nN)
    (.bAnd (.le (.const 1) nG2)
    (.bAnd (.lt nG2 nG0)
    (.bAnd (.lt nG4 (.const 6))
    (.bAnd (.le (.add nG3 (.mul3 g2p1)) (.sub nG0 g2p1))
    (.bAnd (.lt nG5 (.sub nN posTail))
           (.bOr (.le nW nG2) (.eq (.shrSafe nG5 nG2) (.const 0)))))))))
  .bIte cond
    (.bAnd (bHShr 1)
      (.bOr
        (.bAnd (.eq nHTag (.const 2))
          (.bOr
            (.bAnd (.eq sE (.const 1))
              (.bOr (.eq nH0 posLit) (.eq nH0 (.add posTail nG5))))
            (.bAnd (.le (.add posLit (.const 1)) nH0)
            (.bAnd (.le nH0 (.add posLit nG2))
            (.bAnd (.lt bitPos nW)
                   (.eq (.lsb (.shrSafe nG5 bitPos)) (.const 1)))))))
        (.bAnd (.eq nHTag (.const 4))
          (.bOr
            (.bAnd (.eq sE (.const 0))
              (.bOr (.eq nH0 posLit) (.eq nH0 (.add posTail nG5))))
            (.bAnd (.le (.add posLit (.const 1)) nH0)
            (.bAnd (.le nH0 (.add posLit nG2))
                   (.bOr (.le nW bitPos)
                         (.eq (.lsb (.shrSafe nG5 bitPos)) (.const 0)))))))))
    bZero

def wireCase11 : BExpr :=
  .bIte (.bAnd (.eq (.extCarry nGCar (.const 0)) (.const 0))
               (.eq (.extCarry nGCar nB) (.const 0)))
    (.bAnd (.eq nHTag (.const 6))
    (.bAnd (bHShr 6)
    (.bAnd (.eq nH0 nG0)
    (.bAnd (.eq nH1 nG1)
    (.bAnd (.eq nH2 nG2)
    (.bAnd (.lt nH3 nB)
    (.bAnd (.eq nH4 (.extCarry nGCar nH3))
           (.eq nH5 (.extCarry nGCar (.add nH3 (.const 1)))))))))))
    bZero

def wireCase12 : BExpr :=
  .bAnd (.eq nHTag (.const 10))
  (.bAnd (bHShr 6)
  (.bAnd (.eq nH0 nG0)
  (.bAnd (.eq nH1 nG1)
  (.bAnd (.eq nH2 nG2) (.eq nH3 nG3)))))

def wireTag13True : BExpr :=
  .bOr (.bAnd (.eq nHTag (.const 4)) (.eq nHPay (.const 0)))
  (.bOr (.bAnd (.eq nHTag (.const 7)) (.bAnd (bHShr 2) (.bAnd (.eq nH0 nG0) (.eq nH1 nG1))))
        (.bAnd (.eq nHTag (.const 8)) (.bAnd (bHShr 2) (.bAnd (.eq nH0 nG0) (.eq nH1 nG1)))))

def wireTag13False : BExpr := bZero

def wireCase14 : BExpr :=
  .bAnd (.eq nHTag (.const 11))
  (.bAnd (.eq nH0 nG0)
  (.bAnd (.eq nH1 nG1)
  (.bAnd (.eq nH2 nG2) (.eq nH3 (.const 0)))))

def wireCase15 : BExpr :=
  .bAnd (.eq nHTag (.const 14))
  (.bAnd (bHShr 3)
  (.bAnd (.eq nH0 nG0) (.bAnd (.eq nH1 nG1) (.eq nH2 nG2))))

def wireCase16 : BExpr :=
  .bAnd (.eq nHTag (.const 14))
  (.bAnd (bHShr 3) (.bAnd (.eq nH0 nG0) (.eq nH2 nG1)))

def wireCase17 : BExpr :=
  .bOr
    (.bAnd (.eq nHTag (.const 15))
    (.bAnd (bHShr 3)
    (.bAnd (.eq nH0 (.mul3 (.add nG2 (.const 1))))
    (.bAnd (.eq nH1 nG3) (.eq nH2 nG4)))))
    (.bAnd (.eq nHTag (.const 12))
    (.bAnd (bHShr 4)
    (.bAnd (.eq nH0 nG0)
    (.bAnd (.eq nH1 nG1)
    (.bAnd (.eq nH2 nG2) (.eq nH3 nG4))))))

def wireCase18 : BExpr :=
  let posTail := NExpr.add (.add (.shl1 nG0) nG1) (.const 3)
  let g2p1 := NExpr.add nG2 (.const 1)
  let cond :=
    .bAnd (.le (.const 1) nG1)
    (.bAnd (.le posTail nN)
    (.bAnd (.le (.sub nN posTail) nG0)
    (.bAnd (.le (.const 1) nG2) (.lt nG2 nG0))))
  .bIte cond
    (.bOr (.bAnd (.eq nHTag (.const 2)) (.eq nHPay (.const 0)))
    (.bOr (.bAnd (.eq nHTag (.const 7)) (.bAnd (bHShr 2) (.bAnd (.eq nH0 nG0) (.eq nH1 nG1))))
    (.bOr (.bAnd (.eq nHTag (.const 9)) (.bAnd (bHShr 2) (.bAnd (.eq nH0 nG0) (.eq nH1 nG2))))
    (.bOr (.bAnd (.eq nHTag (.const 16)) (.bAnd (bHShr 2)
            (.bAnd (.eq nH0 (.mul3 g2p1)) (.eq nH1 (.sub nG0 g2p1)))))
          (.bAnd (.eq nHTag (.const 17)) (.bAnd (bHShr 5)
            (.bAnd (.eq nH0 nG0)
            (.bAnd (.eq nH1 nG1)
            (.bAnd (.eq nH2 nG2)
            (.bAnd (.lt nH3 nG0) (.lt nH4 (.sub nG0 g2p1))))))))))))
    bZero

def wireCase19 : BExpr :=
  .bOr
    (.bAnd (.eq nHTag (.const 13)) (.bAnd (bHShr 2) (.bAnd (.eq nH0 nG0) (.eq nH1 nG1))))
    (.bAnd (.eq nHTag (.const 18)) (.bAnd (bHShr 3) (.bAnd (.eq nH0 nG0) (.eq nH1 nG1))))

def wireCase20 : BExpr :=
  .bAnd (.eq nHTag (.const 19)) (bHShr 2)

def wireCase21 : BExpr :=
  let bound := NExpr.add (.add (.shl1 nG1) nG2) (.const 3)
  .bIte (.bAnd (.le (.const 1) nG0) (.bAnd (.lt nG0 bound) (.le bound nN)))
    (.bOr
      (.bAnd (.eq nHTag (.const 19)) (.bAnd (bHShr 2) (.bAnd (.eq nH0 nG1) (.eq nH1 nG2))))
      (.bAnd (.eq nHTag (.const 2)) (.bAnd (bHShr 1) (.eq nH0 nG0))))
    bZero

def wireCase22 : BExpr :=
  .bAnd (.eq nHTag (.const 20)) (.eq nHPay (.const 0))

def wireCase23 : BExpr :=
  .bIte (.bAnd (.le (.const 1) nG0) (.le nG0 nN))
    (.bOr
      (.bAnd (.eq nHTag (.const 22)) (.eq nHPay (.const 0)))
      (.bAnd (.eq nHTag (.const 2)) (.bAnd (bHShr 1) (.eq nH0 (.sub nG0 (.const 1))))))
    bZero

def wireCase24 : BExpr :=
  .bIte (.eq nG0 (.const 0))
    (.bAnd (.eq nHTag (.const 22)) (.eq nHPay (.const 0)))
    (.bOr
      (.bAnd (.eq nHTag (.const 23)) (.bAnd (bHShr 1) (.eq nH0 nG0)))
      (.bAnd (.eq nHTag (.const 21)) (.bAnd (bHShr 3) (.eq nH0 nG0))))

def wireCase25 : BExpr :=
  let bound := NExpr.add (.add (.shl1 nH0) nH1) (.const 3)
  .bIte (.eq nG0 (.const 0))
    (.bAnd (.eq nHTag (.const 1)) (.eq nHPay (.const 0)))
    (.bOr
      (.bAnd (.eq nHTag (.const 22)) (.eq nHPay (.const 0)))
      (.bAnd (.eq nHTag (.const 19)) (.bAnd (bHShr 2) (.bAnd (.lt nG0 bound) (.le bound nN)))))

def wireDispatchNon13 : BExpr :=
  .bIte (.eq nGTag (.const 4)) wireCase4
  (.bIte (.eq nGTag (.const 5)) wireCase5
  (.bIte (.eq nGTag (.const 6)) wireCase6
  (.bIte (.eq nGTag (.const 7)) wireCase7
  (.bIte (.eq nGTag (.const 8)) wireCase8
  (.bIte (.eq nGTag (.const 9)) wireCase9
  (.bIte (.eq nGTag (.const 10)) wireCase10
  (.bIte (.eq nGTag (.const 11)) wireCase11
  (.bIte (.eq nGTag (.const 12)) wireCase12
  (.bIte (.eq nGTag (.const 14)) wireCase14
  (.bIte (.eq nGTag (.const 15)) wireCase15
  (.bIte (.eq nGTag (.const 16)) wireCase16
  (.bIte (.eq nGTag (.const 17)) wireCase17
  (.bIte (.eq nGTag (.const 18)) wireCase18
  (.bIte (.eq nGTag (.const 19)) wireCase19
  (.bIte (.eq nGTag (.const 20)) wireCase20
  (.bIte (.eq nGTag (.const 21)) wireCase21
  (.bIte (.eq nGTag (.const 22)) wireCase22
  (.bIte (.eq nGTag (.const 23)) wireCase23
  (.bIte (.eq nGTag (.const 24)) wireCase24
  (.bIte (.eq nGTag (.const 25)) wireCase25
    bFalse))))))))))))))))))))

theorem wireDispatchNon13_ok : wireDispatchNon13.ok = true := by decide
theorem wireTag13True_ok : wireTag13True.ok = true := by decide
theorem wireTag13False_ok : wireTag13False.ok = true := by decide

theorem and_B_sub_one_lt {W x : ℕ} : x &&& (satB W - 1) < satB W := by
  have hB : satB W = 2 ^ satShB W := satB_eq_pow W
  conv_lhs => rw [hB, ← one_mul (2 ^ satShB W), ← Nat.shiftLeft_eq, and_pow_two_sub_one]
  rw [hB]
  exact Nat.mod_lt x (Nat.two_pow_pos _)

theorem wireDispatchNon13_denote {N : ℕ} {h g : Fin (satCircuit N).size}
    {r : Fin 48 → ℕ} (hEnv : WireEnvOK N h g r) (hne13 : gateTag (satW N) g.val ≠ 13) :
    wireDispatchNon13.denote r = satWire N h.val g.val := by
  rcases hEnv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
  change r 0 = _ at h0; change r 1 = _ at h1; change r 2 = _ at h2; change r 3 = _ at h3
  change r 4 = _ at h4; change r 5 = _ at h5; change r 6 = _ at h6; change r 7 = _ at h7
  change r 8 = _ at h8; change r 9 = _ at h9; change r 10 = _ at h10; change r 11 = _ at h11
  change r 12 = _ at h12; change r 13 = _ at h13; change r 14 = _ at h14; change r 15 = _ at h15
  change r 16 = _ at h16; change r 17 = _ at h17; change r 18 = _ at h18; change r 19 = _ at h19
  change r 20 = _ at h20; change r 21 = _ at h21; change r 22 = _ at h22; change r 23 = _ at h23
  change r 24 = _ at h24; change r 25 = _ at h25; change r 26 = _ at h26; change r 27 = _ at h27
  have hgt_lt : gateTag (satW N) g.val < 26 := gateTag_lt g.isLt
  unfold wireDispatchNon13 satWire
  dsimp only
  generalize hgt : gateTag (satW N) g.val = gt at h8 hgt_lt hne13 ⊢
  apply Bool.eq_iff_iff.mpr
  match gt with
  | 0 | 1 | 2 | 3 =>
      simp [BExpr.denote, NExpr.denote, h8]
  | 13 => exact absurd rfl hne13
  | 4 =>
      simp [wireCase4, BExpr.denote, NExpr.denote, h6, h7, h8, h16]
  | 5 =>
      have hjlt : getField (satW N) (gatePay (satW N) h.val) 3 &&& (satB (satW N) - 1) < satB (satW N) :=
        and_B_sub_one_lt
      have hnot1 : ¬(satB (satW N) < getField (satW N) (gatePay (satW N) h.val) 3 &&& (satB (satW N) - 1)) := by omega
      have hnot2 : ¬(satB (satW N) < (getField (satW N) (gatePay (satW N) h.val) 3 &&& (satB (satW N) - 1)) + 1) := by omega
      by_cases hlt : getField (satW N) (gatePay (satW N) g.val) 3 < satB (satW N) <;>
        (simp [wireCase5, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h11, h12, h13, h14, h15,
          h16, h17, h18, h19, h22, h23, h24, h25, h27, hnot1, hnot2, hlt, extractCarry];
          try exact ⟨decide_eq_true, of_decide_eq_true⟩)
  | 6 =>
      have hB0 : ¬(satB (satW N) < 0) := by omega
      have hBB : ¬(satB (satW N) < satB (satW N)) := lt_irrefl _
      simp [wireCase6, BExpr.denote, NExpr.denote, h6, h8, h10, h11, h12, h13, h16, h17, h18, h19,
        h20, h21, h22, h24, h25, h26, hB0, hBB, extractCarry]
  | 7 =>
      by_cases hc : 1 ≤ getField (satW N) (gatePay (satW N) g.val) 1 ∧
          2 * getField (satW N) (gatePay (satW N) g.val) 0 + getField (satW N) (gatePay (satW N) g.val) 1 + 3 ≤ N <;>
        simp [wireCase7, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10, h16, h17, hc]
  | 8 =>
      simp [wireCase8, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10, h16, h17]
  | 9 =>
      by_cases hc : 1 ≤ getField (satW N) (gatePay (satW N) g.val) 1 ∧
          getField (satW N) (gatePay (satW N) g.val) 1 < getField (satW N) (gatePay (satW N) g.val) 0 ∧
          2 * getField (satW N) (gatePay (satW N) g.val) 0 + 2 ≤ N <;>
        simp [wireCase9, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10, h16, h17, hc]
  | 10 =>
      set W := satW N
      set g0 := getField W (gatePay W g.val) 0
      set g1 := getField W (gatePay W g.val) 1
      set g2 := getField W (gatePay W g.val) 2
      set g3 := getField W (gatePay W g.val) 3
      set g4 := getField W (gatePay W g.val) 4
      set g5 := getField W (gatePay W g.val) 5
      set h0v := getField W (gatePay W h.val) 0
      have hcond_iff :
          (1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ 1 ≤ g2 ∧ g2 < g0 ∧ g4 < 6 ∧
            g3 + 3 * (g2 + 1) ≤ g0 - (g2 + 1) ∧ g5 < N - (2 * g0 + g1 + 3) ∧
            (W ≤ g2 ∨ (if g2 < W then g5 >>> g2 else 0) = 0)) ↔
          (1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ 1 ≤ g2 ∧ g2 < g0 ∧ g4 < 6 ∧
            g3 + 3 * (g2 + 1) ≤ g0 - (g2 + 1) ∧ g5 < N - (2 * g0 + g1 + 3) ∧
            (W ≤ g2 ∨ g5 >>> g2 = 0)) := by
        by_cases hWg2 : W ≤ g2
        · simp [hWg2]
        · have hlt : g2 < W := by omega
          simp [hWg2, hlt]
      by_cases hc : 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ 1 ≤ g2 ∧ g2 < g0 ∧ g4 < 6 ∧
          g3 + 3 * (g2 + 1) ≤ g0 - (g2 + 1) ∧ g5 < N - (2 * g0 + g1 + 3) ∧
          (W ≤ g2 ∨ g5 >>> g2 = 0)
      · have hmulR : (if g4 / 2 = 0 then 0 else if g4 / 2 = 1 then g2 + 1 else 2 * (g2 + 1)) =
            g4 / 2 * (g2 + 1) := by
          have hg4 : g4 < 6 := hc.2.2.2.2.1
          have hdiv : g4 / 2 = 0 ∨ g4 / 2 = 1 ∨ g4 / 2 = 2 := by omega
          rcases hdiv with hr | hr | hr <;> simp [hr] <;> ring
        have hmulR' : (if g4 < 2 then 0 else if g4 / 2 = 1 then g2 + 1 else 2 * (g2 + 1)) =
            g4 / 2 * (g2 + 1) := by
          have hg4 : g4 < 6 := hc.2.2.2.2.1
          have hdiv : g4 / 2 = 0 ∨ g4 / 2 = 1 ∨ g4 / 2 = 2 := by omega
          rcases hdiv with hr | hr | hr <;> (have : g4 < 2 ↔ g4 / 2 = 0 := by omega) <;> simp [this, hr] <;> ring
        have hc' := hcond_iff.mpr hc
        simp [wireCase10, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10,
          h16, h17, h18, h19, h20, h21, hc, hc', hmulR, hmulR', Nat.and_one_is_mod, decide_eq_true_eq]
        set posLit := g0 + 2 + (g2 + 1) + g3 + g4 / 2 * (g2 + 1)
        set bp := g2 - 1 - (h0v - (posLit + 1))
        by_cases hbp : bp < W
        · have hnot : ¬(W ≤ bp) := by omega
          have htb : g5.testBit bp = true ↔ (g5 >>> bp) % 2 = 1 := by
            simp [Nat.testBit, Nat.and_one_is_mod]
          simp [hbp, hnot, htb]
        · have hle : W ≤ bp := by omega
          have hlt2 : g5 < 2 ^ bp := lt_of_lt_of_le (getField_lt W _ 5) (Nat.pow_le_pow_right (by decide) hle)
          have htb : g5.testBit bp = false := Nat.testBit_lt_two_pow hlt2
          have hshr : g5 >>> bp = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt2
          simp [hbp, hle, htb, hshr]
      · have hc' : ¬(1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ 1 ≤ g2 ∧ g2 < g0 ∧ g4 < 6 ∧
            g3 + 3 * (g2 + 1) ≤ g0 - (g2 + 1) ∧ g5 < N - (2 * g0 + g1 + 3) ∧
            (W ≤ g2 ∨ (if g2 < W then g5 >>> g2 else 0) = 0)) := fun h' => hc (hcond_iff.mp h')
        simp [wireCase10, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10,
          h16, h17, h18, h19, h20, h21, show ¬(1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ 1 ≤ g2 ∧ g2 < g0 ∧ g4 < 6 ∧
            g3 + 3 * (g2 + 1) ≤ g0 - (g2 + 1) ∧ g5 < N - (2 * g0 + g1 + 3) ∧
            (W ≤ g2 ∨ g5 >>> g2 = 0)) from hc, hc']
  | 11 =>
      have hB0 : ¬(satB (satW N) < 0) := by omega
      have hBB : ¬(satB (satW N) < satB (satW N)) := lt_irrefl _
      by_cases hc : ((gatePay (satW N) g.val >>> (4 * satW N)) &&& ((1 <<< satL (satW N)) - 1)) = 0 ∧
          ((gatePay (satW N) g.val >>> (4 * satW N) >>> (satB (satW N) <<< satShM (satW N))) &&& ((1 <<< satL (satW N)) - 1)) = 0
      · by_cases hlt : getField (satW N) (gatePay (satW N) h.val) 3 < satB (satW N)
        · have hn1 : ¬(satB (satW N) < getField (satW N) (gatePay (satW N) h.val) 3) := by omega
          have hn2 : ¬(satB (satW N) < getField (satW N) (gatePay (satW N) h.val) 3 + 1) := by omega
          simp [wireCase11, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h11, h12, h13, h14, h15,
            h16, h17, h18, h22, h24, h25, h27, hB0, hBB, extractCarry, hc, hlt, hn1, hn2]
        · simp [wireCase11, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h11, h12, h13, h14, h15,
            h16, h17, h18, h22, h24, h25, h27, hB0, hBB, extractCarry, hc, hlt]
      · simp [wireCase11, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h11, h12, h13, h14, h15,
          h16, h17, h18, h22, h24, h25, h27, hB0, hBB, extractCarry, hc]
  | 12 =>
      simp [wireCase12, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h11, h12, h13, h16, h17, h18, h19]
  | 14 =>
      simp [wireCase14, BExpr.denote, NExpr.denote, h6, h8, h10, h11, h12, h13, h16, h17, h18]
  | 15 =>
      simp [wireCase15, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h11, h12, h16, h17, h18]
  | 16 =>
      simp [wireCase16, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h12, h16, h17]
  | 17 =>
      simp [wireCase17, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h11, h12, h13, h16, h17, h18, h19, h20]
  | 18 =>
      by_cases hc : 1 ≤ getField (satW N) (gatePay (satW N) g.val) 1 ∧
          2 * getField (satW N) (gatePay (satW N) g.val) 0 + getField (satW N) (gatePay (satW N) g.val) 1 + 3 ≤ N ∧
          N - (2 * getField (satW N) (gatePay (satW N) g.val) 0 + getField (satW N) (gatePay (satW N) g.val) 1 + 3) ≤ getField (satW N) (gatePay (satW N) g.val) 0 ∧
          1 ≤ getField (satW N) (gatePay (satW N) g.val) 2 ∧
          getField (satW N) (gatePay (satW N) g.val) 2 < getField (satW N) (gatePay (satW N) g.val) 0 <;>
        simp [wireCase18, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10, h11, h12, h13, h14,
          h16, h17, h18, hc]
  | 19 =>
      simp [wireCase19, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h11, h16, h17]
  | 20 =>
      simp [wireCase20, BExpr.denote, NExpr.denote, h3, h6, h7, h8]
  | 21 =>
      by_cases hc : 1 ≤ getField (satW N) (gatePay (satW N) g.val) 0 ∧
          getField (satW N) (gatePay (satW N) g.val) 0 < 2 * getField (satW N) (gatePay (satW N) g.val) 1 + getField (satW N) (gatePay (satW N) g.val) 2 + 3 ∧
          2 * getField (satW N) (gatePay (satW N) g.val) 1 + getField (satW N) (gatePay (satW N) g.val) 2 + 3 ≤ N <;>
        simp [wireCase21, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10, h11, h16, h17, h18, hc]
  | 22 =>
      simp [wireCase22, BExpr.denote, NExpr.denote, h6, h7, h8]
  | 23 =>
      by_cases hc : 1 ≤ getField (satW N) (gatePay (satW N) g.val) 0 ∧
          getField (satW N) (gatePay (satW N) g.val) 0 ≤ N <;>
        simp [wireCase23, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10, h16, hc]
  | 24 =>
      by_cases hc : getField (satW N) (gatePay (satW N) g.val) 0 = 0 <;>
        simp [wireCase24, BExpr.denote, NExpr.denote, h3, h6, h7, h8, h10, h16, hc]
  | 25 =>
      by_cases hc : getField (satW N) (gatePay (satW N) g.val) 0 = 0 <;>
        simp [wireCase25, BExpr.denote, NExpr.denote, h0, h3, h6, h7, h8, h10, h11, h16, hc]
  | _ + 26 => omega

/-! #### Tag 13 Program (`progWireTag13`) and `satWireMachine` -/

def progWireTag13Stage3 : SProg 48 :=
  .seq (SProg.instrs [
      .shl1 ⟨33, by decide⟩ ⟨16, by decide⟩,
      .add ⟨33, by decide⟩ ⟨33, by decide⟩ ⟨17, by decide⟩,
      .loadConst ⟨34, by decide⟩ 3,
      .add ⟨33, by decide⟩ ⟨33, by decide⟩ ⟨34, by decide⟩,
      .lt ⟨34, by decide⟩ ⟨0, by decide⟩ ⟨33, by decide⟩,
      .loadConst ⟨35, by decide⟩ 1,
      .sub ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨34, by decide⟩,
      .bitAnd ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨34, by decide⟩,
      .lt ⟨34, by decide⟩ ⟨17, by decide⟩ ⟨35, by decide⟩,
      .sub ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨34, by decide⟩,
      .bitAnd ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨34, by decide⟩,
      .lt ⟨34, by decide⟩ ⟨31, by decide⟩ ⟨3, by decide⟩,
      .bitAnd ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨34, by decide⟩
    ])
  (.ite ⟨28, by decide⟩
    (SProg.instrs [
      .loadConst ⟨35, by decide⟩ 1,
      .shl ⟨35, by decide⟩ ⟨35, by decide⟩ ⟨31, by decide⟩,
      .sub ⟨34, by decide⟩ ⟨0, by decide⟩ ⟨33, by decide⟩,
      .eq ⟨28, by decide⟩ ⟨34, by decide⟩ ⟨35, by decide⟩
    ])
    .nop)

def progWireTag13Stage1 : SProg 48 :=
  SProg.instrs [
    .copy ⟨29, by decide⟩ ⟨17, by decide⟩,
    .copy ⟨30, by decide⟩ ⟨16, by decide⟩,
    .inc ⟨30, by decide⟩,
    .log2 ⟨30, by decide⟩ ⟨30, by decide⟩,
    .inc ⟨30, by decide⟩,
    .loadConst ⟨31, by decide⟩ 0,
    .lt ⟨28, by decide⟩ ⟨17, by decide⟩ ⟨3, by decide⟩
  ]

def progWireTag13Stage2 : SProg 48 :=
  .ite ⟨28, by decide⟩
    (progMulLoop ⟨29, by decide⟩ ⟨30, by decide⟩ ⟨31, by decide⟩ ⟨32, by decide⟩)
    .nop

def progWireTag13Stage4 : SProg 48 :=
  .ite ⟨28, by decide⟩ wireTag13True.compile wireTag13False.compile

def progWireTag13 : SProg 48 :=
  .seq progWireTag13Stage1
  (.seq progWireTag13Stage2
  (.seq progWireTag13Stage3 progWireTag13Stage4))

def satWireProg : SProg 48 :=
  .seq wireInitProg
    (.seq (SProg.instrs [
        .loadConst ⟨28, by decide⟩ 13,
        .eq ⟨28, by decide⟩ ⟨8, by decide⟩ ⟨28, by decide⟩
      ])
      (.seq (.ite ⟨28, by decide⟩ progWireTag13 wireDispatchNon13.compile)
        (.instr (.copy ⟨0, by decide⟩ ⟨28, by decide⟩))))

abbrev satWireMachine : DLogTimeMachine := satWireProg.toMachine (by decide)

theorem progWireTag13Stage3_isSL : progWireTag13Stage3.isSL = true := by decide

set_option maxHeartbeats 600000 in
theorem progWireTag13Stage3_eval (N W g0 g1 : ℕ) (r r2 : Fin 48 → ℕ)
    (hW : W = satW N) (hg0W : g0 < 2 ^ W) (hg1W : g1 < 2 ^ W)
    (hr2_0 : r2 ⟨0, by decide⟩ = N) (hr2_3 : r2 ⟨3, by decide⟩ = W)
    (hr2_16 : r2 ⟨16, by decide⟩ = g0) (hr2_17 : r2 ⟨17, by decide⟩ = g1)
    (hr2_28 : r2 ⟨28, by decide⟩ = (if g1 < W then 1 else 0))
    (hr2_31 : r2 ⟨31, by decide⟩ = (if g1 < W then g1 * Nat.clog 2 (g0 + 2) else 0))
    (hr2_env : ∀ k : Fin 48, k.val < 28 → r2 k = r k) :
    let res := progWireTag13Stage3.evalSL r2
    res.1 ⟨28, by decide⟩ =
      (if 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ N - (2 * g0 + g1 + 3) = satPadLen g0 g1 then 1 else 0) ∧
    (∀ k : Fin 48, k.val < 28 → res.1 k = r k) ∧
    res.2 ≤ 50 * W + 100 := by
  subst hW
  have hW5 := satW_ge_five N
  have hlN : Nat.log2 N ≤ satW N := log2_le_of_lt_pow (lt_two_pow_satW (Nat.lt_succ_self N))
  have hlW : Nat.log2 (satW N) ≤ satW N := log2_le_of_lt_pow (satW_lt_two_pow (satW N))
  have hlg0 : Nat.log2 g0 ≤ satW N := log2_le_of_lt_pow hg0W
  have hlg1 : Nat.log2 g1 ≤ satW N := log2_le_of_lt_pow hg1W
  have hlg0p1 : Nat.log2 (g0 + 1) ≤ satW N := by
    by_cases h0 : g0 + 1 < 2 ^ satW N
    · exact log2_le_of_lt_pow h0
    · have heq : g0 + 1 = 2 ^ satW N := by omega
      rw [heq, Nat.log2_two_pow]
  have hclog_le : Nat.clog 2 (g0 + 2) ≤ satW N + 1 := by
    rw [satPadLen_clog_eq g0]; omega
  set eVal := if g1 < satW N then g1 * Nat.clog 2 (g0 + 2) else 0
  have hcond_iff : (1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ N - (2 * g0 + g1 + 3) = satPadLen g0 g1) ↔
      (g1 < satW N ∧ 2 * g0 + g1 + 3 ≤ N ∧ 1 ≤ g1 ∧ eVal < satW N ∧ N - (2 * g0 + g1 + 3) = 1 <<< eVal) := by
    constructor
    · rintro ⟨hg1_1, hpos, hpad⟩
      have hNlt : N < 2 ^ satW N := by have := two_pow_satW_gt N; omega
      have hexp_lt : g1 * Nat.clog 2 (g0 + 2) < satW N := by
        by_contra hge
        have h1 : 2 ^ satW N ≤ 2 ^ (g1 * Nat.clog 2 (g0 + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
        unfold satPadLen at hpad; omega
      have hclog1 : 1 ≤ Nat.clog 2 (g0 + 2) := clog2_pos g0
      have hg1ltW : g1 < satW N := by nlinarith
      refine ⟨hg1ltW, hpos, hg1_1, ?_, ?_⟩
      · simp [eVal, hg1ltW, hexp_lt]
      · simp only [eVal, hg1ltW, ↓reduceIte, Nat.shiftLeft_eq, one_mul]; exact hpad
    · rintro ⟨hg1ltW, hpos, hg1_1, _, heq⟩
      refine ⟨hg1_1, hpos, ?_⟩
      simp only [eVal, hg1ltW, ↓reduceIte, Nat.shiftLeft_eq, one_mul] at heq
      exact heq
  have hl2g0 : Nat.log2 (2 * g0) ≤ satW N + 1 :=
    log2_le_of_lt_pow (by rw [pow_succ']; omega)
  have hl2g0g1 : Nat.log2 (2 * g0 + g1) ≤ satW N + 3 := by
    have := log2_add_le (2 * g0) g1; omega
  have hlpos : Nat.log2 (2 * g0 + g1 + 3) ≤ satW N + 5 := by
    have := log2_add_le (2 * g0 + g1) 3
    have h3l' : Nat.log2 3 = 1 := by decide
    omega
  have hleVal : Nat.log2 eVal ≤ 2 * satW N + 2 := by
    apply log2_le_of_lt_pow
    by_cases hg1ltW : g1 < satW N
    · simp only [eVal, hg1ltW, ↓reduceIte]
      have h1 : g1 * Nat.clog 2 (g0 + 2) < 2 ^ satW N * 2 ^ (satW N + 1) :=
        Nat.mul_lt_mul'' hg1W (lt_of_le_of_lt hclog_le (by have := satW_lt_two_pow (satW N); rw [pow_succ']; omega))
      rw [← pow_add] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    · simp only [eVal, hg1ltW, ↓reduceIte]; exact Nat.two_pow_pos _
  have h1l : Nat.log2 1 = 0 := by decide
  have h3l : Nat.log2 3 = 1 := by decide
  have h0l : Nat.log2 0 = 0 := by decide
  have hlNsub : Nat.log2 (N - (2 * g0 + g1 + 3)) ≤ satW N := (log2_sub_le _ _).trans hlN
  simp only [progWireTag13Stage3, SProg.evalSL, SProg.instrs, SProg.seqList, List.map,
    execNonCtrl, DLogInstr.cost, Function.update_self,
    Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨33, by decide⟩),
    Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨34, by decide⟩),
    Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 48) ≠ ⟨35, by decide⟩),
    Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨33, by decide⟩),
    Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨34, by decide⟩),
    Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨35, by decide⟩),
    Function.update_of_ne (by decide : (⟨17, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    Function.update_of_ne (by decide : (⟨17, by decide⟩ : Fin 48) ≠ ⟨33, by decide⟩),
    Function.update_of_ne (by decide : (⟨17, by decide⟩ : Fin 48) ≠ ⟨34, by decide⟩),
    Function.update_of_ne (by decide : (⟨17, by decide⟩ : Fin 48) ≠ ⟨35, by decide⟩),
    Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨33, by decide⟩),
    Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨34, by decide⟩),
    Function.update_of_ne (by decide : (⟨28, by decide⟩ : Fin 48) ≠ ⟨35, by decide⟩),
    Function.update_of_ne (by decide : (⟨31, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    Function.update_of_ne (by decide : (⟨31, by decide⟩ : Fin 48) ≠ ⟨33, by decide⟩),
    Function.update_of_ne (by decide : (⟨31, by decide⟩ : Fin 48) ≠ ⟨34, by decide⟩),
    Function.update_of_ne (by decide : (⟨31, by decide⟩ : Fin 48) ≠ ⟨35, by decide⟩),
    Function.update_of_ne (by decide : (⟨33, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    Function.update_of_ne (by decide : (⟨33, by decide⟩ : Fin 48) ≠ ⟨34, by decide⟩),
    Function.update_of_ne (by decide : (⟨33, by decide⟩ : Fin 48) ≠ ⟨35, by decide⟩),
    Function.update_of_ne (by decide : (⟨34, by decide⟩ : Fin 48) ≠ ⟨35, by decide⟩),
    Function.update_of_ne (by decide : (⟨35, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    Function.update_of_ne (by decide : (⟨35, by decide⟩ : Fin 48) ≠ ⟨34, by decide⟩),
    hr2_0, hr2_3, hr2_16, hr2_17, hr2_28, hr2_31]
  change _ ∧ (∀ k : Fin 48, k.val < 28 → _) ∧ _
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · simp only [hcond_iff]
    by_cases h1 : g1 < satW N <;> by_cases h2 : 2 * g0 + g1 + 3 ≤ N <;> by_cases h3 : 1 ≤ g1 <;>
      by_cases h4 : eVal < satW N
    all_goals (
      simp only [eVal, h1, ↓reduceIte] at h4
      simp only [h1, h2, h3, h4, show (N < 2 * g0 + g1 + 3) ↔ ¬(2 * g0 + g1 + 3 ≤ N) by omega,
        show (g1 < 1) ↔ ¬(1 ≤ g1) by omega, ↓reduceIte, Nat.sub_zero, Nat.sub_self,
        and_self, and_true, true_and, and_false, false_and, Nat.and_zero, Nat.zero_and,
        Nat.and_self, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eVal,
        Function.update_self])
    all_goals try rfl
  · by_cases hc : (((if g1 < satW N then 1 else 0) &&& (1 - if N < 2 * g0 + g1 + 3 then 1 else 0)) &&&
        (1 - if g1 < 1 then 1 else 0)) &&& (if eVal < satW N then 1 else 0) ≠ 0
    · rw [if_pos hc]; dsimp only
      repeat rw [Function.update_of_ne (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]
      exact hr2_env k hk
    · rw [if_neg hc]; dsimp only
      repeat rw [Function.update_of_ne (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]
      exact hr2_env k hk
  · have hlShl : eVal < satW N → Nat.log2 (1 <<< eVal) ≤ satW N := fun he => by
      rw [Nat.shiftLeft_eq, one_mul, Nat.log2_two_pow]; omega
    by_cases h1 : g1 < satW N <;> by_cases h2 : N < 2 * g0 + g1 + 3 <;> by_cases h3 : g1 < 1 <;>
      by_cases h4 : eVal < satW N
    all_goals (
      have h4e := h4
      simp only [eVal, h1, ↓reduceIte] at h4e
      have hleVal' := hleVal
      simp only [eVal, h1, ↓reduceIte] at hleVal'
      simp only [h1, h2, h3, h4, h4e, ↓reduceIte, Nat.sub_zero, Nat.sub_self,
        Nat.and_zero, Nat.zero_and, Nat.and_self, ne_eq, one_ne_zero,
        not_false_eq_true, not_true_eq_false, h0l, h1l, h3l, log2_ite_01, eVal])
    all_goals try omega
    have := hlShl h4; simp only [eVal, h1, ↓reduceIte] at this; omega

theorem progWireTag13Stage4_run {prog : List (DLogInstr 48)} {b4 : ℕ}
    (N : ℕ) (h g : Fin (satCircuit N).size)
    (r3 : Fin 48 → ℕ) (hEnv3 : WireEnvOK N h g r3)
    (hg13 : gateTag (satW N) g.val = 13)
    (hr3_28 : r3 ⟨28, by decide⟩ =
      (let W := satW N; let g0 := getField W (gatePay W g.val) 0; let g1 := getField W (gatePay W g.val) 1
       if 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ N - (2 * g0 + g1 + 3) = satPadLen g0 g1 then 1 else 0))
    (hSlice4 : SliceAt ⟨48, by decide, prog⟩ b4 (progWireTag13Stage4.compile b4)) :
    ∃ (r4 : Fin 48 → ℕ) (c4 : ℕ), SRun ⟨48, by decide, prog⟩ b4 progWireTag13Stage4 r3 r4 c4 ∧
      r4 ⟨28, by decide⟩ = (if satWire N h.val g.val then 1 else 0) ∧
      c4 ≤ 2000 * satW N + 10000 := by
  let M : DLogTimeMachine := ⟨48, by decide, prog⟩
  set W := satW N
  set g0 := getField W (gatePay W g.val) 0
  set g1 := getField W (gatePay W g.val) 1
  have hT := BExpr.evalSL_spec wireTag13True wireTag13True_ok r3 hEnv3
  have hF := BExpr.evalSL_spec wireTag13False wireTag13False_ok r3 hEnv3
  have hT_den : wireTag13True.denote r3 =
      decide ((gateTag W h.val = 4 ∧ gatePay W h.val = 0) ∨
        (gateTag W h.val = 7 ∧ gatePay W h.val >>> (2 * W) = 0 ∧
          getField W (gatePay W h.val) 0 = g0 ∧ getField W (gatePay W h.val) 1 = g1) ∨
        (gateTag W h.val = 8 ∧ gatePay W h.val >>> (2 * W) = 0 ∧
          getField W (gatePay W h.val) 0 = g0 ∧ getField W (gatePay W h.val) 1 = g1)) := by
    rcases hEnv3 with ⟨_, _, _, h3', _, _, h6', h7', _, _, h10', h11', _, _, _, _, h16', h17', _⟩
    change r3 3 = _ at h3'; change r3 6 = _ at h6'; change r3 7 = _ at h7'
    change r3 10 = _ at h10'; change r3 11 = _ at h11'; change r3 16 = _ at h16'; change r3 17 = _ at h17'
    apply Bool.eq_iff_iff.mpr
    simp [wireTag13True, BExpr.denote, NExpr.denote, h3', h6', h7', h10', h11', h16', h17', W, g0, g1]
  have hF_den : wireTag13False.denote r3 =
      decide (gateTag W h.val = 0 ∧ gatePay W h.val = 0) := by
    rcases hEnv3 with ⟨_, _, _, _, _, _, h6', h7', _⟩
    change r3 6 = _ at h6'; change r3 7 = _ at h7'
    apply Bool.eq_iff_iff.mpr
    simp [wireTag13False, BExpr.denote, NExpr.denote, h6', h7', W]
  have hszT : wireTag13True.size ≤ 60 := by decide
  have hszF : wireTag13False.size ≤ 20 := by decide
  have hcT : (wireTag13True.compile.evalSL r3).2 ≤ 60 * (30 * W + 2 * 60 + 40) :=
    hT.2.2.trans (Nat.mul_le_mul hszT (by omega))
  have hcF : (wireTag13False.compile.evalSL r3).2 ≤ 20 * (30 * W + 2 * 20 + 40) :=
    hF.2.2.trans (Nat.mul_le_mul hszF (by omega))
  unfold progWireTag13Stage4 at hSlice4 ⊢
  by_cases hc : 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ N - (2 * g0 + g1 + 3) = satPadLen g0 g1
  · have hcond : r3 ⟨28, by decide⟩ ≠ 0 := by rw [hr3_28, if_pos hc]; decide
    have hlogc : Nat.log2 (r3 ⟨28, by decide⟩) = 0 := by rw [hr3_28, if_pos hc]; decide
    have hT_run := srun_evalSL (M := M) wireTag13True.compile wireTag13True.compile_isSL
      (slice_ite_then hSlice4) r3
    have hT_out := hT.1
    generalize (wireTag13True.compile.evalSL r3).1 = r4 at hT_run hT_out
    generalize (wireTag13True.compile.evalSL r3).2 = c4 at hT_run hcT
    refine ⟨r4, Nat.log2 (r3 ⟨28, by decide⟩) + 1 + (c4 + 1),
      srun_ite_true hSlice4 hcond hT_run, ?_, ?_⟩
    · rw [hT_out, hT_den]
      have hsw : satWire N h.val g.val =
          decide ((gateTag W h.val = 4 ∧ gatePay W h.val = 0) ∨
            (gateTag W h.val = 7 ∧ gatePay W h.val >>> (2 * W) = 0 ∧
              getField W (gatePay W h.val) 0 = g0 ∧ getField W (gatePay W h.val) 1 = g1) ∨
            (gateTag W h.val = 8 ∧ gatePay W h.val >>> (2 * W) = 0 ∧
              getField W (gatePay W h.val) 0 = g0 ∧ getField W (gatePay W h.val) 1 = g1)) := by
        unfold satWire; dsimp only; rw [show gateTag (satW N) g.val = 13 from hg13]; simp only [W, g0, g1] at hc ⊢; rw [if_pos hc]
      rw [hsw]
    · rw [hlogc]; omega
  · have hcond : r3 ⟨28, by decide⟩ = 0 := by rw [hr3_28, if_neg hc]
    have hF_run := srun_evalSL (M := M) wireTag13False.compile wireTag13False.compile_isSL
      (slice_ite_else hSlice4) r3
    have hF_out := hF.1
    generalize (wireTag13False.compile.evalSL r3).1 = r4 at hF_run hF_out
    generalize (wireTag13False.compile.evalSL r3).2 = c4 at hF_run hcF
    refine ⟨r4, 1 + c4, srun_ite_false hSlice4 hcond hF_run, ?_, ?_⟩
    · rw [hF_out, hF_den]
      have hsw : satWire N h.val g.val = decide (gateTag W h.val = 0 ∧ gatePay W h.val = 0) := by
        unfold satWire; dsimp only; rw [show gateTag (satW N) g.val = 13 from hg13]; simp only [W, g0, g1] at hc ⊢; rw [if_neg hc]
      rw [hsw]
    · omega

theorem progWireTag13Stage1_isSL : progWireTag13Stage1.isSL = true := by decide

theorem progWireTag13Stage1_eval (N W g0 g1 : ℕ) (r : Fin 48 → ℕ)
    (hW : W = satW N) (hg0W : g0 < 2 ^ W) (hg1W : g1 < 2 ^ W)
    (hr3 : r ⟨3, by decide⟩ = W) (hr16 : r ⟨16, by decide⟩ = g0) (hr17 : r ⟨17, by decide⟩ = g1) :
    let res := progWireTag13Stage1.evalSL r
    res.1 ⟨29, by decide⟩ = g1 ∧ res.1 ⟨30, by decide⟩ = Nat.clog 2 (g0 + 2) ∧
    res.1 ⟨31, by decide⟩ = 0 ∧ res.1 ⟨28, by decide⟩ = (if g1 < W then 1 else 0) ∧
    (∀ k : Fin 48, k.val < 28 → res.1 k = r k) ∧ res.2 ≤ 15 * W + 30 := by
  subst hW
  have hlW : Nat.log2 (satW N) ≤ satW N := log2_le_of_lt_pow (satW_lt_two_pow (satW N))
  have hlg0 : Nat.log2 g0 ≤ satW N := log2_le_of_lt_pow hg0W
  have hlg1 : Nat.log2 g1 ≤ satW N := log2_le_of_lt_pow hg1W
  have hlg0p1 : Nat.log2 (g0 + 1) ≤ satW N := by
    by_cases h0 : g0 + 1 < 2 ^ satW N
    · exact log2_le_of_lt_pow h0
    · have heq : g0 + 1 = 2 ^ satW N := by omega
      rw [heq, Nat.log2_two_pow]
  have hclog_eq : Nat.log2 (g0 + 1) + 1 = Nat.clog 2 (g0 + 2) := (satPadLen_clog_eq g0).symm
  have h0l : Nat.log2 0 = 0 := by decide
  have hllog : Nat.log2 (Nat.log2 (g0 + 1)) ≤ satW N := (log2_le_of_le hlg0p1).trans hlW
  simp only [progWireTag13Stage1, SProg.evalSL, SProg.instrs, SProg.seqList, List.map,
    execNonCtrl, DLogInstr.cost, Function.update_self,
    Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨29, by decide⟩),
    Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨30, by decide⟩),
    Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 48) ≠ ⟨31, by decide⟩),
    Function.update_of_ne (by decide : (⟨16, by decide⟩ : Fin 48) ≠ ⟨29, by decide⟩),
    Function.update_of_ne (by decide : (⟨17, by decide⟩ : Fin 48) ≠ ⟨29, by decide⟩),
    Function.update_of_ne (by decide : (⟨17, by decide⟩ : Fin 48) ≠ ⟨30, by decide⟩),
    Function.update_of_ne (by decide : (⟨17, by decide⟩ : Fin 48) ≠ ⟨31, by decide⟩),
    Function.update_of_ne (by decide : (⟨29, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    Function.update_of_ne (by decide : (⟨29, by decide⟩ : Fin 48) ≠ ⟨30, by decide⟩),
    Function.update_of_ne (by decide : (⟨29, by decide⟩ : Fin 48) ≠ ⟨31, by decide⟩),
    Function.update_of_ne (by decide : (⟨30, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    Function.update_of_ne (by decide : (⟨30, by decide⟩ : Fin 48) ≠ ⟨31, by decide⟩),
    Function.update_of_ne (by decide : (⟨31, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
    hr3, hr16, hr17]
  refine ⟨trivial, hclog_eq, trivial, trivial, fun k hk => ?_, by omega⟩
  repeat rw [Function.update_of_ne (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]

theorem progWireTag13_run {prog : List (DLogInstr 48)} {base : ℕ}
    (N : ℕ) (h g : Fin (satCircuit N).size)
    (r : Fin 48 → ℕ) (hEnv : WireEnvOK N h g r)
    (hg13 : gateTag (satW N) g.val = 13)
    (hSlice : SliceAt ⟨48, by decide, prog⟩ base (progWireTag13.compile base)) :
    ∃ (r' : Fin 48 → ℕ) (cost : ℕ), SRun ⟨48, by decide, prog⟩ base progWireTag13 r r' cost ∧
      r' ⟨28, by decide⟩ = (if satWire N h.val g.val then 1 else 0) ∧
      cost ≤ 3000 * satW N + 15000 := by
  let M : DLogTimeMachine := ⟨48, by decide, prog⟩
  set W := satW N
  set g0 := getField W (gatePay W g.val) 0
  set g1 := getField W (gatePay W g.val) 1
  have hW5 := satW_ge_five N
  have hr0 : r ⟨0, by decide⟩ = N := hEnv.1
  have hr3 : r ⟨3, by decide⟩ = W := hEnv.2.2.2.1
  have hr16 : r ⟨16, by decide⟩ = g0 := hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr17 : r ⟨17, by decide⟩ = g1 := hEnv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg0W : g0 < 2 ^ W := getField_lt W _ 0
  have hg1W : g1 < 2 ^ W := getField_lt W _ 1
  have hclog_le : Nat.clog 2 (g0 + 2) ≤ W + 1 := by
    rw [satPadLen_clog_eq g0]
    have hlg0p1 : Nat.log2 (g0 + 1) ≤ W := by
      by_cases h0 : g0 + 1 < 2 ^ W
      · exact log2_le_of_lt_pow h0
      · have heq : g0 + 1 = 2 ^ W := by omega
        rw [heq, Nat.log2_two_pow]
    omega
  unfold progWireTag13 at hSlice ⊢
  -- Stage 1
  have hs1_ex : ∃ (r1 : Fin 48 → ℕ) (c1 : ℕ), SRun M base progWireTag13Stage1 r r1 c1 ∧
      r1 ⟨29, by decide⟩ = g1 ∧ r1 ⟨30, by decide⟩ = Nat.clog 2 (g0 + 2) ∧
      r1 ⟨31, by decide⟩ = 0 ∧ r1 ⟨28, by decide⟩ = (if g1 < W then 1 else 0) ∧
      (∀ k : Fin 48, k.val < 28 → r1 k = r k) ∧ c1 ≤ 15 * W + 30 :=
    ⟨_, _, srun_evalSL (M := M) progWireTag13Stage1 progWireTag13Stage1_isSL hSlice.append_left r,
      progWireTag13Stage1_eval N W g0 g1 r rfl hg0W hg1W hr3 hr16 hr17⟩
  obtain ⟨r1, c1, hs1_run, hr1_spec⟩ := hs1_ex
  -- Stage 2: multiplication loop
  set b2 := base + (progWireTag13Stage1.compile base).length
  have hSlice2 := hSlice.append_right
  have hs2_slice : SliceAt M b2 (progWireTag13Stage2.compile b2) := hSlice2.append_left
  have hs2_ex : ∃ (r2 : Fin 48 → ℕ) (c2 : ℕ), SRun M b2 progWireTag13Stage2 r1 r2 c2 ∧
      r2 ⟨28, by decide⟩ = (if g1 < W then 1 else 0) ∧
      r2 ⟨31, by decide⟩ = (if g1 < W then g1 * Nat.clog 2 (g0 + 2) else 0) ∧
      (∀ k : Fin 48, k.val < 28 → r2 k = r k) ∧
      c2 ≤ 105 * W + 20 := by
    unfold progWireTag13Stage2 at hs2_slice ⊢
    by_cases hg1ltW : g1 < W
    · have hcond : r1 ⟨28, by decide⟩ ≠ 0 := by rw [hr1_spec.2.2.2.1, if_pos hg1ltW]; decide
      have hlogc : Nat.log2 (r1 ⟨28, by decide⟩) = 0 := by rw [hr1_spec.2.2.2.1, if_pos hg1ltW]; decide
      set K := Nat.log2 W + 1
      have hWltK : W < 2 ^ K := self_lt_two_pow_log2_succ W
      have hA : r1 ⟨29, by decide⟩ < 2 ^ K := by rw [hr1_spec.1]; omega
      have hB : r1 ⟨30, by decide⟩ < 2 ^ (K + 1) := by
        rw [hr1_spec.2.1, pow_succ']; omega
      have hSum : r1 ⟨31, by decide⟩ + r1 ⟨29, by decide⟩ * r1 ⟨30, by decide⟩ < 2 ^ (K + (K + 1)) := by
        rw [hr1_spec.2.2.1, Nat.zero_add, pow_add]
        exact Nat.mul_lt_mul'' hA hB
      have hne1 : (⟨29, by decide⟩ : Fin 48) ≠ ⟨30, by decide⟩ := by decide
      have hne2 : (⟨29, by decide⟩ : Fin 48) ≠ ⟨31, by decide⟩ := by decide
      have hne3 : (⟨29, by decide⟩ : Fin 48) ≠ ⟨32, by decide⟩ := by decide
      have hne4 : (⟨30, by decide⟩ : Fin 48) ≠ ⟨31, by decide⟩ := by decide
      have hne5 : (⟨30, by decide⟩ : Fin 48) ≠ ⟨32, by decide⟩ := by decide
      have hne6 : (⟨31, by decide⟩ : Fin 48) ≠ ⟨32, by decide⟩ := by decide
      obtain ⟨r2, c2, hmul, hacc, _, hpres, hcmul⟩ :=
        progMulLoop_run hne1 hne2 hne3 hne4 hne5 hne6
          (slice_ite_then hs2_slice) K (K + 1) r1 hA hB hSum
      have hcost_mul : c2 ≤ 100 * W + 1 := by
        have h1 : K * (8 * (K + (K + 1)) + 20) = (Nat.log2 W + 1) * (16 * Nat.log2 W + 44) := by
          dsimp only [K]; ring
        have h2 := mulLoop_cost_le (Nat.log2 W)
        have h3 : 2 ^ Nat.log2 W ≤ W := two_pow_log2_le_self (by omega)
        omega
      refine ⟨r2, _, srun_ite_true hs2_slice hcond hmul, ?_, ?_, ?_, by omega⟩
      · have h28_1 : (⟨28, by decide⟩ : Fin 48) ≠ ⟨29, by decide⟩ := by decide
        have h28_2 : (⟨28, by decide⟩ : Fin 48) ≠ ⟨30, by decide⟩ := by decide
        have h28_3 : (⟨28, by decide⟩ : Fin 48) ≠ ⟨31, by decide⟩ := by decide
        have h28_4 : (⟨28, by decide⟩ : Fin 48) ≠ ⟨32, by decide⟩ := by decide
        rw [hpres (⟨28, by decide⟩ : Fin 48) h28_1 h28_2 h28_3 h28_4, hr1_spec.2.2.2.1]
      · rw [hacc, hr1_spec.2.2.1, Nat.zero_add, hr1_spec.1, hr1_spec.2.1, if_pos hg1ltW]
      · intro k hk
        rw [hpres k (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
            (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
            (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
            (by intro heq; have := congrArg Fin.val heq; simp at this; omega),
          hr1_spec.2.2.2.2.1 k hk]
    · have hcond : r1 ⟨28, by decide⟩ = 0 := by rw [hr1_spec.2.2.2.1, if_neg hg1ltW]
      refine ⟨r1, 1 + 0, srun_ite_false hs2_slice hcond (srun_nop (M := M) r1),
        hr1_spec.2.2.2.1, by rw [hr1_spec.2.2.1, if_neg hg1ltW], hr1_spec.2.2.2.2.1, by omega⟩
  obtain ⟨r2, c2, hs2_run, hr2_28, hr2_31, hr2_env, hc2⟩ := hs2_ex
  -- Stage 3
  set b3 := b2 + (progWireTag13Stage2.compile b2).length
  have hSlice3 := hSlice2.append_right
  have hr2_0 : r2 ⟨0, by decide⟩ = N := (hr2_env ⟨0, by decide⟩ (by decide)).trans hr0
  have hr2_3 : r2 ⟨3, by decide⟩ = W := (hr2_env ⟨3, by decide⟩ (by decide)).trans hr3
  have hr2_16 : r2 ⟨16, by decide⟩ = g0 := (hr2_env ⟨16, by decide⟩ (by decide)).trans hr16
  have hr2_17 : r2 ⟨17, by decide⟩ = g1 := (hr2_env ⟨17, by decide⟩ (by decide)).trans hr17
  have hs3_ex : ∃ (r3 : Fin 48 → ℕ) (c3 : ℕ), SRun M b3 progWireTag13Stage3 r2 r3 c3 ∧
      r3 ⟨28, by decide⟩ =
        (if 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ N - (2 * g0 + g1 + 3) = satPadLen g0 g1 then 1 else 0) ∧
      (∀ k : Fin 48, k.val < 28 → r3 k = r k) ∧
      c3 ≤ 50 * W + 100 :=
    ⟨_, _, srun_evalSL (M := M) progWireTag13Stage3 progWireTag13Stage3_isSL hSlice3.append_left r2,
      progWireTag13Stage3_eval N W g0 g1 r r2 rfl hg0W hg1W hr2_0 hr2_3 hr2_16 hr2_17 hr2_28 hr2_31 hr2_env⟩
  obtain ⟨r3, c3, hs3_run, hr3_28, hr3_env, hc3_le⟩ := hs3_ex
  -- Stage 4: dispatch to wireTag13True / wireTag13False
  set b4 := b3 + (progWireTag13Stage3.compile b3).length
  have hSlice4 : SliceAt M b4 (progWireTag13Stage4.compile b4) := hSlice3.append_right
  have hEnv3 : WireEnvOK N h g r3 := hEnv.congr hr3_env
  obtain ⟨r4, c4, hs4_run, hr4_28, hc4⟩ :=
    progWireTag13Stage4_run N h g r3 hEnv3 hg13 hr3_28 hSlice4
  have hc1_le := hr1_spec.2.2.2.2.2
  exact ⟨r4, c1 + (c2 + (c3 + c4)),
    srun_seq hs1_run (srun_seq hs2_run (srun_seq hs3_run hs4_run)),
    hr4_28, by omega⟩

theorem satWire_uniform (N : ℕ) (h g : Fin (satCircuit N).size) :
    satWireMachine.ComputesWithin N h.val g.val
      (if (satCircuit N).wire h g then 1 else 0) (logSpaceBound 2000000 N) := by
  let r0 : Fin 48 → ℕ := initRegs 48 N h.val g.val
  have hSlice0 : SliceAt satWireMachine 0 (satWireProg.compile 0) := by
    unfold satWireMachine; exact SliceAt.of_toMachine (by decide) satWireProg
  have hW_le := satW_le_three_L N
  -- Stage 1: wireInitProg
  have hinit_run := srun_evalSL (M := satWireMachine) wireInitProg wireInitProg_isSL hSlice0.append_left r0
  have hinit := wireInitProg_eval N h g
  set r1 := (wireInitProg.evalSL r0).1
  set c1 := (wireInitProg.evalSL r0).2
  have hEnv1 : WireEnvOK N h g r1 := hinit.1
  -- Stage 2: check gTag == 13
  have hSlice2 := hSlice0.append_right
  set pChk : SProg 48 := SProg.instrs [
      .loadConst ⟨28, by decide⟩ 13,
      .eq ⟨28, by decide⟩ ⟨8, by decide⟩ ⟨28, by decide⟩
    ]
  have hchk_run := srun_evalSL (M := satWireMachine) pChk (by decide) hSlice2.append_left r1
  set r2 := (pChk.evalSL r1).1
  set c2 := (pChk.evalSL r1).2
  have hr2_28 : r2 ⟨28, by decide⟩ = (if gateTag (satW N) g.val = 13 then 1 else 0) := by
    have hr1_8 : r1 8 = gateTag (satW N) g.val := hEnv1.2.2.2.2.2.2.2.2.1
    simp [r2, pChk, SProg.evalSL, SProg.instrs, SProg.seqList, execNonCtrl, hr1_8]
  have hr2_env : ∀ k : Fin 48, k.val < 28 → r2 k = r1 k := fun k hk => by
    simp only [r2, pChk, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl]
    repeat rw [Function.update_of_ne (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]
  have hEnv2 : WireEnvOK N h g r2 := hEnv1.congr hr2_env
  have hc2 : c2 ≤ 20 := by
    have hgt : Nat.log2 (gateTag (satW N) g.val) ≤ 5 :=
      log2_le_of_lt_pow (lt_trans (gateTag_lt g.isLt) (by decide : satNumTags < 2 ^ 5))
    have h13 : Nat.log2 13 = 3 := by decide
    simp only [c2, pChk, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨8, by decide⟩ : Fin 48) ≠ ⟨28, by decide⟩),
      hEnv1.2.2.2.2.2.2.2.2.1]
    omega
  -- Stage 3: dispatch
  have hSlice3 := hSlice2.append_right
  have hSlice3a := hSlice3.append_left
  have hSlice4 := hSlice3.append_right
  by_cases hg13 : gateTag (satW N) g.val = 13
  · have hcond : r2 ⟨28, by decide⟩ ≠ 0 := by rw [hr2_28, if_pos hg13]; decide
    have hlogc : Nat.log2 (r2 ⟨28, by decide⟩) = 0 := by rw [hr2_28, if_pos hg13]; decide
    obtain ⟨r3, c3, hr3_run, hr3_28, hc3⟩ :=
      progWireTag13_run (prog := satWireProg.compile 0 ++ [.halt]) N h g r2 hEnv2 hg13 (slice_ite_then hSlice3a)
    have hcopy := srun_instr (M := satWireMachine) (.copy ⟨0, by decide⟩ ⟨28, by decide⟩) rfl hSlice4 r3
    have hl28 : Nat.log2 (r3 ⟨28, by decide⟩) = 0 := by rw [hr3_28]; split_ifs <;> decide
    apply toMachine_computesWithin (by decide) satWireProg
      (srun_seq hinit_run (srun_seq hchk_run (srun_seq (srun_ite_true hSlice3a hcond hr3_run) hcopy)))
    · simp only [execNonCtrl, Function.update_self, satCircuit]
      exact hr3_28
    · change c1 + (c2 + (Nat.log2 (r2 ⟨28, by decide⟩) + 1 + (c3 + 1) + (Nat.log2 (r3 ⟨28, by decide⟩) + 1))) ≤
        2000000 * (Nat.clog 2 (N + 2) + 1)
      rw [hlogc, hl28]
      have hc1 : c1 ≤ 2500 * (Nat.clog 2 (N + 2) + 1) := hinit.2
      omega
  · have hcond : r2 ⟨28, by decide⟩ = 0 := by rw [hr2_28, if_neg hg13]
    have hdis_run := srun_evalSL (M := satWireMachine) wireDispatchNon13.compile
      wireDispatchNon13.compile_isSL (slice_ite_else hSlice3a) r2
    have hdis := BExpr.evalSL_spec wireDispatchNon13 wireDispatchNon13_ok r2 hEnv2
    set r3 := (wireDispatchNon13.compile.evalSL r2).1
    have hr3_28 : r3 ⟨28, by decide⟩ = (if satWire N h.val g.val then 1 else 0) := by
      dsimp only [r3]; rw [hdis.1, wireDispatchNon13_denote hEnv2 hg13]
    have hcopy := srun_instr (M := satWireMachine) (.copy ⟨0, by decide⟩ ⟨28, by decide⟩) rfl hSlice4 r3
    have hl28 : Nat.log2 (r3 ⟨28, by decide⟩) = 0 := by rw [hr3_28]; split_ifs <;> decide
    have hsz : wireDispatchNon13.size ≤ 800 := by decide
    apply toMachine_computesWithin (by decide) satWireProg
      (srun_seq hinit_run (srun_seq hchk_run (srun_seq (srun_ite_false hSlice3a hcond hdis_run) hcopy)))
    · simp only [execNonCtrl, Function.update_self, satCircuit]
      exact hr3_28
    · change c1 + (c2 + (1 + (wireDispatchNon13.compile.evalSL r2).2 + (Nat.log2 (r3 ⟨28, by decide⟩) + 1))) ≤
        2000000 * (Nat.clog 2 (N + 2) + 1)
      rw [hl28]
      have hc1 : c1 ≤ 2500 * (Nat.clog 2 (N + 2) + 1) := hinit.2
      have hc3 := hdis.2.2
      have hLpos := clog2_pos N
      nlinarith


end Mathproof.FortnowGrochow
