module

public import Canonization.CircuitPrograms

@[expose] public section

set_option maxHeartbeats 1500000
namespace Mathproof.FortnowGrochow

/-! ### Section 5c: `kindTagMachine` (Straight-Line via `.bitRev` and `.popcount`) -/

theorem getField_gatePay_eq {W g idx : ℕ} (hidx : idx < 14) :
    getField W (gatePay W g) idx = (g >>> (idx * W)) &&& ((1 <<< W) - 1) := by
  unfold getField gatePay satPayBits
  simp only [and_pow_two_sub_one, Nat.shiftRight_eq_div_pow]
  have h14 : 14 * W = (14 - idx) * W + idx * W := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hidx)]
  rw [h14, pow_add, Nat.mod_mul_left_div_self]
  have hdvd : 2 ^ W ∣ 2 ^ ((14 - idx) * W) :=
    Nat.pow_dvd_pow 2 (by simpa [one_mul] using Nat.mul_le_mul_right W (show 1 ≤ 14 - idx by omega))
  exact Nat.mod_mod_of_dvd _ hdvd

theorem shr_iter_eq (g W k : ℕ) : (g >>> (k * W)) >>> W = g >>> ((k + 1) * W) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add, Nat.add_mul, one_mul]

/-- Extract one `W`-bit field from `rCur` into `rDst` using mask `rMask`, then shift `rCur` right by `rW`. -/
def extractStep {R : ℕ} (rCur rDst rMask rW : Fin R) : SProg R :=
  SProg.instrs [.bitAnd rDst rCur rMask, .shr rCur rCur rW]

theorem extractStep_isSL {R : ℕ} (rCur rDst rMask rW : Fin R) :
    (extractStep rCur rDst rMask rW).isSL = true := by
  simp [extractStep, SProg.isSL, SProg.instrs, SProg.seqList, DLogInstr.isNonCtrl]

theorem extractStep_eval {R : ℕ} {rCur rDst rMask rW : Fin R}
    (hCD : rCur ≠ rDst) (hDM : rDst ≠ rMask) (hDW : rDst ≠ rW) (r : Fin R → ℕ) :
    let res := (extractStep rCur rDst rMask rW).evalSL r
    res.1 rDst = r rCur &&& r rMask ∧
    res.1 rCur = r rCur >>> r rW ∧
    (∀ k, k ≠ rCur → k ≠ rDst → res.1 k = r k) ∧
    res.2 = (max (Nat.log2 (r rCur)) (Nat.log2 (r rMask)) + 1) + (r rW + Nat.log2 (r rCur) + 1) := by
  simp only [extractStep, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
    DLogInstr.cost, Function.update_self, Function.update_of_ne hCD, Function.update_of_ne hCD.symm,
    Function.update_of_ne hDW.symm]
  exact ⟨trivial, trivial, fun k hk1 hk2 => by rw [Function.update_of_ne hk1, Function.update_of_ne hk2], trivial⟩

def satKindTagTable : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (4, 3), (5, 4), (6, 5), (7, 4), (8, 4), (9, 4), (10, 4),
   (11, 4), (12, 5), (13, 4), (14, 5), (15, 3), (16, 5), (17, 5), (18, 4),
   (19, 5), (20, 5), (21, 4), (22, 3), (23, 4), (24, 5), (25, 5)]

theorem satKindTagTable_eq (t : ℕ) (ht : t < 26) (ht2 : t ≠ 2) (ht3 : t ≠ 3)
    (N : ℕ) (g : Fin (satCircuit N).size) (hgt : gateTag (satW N) g.val = t) :
    (satKindTagTable.lookup t).getD 0 = ((satCircuit N).kind g).tag := by
  rw [satCircuit_kind]; unfold satKind; dsimp only; rw [hgt]
  match t with
  | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 => rfl
  | 2 => exact absurd rfl ht2
  | 3 => exact absurd rfl ht3
  | _ + 26 => omega

/-- Tag-3 body for `satKindTagProg` (registers: 0=out, 1=g, 2=tmp, 3=W, 4=p14, 5=tag,
    6=maskW, 7=a, 8=b, 9=c, 10=k, 11=gIn, 12=gOut, 13=acc, 14=cnt, 15=bit). -/
def progKindTag3Stage1 : SProg 16 :=
  .seq (SProg.instrs [
      .loadConst ⟨2, by decide⟩ 1,
      .shl ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
      .dec ⟨6, by decide⟩,
      .copy ⟨14, by decide⟩ ⟨1, by decide⟩
    ])
  (.seq (extractStep ⟨14, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩)
  (.seq (extractStep ⟨14, by decide⟩ ⟨8, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩)
  (.seq (extractStep ⟨14, by decide⟩ ⟨9, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩)
  (.seq (extractStep ⟨14, by decide⟩ ⟨10, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩)
  (.seq (extractStep ⟨14, by decide⟩ ⟨11, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩)
    (SProg.instrs [
      .bitAnd ⟨12, by decide⟩ ⟨14, by decide⟩ ⟨6, by decide⟩,
      .shl1 ⟨2, by decide⟩ ⟨3, by decide⟩,
      .lt ⟨2, by decide⟩ ⟨10, by decide⟩ ⟨2, by decide⟩
    ]))))))

def progKindTag3 : SProg 16 :=
  .seq progKindTag3Stage1
  (.seq (.ite ⟨2, by decide⟩
      (SProg.instrs [
        .copy ⟨14, by decide⟩ ⟨10, by decide⟩,
        .inc ⟨14, by decide⟩,
        .bitRev ⟨13, by decide⟩ ⟨8, by decide⟩ ⟨14, by decide⟩,
        .bitAnd ⟨14, by decide⟩ ⟨7, by decide⟩ ⟨13, by decide⟩,
        .popcount ⟨13, by decide⟩ ⟨14, by decide⟩
      ])
      (.instr (.loadConst ⟨13, by decide⟩ 0)))
  (.seq (.instr (.lt ⟨2, by decide⟩ ⟨10, by decide⟩ ⟨3, by decide⟩))
  (.seq (.ite ⟨2, by decide⟩
      (SProg.instrs [.shr ⟨15, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩,
        .lsb ⟨15, by decide⟩ ⟨15, by decide⟩])
      (.instr (.loadConst ⟨15, by decide⟩ 0)))
  (.seq (SProg.instrs [
      .lt ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨11, by decide⟩,        -- W < gIn
      .lt ⟨14, by decide⟩ ⟨3, by decide⟩ ⟨12, by decide⟩,       -- W < gOut
      .bitOr ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨14, by decide⟩      -- (W < gIn) || (W < gOut)
    ])
    (.ite ⟨2, by decide⟩
      (.instr (.loadConst ⟨0, by decide⟩ 0))
      (SProg.instrs [
        .add ⟨13, by decide⟩ ⟨13, by decide⟩ ⟨11, by decide⟩,   -- colSum + gIn
        .shl1 ⟨12, by decide⟩ ⟨12, by decide⟩,                  -- 2 * gOut
        .add ⟨15, by decide⟩ ⟨15, by decide⟩ ⟨12, by decide⟩,   -- bitC + 2 * gOut
        .eq ⟨0, by decide⟩ ⟨13, by decide⟩ ⟨15, by decide⟩
      ]))))))

def satKindTagProg : SProg 16 :=
  .seq (progComputeWP14 ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩)
  (.seq (SProg.instrs [
      .shr ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩,        -- r5 = tag
      .loadConst ⟨2, by decide⟩ 2,
      .eq ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩
    ])
    (.ite ⟨2, by decide⟩
      -- tag = 2
      (.seq (SProg.instrs [
          .loadConst ⟨2, by decide⟩ 1,
          .shl ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
          .dec ⟨6, by decide⟩,
          .bitAnd ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩,
          .lt ⟨2, by decide⟩ ⟨6, by decide⟩ ⟨0, by decide⟩
        ])
        (.ite ⟨2, by decide⟩ (.instr (.loadConst ⟨0, by decide⟩ 2))
          (.instr (.loadConst ⟨0, by decide⟩ 0))))
      -- tag ≠ 2
      (.seq (SProg.instrs [.loadConst ⟨2, by decide⟩ 3,
          .eq ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩])
        (.ite ⟨2, by decide⟩
          progKindTag3
          (progLookup ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 0 satKindTagTable)))))

abbrev satKindTagMachine : DLogTimeMachine := satKindTagProg.toMachine (by decide)

set_option maxHeartbeats 600000 in
theorem progKindTag3_run {base : ℕ} (N : ℕ) (g : Fin (satCircuit N).size)
    (r : Fin 16 → ℕ)
    (hrG : r ⟨1, by decide⟩ = g.val) (hrW : r ⟨3, by decide⟩ = satW N)
    (hSlice : SliceAt satKindTagMachine base (progKindTag3.compile base)) :
    ∃ r' cost, SRun satKindTagMachine base progKindTag3 r r' cost ∧
      r' ⟨0, by decide⟩ =
        (let W := satW N; let p := gatePay W g.val
         let a := getField W p 0; let b := getField W p 1; let c := getField W p 2
         let k := getField W p 3; let gIn := getField W p 4; let gOut := getField W p 5
         if gIn ≤ W ∧ gOut ≤ W ∧ colSum W a b k + gIn = ((c >>> k) &&& 1) + 2 * gOut then 1 else 0) ∧
      cost ≤ 1200 * (Nat.clog 2 (N + 2) + 1) := by
  let M := satKindTagMachine
  set W := satW N
  set p := gatePay W g.val
  set a := getField W p 0; set b := getField W p 1; set c := getField W p 2
  set k := getField W p 3; set gIn := getField W p 4; set gOut := getField W p 5
  have hW_le := satW_le_three_L N
  have hlg := log2_gate_le g
  have hmaskW_log : Nat.log2 ((1 <<< W) - 1) ≤ W :=
    log2_le_of_lt_pow (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
  have hlShl1W : Nat.log2 (1 <<< W) = W := log2_one_shl W
  have hlW : Nat.log2 W ≤ W := log2_le_of_lt_pow (satW_lt_two_pow W)
  have haW : a < 2 ^ W := getField_lt W p 0
  have hbW : b < 2 ^ W := getField_lt W p 1
  have hcW : c < 2 ^ W := getField_lt W p 2
  have hkW : k < 2 ^ W := getField_lt W p 3
  have hgInW : gIn < 2 ^ W := getField_lt W p 4
  have hgOutW : gOut < 2 ^ W := getField_lt W p 5
  -- Decompose progKindTag3 into its 3 sequential stages
  unfold progKindTag3 at hSlice ⊢
  -- Stage 1: extract fields (via extractStep, instant!)
  set s1 : SProg 16 := progKindTag3Stage1
  have hs1_sl : s1.isSL = true := by decide
  have hs1_slice : SliceAt satKindTagMachine base (s1.compile base) := hSlice.append_left
  have hfg0 : g.val &&& ((1 <<< W) - 1) = a := by
    have := getField_gatePay_eq (W := W) (g := g.val) (idx := 0) (by omega)
    simpa [a, p] using this.symm
  have hfg1 : (g.val >>> W) &&& ((1 <<< W) - 1) = b := by
    have := getField_gatePay_eq (W := W) (g := g.val) (idx := 1) (by omega)
    simpa [b, p, one_mul] using this.symm
  have hfg2 : ((g.val >>> W) >>> W) &&& ((1 <<< W) - 1) = c := by
    rw [show g.val >>> W = g.val >>> (1 * W) by rw [one_mul], shr_iter_eq]
    exact (getField_gatePay_eq (W := W) (g := g.val) (idx := 2) (by omega)).symm
  have hfg3 : (((g.val >>> W) >>> W) >>> W) &&& ((1 <<< W) - 1) = k := by
    rw [show g.val >>> W = g.val >>> (1 * W) by rw [one_mul], shr_iter_eq, shr_iter_eq]
    exact (getField_gatePay_eq (W := W) (g := g.val) (idx := 3) (by omega)).symm
  have hfg4 : ((((g.val >>> W) >>> W) >>> W) >>> W) &&& ((1 <<< W) - 1) = gIn := by
    rw [show g.val >>> W = g.val >>> (1 * W) by rw [one_mul], shr_iter_eq, shr_iter_eq, shr_iter_eq]
    exact (getField_gatePay_eq (W := W) (g := g.val) (idx := 4) (by omega)).symm
  have hfg5 : (((((g.val >>> W) >>> W) >>> W) >>> W) >>> W) &&& ((1 <<< W) - 1) = gOut := by
    rw [show g.val >>> W = g.val >>> (1 * W) by rw [one_mul], shr_iter_eq, shr_iter_eq, shr_iter_eq, shr_iter_eq]
    exact (getField_gatePay_eq (W := W) (g := g.val) (idx := 5) (by omega)).symm
  have hs1_ex : ∃ (r1 : Fin 16 → ℕ) (c1 : ℕ), SRun satKindTagMachine base s1 r r1 c1 ∧
      r1 ⟨3, by decide⟩ = W ∧ r1 ⟨7, by decide⟩ = a ∧ r1 ⟨8, by decide⟩ = b ∧
      r1 ⟨9, by decide⟩ = c ∧ r1 ⟨10, by decide⟩ = k ∧ r1 ⟨11, by decide⟩ = gIn ∧
      r1 ⟨12, by decide⟩ = gOut ∧ r1 ⟨2, by decide⟩ = (if k < 2 * W then 1 else 0) ∧
      c1 ≤ 230 * W + 100 := by
    have hs1_run := srun_evalSL (M := satKindTagMachine) s1 hs1_sl hs1_slice r
    have hl0 := log2_shr_le g.val W
    have hl1 := (log2_shr_le (g.val >>> W) W).trans hl0
    have hl2 := (log2_shr_le ((g.val >>> W) >>> W) W).trans hl1
    have hl3 := (log2_shr_le (((g.val >>> W) >>> W) >>> W) W).trans hl2
    have hl4 := (log2_shr_le ((((g.val >>> W) >>> W) >>> W) >>> W) W).trans hl3
    have hl5 := (log2_shr_le (((((g.val >>> W) >>> W) >>> W) >>> W) >>> W) W).trans hl4
    have hlk : Nat.log2 k ≤ W := log2_le_of_lt_pow hkW
    have hl2W : Nat.log2 (2 * W) ≤ W :=
      log2_le_of_lt_pow (lt_trans (satB_sq_gt_two_W W) (satB_sq_lt_two_pow (satW_ge_five N)))
    have h1l : Nat.log2 1 = 0 := by decide
    set p0 : SProg 16 := SProg.instrs [.loadConst ⟨2, by decide⟩ 1,
      .shl ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩, .dec ⟨6, by decide⟩,
      .copy ⟨14, by decide⟩ ⟨1, by decide⟩]
    set q0 := p0.evalSL r
    have hq0_3 : q0.1 ⟨3, by decide⟩ = W := by
      simp [q0, p0, SProg.evalSL, SProg.instrs, SProg.seqList, execNonCtrl]; exact hrW
    have hq0_6 : q0.1 ⟨6, by decide⟩ = (1 <<< W) - 1 := by
      simp [q0, p0, SProg.evalSL, SProg.instrs, SProg.seqList, execNonCtrl]; rw [show r 3 = W from hrW]
    have hq0_14 : q0.1 ⟨14, by decide⟩ = g.val := by
      simp [q0, p0, SProg.evalSL, SProg.instrs, SProg.seqList, execNonCtrl]; exact hrG
    have hq0_c : q0.2 ≤ 20 * W + 20 := by
      simp only [q0, p0, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
        DLogInstr.cost, Function.update_self,
        Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 16) ≠ ⟨6, by decide⟩),
        Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩), hrG, hrW]
      omega
    have he1 := extractStep_eval (rCur := ⟨14, by decide⟩) (rDst := ⟨7, by decide⟩)
      (rMask := ⟨6, by decide⟩) (rW := ⟨3, by decide⟩) (by decide) (by decide) (by decide) q0.1
    set q1 := (extractStep (R := 16) ⟨14, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩).evalSL q0.1
    have hq1_3 : q1.1 ⟨3, by decide⟩ = W := (he1.2.2.1 _ (by decide) (by decide)).trans hq0_3
    have hq1_6 : q1.1 ⟨6, by decide⟩ = (1 <<< W) - 1 := (he1.2.2.1 _ (by decide) (by decide)).trans hq0_6
    have hq1_7 : q1.1 ⟨7, by decide⟩ = a := by rw [he1.1, hq0_14, hq0_6, hfg0]
    have hq1_14 : q1.1 ⟨14, by decide⟩ = g.val >>> W := by rw [he1.2.1, hq0_14, hq0_3]
    have he2 := extractStep_eval (rCur := ⟨14, by decide⟩) (rDst := ⟨8, by decide⟩)
      (rMask := ⟨6, by decide⟩) (rW := ⟨3, by decide⟩) (by decide) (by decide) (by decide) q1.1
    set q2 := (extractStep (R := 16) ⟨14, by decide⟩ ⟨8, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩).evalSL q1.1
    have hq2_3 : q2.1 ⟨3, by decide⟩ = W := (he2.2.2.1 _ (by decide) (by decide)).trans hq1_3
    have hq2_6 : q2.1 ⟨6, by decide⟩ = (1 <<< W) - 1 := (he2.2.2.1 _ (by decide) (by decide)).trans hq1_6
    have hq2_7 : q2.1 ⟨7, by decide⟩ = a := (he2.2.2.1 _ (by decide) (by decide)).trans hq1_7
    have hq2_8 : q2.1 ⟨8, by decide⟩ = b := by rw [he2.1, hq1_14, hq1_6, hfg1]
    have hq2_14 : q2.1 ⟨14, by decide⟩ = (g.val >>> W) >>> W := by rw [he2.2.1, hq1_14, hq1_3]
    have he3 := extractStep_eval (rCur := ⟨14, by decide⟩) (rDst := ⟨9, by decide⟩)
      (rMask := ⟨6, by decide⟩) (rW := ⟨3, by decide⟩) (by decide) (by decide) (by decide) q2.1
    set q3 := (extractStep (R := 16) ⟨14, by decide⟩ ⟨9, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩).evalSL q2.1
    have hq3_3 : q3.1 ⟨3, by decide⟩ = W := (he3.2.2.1 _ (by decide) (by decide)).trans hq2_3
    have hq3_6 : q3.1 ⟨6, by decide⟩ = (1 <<< W) - 1 := (he3.2.2.1 _ (by decide) (by decide)).trans hq2_6
    have hq3_7 : q3.1 ⟨7, by decide⟩ = a := (he3.2.2.1 _ (by decide) (by decide)).trans hq2_7
    have hq3_8 : q3.1 ⟨8, by decide⟩ = b := (he3.2.2.1 _ (by decide) (by decide)).trans hq2_8
    have hq3_9 : q3.1 ⟨9, by decide⟩ = c := by rw [he3.1, hq2_14, hq2_6, hfg2]
    have hq3_14 : q3.1 ⟨14, by decide⟩ = ((g.val >>> W) >>> W) >>> W := by rw [he3.2.1, hq2_14, hq2_3]
    have he4 := extractStep_eval (rCur := ⟨14, by decide⟩) (rDst := ⟨10, by decide⟩)
      (rMask := ⟨6, by decide⟩) (rW := ⟨3, by decide⟩) (by decide) (by decide) (by decide) q3.1
    set q4 := (extractStep (R := 16) ⟨14, by decide⟩ ⟨10, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩).evalSL q3.1
    have hq4_3 : q4.1 ⟨3, by decide⟩ = W := (he4.2.2.1 _ (by decide) (by decide)).trans hq3_3
    have hq4_6 : q4.1 ⟨6, by decide⟩ = (1 <<< W) - 1 := (he4.2.2.1 _ (by decide) (by decide)).trans hq3_6
    have hq4_7 : q4.1 ⟨7, by decide⟩ = a := (he4.2.2.1 _ (by decide) (by decide)).trans hq3_7
    have hq4_8 : q4.1 ⟨8, by decide⟩ = b := (he4.2.2.1 _ (by decide) (by decide)).trans hq3_8
    have hq4_9 : q4.1 ⟨9, by decide⟩ = c := (he4.2.2.1 _ (by decide) (by decide)).trans hq3_9
    have hq4_10 : q4.1 ⟨10, by decide⟩ = k := by rw [he4.1, hq3_14, hq3_6, hfg3]
    have hq4_14 : q4.1 ⟨14, by decide⟩ = (((g.val >>> W) >>> W) >>> W) >>> W := by rw [he4.2.1, hq3_14, hq3_3]
    have he5 := extractStep_eval (rCur := ⟨14, by decide⟩) (rDst := ⟨11, by decide⟩)
      (rMask := ⟨6, by decide⟩) (rW := ⟨3, by decide⟩) (by decide) (by decide) (by decide) q4.1
    set q5 := (extractStep (R := 16) ⟨14, by decide⟩ ⟨11, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩).evalSL q4.1
    have hq5_3 : q5.1 ⟨3, by decide⟩ = W := (he5.2.2.1 _ (by decide) (by decide)).trans hq4_3
    have hq5_6 : q5.1 ⟨6, by decide⟩ = (1 <<< W) - 1 := (he5.2.2.1 _ (by decide) (by decide)).trans hq4_6
    have hq5_7 : q5.1 ⟨7, by decide⟩ = a := (he5.2.2.1 _ (by decide) (by decide)).trans hq4_7
    have hq5_8 : q5.1 ⟨8, by decide⟩ = b := (he5.2.2.1 _ (by decide) (by decide)).trans hq4_8
    have hq5_9 : q5.1 ⟨9, by decide⟩ = c := (he5.2.2.1 _ (by decide) (by decide)).trans hq4_9
    have hq5_10 : q5.1 ⟨10, by decide⟩ = k := (he5.2.2.1 _ (by decide) (by decide)).trans hq4_10
    have hq5_11 : q5.1 ⟨11, by decide⟩ = gIn := by rw [he5.1, hq4_14, hq4_6, hfg4]
    have hq5_14 : q5.1 ⟨14, by decide⟩ = ((((g.val >>> W) >>> W) >>> W) >>> W) >>> W := by rw [he5.2.1, hq4_14, hq4_3]
    have hc1e := he1.2.2.2; rw [hq0_14, hq0_6, hq0_3] at hc1e
    have hc2e := he2.2.2.2; rw [hq1_14, hq1_6, hq1_3] at hc2e
    have hc3e := he3.2.2.2; rw [hq2_14, hq2_6, hq2_3] at hc3e
    have hc4e := he4.2.2.2; rw [hq3_14, hq3_6, hq3_3] at hc4e
    have hc5e := he5.2.2.2; rw [hq4_14, hq4_6, hq4_3] at hc5e
    set pEnd : SProg 16 := SProg.instrs [
      .bitAnd ⟨12, by decide⟩ ⟨14, by decide⟩ ⟨6, by decide⟩,
      .shl1 ⟨2, by decide⟩ ⟨3, by decide⟩,
      .lt ⟨2, by decide⟩ ⟨10, by decide⟩ ⟨2, by decide⟩]
    have hpEnd : (pEnd.evalSL q5.1).1 ⟨3, by decide⟩ = W ∧ (pEnd.evalSL q5.1).1 ⟨7, by decide⟩ = a ∧
        (pEnd.evalSL q5.1).1 ⟨8, by decide⟩ = b ∧ (pEnd.evalSL q5.1).1 ⟨9, by decide⟩ = c ∧
        (pEnd.evalSL q5.1).1 ⟨10, by decide⟩ = k ∧ (pEnd.evalSL q5.1).1 ⟨11, by decide⟩ = gIn ∧
        (pEnd.evalSL q5.1).1 ⟨12, by decide⟩ = gOut ∧
        (pEnd.evalSL q5.1).1 ⟨2, by decide⟩ = (if k < 2 * W then 1 else 0) ∧
        (pEnd.evalSL q5.1).2 ≤ 20 * W + 20 := by
      simp only [pEnd, SProg.evalSL, SProg.instrs, SProg.seqList, List.map,
        execNonCtrl, DLogInstr.cost, Function.update_self,
        Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 16) ≠ ⟨12, by decide⟩),
        Function.update_of_ne (by decide : (⟨7, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨7, by decide⟩ : Fin 16) ≠ ⟨12, by decide⟩),
        Function.update_of_ne (by decide : (⟨8, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨8, by decide⟩ : Fin 16) ≠ ⟨12, by decide⟩),
        Function.update_of_ne (by decide : (⟨9, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨9, by decide⟩ : Fin 16) ≠ ⟨12, by decide⟩),
        Function.update_of_ne (by decide : (⟨10, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨10, by decide⟩ : Fin 16) ≠ ⟨12, by decide⟩),
        Function.update_of_ne (by decide : (⟨11, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨11, by decide⟩ : Fin 16) ≠ ⟨12, by decide⟩),
        Function.update_of_ne (by decide : (⟨12, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        hq5_3, hq5_6, hq5_7, hq5_8, hq5_9, hq5_10, hq5_11, hq5_14, hfg5]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, by omega⟩
    have hmaskA : Nat.log2 ((1 <<< W) - 1) ≤ 14 * W + 5 := hmaskW_log.trans (by omega)
    have hq1_c : q1.2 ≤ 2 * (14 * W + 5) + W + 2 := extractStep_cost_le hc1e hlg hmaskA
    have hq2_c : q2.2 ≤ 2 * (14 * W + 5) + W + 2 := extractStep_cost_le hc2e (hl0.trans hlg) hmaskA
    have hq3_c : q3.2 ≤ 2 * (14 * W + 5) + W + 2 := extractStep_cost_le hc3e (hl1.trans hlg) hmaskA
    have hq4_c : q4.2 ≤ 2 * (14 * W + 5) + W + 2 := extractStep_cost_le hc4e (hl2.trans hlg) hmaskA
    have hq5_c : q5.2 ≤ 2 * (14 * W + 5) + W + 2 := extractStep_cost_le hc5e (hl3.trans hlg) hmaskA
    have hcost_sum : q0.2 + (q1.2 + (q2.2 + (q3.2 + (q4.2 + (q5.2 + (pEnd.evalSL q5.1).2))))) ≤ 230 * W + 100 := by
      have hpe := hpEnd.2.2.2.2.2.2.2.2
      exact (Nat.add_le_add hq0_c (Nat.add_le_add hq1_c (Nat.add_le_add hq2_c (Nat.add_le_add hq3_c
        (Nat.add_le_add hq4_c (Nat.add_le_add hq5_c hpe)))))).trans (by omega)
    have hr1_unfold : s1.evalSL r = ((pEnd.evalSL q5.1).1,
        q0.2 + (q1.2 + (q2.2 + (q3.2 + (q4.2 + (q5.2 + (pEnd.evalSL q5.1).2)))))) := by
      simp only [s1, progKindTag3Stage1, evalSL_seq, q0, q1, q2, q3, q4, q5, p0, pEnd]
    refine ⟨(s1.evalSL r).1, (s1.evalSL r).2, hs1_run, ?_⟩
    rw [hr1_unfold]; dsimp only
    exact ⟨hpEnd.1, hpEnd.2.1, hpEnd.2.2.1, hpEnd.2.2.2.1, hpEnd.2.2.2.2.1,
      hpEnd.2.2.2.2.2.1, hpEnd.2.2.2.2.2.2.1, hpEnd.2.2.2.2.2.2.2.1, hcost_sum⟩
  obtain ⟨r1, c1, hs1_run, hr1_eq⟩ := hs1_ex
  -- Stage 2: compute colSum W a b k in r13 using .bitRev and .popcount
  set b2 := base + (s1.compile base).length
  have hslice2 := hSlice.append_right
  set s2 : SProg 16 := .ite ⟨2, by decide⟩
      (SProg.instrs [
        .copy ⟨14, by decide⟩ ⟨10, by decide⟩,
        .inc ⟨14, by decide⟩,
        .bitRev ⟨13, by decide⟩ ⟨8, by decide⟩ ⟨14, by decide⟩,
        .bitAnd ⟨14, by decide⟩ ⟨7, by decide⟩ ⟨13, by decide⟩,
        .popcount ⟨13, by decide⟩ ⟨14, by decide⟩
      ])
      (.instr (.loadConst ⟨13, by decide⟩ 0))
  have hs2_slice : SliceAt M b2 (s2.compile b2) := hslice2.append_left
  have hs2_sl : s2.isSL = true := by decide
  have hs2_eval := srun_evalSL (M := M) s2 hs2_sl hs2_slice r1
  set r2 := (s2.evalSL r1).1
  set c2 := (s2.evalSL r1).2
  have hr2_eq : r2 ⟨3, by decide⟩ = W ∧ r2 ⟨9, by decide⟩ = c ∧ r2 ⟨10, by decide⟩ = k ∧
      r2 ⟨11, by decide⟩ = gIn ∧ r2 ⟨12, by decide⟩ = gOut ∧
      r2 ⟨13, by decide⟩ = colSum W a b k ∧ c2 ≤ 20 * W + 30 := by
    have hla : Nat.log2 a ≤ W := log2_le_of_lt_pow haW
    have hlb : Nat.log2 b ≤ W := log2_le_of_lt_pow hbW
    have hlk : Nat.log2 k ≤ W := log2_le_of_lt_pow hkW
    have h0l : Nat.log2 0 = 0 := by decide
    have h1l : Nat.log2 1 = 0 := by decide
    simp only [r2, c2, s2, SProg.evalSL, SProg.instrs, SProg.seqList, List.map,
      execNonCtrl, DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 16) ≠ ⟨13, by decide⟩),
      Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 16) ≠ ⟨14, by decide⟩),
      Function.update_of_ne (by decide : (⟨7, by decide⟩ : Fin 16) ≠ ⟨13, by decide⟩),
      Function.update_of_ne (by decide : (⟨7, by decide⟩ : Fin 16) ≠ ⟨14, by decide⟩),
      Function.update_of_ne (by decide : (⟨8, by decide⟩ : Fin 16) ≠ ⟨13, by decide⟩),
      Function.update_of_ne (by decide : (⟨8, by decide⟩ : Fin 16) ≠ ⟨14, by decide⟩),
      Function.update_of_ne (by decide : (⟨9, by decide⟩ : Fin 16) ≠ ⟨13, by decide⟩),
      Function.update_of_ne (by decide : (⟨9, by decide⟩ : Fin 16) ≠ ⟨14, by decide⟩),
      Function.update_of_ne (by decide : (⟨10, by decide⟩ : Fin 16) ≠ ⟨13, by decide⟩),
      Function.update_of_ne (by decide : (⟨10, by decide⟩ : Fin 16) ≠ ⟨14, by decide⟩),
      Function.update_of_ne (by decide : (⟨11, by decide⟩ : Fin 16) ≠ ⟨13, by decide⟩),
      Function.update_of_ne (by decide : (⟨11, by decide⟩ : Fin 16) ≠ ⟨14, by decide⟩),
      Function.update_of_ne (by decide : (⟨12, by decide⟩ : Fin 16) ≠ ⟨13, by decide⟩),
      Function.update_of_ne (by decide : (⟨12, by decide⟩ : Fin 16) ≠ ⟨14, by decide⟩),
      Function.update_of_ne (by decide : (⟨13, by decide⟩ : Fin 16) ≠ ⟨14, by decide⟩),
      hr1_eq.1, hr1_eq.2.1, hr1_eq.2.2.1, hr1_eq.2.2.2.1, hr1_eq.2.2.2.2.1,
      hr1_eq.2.2.2.2.2.1, hr1_eq.2.2.2.2.2.2.1, hr1_eq.2.2.2.2.2.2.2.1]
    by_cases hk2W : k < 2 * W
    · simp only [hk2W, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      have hbr : bitRevNat (k + 1) b 0 = bitRev (k + 1) b := bitRevNat_eq_bitRevAux (k + 1) b 0
      have hpc : popcountNat (a &&& bitRev (k + 1) b) = popcount (a &&& bitRev (k + 1) b) :=
        popcountNat_eq_popcount _
      have hlr : Nat.log2 (bitRev (k + 1) b) ≤ 2 * W := by
        apply log2_le_of_lt_pow
        have hbit : ∀ i, 2 * W ≤ i → (bitRev (k + 1) b).testBit i = false := by
          intro i hi; rw [bitRev_testBit]; simp [show ¬(i < k + 1) by omega]
        by_contra hge
        have hpos : 0 < 2 ^ (2 * W) := Nat.two_pow_pos _
        have hne : bitRev (k + 1) b ≠ 0 := by omega
        have hlog : 2 * W ≤ Nat.log2 (bitRev (k + 1) b) := by
          rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by decide) (by omega)
        have ht := Nat.testBit_log2 hne
        rw [hbit _ hlog] at ht; cases ht
      have hland : Nat.log2 (a &&& bitRev (k + 1) b) ≤ W := (log2_and_le_left _ _).trans hla
      rw [hbr, hpc]
      simp only [Function.update_apply, Fin.mk.injEq, show (3 : ℕ) ≠ 13 by decide, show (3 : ℕ) ≠ 14 by decide,
        show (9 : ℕ) ≠ 13 by decide, show (9 : ℕ) ≠ 14 by decide,
        show (10 : ℕ) ≠ 13 by decide, show (10 : ℕ) ≠ 14 by decide,
        show (11 : ℕ) ≠ 13 by decide, show (11 : ℕ) ≠ 14 by decide,
        show (12 : ℕ) ≠ 13 by decide, show (12 : ℕ) ≠ 14 by decide, ↓reduceIte,
        hr1_eq.1, hr1_eq.2.2.2.1, hr1_eq.2.2.2.2.1, hr1_eq.2.2.2.2.2.1, hr1_eq.2.2.2.2.2.2.1]
      refine ⟨trivial, trivial, trivial, trivial, trivial, by simp [colSum, hk2W], by omega⟩
    · simp only [hk2W, ↓reduceIte, ne_eq, not_true_eq_false]
      simp only [Function.update_apply, Fin.mk.injEq, show (3 : ℕ) ≠ 13 by decide,
        show (9 : ℕ) ≠ 13 by decide, show (10 : ℕ) ≠ 13 by decide,
        show (11 : ℕ) ≠ 13 by decide, show (12 : ℕ) ≠ 13 by decide, ↓reduceIte,
        hr1_eq.1, hr1_eq.2.2.2.1, hr1_eq.2.2.2.2.1, hr1_eq.2.2.2.2.2.1, hr1_eq.2.2.2.2.2.2.1]
      refine ⟨trivial, trivial, trivial, trivial, trivial, by simp [colSum, hk2W], by omega⟩
  obtain ⟨hr2W, hr2C, hr2K, hr2In, hr2Out, hr2Col, hc2⟩ := hr2_eq
  -- Stage 3: remaining part is completely loop-free!
  set b3 := b2 + (s2.compile b2).length
  set s3 : SProg 16 :=
    .seq (.instr (.lt ⟨2, by decide⟩ ⟨10, by decide⟩ ⟨3, by decide⟩))
    (.seq (.ite ⟨2, by decide⟩
        (SProg.instrs [.shr ⟨15, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩,
          .lsb ⟨15, by decide⟩ ⟨15, by decide⟩])
        (.instr (.loadConst ⟨15, by decide⟩ 0)))
    (.seq (SProg.instrs [
        .lt ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨11, by decide⟩,
        .lt ⟨14, by decide⟩ ⟨3, by decide⟩ ⟨12, by decide⟩,
        .bitOr ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨14, by decide⟩
      ])
      (.ite ⟨2, by decide⟩
        (.instr (.loadConst ⟨0, by decide⟩ 0))
        (SProg.instrs [
          .add ⟨13, by decide⟩ ⟨13, by decide⟩ ⟨11, by decide⟩,
          .shl1 ⟨12, by decide⟩ ⟨12, by decide⟩,
          .add ⟨15, by decide⟩ ⟨15, by decide⟩ ⟨12, by decide⟩,
          .eq ⟨0, by decide⟩ ⟨13, by decide⟩ ⟨15, by decide⟩
        ]))))
  have hs3_sl : s3.isSL = true := by decide
  have hs3_slice : SliceAt M b3 (s3.compile b3) := hslice2.append_right
  have hs3_run := srun_evalSL (M := M) s3 hs3_sl hs3_slice r2
  have hbitC_eq : (if k < W then (c >>> k) % 2 else 0) = ((c >>> k) &&& 1) := by
    rw [Nat.and_one_is_mod]
    by_cases hkW' : k < W
    · rw [if_pos hkW']
    · rw [if_neg hkW', Nat.shiftRight_eq_div_pow]
      have hlt : c < 2 ^ k := lt_of_lt_of_le hcW (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt]
  refine ⟨(s3.evalSL r2).1, c1 + (c2 + (s3.evalSL r2).2),
    srun_seq hs1_run (srun_seq hs2_eval hs3_run), ?_, ?_⟩
  · simp +decide only [s3, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      Function.update_apply, Fin.mk.injEq, hr2W, hr2C, hr2K, hr2In, hr2Out, hr2Col]
    by_cases hkW' : k < W <;> by_cases hIn : W < gIn <;> by_cases hOut : W < gOut
    all_goals simp +decide only [hkW', hIn, hOut, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
      not_true_eq_false, Function.update_apply, Fin.mk.injEq, hr2W, hr2C, hr2K, hr2In, hr2Out, hr2Col]
    all_goals first
      | (intro _ _; dsimp only [gIn, gOut, p] at hIn hOut; omega)
      | (have : ¬ (gIn ≤ W ∧ gOut ≤ W ∧ colSum W a b k + gIn = ((c >>> k) &&& 1) + 2 * gOut) := by omega
         simp [this]; try (intro _ _; dsimp only [gIn, gOut, p] at hIn hOut; omega))
      | (have h1 : (if k < W then (c >>> k) % 2 else 0) = ((c >>> k) &&& 1) := hbitC_eq
         simp only [hkW', ↓reduceIte] at h1
         rw [← h1]
         have : gIn ≤ W ∧ gOut ≤ W := by omega
         dsimp only [a, b, c, k, gIn, gOut, p] at this ⊢
         simp [this])
  · have hlk : Nat.log2 k ≤ W := log2_le_of_lt_pow hkW
    have hlc : Nat.log2 c ≤ W := log2_le_of_lt_pow hcW
    have hlShrC : Nat.log2 (c >>> k) ≤ W := (log2_shr_le c k).trans hlc
    have hlIn : Nat.log2 gIn ≤ W := log2_le_of_lt_pow hgInW
    have hlOut : Nat.log2 gOut ≤ W := log2_le_of_lt_pow hgOutW
    have hlCol : Nat.log2 (colSum W a b k) ≤ W :=
      log2_le_of_lt_pow (lt_of_le_of_lt (colSum_le_W haW) (satW_lt_two_pow W))
    have hlColIn : Nat.log2 (colSum W a b k + gIn) ≤ W + 2 := by
      have := log2_add_le (colSum W a b k) gIn; omega
    have hl2Out : Nat.log2 (2 * gOut) ≤ W + 1 := by
      have : 2 * gOut < 2 ^ (W + 1) := by rw [pow_succ']; omega
      exact log2_le_of_lt_pow this
    have hlBit : ∀ x, x ≤ 1 → Nat.log2 x = 0 := fun x hx => by
      match x with | 0 => decide | 1 => decide | _ + 2 => omega
    have hlRhs : ∀ x, x ≤ 1 → Nat.log2 (x + 2 * gOut) ≤ W + 3 := fun x hx => by
      have := log2_add_le x (2 * gOut); have := hlBit x hx; omega
    have h0l : Nat.log2 0 = 0 := by decide
    have h1l : Nat.log2 1 = 0 := by decide
    have hite1 : Nat.log2 (if W < gIn then 1 else 0) = 0 := log2_ite_01 _
    have hite2 : Nat.log2 (if W < gOut then 1 else 0) = 0 := log2_ite_01 _
    simp +decide only [s3, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_apply, Fin.mk.injEq, hr2W, hr2C, hr2K, hr2In, hr2Out, hr2Col]
    have hmodle : (c >>> k) % 2 ≤ 1 := by omega
    have hlr1 := hlRhs ((c >>> k) % 2) hmodle
    have hlr0 := hlRhs 0 (by omega)
    have hlb1 := hlBit ((c >>> k) % 2) hmodle
    have hc1_le := hr1_eq.2.2.2.2.2.2.2.2
    by_cases hkW' : k < W <;> by_cases hIn : W < gIn <;> by_cases hOut : W < gOut <;>
      simp +decide only [hkW', hIn, hOut, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
        not_true_eq_false, Function.update_apply, Fin.mk.injEq, hr2W, hr2C, hr2K, hr2In, hr2Out, hr2Col,
        h0l, h1l, hlb1, Nat.or_zero, Nat.zero_or, Nat.or_self] <;>
      omega

theorem satKindTag_uniform (N : ℕ) (g : Fin (satCircuit N).size) :
    satKindTagMachine.ComputesWithin N g.val 0 ((satCircuit N).kind g).tag (logSpaceBound 2000 N) := by
  let r0 : Fin 16 → ℕ := initRegs 16 N g.val 0
  have hSlice0 : SliceAt satKindTagMachine 0 (satKindTagProg.compile 0) :=
    SliceAt.of_toMachine (by decide) satKindTagProg
  have hW_le := satW_le_three_L N
  have hlg := log2_gate_le g
  have hgt_lt : gateTag (satW N) g.val < 26 := gateTag_lt g.isLt
  have hlTag : Nat.log2 (gateTag (satW N) g.val) ≤ 5 :=
    log2_le_of_lt_pow (by omega : gateTag (satW N) g.val < 2 ^ 5)
  -- Step 1: progComputeWP14
  set p1 : SProg 16 := progComputeWP14 ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩
  have hp1_run := srun_evalSL (M := satKindTagMachine) p1 (by decide) hSlice0.append_left r0
  have hp1 := progComputeWP14_eval (r0 := ⟨0, by decide⟩) (rW := ⟨3, by decide⟩)
    (rP14 := ⟨4, by decide⟩) (rTmp := ⟨2, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r0
  set r1 : Fin 16 → ℕ := (p1.evalSL r0).1
  set c1 := (p1.evalSL r0).2
  have hr1_0 : r1 ⟨0, by decide⟩ = N := hp1.2.2.1 ⟨0, by decide⟩ (by decide) (by decide) (by decide)
  have hr1_1 : r1 ⟨1, by decide⟩ = g.val := hp1.2.2.1 ⟨1, by decide⟩ (by decide) (by decide) (by decide)
  have hr1_W : r1 ⟨3, by decide⟩ = satW N := hp1.1
  have hr1_P : r1 ⟨4, by decide⟩ = satPayBits (satW N) := hp1.2.1
  have hc1 : c1 ≤ 30 * (Nat.clog 2 (N + 2) + 1) := hp1.2.2.2
  -- Step 2: extract tag & check tag == 2
  have hSlice2 := hSlice0.append_right
  set p2 : SProg 16 := SProg.instrs [
      .shr ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩,
      .loadConst ⟨2, by decide⟩ 2,
      .eq ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩
    ]
  have hp2_run := srun_evalSL (M := satKindTagMachine) p2 (by decide) hSlice2.append_left r1
  set r2 : Fin 16 → ℕ := (p2.evalSL r1).1
  set c2 := (p2.evalSL r1).2
  have hr2_0 : r2 ⟨0, by decide⟩ = N := by
    simp only [r2, p2, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr1_0]
  have hr2_1 : r2 ⟨1, by decide⟩ = g.val := by
    simp only [r2, p2, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr1_1]
  have hr2_W : r2 ⟨3, by decide⟩ = satW N := by
    simp only [r2, p2, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr1_W]
  have hr2_tag : r2 ⟨5, by decide⟩ = gateTag (satW N) g.val := by
    simp only [r2, p2, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self, hr1_1, hr1_P]; rfl
  have hr2_eq2 : r2 ⟨2, by decide⟩ = (if gateTag (satW N) g.val = 2 then 1 else 0) := by
    simp only [r2, p2, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      Function.update_self, Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩)]
    rw [hr1_1, hr1_P]; rfl
  have hc2 : c2 ≤ 30 * satW N + 25 := by
    simp only [c2, p2, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
      DLogInstr.cost, Function.update_self,
      Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩)]
    rw [hr1_1, hr1_P]
    have h2l : Nat.log2 2 = 1 := by decide
    change satPayBits (satW N) + Nat.log2 g.val + 1 + (Nat.log2 2 + 1 + (max (Nat.log2 (gateTag (satW N) g.val)) (Nat.log2 2) + 1)) ≤ 30 * satW N + 25
    unfold satPayBits; omega
  -- Step 3: dispatch
  have hSlice3 := hSlice2.append_right
  by_cases ht2 : gateTag (satW N) g.val = 2
  · have hcond : r2 ⟨2, by decide⟩ ≠ 0 := by rw [hr2_eq2, if_pos ht2]; decide
    have hr2_2_log : Nat.log2 (r2 ⟨2, by decide⟩) = 0 := by rw [hr2_eq2, if_pos ht2]; decide
    set pThen : SProg 16 := .seq (SProg.instrs [
        .loadConst ⟨2, by decide⟩ 1,
        .shl ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
        .dec ⟨6, by decide⟩,
        .bitAnd ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩,
        .lt ⟨2, by decide⟩ ⟨6, by decide⟩ ⟨0, by decide⟩
      ])
      (.ite ⟨2, by decide⟩ (.instr (.loadConst ⟨0, by decide⟩ 2))
        (.instr (.loadConst ⟨0, by decide⟩ 0)))
    have hthen_run := srun_evalSL (M := satKindTagMachine) pThen (by decide) (slice_ite_then hSlice3) r2
    have hthen_spec : (pThen.evalSL r2).1 ⟨0, by decide⟩ = (if g.val &&& ((1 <<< satW N) - 1) < N then 2 else 0) ∧
        (pThen.evalSL r2).2 ≤ 30 * satW N + 40 := by
      have hlMask : Nat.log2 ((1 <<< satW N) - 1) ≤ satW N :=
        log2_le_of_lt_pow (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
      have hlShl1W : Nat.log2 (1 <<< satW N) = satW N := log2_one_shl (satW N)
      have hlG0 : Nat.log2 (g.val &&& ((1 <<< satW N) - 1)) ≤ satW N :=
        (log2_and_le_right _ _).trans hlMask
      have hlN : Nat.log2 N ≤ satW N := log2_le_of_lt_pow (lt_two_pow_satW (Nat.lt_succ_self N))
      have h0l : Nat.log2 0 = 0 := by decide
      have h1l : Nat.log2 1 = 0 := by decide
      have h2l : Nat.log2 2 = 1 := by decide
      simp only [pThen, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
        DLogInstr.cost, Function.update_self,
        Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 16) ≠ ⟨6, by decide⟩),
        Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 16) ≠ ⟨6, by decide⟩),
        Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩),
        hr2_0, hr2_1, hr2_W]
      by_cases hlt : g.val &&& ((1 <<< satW N) - 1) < N <;> simp [hlt] <;> omega
    apply toMachine_computesWithin (by decide) satKindTagProg
      (srun_seq hp1_run (srun_seq hp2_run (srun_ite_true hSlice3 hcond hthen_run)))
    · rw [hthen_spec.1, satCircuit_kind]; unfold satKind; dsimp only; rw [ht2, getField_gatePay_zero]
      by_cases hlt : g.val &&& ((1 <<< satW N) - 1) < N <;> simp [hlt, GateKind.tag]
    · have := hthen_spec.2; unfold logSpaceBound; omega
  · have hcond2 : r2 ⟨2, by decide⟩ = 0 := by rw [hr2_eq2, if_neg ht2]
    have hSliceElse := slice_ite_else hSlice3
    set pChk3 : SProg 16 := SProg.instrs [.loadConst ⟨2, by decide⟩ 3, .eq ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩]
    have hchk3_run := srun_evalSL (M := satKindTagMachine) pChk3 (by decide) hSliceElse.append_left r2
    set r3 : Fin 16 → ℕ := (pChk3.evalSL r2).1
    set c3 := (pChk3.evalSL r2).2
    have hr3_1 : r3 ⟨1, by decide⟩ = g.val := by
      simp only [r3, pChk3, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr2_1]
    have hr3_W : r3 ⟨3, by decide⟩ = satW N := by
      simp only [r3, pChk3, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr2_W]
    have hr3_tag : r3 ⟨5, by decide⟩ = gateTag (satW N) g.val := by
      simp only [r3, pChk3, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr2_tag]
    have hr3_eq3 : r3 ⟨2, by decide⟩ = (if gateTag (satW N) g.val = 3 then 1 else 0) := by
      simp only [r3, pChk3, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
        Function.update_self, Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩)]
      rw [hr2_tag]
    have hc3 : c3 ≤ 15 := by
      simp only [c3, pChk3, SProg.evalSL, SProg.instrs, SProg.seqList, List.map, execNonCtrl,
        DLogInstr.cost, Function.update_self,
        Function.update_of_ne (by decide : (⟨5, by decide⟩ : Fin 16) ≠ ⟨2, by decide⟩)]
      rw [hr2_tag]
      have h3l : Nat.log2 3 = 1 := by decide
      omega
    have hSlice3b := hSliceElse.append_right
    by_cases ht3 : gateTag (satW N) g.val = 3
    · have hcond3 : r3 ⟨2, by decide⟩ ≠ 0 := by rw [hr3_eq3, if_pos ht3]; decide
      have hr3_2_log : Nat.log2 (r3 ⟨2, by decide⟩) = 0 := by rw [hr3_eq3, if_pos ht3]; decide
      obtain ⟨r4, c4, hr4_run, hr4_out, hc4⟩ :=
        progKindTag3_run N g r3 hr3_1 hr3_W (slice_ite_then hSlice3b)
      apply toMachine_computesWithin (by decide) satKindTagProg
        (srun_seq hp1_run (srun_seq hp2_run (srun_ite_false hSlice3 hcond2
          (srun_seq hchk3_run (srun_ite_true hSlice3b hcond3 hr4_run)))))
      · rw [hr4_out, satCircuit_kind]; unfold satKind; dsimp only; rw [ht3]
        by_cases hP : getField (satW N) (gatePay (satW N) g.val) 4 ≤ satW N ∧
            getField (satW N) (gatePay (satW N) g.val) 5 ≤ satW N ∧
            colSum (satW N) (getField (satW N) (gatePay (satW N) g.val) 0)
              (getField (satW N) (gatePay (satW N) g.val) 1)
              (getField (satW N) (gatePay (satW N) g.val) 3) +
              getField (satW N) (gatePay (satW N) g.val) 4 =
            ((getField (satW N) (gatePay (satW N) g.val) 2 >>>
              getField (satW N) (gatePay (satW N) g.val) 3) &&& 1) +
              2 * getField (satW N) (gatePay (satW N) g.val) 5
        · rw [if_pos hP, decide_eq_true hP]; rfl
        · rw [if_neg hP, decide_eq_false hP]; rfl
      · unfold logSpaceBound; omega
    · have hcond3 : r3 ⟨2, by decide⟩ = 0 := by rw [hr3_eq3, if_neg ht3]
      set pLk : SProg 16 := progLookup ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 0 satKindTagTable
      have hlk_run := srun_evalSL (M := satKindTagMachine) pLk (progLookup_isSL _ _ _ _ _) (slice_ite_else hSlice3b) r3
      have hlk := progLookup_eval (rKey := ⟨5, by decide⟩) (rOut := ⟨0, by decide⟩)
        (rTmp := ⟨2, by decide⟩) (by decide) (by decide) (by decide) 0 satKindTagTable r3
        (by rw [hr3_tag]; exact hlTag) (by decide) (by decide)
      apply toMachine_computesWithin (by decide) satKindTagProg
        (srun_seq hp1_run (srun_seq hp2_run (srun_ite_false hSlice3 hcond2
          (srun_seq hchk3_run (srun_ite_false hSlice3b hcond3 hlk_run)))))
      · rw [hlk.1, hr3_tag]
        exact satKindTagTable_eq _ hgt_lt ht2 ht3 N g rfl
      · have hc4 : (pLk.evalSL r3).2 ≤ 25 * (satKindTagTable.length + 1) := hlk.2
        have hlen : satKindTagTable.length = 24 := rfl
        have hLpos := clog2_pos N
        unfold logSpaceBound; omega


end Mathproof.FortnowGrochow
