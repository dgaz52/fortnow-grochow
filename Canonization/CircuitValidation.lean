module

public import Canonization.CircuitArithmetic

@[expose] public section

set_option maxHeartbeats 1500000
namespace Mathproof.FortnowGrochow

theorem satWire_eq_7 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 7) :
    satWire N hVal gVal =
      if 1 ≤ getField (satW N) (gatePay (satW N) gVal) 1 ∧
         2 * getField (satW N) (gatePay (satW N) gVal) 0 + getField (satW N) (gatePay (satW N) gVal) 1 + 3 ≤ N then
        decide ((gateTag (satW N) hVal = 2 ∧ gatePay (satW N) hVal >>> satW N = 0 ∧
            ((1 ≤ getField (satW N) (gatePay (satW N) hVal) 0 ∧ getField (satW N) (gatePay (satW N) hVal) 0 ≤ getField (satW N) (gatePay (satW N) gVal) 0) ∨
             (2 * getField (satW N) (gatePay (satW N) gVal) 0 + 2 ≤ getField (satW N) (gatePay (satW N) hVal) 0 ∧
              getField (satW N) (gatePay (satW N) hVal) 0 ≤ 2 * getField (satW N) (gatePay (satW N) gVal) 0 + getField (satW N) (gatePay (satW N) gVal) 1 + 1))) ∨
          (gateTag (satW N) hVal = 4 ∧ gatePay (satW N) hVal >>> satW N = 0 ∧
            (getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 + 1 ∨
             getField (satW N) (gatePay (satW N) hVal) 0 = 2 * getField (satW N) (gatePay (satW N) gVal) 0 + getField (satW N) (gatePay (satW N) gVal) 1 + 2)))
      else decide (gateTag (satW N) hVal = 0 ∧ gatePay (satW N) hVal = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_8 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 8) :
    satWire N hVal gVal =
      decide (gateTag (satW N) hVal = 4 ∧ gatePay (satW N) hVal >>> satW N = 0 ∧
        2 * getField (satW N) (gatePay (satW N) gVal) 0 + getField (satW N) (gatePay (satW N) gVal) 1 + 3 ≤
          getField (satW N) (gatePay (satW N) hVal) 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 0 < N) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_9 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 9) :
    satWire N hVal gVal =
      if 1 ≤ getField (satW N) (gatePay (satW N) gVal) 1 ∧
         getField (satW N) (gatePay (satW N) gVal) 1 < getField (satW N) (gatePay (satW N) gVal) 0 ∧
         2 * getField (satW N) (gatePay (satW N) gVal) 0 + 2 ≤ N then
        decide ((gateTag (satW N) hVal = 2 ∧ gatePay (satW N) hVal >>> satW N = 0 ∧
            getField (satW N) (gatePay (satW N) gVal) 0 + 2 ≤ getField (satW N) (gatePay (satW N) hVal) 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 < getField (satW N) (gatePay (satW N) gVal) 0 + 2 + getField (satW N) (gatePay (satW N) gVal) 1) ∨
          (gateTag (satW N) hVal = 4 ∧ gatePay (satW N) hVal >>> satW N = 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 + 2 + getField (satW N) (gatePay (satW N) gVal) 1))
      else decide (gateTag (satW N) hVal = 0 ∧ gatePay (satW N) hVal = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_10 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 10) :
    satWire N hVal gVal =
      let W := satW N; let gPay := gatePay W gVal
      let g0 := getField W gPay 0; let g1 := getField W gPay 1; let g2 := getField W gPay 2
      let g3 := getField W gPay 3; let g4 := getField W gPay 4; let g5 := getField W gPay 5
      let r := g4 / 2; let s := g4 % 2
      let posTail := 2 * g0 + g1 + 3
      let posLit := g0 + 2 + (g2 + 1) + g3 + r * (g2 + 1)
      let hTag := gateTag W hVal; let hPay := gatePay W hVal; let h0 := getField W hPay 0
      if 1 ≤ g1 ∧ posTail ≤ N ∧ 1 ≤ g2 ∧ g2 < g0 ∧ g4 < 6 ∧
          g3 + 3 * (g2 + 1) ≤ g0 - (g2 + 1) ∧ g5 < N - posTail ∧
          (W ≤ g2 ∨ g5 >>> g2 = 0) then
        decide (hPay >>> W = 0 ∧
          ((hTag = 2 ∧ ((s = 1 ∧ (h0 = posLit ∨ h0 = posTail + g5)) ∨
              (posLit + 1 ≤ h0 ∧ h0 ≤ posLit + g2 ∧
                let bitPos := g2 - 1 - (h0 - (posLit + 1))
                bitPos < W ∧ ((g5 >>> bitPos) &&& 1) = 1))) ∨
           (hTag = 4 ∧ ((s = 0 ∧ (h0 = posLit ∨ h0 = posTail + g5)) ∨
              (posLit + 1 ≤ h0 ∧ h0 ≤ posLit + g2 ∧
                let bitPos := g2 - 1 - (h0 - (posLit + 1))
                (W ≤ bitPos ∨ ((g5 >>> bitPos) &&& 1) = 0))))))
      else decide (hTag = 0 ∧ hPay = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_12 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 12) :
    satWire N hVal gVal =
      decide (gateTag (satW N) hVal = 10 ∧ gatePay (satW N) hVal >>> (6 * satW N) = 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1 ∧
        getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 2 ∧
        getField (satW N) (gatePay (satW N) hVal) 3 = getField (satW N) (gatePay (satW N) gVal) 3) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_13 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 13) :
    satWire N hVal gVal =
      if 1 ≤ getField (satW N) (gatePay (satW N) gVal) 1 ∧
         2 * getField (satW N) (gatePay (satW N) gVal) 0 + getField (satW N) (gatePay (satW N) gVal) 1 + 3 ≤ N ∧
         N - (2 * getField (satW N) (gatePay (satW N) gVal) 0 + getField (satW N) (gatePay (satW N) gVal) 1 + 3) =
           satPadLen (getField (satW N) (gatePay (satW N) gVal) 0) (getField (satW N) (gatePay (satW N) gVal) 1) then
        decide ((gateTag (satW N) hVal = 4 ∧ gatePay (satW N) hVal = 0) ∨
          (gateTag (satW N) hVal = 7 ∧ gatePay (satW N) hVal >>> (2 * satW N) = 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1) ∨
          (gateTag (satW N) hVal = 8 ∧ gatePay (satW N) hVal >>> (2 * satW N) = 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1))
      else decide (gateTag (satW N) hVal = 0 ∧ gatePay (satW N) hVal = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_17 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 17) :
    satWire N hVal gVal =
      decide ((gateTag (satW N) hVal = 15 ∧ gatePay (satW N) hVal >>> (3 * satW N) = 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 0 = 3 * (getField (satW N) (gatePay (satW N) gVal) 2 + 1) ∧
          getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 3 ∧
          getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 4) ∨
        (gateTag (satW N) hVal = 12 ∧ gatePay (satW N) hVal >>> (4 * satW N) = 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1 ∧
          getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 2 ∧
          getField (satW N) (gatePay (satW N) hVal) 3 = getField (satW N) (gatePay (satW N) gVal) 4)) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_18 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 18) :
    satWire N hVal gVal =
      let W := satW N; let gPay := gatePay W gVal
      let g0 := getField W gPay 0; let g1 := getField W gPay 1; let g2 := getField W gPay 2
      let hTag := gateTag W hVal; let hPay := gatePay W hVal
      let h0 := getField W hPay 0; let h1 := getField W hPay 1; let h2 := getField W hPay 2
      let h3 := getField W hPay 3; let h4 := getField W hPay 4
      if 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ N - (2 * g0 + g1 + 3) ≤ g0 ∧ 1 ≤ g2 ∧ g2 < g0 then
        decide ((hTag = 2 ∧ hPay = 0) ∨
          (hTag = 7 ∧ hPay >>> (2 * W) = 0 ∧ h0 = g0 ∧ h1 = g1) ∨
          (hTag = 9 ∧ hPay >>> (2 * W) = 0 ∧ h0 = g0 ∧ h1 = g2) ∨
          (hTag = 16 ∧ hPay >>> (2 * W) = 0 ∧ h0 = 3 * (g2 + 1) ∧ h1 = g0 - (g2 + 1)) ∨
          (hTag = 17 ∧ hPay >>> (5 * W) = 0 ∧ h0 = g0 ∧ h1 = g1 ∧ h2 = g2 ∧
            h3 < g0 ∧ h4 < g0 - (g2 + 1)))
      else decide (hTag = 0 ∧ hPay = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_19 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 19) :
    satWire N hVal gVal =
      decide ((gateTag (satW N) hVal = 13 ∧ gatePay (satW N) hVal >>> (2 * satW N) = 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1) ∨
        (gateTag (satW N) hVal = 18 ∧ gatePay (satW N) hVal >>> (3 * satW N) = 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1)) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_20 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 20) :
    satWire N hVal gVal =
      decide (gateTag (satW N) hVal = 19 ∧ gatePay (satW N) hVal >>> (2 * satW N) = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_21 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 21) :
    satWire N hVal gVal =
      if 1 ≤ getField (satW N) (gatePay (satW N) gVal) 0 ∧
         getField (satW N) (gatePay (satW N) gVal) 0 <
           2 * getField (satW N) (gatePay (satW N) gVal) 1 + getField (satW N) (gatePay (satW N) gVal) 2 + 3 ∧
         2 * getField (satW N) (gatePay (satW N) gVal) 1 + getField (satW N) (gatePay (satW N) gVal) 2 + 3 ≤ N then
        decide ((gateTag (satW N) hVal = 19 ∧ gatePay (satW N) hVal >>> (2 * satW N) = 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 1 ∧
            getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 2) ∨
          (gateTag (satW N) hVal = 2 ∧ gatePay (satW N) hVal >>> satW N = 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0))
      else decide (gateTag (satW N) hVal = 0 ∧ gatePay (satW N) hVal = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_22 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 22) :
    satWire N hVal gVal = decide (gateTag (satW N) hVal = 20 ∧ gatePay (satW N) hVal = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_23 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 23) :
    satWire N hVal gVal =
      if 1 ≤ getField (satW N) (gatePay (satW N) gVal) 0 ∧ getField (satW N) (gatePay (satW N) gVal) 0 ≤ N then
        decide ((gateTag (satW N) hVal = 22 ∧ gatePay (satW N) hVal = 0) ∨
          (gateTag (satW N) hVal = 2 ∧ gatePay (satW N) hVal >>> satW N = 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 - 1))
      else decide (gateTag (satW N) hVal = 0 ∧ gatePay (satW N) hVal = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_24 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 24) :
    satWire N hVal gVal =
      if getField (satW N) (gatePay (satW N) gVal) 0 = 0 then
        decide (gateTag (satW N) hVal = 22 ∧ gatePay (satW N) hVal = 0)
      else
        decide ((gateTag (satW N) hVal = 23 ∧ gatePay (satW N) hVal >>> satW N = 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0) ∨
          (gateTag (satW N) hVal = 21 ∧ gatePay (satW N) hVal >>> (3 * satW N) = 0 ∧
            getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0)) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_25 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 25) :
    satWire N hVal gVal =
      if getField (satW N) (gatePay (satW N) gVal) 0 = 0 then
        decide (gateTag (satW N) hVal = 1 ∧ gatePay (satW N) hVal = 0)
      else
        decide ((gateTag (satW N) hVal = 22 ∧ gatePay (satW N) hVal = 0) ∨
          (gateTag (satW N) hVal = 19 ∧ gatePay (satW N) hVal >>> (2 * satW N) = 0 ∧
            getField (satW N) (gatePay (satW N) gVal) 0 <
              2 * getField (satW N) (gatePay (satW N) hVal) 0 + getField (satW N) (gatePay (satW N) hVal) 1 + 3 ∧
            2 * getField (satW N) (gatePay (satW N) hVal) 0 + getField (satW N) (gatePay (satW N) hVal) 1 + 3 ≤ N)) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem mk_inputBit_eval {z : Bits} {i : ℕ} (hi : i < z.length)
    (hiW : i < 2 ^ satPayBits (satW z.length)) :
    (satCircuit z.length).evalGate (bitsToInput z) (mkFinGate z.length 2 i (by decide) hiW) = z[i]'hi := by
  have hlt : i < 2 ^ satW z.length := lt_two_pow_satW (by omega)
  have hf0 : getField (satW z.length) (gatePay (satW z.length) (mkFinGate z.length 2 i (by decide) hiW).val) 0 = i := by
    rw [mkFinGate_val, gatePay_mkGate hiW, getField_zero_of_lt hlt]
  have hev := eval_inputBit z.length (bitsToInput z) (mkFinGate z.length 2 i (by decide) hiW)
    (gateTag_mkGate hiW) (by rw [hf0]; exact hi)
  rw [hev]; simp only [bitsToInput, hf0]

theorem mk_notInput_eval {z : Bits} {i : ℕ} (hi : i < z.length)
    (hiW : i < 2 ^ satPayBits (satW z.length)) :
    (satCircuit z.length).evalGate (bitsToInput z) (mkFinGate z.length 4 i (by decide) hiW) = !(z[i]'hi) := by
  have hlt : i < 2 ^ satW z.length := lt_two_pow_satW (by omega)
  have hf0 : getField (satW z.length) (gatePay (satW z.length) (mkFinGate z.length 4 i (by decide) hiW).val) 0 = i := by
    rw [mkFinGate_val, gatePay_mkGate hiW, getField_zero_of_lt hlt]
  have hev := eval_notInput z.length (bitsToInput z) (mkFinGate z.length 4 i (by decide) hiW)
    (gateTag_mkGate hiW) (by rw [hf0]; exact hi)
  rw [hev]; simp only [bitsToInput, hf0]

theorem eval_hdrMatch (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 7) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      1 ≤ getField (satW z.length) (gatePay (satW z.length) g.val) 1 ∧
      ∃ x tail, x.length = getField (satW z.length) (gatePay (satW z.length) g.val) 0 ∧
        z.drop 1 = header x (getField (satW z.length) (gatePay (satW z.length) g.val) 1) ++ tail := by
  have hk : (satCircuit z.length).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  let N := z.length; set W := satW z.length; set p := gatePay W g.val
  set n := getField W p 0; set d := getField W p 1
  rw [(satCircuit N).evalGate_andGate (bitsToInput z) hk]
  constructor
  · intro hall
    by_cases hbd : 1 ≤ d ∧ 2 * n + d + 3 ≤ N
    · refine ⟨hbd.1, (parseHeader_bit_iff z n d hbd.1).mpr ⟨hbd.2, ?_, ?_, ?_, ?_⟩⟩
      · intro i hi1 hin
        have hiN : i < N := by omega
        have hiW : i < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : i < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        let h := mkFinGate N 2 i (by decide) hiP
        have hw : (satCircuit N).wire h g = true := by
          change satWire N h.val g.val = true
          rw [satWire_eq_7 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP]
          left; exact ⟨rfl, shr_W_eq_zero hiW, by rw [getField_zero_of_lt hiW]; left; exact ⟨hi1, hin⟩⟩
        have hev := hall h hw
        rw [mk_inputBit_eval hiN] at hev
        rw [List.getElem?_eq_getElem hiN, hev]
      · have hiN : n + 1 < N := by omega
        have hiW : n + 1 < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : n + 1 < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        let h := mkFinGate N 4 (n + 1) (by decide) hiP
        have hw : (satCircuit N).wire h g = true := by
          change satWire N h.val g.val = true
          rw [satWire_eq_7 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP]
          right; exact ⟨rfl, shr_W_eq_zero hiW, by rw [getField_zero_of_lt hiW]; left; rfl⟩
        have hev := hall h hw
        rw [mk_notInput_eval hiN, Bool.not_eq_true'] at hev
        rw [List.getElem?_eq_getElem hiN, hev]
      · intro i hi1 hi2
        have hiN : i < N := by omega
        have hiW : i < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : i < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        let h := mkFinGate N 2 i (by decide) hiP
        have hw : (satCircuit N).wire h g = true := by
          change satWire N h.val g.val = true
          rw [satWire_eq_7 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP]
          left; exact ⟨rfl, shr_W_eq_zero hiW, by rw [getField_zero_of_lt hiW]; right; exact ⟨hi1, hi2⟩⟩
        have hev := hall h hw
        rw [mk_inputBit_eval hiN] at hev
        rw [List.getElem?_eq_getElem hiN, hev]
      · have hiN : 2 * n + d + 2 < N := by omega
        have hiW : 2 * n + d + 2 < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : 2 * n + d + 2 < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        let h := mkFinGate N 4 (2 * n + d + 2) (by decide) hiP
        have hw : (satCircuit N).wire h g = true := by
          change satWire N h.val g.val = true
          rw [satWire_eq_7 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP]
          right; exact ⟨rfl, shr_W_eq_zero hiW, by rw [getField_zero_of_lt hiW]; right; rfl⟩
        have hev := hall h hw
        rw [mk_notInput_eval hiN, Bool.not_eq_true'] at hev
        rw [List.getElem?_eq_getElem hiN, hev]
    · let h0 := mkFinGate N 0 0 (by decide) (Nat.two_pow_pos _)
      have hw : (satCircuit N).wire h0 g = true := by
        change satWire N h0.val g.val = true
        rw [satWire_eq_7 ht, if_neg hbd, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hw
      rw [eval_constFalse N _ h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨hd1, hex⟩ h hwire
    obtain ⟨hlen, h1, h2, h3, h4⟩ := (parseHeader_bit_iff z n d hd1).mp hex
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_7 ht, if_pos ⟨hd1, hlen⟩, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, (⟨hi1, hin⟩ | ⟨hi1, hi2⟩)⟩ | ⟨hht, _, (heq | heq)⟩
    · have hiN : getField W (gatePay W h.val) 0 < N := by dsimp only [n, d, p, W] at *; omega
      rw [eval_inputBit N _ h hht hiN]; dsimp [bitsToInput]
      have hg := h1 _ hi1 hin; rw [List.getElem?_eq_getElem hiN] at hg; exact Option.some.inj hg
    · have hiN : getField W (gatePay W h.val) 0 < N := by dsimp only [n, d, p, W] at *; omega
      rw [eval_inputBit N _ h hht hiN]; dsimp [bitsToInput]
      have hg := h3 _ hi1 hi2; rw [List.getElem?_eq_getElem hiN] at hg; exact Option.some.inj hg
    · have hiN : getField W (gatePay W h.val) 0 < N := by dsimp only [n, d, p, W] at *; omega
      rw [eval_notInput N _ h hht hiN, Bool.not_eq_true']; dsimp [bitsToInput]
      have hg := h2; rw [← heq, List.getElem?_eq_getElem hiN] at hg; exact Option.some.inj hg
    · have hiN : getField W (gatePay W h.val) 0 < N := by dsimp only [n, d, p, W] at *; omega
      rw [eval_notInput N _ h hht hiN, Bool.not_eq_true']; dsimp [bitsToInput]
      have hg := h4; rw [← heq, List.getElem?_eq_getElem hiN] at hg; exact Option.some.inj hg

theorem eval_allZeroTail (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 8) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      isAllZero (z.drop (2 * getField (satW z.length) (gatePay (satW z.length) g.val) 0 +
        getField (satW z.length) (gatePay (satW z.length) g.val) 1 + 3)) = true := by
  have hk : (satCircuit z.length).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  let N := z.length; set W := satW z.length; set p := gatePay W g.val
  set n := getField W p 0; set d := getField W p 1
  set posTail := 2 * n + d + 3
  rw [(satCircuit N).evalGate_andGate (bitsToInput z) hk]
  have hzero_iff : isAllZero (z.drop posTail) = true ↔ ∀ i, posTail ≤ i → (hi : i < N) → z[i] = false := by
    unfold isAllZero
    rw [List.all_eq_true]
    constructor
    · intro hall i hge hi
      have hmem : z[i] ∈ z.drop posTail := by
        have hlt : i - posTail < (z.drop posTail).length := by simp; omega
        have heq : (z.drop posTail)[i - posTail]'hlt = z[i] := by
          simp only [List.getElem_drop]; congr 1; omega
        rw [← heq]; exact List.getElem_mem hlt
      have hb := hall _ hmem
      simpa using hb
    · intro hall b hb
      rw [List.mem_iff_getElem] at hb
      rcases hb with ⟨k, hk, rfl⟩
      simp only [List.length_drop] at hk
      simp only [List.getElem_drop, Bool.not_eq_true']
      exact hall (posTail + k) (by omega) (by omega)
  rw [hzero_iff]
  constructor
  · intro hall i hge hi
    have hiW : i < 2 ^ W := lt_two_pow_satW (by omega)
    have hiP : i < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
    let h := mkFinGate N 4 i (by decide) hiP
    have hw : (satCircuit N).wire h g = true := by
      change satWire N h.val g.val = true
      rw [satWire_eq_8 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP,
        getField_zero_of_lt hiW]
      exact ⟨rfl, shr_W_eq_zero hiW, hge, hi⟩
    have hev := hall h hw
    rw [mk_notInput_eval hi, Bool.not_eq_true'] at hev
    exact hev
  · intro hall h hwire
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_8 ht, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hge, hi⟩
    rw [eval_notInput N _ h hht hi, Bool.not_eq_true']
    exact hall _ hge hi

theorem eval_bHdrMatch (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 9)
    (h2n : 2 * getField (satW z.length) (gatePay (satW z.length) g.val) 0 + 2 ≤ z.length) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      1 ≤ getField (satW z.length) (gatePay (satW z.length) g.val) 1 ∧
      ∃ body, parseUnary ((z.drop (getField (satW z.length) (gatePay (satW z.length) g.val) 0 + 2)).take
        (getField (satW z.length) (gatePay (satW z.length) g.val) 0)) =
        some (getField (satW z.length) (gatePay (satW z.length) g.val) 1, body) := by
  have hk : (satCircuit z.length).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  set W := satW z.length; set p := gatePay W g.val
  set n := getField W p 0; set b := getField W p 1
  set x := (z.drop (n + 2)).take n
  have hxLen : x.length = n := by simp [x]; omega
  rw [(satCircuit z.length).evalGate_andGate (bitsToInput z) hk, parseUnary_bit_iff x b, hxLen]
  constructor
  · intro hall
    by_cases hbd : 1 ≤ b ∧ b < n ∧ 2 * n + 2 ≤ z.length
    · refine ⟨hbd.1, hbd.2.1, ?_, ?_⟩
      · intro i hi
        have hiN : n + 2 + i < z.length := by omega
        have hiW : n + 2 + i < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : n + 2 + i < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        let h := mkFinGate z.length 2 (n + 2 + i) (by decide) hiP
        have hw : (satCircuit z.length).wire h g = true := by
          change satWire z.length h.val g.val = true
          rw [satWire_eq_9 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP]
          left; refine ⟨rfl, shr_W_eq_zero hiW, ?_, ?_⟩
          · rw [getField_zero_of_lt hiW]; dsimp only [n, b, p, W] at *; omega
          · rw [getField_zero_of_lt hiW]; dsimp only [n, b, p, W] at *; omega
        have hev := hall h hw
        rw [mk_inputBit_eval hiN] at hev
        simp only [x, List.getElem?_take_of_lt (by omega : i < n), List.getElem?_drop,
          List.getElem?_eq_getElem hiN, hev]
      · have hiN : n + 2 + b < z.length := by omega
        have hiW : n + 2 + b < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : n + 2 + b < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        let h := mkFinGate z.length 4 (n + 2 + b) (by decide) hiP
        have hw : (satCircuit z.length).wire h g = true := by
          change satWire z.length h.val g.val = true
          rw [satWire_eq_9 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP]
          right; exact ⟨rfl, shr_W_eq_zero hiW, by rw [getField_zero_of_lt hiW]⟩
        have hev := hall h hw
        rw [mk_notInput_eval hiN, Bool.not_eq_true'] at hev
        simp only [x, List.getElem?_take_of_lt hbd.2.1, List.getElem?_drop,
          List.getElem?_eq_getElem hiN, hev]
    · let h0 := mkFinGate z.length 0 0 (by decide) (Nat.two_pow_pos _)
      have hw : (satCircuit z.length).wire h0 g = true := by
        change satWire z.length h0.val g.val = true
        rw [satWire_eq_9 ht, if_neg hbd, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hw
      rw [eval_constFalse z.length _ h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨hb1, hbn, hones, hzero⟩ h hwire
    change satWire z.length h.val g.val = true at hwire
    rw [satWire_eq_9 ht, if_pos ⟨hb1, hbn, h2n⟩, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hge, hlt⟩ | ⟨hht, _, heq⟩
    · have hiN : getField W (gatePay W h.val) 0 < z.length := by dsimp only [n, b, p, W] at *; omega
      rw [eval_inputBit z.length _ h hht hiN]; dsimp [bitsToInput]
      have ho := hones (getField W (gatePay W h.val) 0 - (n + 2)) (by dsimp only [n, b, p, W] at *; omega)
      simp only [x, List.getElem?_take_of_lt (by dsimp only [n, b, p, W] at *; omega : getField W (gatePay W h.val) 0 - (n + 2) < n),
        List.getElem?_drop, show n + 2 + (getField W (gatePay W h.val) 0 - (n + 2)) = getField W (gatePay W h.val) 0 by dsimp only [n, b, p, W] at *; omega,
        List.getElem?_eq_getElem hiN, Option.some.injEq] at ho
      exact ho
    · have hiN : getField W (gatePay W h.val) 0 < z.length := by dsimp only [n, b, p, W] at *; omega
      rw [eval_notInput z.length _ h hht hiN, Bool.not_eq_true']; dsimp [bitsToInput]
      have heq' : getField W (gatePay W h.val) 0 = n + 2 + b := heq
      simp only [x, List.getElem?_take_of_lt hbn, List.getElem?_drop, ← heq',
        List.getElem?_eq_getElem hiN, Option.some.injEq] at hzero
      exact hzero

theorem eval_litMatch (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 10) :
    let W := satW z.length; let p := gatePay W g.val
    let n := getField W p 0; let d := getField W p 1; let b := getField W p 2
    let pos := getField W p 3; let rs := getField W p 4; let j := getField W p 5
    let r := rs / 2; let s := (rs % 2 == 1)
    let posTail := 2 * n + d + 3
    let body := ((z.drop (n + 2)).take n).drop (b + 1)
    let w := z.drop posTail
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      1 ≤ d ∧ posTail ≤ z.length ∧ 1 ≤ b ∧ b < n ∧ rs < 6 ∧
      pos + 3 * (b + 1) ≤ n - (b + 1) ∧ j < w.length ∧
      body[pos + r * (b + 1)]? = some s ∧
      w[j]? = some s ∧
      ofBitsMSB ((body.drop (pos + r * (b + 1) + 1)).take b) = j := by
  have hk : (satCircuit z.length).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  dsimp only
  set W := satW z.length; set p := gatePay W g.val
  set n := getField W p 0; set d := getField W p 1; set b := getField W p 2
  set pos := getField W p 3; set rs := getField W p 4; set j := getField W p 5
  set r := rs / 2; set sBit := rs % 2; set s : Bool := (sBit == 1)
  set posTail := 2 * n + d + 3
  set posLit := n + 2 + (b + 1) + pos + r * (b + 1)
  set body := ((z.drop (n + 2)).take n).drop (b + 1)
  set w := z.drop posTail
  have hwLen : w.length = z.length - posTail := by simp [w]
  have hjW : j < 2 ^ W := getField_lt W p 5
  rw [(satCircuit z.length).evalGate_andGate (bitsToInput z) hk]
  have hbody_get : ∀ idx, posTail ≤ z.length → b < n → idx < n - (b + 1) →
      body[idx]? = z[n + 2 + (b + 1) + idx]? := by
    intro idx hpt hbn hidx
    simp only [body, List.getElem?_drop, List.getElem?_take_of_lt (by omega : b + 1 + idx < n)]
    congr 1; omega
  have hslice_len : ∀ (hpt : posTail ≤ z.length) (hbn : b < n) (hr : rs < 6) (hpos : pos + 3 * (b + 1) ≤ n - (b + 1)),
      ((body.drop (pos + r * (b + 1) + 1)).take b).length = b := by
    intro hpt hbn hr hpos
    have hr3 : r ≤ 2 := by dsimp [r]; omega
    have hblen : body.length = n - (b + 1) := by simp [body]; omega
    simp only [List.length_take, List.length_drop, hblen]
    have : r * (b + 1) ≤ 2 * (b + 1) := Nat.mul_le_mul_right _ hr3
    omega
  have hslice_get : ∀ (hpt : posTail ≤ z.length) (hbn : b < n) (hr : rs < 6) (hpos : pos + 3 * (b + 1) ≤ n - (b + 1))
      (off : ℕ) (hoff : off < b),
      ((body.drop (pos + r * (b + 1) + 1)).take b)[off]'(by rw [hslice_len hpt hbn hr hpos]; exact hoff) =
        z[posLit + 1 + off]'(by
          have hr3 : r ≤ 2 := by dsimp [r]; omega
          have : r * (b + 1) ≤ 2 * (b + 1) := Nat.mul_le_mul_right _ hr3
          dsimp [posLit, posTail] at *; omega) := by
    intro hpt hbn hr hpos off hoff
    have hr3 : r ≤ 2 := by dsimp [r]; omega
    have hrmul : r * (b + 1) ≤ 2 * (b + 1) := Nat.mul_le_mul_right _ hr3
    have hidxN : posLit + 1 + off < z.length := by dsimp [posLit, posTail] at *; omega
    have h1 := hbody_get (pos + r * (b + 1) + 1 + off) hpt hbn (by omega)
    have h2 : ((body.drop (pos + r * (b + 1) + 1)).take b)[off]? =
        body[pos + r * (b + 1) + 1 + off]? := by
      rw [List.getElem?_take_of_lt hoff, List.getElem?_drop]
    rw [h1, show n + 2 + (b + 1) + (pos + r * (b + 1) + 1 + off) = posLit + 1 + off by dsimp [posLit]; omega,
      List.getElem?_eq_getElem (by rw [hslice_len hpt hbn hr hpos]; exact hoff),
      List.getElem?_eq_getElem hidxN] at h2
    exact Option.some.inj h2
  constructor
  · intro hall
    by_cases hbd : 1 ≤ d ∧ posTail ≤ z.length ∧ 1 ≤ b ∧ b < n ∧ rs < 6 ∧
        pos + 3 * (b + 1) ≤ n - (b + 1) ∧ j < z.length - posTail ∧ (W ≤ b ∨ j >>> b = 0)
    · rcases hbd with ⟨hd1, hpt, hb1, hbn, hrs6, hpos, hjlt, hjhi⟩
      have hr3 : r ≤ 2 := by dsimp [r]; omega
      have hrmul : r * (b + 1) ≤ 2 * (b + 1) := Nat.mul_le_mul_right _ hr3
      have hposLitN : posLit < z.length := by dsimp [posLit, posTail] at *; omega
      have hposTailJ : posTail + j < z.length := by omega
      have hcond : 1 ≤ d ∧ posTail ≤ z.length ∧ 1 ≤ b ∧ b < n ∧ rs < 6 ∧
          pos + 3 * (b + 1) ≤ n - (b + 1) ∧ j < z.length - posTail ∧ (W ≤ b ∨ j >>> b = 0) :=
        ⟨hd1, hpt, hb1, hbn, hrs6, hpos, hjlt, hjhi⟩
      refine ⟨hd1, hpt, hb1, hbn, hrs6, hpos, by rw [hwLen]; exact hjlt, ?_, ?_, ?_⟩
      · -- body[pos + r*(b+1)]? = some s
        rw [hbody_get _ hpt hbn (by omega), show n + 2 + (b + 1) + (pos + r * (b + 1)) = posLit by dsimp [posLit]; omega,
          List.getElem?_eq_getElem hposLitN]
        have hiW : posLit < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : posLit < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        rcases Nat.mod_two_eq_zero_or_one rs with hs0 | hs1
        · let h := mkFinGate z.length 4 posLit (by decide) hiP
          have hw : (satCircuit z.length).wire h g = true := by
            change satWire z.length h.val g.val = true
            rw [satWire_eq_10 ht]; dsimp only
            rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP,
              getField_zero_of_lt hiW]
            exact ⟨shr_W_eq_zero hiW, Or.inr ⟨rfl, Or.inl ⟨hs0, Or.inl rfl⟩⟩⟩
          have hev := hall h hw
          rw [mk_notInput_eval hposLitN, Bool.not_eq_true'] at hev
          simp [s, sBit, hs0, hev]
        · let h := mkFinGate z.length 2 posLit (by decide) hiP
          have hw : (satCircuit z.length).wire h g = true := by
            change satWire z.length h.val g.val = true
            rw [satWire_eq_10 ht]; dsimp only
            rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP,
              getField_zero_of_lt hiW]
            exact ⟨shr_W_eq_zero hiW, Or.inl ⟨rfl, Or.inl ⟨hs1, Or.inl rfl⟩⟩⟩
          have hev := hall h hw
          rw [mk_inputBit_eval hposLitN] at hev
          simp [s, sBit, hs1, hev]
      · -- w[j]? = some s
        simp only [w, List.getElem?_drop, List.getElem?_eq_getElem hposTailJ]
        have hiW : posTail + j < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : posTail + j < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        rcases Nat.mod_two_eq_zero_or_one rs with hs0 | hs1
        · let h := mkFinGate z.length 4 (posTail + j) (by decide) hiP
          have hw : (satCircuit z.length).wire h g = true := by
            change satWire z.length h.val g.val = true
            rw [satWire_eq_10 ht]; dsimp only
            rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP,
              getField_zero_of_lt hiW]
            exact ⟨shr_W_eq_zero hiW, Or.inr ⟨rfl, Or.inl ⟨hs0, Or.inr rfl⟩⟩⟩
          have hev := hall h hw
          rw [mk_notInput_eval hposTailJ, Bool.not_eq_true'] at hev
          simp [s, sBit, hs0, hev]
        · let h := mkFinGate z.length 2 (posTail + j) (by decide) hiP
          have hw : (satCircuit z.length).wire h g = true := by
            change satWire z.length h.val g.val = true
            rw [satWire_eq_10 ht]; dsimp only
            rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP,
              getField_zero_of_lt hiW]
            exact ⟨shr_W_eq_zero hiW, Or.inl ⟨rfl, Or.inl ⟨hs1, Or.inr rfl⟩⟩⟩
          have hev := hall h hw
          rw [mk_inputBit_eval hposTailJ] at hev
          simp [s, sBit, hs1, hev]
      · -- ofBitsMSB = j
        rw [ofBitsMSB_eq_iff _ hjW]
        have hlen := hslice_len hpt hbn hrs6 hpos
        refine ⟨fun hlt => by rw [hlen] at hlt ⊢; exact hjhi.elim (fun hW => absurd hlt (not_lt_of_ge hW)) id, fun off hoff => ?_⟩
        have hoff' : off < b := by rw [hlen] at hoff; exact hoff
        rw [hslice_get hpt hbn hrs6 hpos off hoff']
        have hidxN : posLit + 1 + off < z.length := by dsimp [posLit, posTail] at *; omega
        have hiW : posLit + 1 + off < 2 ^ W := lt_two_pow_satW (by omega)
        have hiP : posLit + 1 + off < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
        dsimp only
        rw [hlen]
        set bitPos := b - 1 - off
        have hsub : posLit + 1 + off - (posLit + 1) = off := by omega
        by_cases hbpW : bitPos < W
        · simp only [hbpW, ↓reduceIte]
          rcases Nat.mod_two_eq_zero_or_one (j >>> bitPos) with hb0 | hb1
          · have hand0 : ((j >>> bitPos) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; exact hb0
            let h := mkFinGate z.length 4 (posLit + 1 + off) (by decide) hiP
            have hw : (satCircuit z.length).wire h g = true := by
              change satWire z.length h.val g.val = true
              rw [satWire_eq_10 ht]; dsimp only
              rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP,
                getField_zero_of_lt hiW]
              refine ⟨shr_W_eq_zero hiW, Or.inr ⟨rfl, Or.inr ⟨by dsimp only [posLit, n, d, b, pos, rs, r, p, W] at *; omega, by dsimp only [posLit, n, d, b, pos, rs, r, p, W] at *; omega, ?_⟩⟩⟩
              rw [hsub]; exact Or.inr hand0
            have hev := hall h hw
            rw [mk_notInput_eval hidxN, Bool.not_eq_true'] at hev
            rw [hev, hand0]; rfl
          · have hand1 : ((j >>> bitPos) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; exact hb1
            let h := mkFinGate z.length 2 (posLit + 1 + off) (by decide) hiP
            have hw : (satCircuit z.length).wire h g = true := by
              change satWire z.length h.val g.val = true
              rw [satWire_eq_10 ht]; dsimp only
              rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP,
                getField_zero_of_lt hiW]
              refine ⟨shr_W_eq_zero hiW, Or.inl ⟨rfl, Or.inr ⟨by dsimp only [posLit, n, d, b, pos, rs, r, p, W] at *; omega, by dsimp only [posLit, n, d, b, pos, rs, r, p, W] at *; omega, ?_⟩⟩⟩
              rw [hsub]; exact ⟨hbpW, hand1⟩
            have hev := hall h hw
            rw [mk_inputBit_eval hidxN] at hev
            rw [hev, hand1]; rfl
        · simp only [hbpW, ↓reduceIte]
          let h := mkFinGate z.length 4 (posLit + 1 + off) (by decide) hiP
          have hw : (satCircuit z.length).wire h g = true := by
            change satWire z.length h.val g.val = true
            rw [satWire_eq_10 ht]; dsimp only
            rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP,
              getField_zero_of_lt hiW]
            refine ⟨shr_W_eq_zero hiW, Or.inr ⟨rfl, Or.inr ⟨by dsimp only [posLit, n, d, b, pos, rs, r, p, W] at *; omega, by dsimp only [posLit, n, d, b, pos, rs, r, p, W] at *; omega, ?_⟩⟩⟩
            rw [hsub]; exact Or.inl (by dsimp only [bitPos, b, p, W] at *; omega)
          have hev := hall h hw
          rw [mk_notInput_eval hidxN, Bool.not_eq_true'] at hev
          exact hev
    · let h0 := mkFinGate z.length 0 0 (by decide) (Nat.two_pow_pos _)
      have hw : (satCircuit z.length).wire h0 g = true := by
        change satWire z.length h0.val g.val = true
        rw [satWire_eq_10 ht]; dsimp only
        rw [if_neg hbd, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hw
      rw [eval_constFalse z.length _ h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨hd1, hpt, hb1, hbn, hrs6, hpos, hjlt, hbody_s, hw_s, hmsb⟩ h hwire
    have hr3 : r ≤ 2 := by dsimp [r]; omega
    have hrmul : r * (b + 1) ≤ 2 * (b + 1) := Nat.mul_le_mul_right _ hr3
    have hposLitN : posLit < z.length := by dsimp [posLit, posTail] at *; omega
    have hposTailJ : posTail + j < z.length := by rw [hwLen] at hjlt; omega
    have hlen := hslice_len hpt hbn hrs6 hpos
    obtain ⟨hjhi, hbits⟩ := (ofBitsMSB_eq_iff _ hjW).mp hmsb
    have hcond : 1 ≤ d ∧ posTail ≤ z.length ∧ 1 ≤ b ∧ b < n ∧ rs < 6 ∧
        pos + 3 * (b + 1) ≤ n - (b + 1) ∧ j < z.length - posTail ∧ (W ≤ b ∨ j >>> b = 0) := by
      refine ⟨hd1, hpt, hb1, hbn, hrs6, hpos, by rw [hwLen] at hjlt; exact hjlt, ?_⟩
      by_cases hWb : W ≤ b
      · exact Or.inl hWb
      · exact Or.inr (by have := hjhi (by rw [hlen]; omega); rwa [hlen] at this)
    change satWire z.length h.val g.val = true at hwire
    rw [satWire_eq_10 ht] at hwire; dsimp only at hwire
    rw [if_pos hcond, decide_eq_true_eq] at hwire
    rcases hwire with ⟨_, ⟨hht, ⟨hs1, heq | heq⟩ | ⟨hge, hle, hbpW, hand1⟩⟩ | ⟨hht, ⟨hs0, heq | heq⟩ | ⟨hge, hle, hbp0⟩⟩⟩
    · have hiN : getField W (gatePay W h.val) 0 < z.length := by dsimp only [posLit, posTail, n, d, b, pos, rs, r, p, W] at *; omega
      rw [eval_inputBit z.length _ h hht hiN]; dsimp [bitsToInput]
      rw [hbody_get _ hpt hbn (by omega), show n + 2 + (b + 1) + (pos + r * (b + 1)) = posLit by dsimp [posLit]; omega,
        List.getElem?_eq_getElem hposLitN, Option.some.injEq] at hbody_s
      have : s = true := by dsimp only [s, sBit, rs, p, W] at *; rw [hs1]; rfl
      simpa [heq, this] using hbody_s
    · have hiN : getField W (gatePay W h.val) 0 < z.length := by dsimp only [posLit, posTail, n, d, b, pos, rs, r, j, p, W] at *; omega
      rw [eval_inputBit z.length _ h hht hiN]; dsimp [bitsToInput]
      simp only [w, List.getElem?_drop, List.getElem?_eq_getElem hposTailJ, Option.some.injEq] at hw_s
      have : s = true := by dsimp only [s, sBit, rs, p, W] at *; rw [hs1]; rfl
      simpa [heq, this] using hw_s
    · have hiN : getField W (gatePay W h.val) 0 < z.length := by dsimp only [posLit, posTail, n, d, b, pos, rs, r, p, W] at *; omega
      rw [eval_inputBit z.length _ h hht hiN]; dsimp [bitsToInput]
      let off := getField W (gatePay W h.val) 0 - (posLit + 1)
      have hoff : off < b := by dsimp only [off, posLit, n, d, b, pos, rs, r, p, W] at *; omega
      have hspec := hbits off (by rw [hlen]; exact hoff)
      rw [hslice_get hpt hbn hrs6 hpos off hoff] at hspec
      dsimp only at hspec; rw [hlen, if_pos hbpW, hand1] at hspec
      simpa [show posLit + 1 + off = getField W (gatePay W h.val) 0 by dsimp only [off, posLit, n, d, b, pos, rs, r, p, W] at *; omega] using hspec
    · have hiN : getField W (gatePay W h.val) 0 < z.length := by dsimp only [posLit, posTail, n, d, b, pos, rs, r, p, W] at *; omega
      rw [eval_notInput z.length _ h hht hiN, Bool.not_eq_true']; dsimp [bitsToInput]
      rw [hbody_get _ hpt hbn (by omega), show n + 2 + (b + 1) + (pos + r * (b + 1)) = posLit by dsimp [posLit]; omega,
        List.getElem?_eq_getElem hposLitN, Option.some.injEq] at hbody_s
      have : s = false := by dsimp only [s, sBit, rs, p, W] at *; rw [hs0]; rfl
      simpa [heq, this] using hbody_s
    · have hiN : getField W (gatePay W h.val) 0 < z.length := by dsimp only [posLit, posTail, n, d, b, pos, rs, r, j, p, W] at *; omega
      rw [eval_notInput z.length _ h hht hiN, Bool.not_eq_true']; dsimp [bitsToInput]
      simp only [w, List.getElem?_drop, List.getElem?_eq_getElem hposTailJ, Option.some.injEq] at hw_s
      have : s = false := by dsimp only [s, sBit, rs, p, W] at *; rw [hs0]; rfl
      simpa [heq, this] using hw_s
    · have hiN : getField W (gatePay W h.val) 0 < z.length := by dsimp only [posLit, posTail, n, d, b, pos, rs, r, p, W] at *; omega
      rw [eval_notInput z.length _ h hht hiN, Bool.not_eq_true']; dsimp [bitsToInput]
      let off := getField W (gatePay W h.val) 0 - (posLit + 1)
      have hoff : off < b := by dsimp only [off, posLit, n, d, b, pos, rs, r, p, W] at *; omega
      have hspec := hbits off (by rw [hlen]; exact hoff)
      rw [hslice_get hpt hbn hrs6 hpos off hoff] at hspec
      dsimp only at hspec; rw [hlen] at hspec
      have hval : z[posLit + 1 + off]'(by omega) = false := by
        rcases hbp0 with hgeW | hand0
        · rw [if_neg (by dsimp only [off, posLit, n, d, b, pos, rs, r, p, W] at *; omega)] at hspec; exact hspec
        · by_cases hbpW : b - 1 - off < W
          · rw [if_pos hbpW, hand0] at hspec; exact hspec
          · rw [if_neg hbpW] at hspec; exact hspec
      simpa [show posLit + 1 + off = getField W (gatePay W h.val) 0 by dsimp only [off, posLit, n, d, b, pos, rs, r, p, W] at *; omega] using hval

theorem eval_clauseAtPosSat (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 12) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      let W := satW z.length; let p := gatePay W g.val
      let n := getField W p 0; let d := getField W p 1; let b := getField W p 2; let pos := getField W p 3
      let posTail := 2 * n + d + 3
      let body := ((z.drop (n + 2)).take n).drop (b + 1)
      let w := z.drop posTail
      1 ≤ d ∧ posTail ≤ z.length ∧ 1 ≤ b ∧ b < n ∧ pos + 3 * (b + 1) ≤ n - (b + 1) ∧
      ∃ r < 3, ∃ s : Bool, ∃ j < w.length,
        body[pos + r * (b + 1)]? = some s ∧ w[j]? = some s ∧
        ofBitsMSB ((body.drop (pos + r * (b + 1) + 1)).take b) = j := by
  have hk : (satCircuit z.length).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  dsimp only
  set W := satW z.length; set p := gatePay W g.val
  set n := getField W p 0; set d := getField W p 1; set b := getField W p 2; set pos := getField W p 3
  rw [(satCircuit z.length).evalGate_orGate (bitsToInput z) hk]
  constructor
  · rintro ⟨h, hwire, hev⟩
    change satWire z.length h.val g.val = true at hwire
    rw [satWire_eq_12 ht, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hh0, hh1, hh2, hh3⟩
    have hev' := (eval_litMatch z h hht).mp hev
    rw [hh0, hh1, hh2, hh3] at hev'
    rcases hev' with ⟨hd1, hpt, hb1, hbn, hrs6, hpos, hjlt, hbody, hw, hmsb⟩
    exact ⟨hd1, hpt, hb1, hbn, hpos, getField W (gatePay W h.val) 4 / 2, by dsimp only [W] at *; omega,
      (getField W (gatePay W h.val) 4 % 2 == 1), getField W (gatePay W h.val) 5, hjlt, hbody, hw, hmsb⟩
  · rintro ⟨hd1, hpt, hb1, hbn, hpos, r, hr3, s, j, hjlt, hbody, hw, hmsb⟩
    let rs := 2 * r + if s then 1 else 0
    have hrs6 : rs < 6 := by dsimp [rs]; cases s <;> simp <;> omega
    have hW5 : 5 ≤ W := satW_ge_five z.length
    have hrsW : rs < 2 ^ W := lt_of_lt_of_le hrs6 (by
      have : 2 ^ 5 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW5; omega)
    have hjW : j < 2 ^ W := by
      have hjN : j < z.length := by simp at hjlt; omega
      exact lt_two_pow_satW (by omega)
    have hnW := getField_lt W p 0; have hdW := getField_lt W p 1
    have hbW := getField_lt W p 2; have hposW := getField_lt W p 3
    have hp6 : pack6 W n d b pos rs j < 2 ^ (6 * W) := pack6_lt hnW hdW hbW hposW hrsW hjW
    have hpayLt : pack6 W n d b pos rs j < 2 ^ satPayBits W := lt_of_lt_of_le hp6 (pow_le_payBits (by omega))
    let h := mkFinGate z.length 10 (pack6 W n d b pos rs j) (by decide) hpayLt
    refine ⟨h, ?_, ?_⟩
    · change satWire z.length h.val g.val = true
      rw [satWire_eq_12 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hpayLt, gatePay_mkGate hpayLt]
      exact ⟨rfl, shr_eq_zero_of_lt hp6, getField_pack6_0 hnW hdW hbW hposW hrsW,
        getField_pack6_1 hnW hdW hbW hposW hrsW, getField_pack6_2 hnW hdW hbW hposW hrsW,
        getField_pack6_3 hnW hdW hbW hposW hrsW⟩
    · apply (eval_litMatch z h (gateTag_mkGate hpayLt)).mpr
      rw [mkFinGate_val, gatePay_mkGate hpayLt, getField_pack6_0 hnW hdW hbW hposW hrsW,
        getField_pack6_1 hnW hdW hbW hposW hrsW, getField_pack6_2 hnW hdW hbW hposW hrsW,
        getField_pack6_3 hnW hdW hbW hposW hrsW, getField_pack6_4 hnW hdW hbW hposW hrsW,
        getField_pack6_5 hnW hdW hbW hposW hrsW hjW]
      have hdiv : rs / 2 = r := by dsimp [rs]; cases s <;> simp; omega
      have hmod : (rs % 2 == 1) = s := by dsimp [rs]; cases s <;> simp
      rw [hdiv, hmod]
      exact ⟨hd1, hpt, hb1, hbn, hrs6, hpos, hjlt, hbody, hw, hmsb⟩

theorem eval_clauseImp (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 17)
    (hb3 : 3 * (getField (satW z.length) (gatePay (satW z.length) g.val) 2 + 1) < 2 ^ satW z.length) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      let W := satW z.length; let p := gatePay W g.val
      let n := getField W p 0; let d := getField W p 1; let b := getField W p 2
      let c := getField W p 3; let pos := getField W p 4
      let posTail := 2 * n + d + 3
      let body := ((z.drop (n + 2)).take n).drop (b + 1)
      let w := z.drop posTail
      3 * (b + 1) * c = pos →
        1 ≤ d ∧ posTail ≤ z.length ∧ 1 ≤ b ∧ b < n ∧ pos + 3 * (b + 1) ≤ n - (b + 1) ∧
        ∃ r < 3, ∃ s : Bool, ∃ j < w.length,
          body[pos + r * (b + 1)]? = some s ∧ w[j]? = some s ∧
          ofBitsMSB ((body.drop (pos + r * (b + 1) + 1)).take b) = j := by
  have hk : (satCircuit z.length).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  let N := z.length; let W := satW N; let p := gatePay W g.val
  let n := getField W p 0; let d := getField W p 1; let b := getField W p 2
  let c := getField W p 3; let pos := getField W p 4
  rw [(satCircuit N).evalGate_orGate (bitsToInput z) hk]
  dsimp only
  constructor
  · rintro ⟨h, hwire, hev⟩ hmul
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_17 ht, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hh0, hh1, hh2⟩ | ⟨hht, _, hh0, hh1, hh2, hh3⟩
    · rw [eval_notMulEq N _ h hht, hh0, hh1, hh2] at hev
      exact absurd hmul hev
    · have hev' := (eval_clauseAtPosSat z h hht).mp hev
      dsimp only at hev'
      rwa [hh0, hh1, hh2, hh3] at hev'
  · intro himp
    by_cases hmul : 3 * (b + 1) * c = pos
    · have hnW := getField_lt W p 0; have hdW := getField_lt W p 1
      have hbW := getField_lt W p 2; have hposW := getField_lt W p 4
      have hp4 : pack4 W n d b pos < 2 ^ (4 * W) := pack4_lt hnW hdW hbW hposW
      have hpayLt : pack4 W n d b pos < 2 ^ satPayBits W := lt_of_lt_of_le hp4 (pow_le_payBits (by omega))
      let h := mkFinGate N 12 (pack4 W n d b pos) (by decide) hpayLt
      refine ⟨h, ?_, ?_⟩
      · change satWire N h.val g.val = true
        rw [satWire_eq_17 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hpayLt, gatePay_mkGate hpayLt]
        right; exact ⟨rfl, shr_eq_zero_of_lt hp4, getField_pack4_0 hnW hdW hbW,
          getField_pack4_1 hnW hdW hbW, getField_pack4_2 hnW hdW hbW, getField_pack4_3 hnW hdW hbW hposW⟩
      · rw [eval_clauseAtPosSat z h (gateTag_mkGate hpayLt)]
        dsimp only
        rw [mkFinGate_val, gatePay_mkGate hpayLt, getField_pack4_0 hnW hdW hbW,
          getField_pack4_1 hnW hdW hbW, getField_pack4_2 hnW hdW hbW, getField_pack4_3 hnW hdW hbW hposW]
        exact himp hmul
    · have hcW := getField_lt W p 3; have hposW := getField_lt W p 4
      have hp3 : pack3 W (3 * (b + 1)) c pos < 2 ^ (3 * W) := pack3_lt hb3 hcW hposW
      have hpayLt : pack3 W (3 * (b + 1)) c pos < 2 ^ satPayBits W := lt_of_lt_of_le hp3 (pow_le_payBits (by omega))
      let h := mkFinGate N 15 (pack3 W (3 * (b + 1)) c pos) (by decide) hpayLt
      refine ⟨h, ?_, ?_⟩
      · change satWire N h.val g.val = true
        rw [satWire_eq_17 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hpayLt, gatePay_mkGate hpayLt]
        left; exact ⟨rfl, shr_eq_zero_of_lt hp3, getField_pack3_0 hb3 hcW,
          getField_pack3_1 hb3 hcW, getField_pack3_2 hb3 hcW hposW⟩
      · rw [eval_notMulEq N _ h (gateTag_mkGate hpayLt), mkFinGate_val, gatePay_mkGate hpayLt,
          getField_pack3_0 hb3 hcW, getField_pack3_1 hb3 hcW, getField_pack3_2 hb3 hcW hposW]
        exact hmul

theorem eval_anchorValid (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 13) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      let W := satW z.length; let p := gatePay W g.val
      let n := getField W p 0; let d := getField W p 1
      1 ≤ d ∧ ∃ x tail, x.length = n ∧ z = false :: header x d ++ tail ∧
        isAllZero tail = true ∧ tail.length = satPadLen n d := by
  have hk : (satCircuit z.length).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  dsimp only
  set W := satW z.length; set p := gatePay W g.val
  set n := getField W p 0; set d := getField W p 1
  rw [(satCircuit z.length).evalGate_andGate (bitsToInput z) hk]
  constructor
  · intro hall
    by_cases hbd : 1 ≤ d ∧ 2 * n + d + 3 ≤ z.length ∧ z.length - (2 * n + d + 3) = satPadLen n d
    · have h0N : 0 < z.length := by omega
      have h0P : 0 < 2 ^ satPayBits W := Nat.two_pow_pos _
      let hNot0 := mkFinGate z.length 4 0 (by decide) h0P
      have hw0 : (satCircuit z.length).wire hNot0 g = true := by
        change satWire z.length hNot0.val g.val = true
        rw [satWire_eq_13 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate h0P, gatePay_mkGate h0P]
        left; exact ⟨rfl, rfl⟩
      have hz0 : z[0]'h0N = false := by
        have hev := hall hNot0 hw0
        rw [mk_notInput_eval h0N, Bool.not_eq_true'] at hev; exact hev
      have hnW := getField_lt W p 0; have hdW := getField_lt W p 1
      have hp2 : pack2 W n d < 2 ^ (2 * W) := pack2_lt hnW hdW
      have hp2Lt : pack2 W n d < 2 ^ satPayBits W := lt_of_lt_of_le hp2 (pow_le_payBits (by omega))
      let hHdr := mkFinGate z.length 7 (pack2 W n d) (by decide) hp2Lt
      have hwHdr : (satCircuit z.length).wire hHdr g = true := by
        change satWire z.length hHdr.val g.val = true
        rw [satWire_eq_13 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp2Lt, gatePay_mkGate hp2Lt]
        right; left; exact ⟨rfl, shr_eq_zero_of_lt hp2, getField_pack2_0 hnW, getField_pack2_1 hnW hdW⟩
      have hHdrEv := (eval_hdrMatch z hHdr (gateTag_mkGate hp2Lt)).mp (hall hHdr hwHdr)
      rw [mkFinGate_val, gatePay_mkGate hp2Lt, getField_pack2_0 hnW, getField_pack2_1 hnW hdW] at hHdrEv
      obtain ⟨_, x, tail, hxLen, hdrop⟩ := hHdrEv
      let hZero := mkFinGate z.length 8 (pack2 W n d) (by decide) hp2Lt
      have hwZero : (satCircuit z.length).wire hZero g = true := by
        change satWire z.length hZero.val g.val = true
        rw [satWire_eq_13 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp2Lt, gatePay_mkGate hp2Lt]
        right; right; exact ⟨rfl, shr_eq_zero_of_lt hp2, getField_pack2_0 hnW, getField_pack2_1 hnW hdW⟩
      have hZeroEv := (eval_allZeroTail z hZero (gateTag_mkGate hp2Lt)).mp (hall hZero hwZero)
      rw [mkFinGate_val, gatePay_mkGate hp2Lt, getField_pack2_0 hnW, getField_pack2_1 hnW hdW] at hZeroEv
      have hz_eq : z = false :: header x d ++ tail := by
        cases hzc : z with
        | nil => rw [hzc] at h0N; simp at h0N
        | cons b rest =>
          have hb0 : b = false := by
            have := hz0; simp only [hzc, List.getElem_cons_zero] at this; exact this
          subst hb0
          simp only [hzc, List.drop_succ_cons, List.drop_zero] at hdrop
          rw [hdrop]; rfl
      have htail_eq : z.drop (2 * n + d + 3) = tail := by
        rw [hz_eq]
        have hlen : (false :: header x d).length = 2 * n + d + 3 := by simp [header_length, hxLen]; omega
        rw [← hlen, List.drop_left]
      rw [htail_eq] at hZeroEv
      have htail_len : tail.length = satPadLen n d := by
        have h1 := congrArg List.length hz_eq
        simp only [List.length_cons, List.length_append, header_length, hxLen] at h1
        omega
      exact ⟨hbd.1, x, tail, hxLen, hz_eq, hZeroEv, htail_len⟩
    · let h0 := mkFinGate z.length 0 0 (by decide) (Nat.two_pow_pos _)
      have hw : (satCircuit z.length).wire h0 g = true := by
        change satWire z.length h0.val g.val = true
        rw [satWire_eq_13 ht, if_neg hbd, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hw
      rw [eval_constFalse z.length _ h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨hd1, x, tail, hxLen, hz_eq, hzero, hlen⟩ h hwire
    have hN_eq : z.length = 2 * n + d + 3 + tail.length := by
      have h1 := congrArg List.length hz_eq
      simp only [List.length_cons, List.length_append, header_length, hxLen] at h1
      omega
    have hbd : 1 ≤ d ∧ 2 * n + d + 3 ≤ z.length ∧ z.length - (2 * n + d + 3) = satPadLen n d := ⟨hd1, by omega, by omega⟩
    change satWire z.length h.val g.val = true at hwire
    rw [satWire_eq_13 ht, if_pos hbd, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, hhp⟩ | ⟨hht, _, hh0, hh1⟩ | ⟨hht, _, hh0, hh1⟩
    · have h0N : 0 < z.length := by omega
      have hf0 : getField W (gatePay W h.val) 0 = 0 := by rw [hhp, getField_zero_of_lt (Nat.two_pow_pos _)]
      rw [eval_notInput z.length _ h hht (by rw [hf0]; exact h0N), Bool.not_eq_true']
      dsimp [bitsToInput]
      have hz0 : z[0]? = some false := by rw [hz_eq]; rfl
      rw [← hf0, List.getElem?_eq_getElem (by rw [hf0]; exact h0N)] at hz0
      exact Option.some.inj hz0
    · have hh0' : getField (satW z.length) (gatePay (satW z.length) h.val) 0 = n := hh0
      have hh1' : getField (satW z.length) (gatePay (satW z.length) h.val) 1 = d := hh1
      rw [eval_hdrMatch z h hht, hh0', hh1']
      exact ⟨hd1, x, tail, hxLen, by rw [hz_eq]; rfl⟩
    · rw [eval_allZeroTail z h hht, hh0, hh1]
      have htail_eq : z.drop (2 * n + d + 3) = tail := by
        rw [hz_eq]
        have hl : (false :: header x d).length = 2 * n + d + 3 := by simp [header_length, hxLen]
        rw [← hl, List.drop_left]
      rwa [htail_eq]

theorem eval_satValid (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 18) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      let W := satW z.length; let p := gatePay W g.val
      let n := getField W p 0; let d := getField W p 1; let b := getField W p 2
      1 ≤ d ∧ 1 ≤ b ∧ ∃ x w, x.length = n ∧ z = true :: header x d ++ w ∧
        w.length ≤ n ∧ ∃ φ, decodeCNF3 x = some (b, φ) ∧ φ.all (evalClause3 w) = true := by
  have hk : (satCircuit z.length).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  dsimp only
  set W := satW z.length; set p := gatePay W g.val
  set n := getField W p 0; set d := getField W p 1; set b := getField W p 2
  rw [(satCircuit z.length).evalGate_andGate (bitsToInput z) hk]
  constructor
  · intro hall
    by_cases hbd : 1 ≤ d ∧ 2 * n + d + 3 ≤ z.length ∧ z.length - (2 * n + d + 3) ≤ n ∧ 1 ≤ b ∧ b < n
    · rcases hbd with ⟨hd1, hpt, hwle, hb1, hbn⟩
      have hcond : 1 ≤ d ∧ 2 * n + d + 3 ≤ z.length ∧ z.length - (2 * n + d + 3) ≤ n ∧ 1 ≤ b ∧ b < n :=
        ⟨hd1, hpt, hwle, hb1, hbn⟩
      have h0N : 0 < z.length := by omega
      have h0P : 0 < 2 ^ satPayBits W := Nat.two_pow_pos _
      let hIn0 := mkFinGate z.length 2 0 (by decide) h0P
      have hw0 : (satCircuit z.length).wire hIn0 g = true := by
        change satWire z.length hIn0.val g.val = true
        rw [satWire_eq_18 ht]; dsimp only
        rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate h0P, gatePay_mkGate h0P]
        left; exact ⟨rfl, rfl⟩
      have hz0 : z[0]'h0N = true := by
        have hev := hall hIn0 hw0; rw [mk_inputBit_eval h0N] at hev; exact hev
      have hnW := getField_lt W p 0; have hdW := getField_lt W p 1; have hbW := getField_lt W p 2
      have hp2nd : pack2 W n d < 2 ^ (2 * W) := pack2_lt hnW hdW
      have hp2ndLt : pack2 W n d < 2 ^ satPayBits W := lt_of_lt_of_le hp2nd (pow_le_payBits (by omega))
      let hHdr := mkFinGate z.length 7 (pack2 W n d) (by decide) hp2ndLt
      have hwHdr : (satCircuit z.length).wire hHdr g = true := by
        change satWire z.length hHdr.val g.val = true
        rw [satWire_eq_18 ht]; dsimp only
        rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp2ndLt, gatePay_mkGate hp2ndLt]
        right; left; exact ⟨rfl, shr_eq_zero_of_lt hp2nd, getField_pack2_0 hnW, getField_pack2_1 hnW hdW⟩
      have hHdrEv := (eval_hdrMatch z hHdr (gateTag_mkGate hp2ndLt)).mp (hall hHdr hwHdr)
      rw [mkFinGate_val, gatePay_mkGate hp2ndLt, getField_pack2_0 hnW, getField_pack2_1 hnW hdW] at hHdrEv
      obtain ⟨_, x, w, hxLen, hdrop⟩ := hHdrEv
      have hz_eq : z = true :: header x d ++ w := by
        cases hzc : z with
        | nil => rw [hzc] at h0N; simp at h0N
        | cons bit rest =>
          have hb0 : bit = true := by
            have := hz0; simp only [hzc, List.getElem_cons_zero] at this; exact this
          subst hb0
          simp only [hzc, List.drop_succ_cons, List.drop_zero] at hdrop
          rw [hdrop]; rfl
      have hx_slice : (z.drop (n + 2)).take n = x := by
        rw [hz_eq]; unfold header
        have hlen1 : (true :: unary x.length).length = n + 2 := by simp [hxLen]; omega
        have h1 : ((true :: unary x.length) ++ (x ++ (unary d ++ w))).drop (n + 2) = x ++ (unary d ++ w) := by
          rw [← hlen1, List.drop_left]
        have h2 : ((true :: (unary x.length ++ x ++ unary d)) ++ w).drop (n + 2) = x ++ (unary d ++ w) := by
          simpa [List.append_assoc] using h1
        rw [h2, show n = x.length from hxLen.symm, List.take_left]
      have hw_slice : z.drop (2 * n + d + 3) = w := by
        rw [hz_eq]
        have hlen : (true :: header x d).length = 2 * n + d + 3 := by simp [header_length, hxLen]; omega
        rw [← hlen, List.drop_left]
      have hwLen_le : w.length ≤ n := by
        have h1 := congrArg List.length hz_eq
        simp only [List.length_cons, List.length_append, header_length, hxLen] at h1; omega
      -- bHdrMatch
      have hp2nb : pack2 W n b < 2 ^ (2 * W) := pack2_lt hnW hbW
      have hp2nbLt : pack2 W n b < 2 ^ satPayBits W := lt_of_lt_of_le hp2nb (pow_le_payBits (by omega))
      let hBHdr := mkFinGate z.length 9 (pack2 W n b) (by decide) hp2nbLt
      have hwBHdr : (satCircuit z.length).wire hBHdr g = true := by
        change satWire z.length hBHdr.val g.val = true
        rw [satWire_eq_18 ht]; dsimp only
        rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp2nbLt, gatePay_mkGate hp2nbLt]
        right; right; left; exact ⟨rfl, shr_eq_zero_of_lt hp2nb, getField_pack2_0 hnW, getField_pack2_1 hnW hbW⟩
      have hBHdrEv := (eval_bHdrMatch z hBHdr (gateTag_mkGate hp2nbLt) (by
        rw [mkFinGate_val, gatePay_mkGate hp2nbLt, getField_pack2_0 hnW]; omega)).mp (hall hBHdr hwBHdr)
      rw [mkFinGate_val, gatePay_mkGate hp2nbLt, getField_pack2_0 hnW, getField_pack2_1 hnW hbW, hx_slice] at hBHdrEv
      obtain ⟨_, body, hparseU⟩ := hBHdrEv
      have hx_body : x = unary b ++ body := (parseUnary_eq_some_iff x b body).mp hparseU
      have hbody_eq : x.drop (b + 1) = body := by
        rw [hx_body, show b + 1 = (unary b).length by simp, List.drop_left]
      have hbody_len : body.length = n - (b + 1) := by
        have := congrArg List.length hx_body; simp [hxLen] at this; omega
      -- divides
      have hb3W : 3 * (b + 1) < 2 ^ W := by
        have : 3 * (b + 1) ≤ 3 * z.length := by omega
        have := two_pow_satW_gt z.length; dsimp only [W]; omega
      have hLW : n - (b + 1) < 2 ^ W := lt_of_le_of_lt (Nat.sub_le _ _) hnW
      have hp2div : pack2 W (3 * (b + 1)) (n - (b + 1)) < 2 ^ (2 * W) := pack2_lt hb3W hLW
      have hp2divLt : pack2 W (3 * (b + 1)) (n - (b + 1)) < 2 ^ satPayBits W :=
        lt_of_lt_of_le hp2div (pow_le_payBits (by omega))
      let hDiv := mkFinGate z.length 16 (pack2 W (3 * (b + 1)) (n - (b + 1))) (by decide) hp2divLt
      have hwDiv : (satCircuit z.length).wire hDiv g = true := by
        change satWire z.length hDiv.val g.val = true
        rw [satWire_eq_18 ht]; dsimp only
        rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp2divLt, gatePay_mkGate hp2divLt]
        right; right; right; left; exact ⟨rfl, shr_eq_zero_of_lt hp2div, getField_pack2_0 hb3W, getField_pack2_1 hb3W hLW⟩
      have hDivEv := (eval_divides z.length _ hDiv (gateTag_mkGate hp2divLt) (by
        rw [mkFinGate_val, gatePay_mkGate hp2divLt, getField_pack2_0 hb3W]; omega)).mp (hall hDiv hwDiv)
      rw [mkFinGate_val, gatePay_mkGate hp2divLt, getField_pack2_0 hb3W, getField_pack2_1 hb3W hLW] at hDivEv
      obtain ⟨m, hm⟩ := hDivEv
      -- clauseImp
      have hclauses : ∃ φ, decodeClauses3 b body.length body = some φ ∧ φ.all (evalClause3 w) = true := by
        rw [decodeClauses3_iff b hb1 body w]
        refine ⟨m, by omega, fun c pos hpos hmul => ?_⟩
        have hc_lt_n : c < n := by
          have : c ≤ 3 * (b + 1) * c := Nat.le_mul_of_pos_left c (by omega)
          omega
        have hcW : c < 2 ^ W := lt_trans hc_lt_n hnW
        have hposW : pos < 2 ^ W := lt_trans (by omega : pos < n) hnW
        have hp5 : pack5 W n d b c pos < 2 ^ (5 * W) := pack5_lt hnW hdW hbW hcW hposW
        have hp5Lt : pack5 W n d b c pos < 2 ^ satPayBits W := lt_of_lt_of_le hp5 (pow_le_payBits (by omega))
        let hImp := mkFinGate z.length 17 (pack5 W n d b c pos) (by decide) hp5Lt
        have hwImp : (satCircuit z.length).wire hImp g = true := by
          change satWire z.length hImp.val g.val = true
          rw [satWire_eq_18 ht]; dsimp only
          rw [if_pos hcond, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp5Lt, gatePay_mkGate hp5Lt]
          right; right; right; right
          exact ⟨rfl, shr_eq_zero_of_lt hp5, getField_pack5_0 hnW hdW hbW hcW,
            getField_pack5_1 hnW hdW hbW hcW, getField_pack5_2 hnW hdW hbW hcW,
            by rw [getField_pack5_3 hnW hdW hbW hcW]; exact hc_lt_n,
            by rw [getField_pack5_4 hnW hdW hbW hcW hposW]; dsimp only [n, b, p, W] at *; omega⟩
        have hImpEv := (eval_clauseImp z hImp (gateTag_mkGate hp5Lt) (by
          rw [mkFinGate_val, gatePay_mkGate hp5Lt, getField_pack5_2 hnW hdW hbW hcW]; exact hb3W)).mp (hall hImp hwImp)
        dsimp only at hImpEv
        rw [mkFinGate_val, gatePay_mkGate hp5Lt, getField_pack5_0 hnW hdW hbW hcW,
          getField_pack5_1 hnW hdW hbW hcW, getField_pack5_2 hnW hdW hbW hcW,
          getField_pack5_3 hnW hdW hbW hcW, getField_pack5_4 hnW hdW hbW hcW hposW,
          hx_slice, hbody_eq, hw_slice] at hImpEv
        exact (hImpEv hmul).2.2.2.2.2
      obtain ⟨φ, hdec, hallφ⟩ := hclauses
      refine ⟨hd1, hb1, x, w, hxLen, hz_eq, hwLen_le, φ, ?_, hallφ⟩
      unfold decodeCNF3
      rw [hparseU]
      simp only [bind, Option.bind_some]
      rw [if_pos hb1, hdec]
      rfl
    · let h0 := mkFinGate z.length 0 0 (by decide) (Nat.two_pow_pos _)
      have hw : (satCircuit z.length).wire h0 g = true := by
        change satWire z.length h0.val g.val = true
        rw [satWire_eq_18 ht]; dsimp only
        rw [if_neg hbd, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hw
      rw [eval_constFalse z.length _ h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨hd1, hb1, x, w, hxLen, hz_eq, hwLen_le, φ, hdecCNF, hallφ⟩ h hwire
    unfold decodeCNF3 at hdecCNF
    cases hpu : parseUnary x with
    | none => simp [hpu] at hdecCNF
    | some pair =>
      rcases pair with ⟨b', body⟩
      simp only [hpu, bind, Option.bind_some] at hdecCNF
      split at hdecCNF
      · rename_i hb'
        cases hdc : decodeClauses3 b' body.length body with
        | none => simp [hdc] at hdecCNF
        | some φ' =>
          simp only [hdc, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hdecCNF
          rcases hdecCNF with ⟨hb_eq, rfl⟩
          have hx_body : x = unary b ++ body := by rw [← hb_eq]; exact (parseUnary_eq_some_iff x b' body).mp hpu
          have hbn : b < n := by
            have := congrArg List.length hx_body; simp [hxLen] at this; omega
          have hN_eq : z.length = 2 * n + d + 3 + w.length := by
            have h1 := congrArg List.length hz_eq
            simp only [List.length_cons, List.length_append, header_length, hxLen] at h1
            omega
          have hcond : 1 ≤ d ∧ 2 * n + d + 3 ≤ z.length ∧ z.length - (2 * n + d + 3) ≤ n ∧ 1 ≤ b ∧ b < n :=
            ⟨hd1, by omega, by omega, hb1, hbn⟩
          have hx_slice : (z.drop (n + 2)).take n = x := by
            rw [hz_eq]; unfold header
            have hlen1 : (true :: unary x.length).length = n + 2 := by simp [hxLen]
            have h1 : ((true :: unary x.length) ++ (x ++ (unary d ++ w))).drop (n + 2) = x ++ (unary d ++ w) := by
              rw [← hlen1, List.drop_left]
            have h2 : ((true :: (unary x.length ++ x ++ unary d)) ++ w).drop (n + 2) = x ++ (unary d ++ w) := by
              simpa [List.append_assoc] using h1
            rw [h2, show n = x.length from hxLen.symm, List.take_left]
          have hbody_eq : x.drop (b + 1) = body := by
            rw [hx_body, show b + 1 = (unary b).length by simp, List.drop_left]
          have hbody_len : body.length = n - (b + 1) := by
            have := congrArg List.length hx_body; simp [hxLen] at this; omega
          have hw_slice : z.drop (2 * n + d + 3) = w := by
            rw [hz_eq]
            have hlen : (true :: header x d).length = 2 * n + d + 3 := by simp [header_length, hxLen]; try omega
            rw [← hlen, List.drop_left]
          obtain ⟨m, hm, hcl⟩ := (decodeClauses3_iff b hb1 body w).mp ⟨φ', by rw [← hb_eq]; exact hdc, hallφ⟩
          change satWire z.length h.val g.val = true at hwire
          rw [satWire_eq_18 ht] at hwire; dsimp only at hwire
          rw [if_pos hcond, decide_eq_true_eq] at hwire
          rcases hwire with ⟨hht, hhp⟩ | ⟨hht, _, hh0, hh1⟩ | ⟨hht, _, hh0, hh1⟩ | ⟨hht, _, hh0, hh1⟩ | ⟨hht, _, hh0, hh1, hh2, _, hh4⟩
          · have h0N : 0 < z.length := by omega
            have hf0 : getField W (gatePay W h.val) 0 = 0 := by rw [hhp, getField_zero_of_lt (Nat.two_pow_pos _)]
            rw [eval_inputBit z.length _ h hht (by rw [hf0]; exact h0N)]
            dsimp [bitsToInput]
            have hz0 : z[0]? = some true := by rw [hz_eq]; rfl
            rw [← hf0, List.getElem?_eq_getElem (by rw [hf0]; exact h0N)] at hz0
            exact Option.some.inj hz0
          · have hh0' : getField (satW z.length) (gatePay (satW z.length) h.val) 0 = n := hh0
            have hh1' : getField (satW z.length) (gatePay (satW z.length) h.val) 1 = d := hh1
            rw [eval_hdrMatch z h hht, hh0', hh1']
            exact ⟨hd1, x, w, hxLen, by rw [hz_eq]; rfl⟩
          · have hh0' : getField (satW z.length) (gatePay (satW z.length) h.val) 0 = n := hh0
            have hh1' : getField (satW z.length) (gatePay (satW z.length) h.val) 1 = b := hh1
            rw [eval_bHdrMatch z h hht (by rw [hh0']; omega), hh0', hh1', hx_slice]
            exact ⟨hb1, body, by rw [← hb_eq]; exact hpu⟩
          · have hh0' : getField (satW z.length) (gatePay (satW z.length) h.val) 0 = 3 * (b + 1) := hh0
            have hh1' : getField (satW z.length) (gatePay (satW z.length) h.val) 1 = n - (b + 1) := hh1
            rw [eval_divides z.length _ h hht (by rw [hh0']; omega), hh0', hh1']
            exact ⟨m, by omega⟩
          · have hh0' : getField (satW z.length) (gatePay (satW z.length) h.val) 0 = n := hh0
            have hh1' : getField (satW z.length) (gatePay (satW z.length) h.val) 1 = d := hh1
            have hh2' : getField (satW z.length) (gatePay (satW z.length) h.val) 2 = b := hh2
            have hh4' : getField (satW z.length) (gatePay (satW z.length) h.val) 4 < n - (b + 1) := hh4
            have hb3W : 3 * (b + 1) < 2 ^ W := by
              have : 3 * (b + 1) ≤ 3 * z.length := by omega
              have := two_pow_satW_gt z.length; dsimp only [W]; omega
            rw [eval_clauseImp z h hht (by rw [hh2']; exact hb3W)]
            dsimp only
            rw [hh0', hh1', hh2', hx_slice, hbody_eq, hw_slice]
            intro hmul
            have hpos_le : getField (satW z.length) (gatePay (satW z.length) h.val) 4 + 3 * (b + 1) ≤ n - (b + 1) := by
              have hc_lt_m : getField (satW z.length) (gatePay (satW z.length) h.val) 3 < m := by
                by_contra hge
                have : 3 * (b + 1) * m ≤ 3 * (b + 1) * getField (satW z.length) (gatePay (satW z.length) h.val) 3 :=
                  Nat.mul_le_mul_left _ (by omega)
                omega
              have hle : 3 * (b + 1) * (getField (satW z.length) (gatePay (satW z.length) h.val) 3 + 1) ≤ 3 * (b + 1) * m :=
                Nat.mul_le_mul_left _ hc_lt_m
              rw [Nat.mul_succ] at hle; omega
            exact ⟨hd1, by omega, hb1, hbn, hpos_le, hcl _ _ (by omega) hmul⟩
      · simp at hdecCNF

/-- Predicate characterizing when `z` is a valid anchor or witness record for `(n, d)`. -/
def isValidRecordFor (z : Bits) (n d : ℕ) : Prop :=
  1 ≤ d ∧
    ((∃ x tail, x.length = n ∧ z = false :: header x d ++ tail ∧
        isAllZero tail = true ∧ tail.length = satPadLen n d) ∨
     (∃ x w, x.length = n ∧ z = true :: header x d ++ w ∧
        w.length ≤ n ∧ evalSAT x w = true))

theorem eval_validPair (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 19) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      isValidRecordFor z (getField (satW z.length) (gatePay (satW z.length) g.val) 0)
        (getField (satW z.length) (gatePay (satW z.length) g.val) 1) := by
  have hk : (satCircuit z.length).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  let N := z.length; set W := satW z.length; set p := gatePay W g.val
  set n := getField W p 0; set d := getField W p 1
  rw [(satCircuit N).evalGate_orGate (bitsToInput z) hk]
  constructor
  · rintro ⟨h, hwire, hev⟩
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_19 ht, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hh0, hh1⟩ | ⟨hht, _, hh0, hh1⟩
    · have hev' := (eval_anchorValid z h hht).mp hev
      dsimp only at hev'; rw [hh0, hh1] at hev'
      exact ⟨hev'.1, Or.inl hev'.2⟩
    · have hev' := (eval_satValid z h hht).mp hev
      dsimp only at hev'; rw [hh0, hh1] at hev'
      rcases hev' with ⟨hd1, _, x, w, hxLen, hz_eq, hwle, φ, hdec, hall⟩
      refine ⟨hd1, Or.inr ⟨x, w, hxLen, hz_eq, hwle, ?_⟩⟩
      simp [evalSAT, hdec, hall]
  · rintro ⟨hd1, hanc | hwit⟩
    · have hnW := getField_lt W p 0; have hdW := getField_lt W p 1
      have hp2 : pack2 W n d < 2 ^ (2 * W) := pack2_lt hnW hdW
      have hp2Lt : pack2 W n d < 2 ^ satPayBits W := lt_of_lt_of_le hp2 (pow_le_payBits (by omega))
      let h := mkFinGate N 13 (pack2 W n d) (by decide) hp2Lt
      refine ⟨h, ?_, ?_⟩
      · change satWire N h.val g.val = true
        rw [satWire_eq_19 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp2Lt, gatePay_mkGate hp2Lt]
        left; exact ⟨rfl, shr_eq_zero_of_lt hp2, getField_pack2_0 hnW, getField_pack2_1 hnW hdW⟩
      · rw [eval_anchorValid z h (gateTag_mkGate hp2Lt)]
        dsimp only; rw [mkFinGate_val, gatePay_mkGate hp2Lt, getField_pack2_0 hnW, getField_pack2_1 hnW hdW]
        exact ⟨hd1, hanc⟩
    · rcases hwit with ⟨x, w, hxLen, hz_eq, hwle, heval⟩
      unfold evalSAT at heval
      cases hdec : decodeCNF3 x with
      | none => simp [hdec] at heval
      | some pair =>
        rcases pair with ⟨b, φ⟩
        simp only [hdec] at heval
        have hb1 : 1 ≤ b ∧ b < n := by
          unfold decodeCNF3 at hdec
          cases hpu : parseUnary x with
          | none => simp [hpu] at hdec
          | some pr =>
            rcases pr with ⟨b', body⟩
            simp only [hpu, bind, Option.bind_some] at hdec
            split at hdec
            · cases hdc : decodeClauses3 b' body.length body <;> simp [hdc] at hdec
              rcases hdec with ⟨rfl, _⟩
              have hx_eq := (parseUnary_eq_some_iff x b' body).mp hpu
              have := congrArg List.length hx_eq; simp [hxLen] at this; omega
            · simp at hdec
        have hnW := getField_lt W p 0; have hdW := getField_lt W p 1
        have hbW : b < 2 ^ W := lt_trans hb1.2 hnW
        have hp3 : pack3 W n d b < 2 ^ (3 * W) := pack3_lt hnW hdW hbW
        have hp3Lt : pack3 W n d b < 2 ^ satPayBits W := lt_of_lt_of_le hp3 (pow_le_payBits (by omega))
        let h := mkFinGate N 18 (pack3 W n d b) (by decide) hp3Lt
        refine ⟨h, ?_, ?_⟩
        · change satWire N h.val g.val = true
          rw [satWire_eq_19 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp3Lt, gatePay_mkGate hp3Lt]
          right; exact ⟨rfl, shr_eq_zero_of_lt hp3, getField_pack3_0 hnW hdW, getField_pack3_1 hnW hdW⟩
        · rw [eval_satValid z h (gateTag_mkGate hp3Lt)]
          dsimp only; rw [mkFinGate_val, gatePay_mkGate hp3Lt, getField_pack3_0 hnW hdW,
            getField_pack3_1 hnW hdW, getField_pack3_2 hnW hdW hbW]
          exact ⟨hd1, hb1.1, x, w, hxLen, hz_eq, hwle, φ, hdec, heval⟩

theorem eval_anyValid (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 20) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔ ∃ n d, isValidRecordFor z n d := by
  have hk : (satCircuit z.length).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  let N := z.length; let W := satW N
  rw [(satCircuit N).evalGate_orGate (bitsToInput z) hk]
  constructor
  · rintro ⟨h, hwire, hev⟩
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_20 ht, decide_eq_true_eq] at hwire
    rw [eval_validPair z h hwire.1] at hev
    exact ⟨_, _, hev⟩
  · rintro ⟨n, d, hval⟩
    have hbd : 2 * n + d + 3 ≤ N := by
      rcases hval with ⟨_, ⟨x, tail, hx, hz, _, _⟩ | ⟨x, w, hx, hz, _, _⟩⟩
      · have := congrArg List.length hz; simp [header_length, hx] at this; dsimp [N]; omega
      · have := congrArg List.length hz; simp [header_length, hx] at this; dsimp [N]; omega
    have hnW : n < 2 ^ W := lt_two_pow_satW (by omega)
    have hdW : d < 2 ^ W := lt_two_pow_satW (by omega)
    have hp2 : pack2 W n d < 2 ^ (2 * W) := pack2_lt hnW hdW
    have hp2Lt : pack2 W n d < 2 ^ satPayBits W := lt_of_lt_of_le hp2 (pow_le_payBits (by omega))
    let h := mkFinGate N 19 (pack2 W n d) (by decide) hp2Lt
    refine ⟨h, ?_, ?_⟩
    · change satWire N h.val g.val = true
      rw [satWire_eq_20 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp2Lt, gatePay_mkGate hp2Lt]
      exact ⟨rfl, shr_eq_zero_of_lt hp2⟩
    · rw [eval_validPair z h (gateTag_mkGate hp2Lt), mkFinGate_val, gatePay_mkGate hp2Lt,
        getField_pack2_0 hnW, getField_pack2_1 hnW hdW]
      exact hval

theorem eval_notAnyValid (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 22) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔ ¬ ∃ n d, isValidRecordFor z n d := by
  have hk : (satCircuit z.length).kind g = .notGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  let N := z.length; let W := satW N
  have h0P : 0 < 2 ^ satPayBits W := Nat.two_pow_pos _
  let h0 := mkFinGate N 20 0 (by decide) h0P
  have huniq : ∀ h : Fin (satCircuit N).size, (satCircuit N).wire h g = true ↔ h = h0 := by
    intro h
    change satWire N h.val g.val = true ↔ h = h0
    rw [satWire_eq_22 ht, decide_eq_true_eq]
    constructor
    · rintro ⟨hht, hhp⟩
      apply Fin.ext; change h.val = mkGate W 20 0
      rw [← mkGate_reconstruct W h.val, hht, hhp]
    · rintro rfl; exact ⟨gateTag_mkGate h0P, gatePay_mkGate h0P⟩
  rw [(satCircuit N).evalGate_notGate_unique (bitsToInput z) hk huniq]
  have hev := eval_anyValid z h0 (gateTag_mkGate h0P)
  rw [Bool.not_eq_true']
  cases hval : (satCircuit N).evalGate (bitsToInput z) h0 <;> simp_all [N]

theorem eval_validBitTerm (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 21) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      let W := satW z.length; let p := gatePay W g.val
      let i := getField W p 0; let n := getField W p 1; let d := getField W p 2
      1 ≤ i ∧ i < 2 * n + d + 3 ∧ 2 * n + d + 3 ≤ z.length ∧
      isValidRecordFor z n d ∧ z[i]? = some true := by
  have hk : (satCircuit z.length).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  let N := z.length; set W := satW z.length; set p := gatePay W g.val
  set i := getField W p 0; set n := getField W p 1; set d := getField W p 2
  rw [(satCircuit N).evalGate_andGate (bitsToInput z) hk]
  constructor
  · intro hall
    by_cases hbd : 1 ≤ i ∧ i < 2 * n + d + 3 ∧ 2 * n + d + 3 ≤ N
    · have hiN : i < N := by omega
      have hiW := getField_lt W p 0; have hnW := getField_lt W p 1; have hdW := getField_lt W p 2
      have hp2 : pack2 W n d < 2 ^ (2 * W) := pack2_lt hnW hdW
      have hp2Lt : pack2 W n d < 2 ^ satPayBits W := lt_of_lt_of_le hp2 (pow_le_payBits (by omega))
      let hVP := mkFinGate N 19 (pack2 W n d) (by decide) hp2Lt
      have hwVP : (satCircuit N).wire hVP g = true := by
        change satWire N hVP.val g.val = true
        rw [satWire_eq_21 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hp2Lt, gatePay_mkGate hp2Lt]
        left; exact ⟨rfl, shr_eq_zero_of_lt hp2, getField_pack2_0 hnW, getField_pack2_1 hnW hdW⟩
      have hVPEv := (eval_validPair z hVP (gateTag_mkGate hp2Lt)).mp (hall hVP hwVP)
      rw [mkFinGate_val, gatePay_mkGate hp2Lt, getField_pack2_0 hnW, getField_pack2_1 hnW hdW] at hVPEv
      have hiP : i < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
      let hIn := mkFinGate N 2 i (by decide) hiP
      have hwIn : (satCircuit N).wire hIn g = true := by
        change satWire N hIn.val g.val = true
        rw [satWire_eq_21 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP]
        right; exact ⟨rfl, by simpa [one_mul] using shr_eq_zero_of_lt (W := W) (k := 1) (by simpa using hiW), getField_zero_of_lt hiW⟩
      have hInEv := hall hIn hwIn
      rw [mk_inputBit_eval hiN] at hInEv
      exact ⟨hbd.1, hbd.2.1, hbd.2.2, hVPEv, by rw [List.getElem?_eq_getElem hiN, hInEv]⟩
    · let h0 := mkFinGate N 0 0 (by decide) (Nat.two_pow_pos _)
      have hw : (satCircuit N).wire h0 g = true := by
        change satWire N h0.val g.val = true
        rw [satWire_eq_21 ht, if_neg hbd, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hw
      rw [eval_constFalse N _ h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨hi1, hi2, hpt, hvp, hzi⟩ h hwire
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_21 ht, if_pos ⟨hi1, hi2, hpt⟩, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hh0, hh1⟩ | ⟨hht, _, hh0⟩
    · rw [eval_validPair z h hht, hh0, hh1]; exact hvp
    · have hiN : getField W (gatePay W h.val) 0 < N := by dsimp only [i, n, d, p, W] at *; omega
      rw [eval_inputBit N _ h hht hiN]; dsimp [bitsToInput]
      rw [← hh0, List.getElem?_eq_getElem hiN] at hzi
      exact Option.some.inj hzi

theorem eval_invalidBitTerm (z : Bits) (g : Fin (satCircuit z.length).size)
    (ht : gateTag (satW z.length) g.val = 23) :
    (satCircuit z.length).evalGate (bitsToInput z) g = true ↔
      let i := getField (satW z.length) (gatePay (satW z.length) g.val) 0
      1 ≤ i ∧ i ≤ z.length ∧ (¬ ∃ n d, isValidRecordFor z n d) ∧ z[i - 1]? = some true := by
  have hk : (satCircuit z.length).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  let N := z.length; let W := satW N; let i := getField W (gatePay W g.val) 0
  rw [(satCircuit N).evalGate_andGate (bitsToInput z) hk]
  constructor
  · intro hall
    by_cases hbd : 1 ≤ i ∧ i ≤ N
    · have h0P : 0 < 2 ^ satPayBits W := Nat.two_pow_pos _
      let hNot := mkFinGate N 22 0 (by decide) h0P
      have hwNot : (satCircuit N).wire hNot g = true := by
        change satWire N hNot.val g.val = true
        rw [satWire_eq_23 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate h0P, gatePay_mkGate h0P]
        left; exact ⟨rfl, rfl⟩
      have hNotEv := (eval_notAnyValid z hNot (gateTag_mkGate h0P)).mp (hall hNot hwNot)
      have hiN : i - 1 < N := by omega
      have hiW : i - 1 < 2 ^ W := lt_two_pow_satW (by omega)
      have hiP : i - 1 < 2 ^ satPayBits W := lt_payBits_of_lt_W hiW
      let hIn := mkFinGate N 2 (i - 1) (by decide) hiP
      have hwIn : (satCircuit N).wire hIn g = true := by
        change satWire N hIn.val g.val = true
        rw [satWire_eq_23 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP]
        right; exact ⟨rfl, by simpa [one_mul] using shr_eq_zero_of_lt (W := W) (k := 1) (by simpa using hiW), getField_zero_of_lt hiW⟩
      have hInEv := hall hIn hwIn
      rw [mk_inputBit_eval hiN] at hInEv
      exact ⟨hbd.1, hbd.2, hNotEv, by rw [List.getElem?_eq_getElem hiN, hInEv]⟩
    · let h0 := mkFinGate N 0 0 (by decide) (Nat.two_pow_pos _)
      have hw : (satCircuit N).wire h0 g = true := by
        change satWire N h0.val g.val = true
        rw [satWire_eq_23 ht, if_neg hbd, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hw
      rw [eval_constFalse N _ h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨hi1, hiN, hnot, hzi⟩ h hwire
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_23 ht, if_pos ⟨hi1, hiN⟩, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _⟩ | ⟨hht, _, hh0⟩
    · rw [eval_notAnyValid z h hht]; exact hnot
    · have hi1N : getField W (gatePay W h.val) 0 < N := by dsimp only [i, W, N] at *; omega
      rw [eval_inputBit N _ h hht hi1N]; dsimp [bitsToInput]
      rw [← hh0, List.getElem?_eq_getElem hi1N] at hzi
      exact Option.some.inj hzi

theorem isValidRecordFor_unique {z : Bits} {n₁ d₁ n₂ d₂ : ℕ}
    (h1 : isValidRecordFor z n₁ d₁) (h2 : isValidRecordFor z n₂ d₂) : n₁ = n₂ ∧ d₁ = d₂ := by
  have hdrop : ∀ n d, isValidRecordFor z n d → ∃ x t, x.length = n ∧ z.drop 1 = header x d ++ t := by
    rintro n d ⟨_, ⟨x, t, hx, hz, _, _⟩ | ⟨x, w, hx, hz, _, _⟩⟩
    · exact ⟨x, t, hx, by rw [hz]; rfl⟩
    · exact ⟨x, w, hx, by rw [hz]; rfl⟩
  obtain ⟨x₁, t₁, hx₁, hd₁⟩ := hdrop n₁ d₁ h1
  obtain ⟨x₂, t₂, hx₂, hd₂⟩ := hdrop n₂ d₂ h2
  rw [hd₁] at hd₂
  obtain ⟨rfl, rfl, _⟩ := header_append_injective hd₂
  exact ⟨hx₁.symm.trans hx₂, rfl⟩


end Mathproof.FortnowGrochow
