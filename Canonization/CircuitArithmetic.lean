module

public import Canonization.CircuitCore

@[expose] public section

set_option maxHeartbeats 1500000
namespace Mathproof.FortnowGrochow

theorem eval_constFalse (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 0) : (satCircuit N).evalGate x g = false :=
  (satCircuit N).evalGate_const x (by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl)

theorem eval_constTrue (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 1) : (satCircuit N).evalGate x g = true :=
  (satCircuit N).evalGate_const x (by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl)

theorem eval_inputBit (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 2)
    (hi : getField (satW N) (gatePay (satW N) g.val) 0 < N) :
    (satCircuit N).evalGate x g = x ⟨getField (satW N) (gatePay (satW N) g.val) 0, hi⟩ :=
  (satCircuit N).evalGate_input x (by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; simp only [hi, dite_true, ↓reduceDIte])

theorem eval_mulStep (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 3) :
    (satCircuit N).evalGate x g =
      decide (getField (satW N) (gatePay (satW N) g.val) 4 ≤ satW N ∧
        getField (satW N) (gatePay (satW N) g.val) 5 ≤ satW N ∧
        colSum (satW N) (getField (satW N) (gatePay (satW N) g.val) 0)
          (getField (satW N) (gatePay (satW N) g.val) 1)
          (getField (satW N) (gatePay (satW N) g.val) 3) +
          getField (satW N) (gatePay (satW N) g.val) 4 =
          ((getField (satW N) (gatePay (satW N) g.val) 2 >>>
            getField (satW N) (gatePay (satW N) g.val) 3) &&& 1) +
          2 * getField (satW N) (gatePay (satW N) g.val) 5) :=
  (satCircuit N).evalGate_const x (by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl)

theorem eval_notInput (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 4)
    (hi : getField (satW N) (gatePay (satW N) g.val) 0 < N) :
    (satCircuit N).evalGate x g = !(x ⟨getField (satW N) (gatePay (satW N) g.val) 0, hi⟩) := by
  have hk : (satCircuit N).kind g = .notGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  set W := satW N
  set i := getField W (gatePay W g.val) 0
  have hiW : i < 2 ^ satPayBits W :=
    lt_of_lt_of_le (getField_lt W _ 0) (by simpa [one_mul] using pow_le_payBits (W := W) (k := 1) (by omega))
  let h0 : Fin (satCircuit N).size := mkFinGate N 2 i (by decide) hiW
  have huniq : ∀ h : Fin (satCircuit N).size, (satCircuit N).wire h g = true ↔ h = h0 := by
    intro h
    change satWire N h.val g.val = true ↔ h = h0
    rw [satWire_eq_4 ht, decide_eq_true_eq]
    constructor
    · rintro ⟨hht, hhp⟩
      apply Fin.ext
      change h.val = mkGate W 2 i
      rw [← mkGate_reconstruct W h.val, hht, hhp]
    · rintro rfl
      exact ⟨gateTag_mkGate hiW, gatePay_mkGate hiW⟩
  rw [(satCircuit N).evalGate_notGate_unique x hk huniq]
  have hh0t : gateTag W h0.val = 2 := gateTag_mkGate hiW
  have hh0f : getField W (gatePay W h0.val) 0 = i := by
    rw [mkFinGate_val, gatePay_mkGate hiW, getField_zero_of_lt (getField_lt W _ 0)]
  have hev := eval_inputBit N x h0 hh0t (by rw [hh0f]; exact hi)
  rw [hev]; congr 2; exact Fin.ext hh0f

theorem eval_mulBlockCheck (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 5) :
    (satCircuit N).evalGate x g = true ↔
      getField (satW N) (gatePay (satW N) g.val) 3 < satB (satW N) ∧
      ∀ j < satB (satW N),
        extractCarry (satW N) (gatePay (satW N) g.val >>> (4 * satW N)) j ≤ satW N ∧
        extractCarry (satW N) (gatePay (satW N) g.val >>> (4 * satW N)) (j + 1) ≤ satW N ∧
        colSum (satW N) (getField (satW N) (gatePay (satW N) g.val) 0)
          (getField (satW N) (gatePay (satW N) g.val) 1)
          ((getField (satW N) (gatePay (satW N) g.val) 3 <<< satShB (satW N)) + j) +
          extractCarry (satW N) (gatePay (satW N) g.val >>> (4 * satW N)) j =
          ((getField (satW N) (gatePay (satW N) g.val) 2 >>>
            ((getField (satW N) (gatePay (satW N) g.val) 3 <<< satShB (satW N)) + j)) &&& 1) +
          2 * extractCarry (satW N) (gatePay (satW N) g.val >>> (4 * satW N)) (j + 1) := by
  have hk : (satCircuit N).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  set W := satW N; set p := gatePay W g.val
  set a := getField W p 0; set b := getField W p 1; set c := getField W p 2
  set t := getField W p 3; set car := p >>> (4 * W)
  have hW5 : 5 ≤ W := satW_ge_five N
  rw [(satCircuit N).evalGate_andGate x hk]
  constructor
  · intro hall
    by_cases htB : t < satB W
    · refine ⟨htB, fun j hj => ?_⟩
      set k := (t <<< satShB W) + j
      set gIn := extractCarry W car j
      set gOut := extractCarry W car (j + 1)
      have hjB : j < 2 ^ satShB W := by rwa [← satB_eq_pow]
      have hklt : k < 2 ^ W := by
        have hkB2 : k < satB W * satB W := by
          dsimp [k]; rw [Nat.shiftLeft_eq, ← satB_eq_pow]
          have : (t + 1) * satB W ≤ satB W * satB W := Nat.mul_le_mul_right _ htB
          rw [Nat.add_mul, one_mul] at this; omega
        exact lt_trans hkB2 (satB_sq_lt_two_pow hW5)
      have hgIn : gIn < 2 ^ W := lt_trans (extractCarry_lt W car j) (two_pow_satL_lt_two_pow hW5)
      have hgOut : gOut < 2 ^ W := lt_trans (extractCarry_lt W car (j + 1)) (two_pow_satL_lt_two_pow hW5)
      have ha : a < 2 ^ W := getField_lt W p 0
      have hb : b < 2 ^ W := getField_lt W p 1
      have hc : c < 2 ^ W := getField_lt W p 2
      have hpay6 : pack6 W a b c k gIn gOut < 2 ^ (6 * W) := pack6_lt ha hb hc hklt hgIn hgOut
      have hpayLt : pack6 W a b c k gIn gOut < 2 ^ satPayBits W :=
        lt_of_lt_of_le hpay6 (pow_le_payBits (by omega))
      let h : Fin (satCircuit N).size := mkFinGate N 3 (pack6 W a b c k gIn gOut) (by decide) hpayLt
      have hwire : (satCircuit N).wire h g = true := by
        change satWire N h.val g.val = true
        rw [satWire_eq_5 ht, if_pos htB, decide_eq_true_eq, mkFinGate_val,
          gateTag_mkGate hpayLt, gatePay_mkGate hpayLt]
        have hk_shr : k >>> satShB W = t := by
          dsimp [k]
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
            Nat.mul_comm t, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hjB, Nat.add_zero]
        have hk_and : k &&& (satB W - 1) = j := by
          dsimp [k]; rw [satB_eq_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
            Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hjB]
        refine ⟨rfl, shr_eq_zero_of_lt hpay6, getField_pack6_0 ha hb hc hklt hgIn,
          getField_pack6_1 ha hb hc hklt hgIn, getField_pack6_2 ha hb hc hklt hgIn, ?_, ?_, ?_⟩
        · rw [getField_pack6_3 ha hb hc hklt hgIn]; exact hk_shr
        · rw [getField_pack6_4 ha hb hc hklt hgIn, getField_pack6_3 ha hb hc hklt hgIn, hk_and]
        · rw [getField_pack6_5 ha hb hc hklt hgIn hgOut, getField_pack6_3 ha hb hc hklt hgIn, hk_and]
      have hev := hall h hwire
      rw [eval_mulStep N x h (gateTag_mkGate hpayLt), mkFinGate_val, gatePay_mkGate hpayLt,
        getField_pack6_0 ha hb hc hklt hgIn, getField_pack6_1 ha hb hc hklt hgIn,
        getField_pack6_2 ha hb hc hklt hgIn, getField_pack6_3 ha hb hc hklt hgIn,
        getField_pack6_4 ha hb hc hklt hgIn, getField_pack6_5 ha hb hc hklt hgIn hgOut] at hev
      exact of_decide_eq_true hev
    · let h0 : Fin (satCircuit N).size := mkFinGate N 0 0 (by decide) (Nat.two_pow_pos _)
      have hwire : (satCircuit N).wire h0 g = true := by
        change satWire N h0.val g.val = true
        rw [satWire_eq_5 ht, if_neg htB, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hwire
      rw [eval_constFalse N x h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨htB, hsteps⟩ h hwire
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_5 ht, if_pos htB, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hh0, hh1, hh2, hh3, hh4, hh5⟩
    rw [eval_mulStep N x h hht]
    set k := getField W (gatePay W h.val) 3
    set j := k &&& (satB W - 1)
    have hjB : j < satB W := by
      dsimp [j]; rw [satB_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt k (Nat.two_pow_pos _)
    have hkeq : (t <<< satShB W) + j = k := by
      change (getField (satW N) (gatePay (satW N) g.val) 3 <<< satShB (satW N)) + j = k
      rw [← hh3]; dsimp [j]
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, satB_eq_pow, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mul_comm, Nat.div_add_mod]
    rw [hh0, hh1, hh2, hh4, hh5, ← hkeq]
    exact decide_eq_true (hsteps j hjB)

theorem eval_mulBlockValid (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 6) :
    (satCircuit N).evalGate x g = true ↔
      getField (satW N) (gatePay (satW N) g.val) 3 < satB (satW N) ∧
      ∃ γ : ℕ → ℕ,
        γ 0 = getField (satW N) (gatePay (satW N) g.val) 4 ∧
        γ (satB (satW N)) = getField (satW N) (gatePay (satW N) g.val) 5 ∧
        ∀ j < satB (satW N),
          γ j ≤ satW N ∧ γ (j + 1) ≤ satW N ∧
          colSum (satW N) (getField (satW N) (gatePay (satW N) g.val) 0)
            (getField (satW N) (gatePay (satW N) g.val) 1)
            ((getField (satW N) (gatePay (satW N) g.val) 3 <<< satShB (satW N)) + j) + γ j =
            ((getField (satW N) (gatePay (satW N) g.val) 2 >>>
              ((getField (satW N) (gatePay (satW N) g.val) 3 <<< satShB (satW N)) + j)) &&& 1) +
            2 * γ (j + 1) := by
  have hk : (satCircuit N).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  set W := satW N; set p := gatePay W g.val
  set a := getField W p 0; set b := getField W p 1; set c := getField W p 2
  set t := getField W p 3; set gStart := getField W p 4; set gEnd := getField W p 5
  have hW5 : 5 ≤ W := satW_ge_five N
  rw [(satCircuit N).evalGate_orGate x hk]
  constructor
  · rintro ⟨h, hwire, hev⟩
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_6 ht, decide_eq_true_eq] at hwire
    rcases hwire with ⟨htB, hht, hh0, hh1, hh2, hh3, hst, hen⟩
    rw [eval_mulBlockCheck N x h hht] at hev
    rw [hh0, hh1, hh2, hh3] at hev
    exact ⟨htB, fun j => extractCarry W (gatePay W h.val >>> (4 * W)) j, hst, hen, hev.2⟩
  · rintro ⟨htB, γ, hγ0, hγB, hsteps⟩
    have hγL : ∀ j ≤ satB W, γ j < 2 ^ satL W := by
      intro j hj
      by_cases hj0 : j < satB W
      · exact lt_of_le_of_lt (hsteps j hj0).1 (satL_spec W)
      · have hjeq : j = satB W := by omega
        have hBpos : 0 < satB W := by rw [satB_eq_pow]; exact Nat.two_pow_pos _
        have hlast := (hsteps (satB W - 1) (by omega)).2.1
        rw [Nat.sub_add_cancel hBpos] at hlast
        rw [hjeq]; exact lt_of_le_of_lt hlast (satL_spec W)
    set car := packCarries W γ
    have hcarLt : car < 2 ^ (10 * W) := packCarries_lt hW5 hγL
    have ha : a < 2 ^ W := getField_lt W p 0
    have hb : b < 2 ^ W := getField_lt W p 1
    have hc : c < 2 ^ W := getField_lt W p 2
    have htLt : t < 2 ^ W := getField_lt W p 3
    have hpayLt : packCar W a b c t car < 2 ^ satPayBits W := packCar_lt ha hb hc htLt hcarLt
    let h : Fin (satCircuit N).size := mkFinGate N 5 (packCar W a b c t car) (by decide) hpayLt
    refine ⟨h, ?_, ?_⟩
    · change satWire N h.val g.val = true
      rw [satWire_eq_6 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hpayLt,
        gatePay_mkGate hpayLt, getField_packCar_0 ha hb hc htLt, getField_packCar_1 ha hb hc htLt,
        getField_packCar_2 ha hb hc htLt, getField_packCar_3 ha hb hc htLt,
        packCar_shr ha hb hc htLt]
      exact ⟨htB, rfl, rfl, rfl, rfl, rfl,
        by rw [extractCarry_packCarries hγL (Nat.zero_le _), hγ0],
        by rw [extractCarry_packCarries hγL le_rfl, hγB]⟩
    · rw [eval_mulBlockCheck N x h (gateTag_mkGate hpayLt), mkFinGate_val, gatePay_mkGate hpayLt,
        getField_packCar_0 ha hb hc htLt, getField_packCar_1 ha hb hc htLt,
        getField_packCar_2 ha hb hc htLt, getField_packCar_3 ha hb hc htLt,
        packCar_shr ha hb hc htLt]
      refine ⟨htB, fun j hj => ?_⟩
      have hj' : j < satB W := hj
      rw [extractCarry_packCarries hγL (by omega), extractCarry_packCarries hγL (by omega)]
      exact hsteps j hj'

theorem eval_mulGlobalCheck (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 11) :
    (satCircuit N).evalGate x g = true ↔
      extractCarry (satW N) (gatePay (satW N) g.val >>> (4 * satW N)) 0 = 0 ∧
      extractCarry (satW N) (gatePay (satW N) g.val >>> (4 * satW N)) (satB (satW N)) = 0 ∧
      ∀ t < satB (satW N), ∃ γ : ℕ → ℕ,
        γ 0 = extractCarry (satW N) (gatePay (satW N) g.val >>> (4 * satW N)) t ∧
        γ (satB (satW N)) = extractCarry (satW N) (gatePay (satW N) g.val >>> (4 * satW N)) (t + 1) ∧
        ∀ j < satB (satW N),
          γ j ≤ satW N ∧ γ (j + 1) ≤ satW N ∧
          colSum (satW N) (getField (satW N) (gatePay (satW N) g.val) 0)
            (getField (satW N) (gatePay (satW N) g.val) 1) ((t <<< satShB (satW N)) + j) + γ j =
            ((getField (satW N) (gatePay (satW N) g.val) 2 >>> ((t <<< satShB (satW N)) + j)) &&& 1) +
            2 * γ (j + 1) := by
  have hk : (satCircuit N).kind g = .andGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  set W := satW N; set p := gatePay W g.val
  set a := getField W p 0; set b := getField W p 1; set c := getField W p 2
  set car := p >>> (4 * W)
  have hW5 : 5 ≤ W := satW_ge_five N
  rw [(satCircuit N).evalGate_andGate x hk]
  constructor
  · intro hall
    by_cases hbd : extractCarry W car 0 = 0 ∧ extractCarry W car (satB W) = 0
    · refine ⟨hbd.1, hbd.2, fun t htB => ?_⟩
      have ha : a < 2 ^ W := getField_lt W p 0
      have hb : b < 2 ^ W := getField_lt W p 1
      have hc : c < 2 ^ W := getField_lt W p 2
      have htLt : t < 2 ^ W := lt_trans (lt_of_lt_of_le htB (Nat.le_mul_of_pos_right _ (by rw [satB_eq_pow]; exact Nat.two_pow_pos _))) (satB_sq_lt_two_pow hW5)
      have hg0 : extractCarry W car t < 2 ^ W := lt_trans (extractCarry_lt W car t) (two_pow_satL_lt_two_pow hW5)
      have hg1 : extractCarry W car (t + 1) < 2 ^ W := lt_trans (extractCarry_lt W car (t + 1)) (two_pow_satL_lt_two_pow hW5)
      have hpay6 : pack6 W a b c t (extractCarry W car t) (extractCarry W car (t + 1)) < 2 ^ (6 * W) :=
        pack6_lt ha hb hc htLt hg0 hg1
      have hpayLt : pack6 W a b c t (extractCarry W car t) (extractCarry W car (t + 1)) < 2 ^ satPayBits W :=
        lt_of_lt_of_le hpay6 (pow_le_payBits (by omega))
      let h : Fin (satCircuit N).size := mkFinGate N 6 _ (by decide) hpayLt
      have hwire : (satCircuit N).wire h g = true := by
        change satWire N h.val g.val = true
        rw [satWire_eq_11 ht, if_pos hbd, decide_eq_true_eq, mkFinGate_val,
          gateTag_mkGate hpayLt, gatePay_mkGate hpayLt]
        exact ⟨rfl, shr_eq_zero_of_lt hpay6, getField_pack6_0 ha hb hc htLt hg0,
          getField_pack6_1 ha hb hc htLt hg0, getField_pack6_2 ha hb hc htLt hg0,
          by rw [getField_pack6_3 ha hb hc htLt hg0]; exact htB,
          by rw [getField_pack6_4 ha hb hc htLt hg0, getField_pack6_3 ha hb hc htLt hg0],
          by rw [getField_pack6_5 ha hb hc htLt hg0 hg1, getField_pack6_3 ha hb hc htLt hg0]⟩
      have hev := hall h hwire
      rw [eval_mulBlockValid N x h (gateTag_mkGate hpayLt), mkFinGate_val, gatePay_mkGate hpayLt,
        getField_pack6_0 ha hb hc htLt hg0, getField_pack6_1 ha hb hc htLt hg0,
        getField_pack6_2 ha hb hc htLt hg0, getField_pack6_3 ha hb hc htLt hg0,
        getField_pack6_4 ha hb hc htLt hg0, getField_pack6_5 ha hb hc htLt hg0 hg1] at hev
      exact hev.2
    · let h0 : Fin (satCircuit N).size := mkFinGate N 0 0 (by decide) (Nat.two_pow_pos _)
      have hwire : (satCircuit N).wire h0 g = true := by
        change satWire N h0.val g.val = true
        rw [satWire_eq_11 ht, if_neg hbd, decide_eq_true_eq]
        exact ⟨gateTag_mkGate (Nat.two_pow_pos _), gatePay_mkGate (Nat.two_pow_pos _)⟩
      have hev := hall h0 hwire
      rw [eval_constFalse N x h0 (gateTag_mkGate (Nat.two_pow_pos _))] at hev
      cases hev
  · rintro ⟨h0, hB, hblocks⟩ h hwire
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_11 ht, if_pos ⟨h0, hB⟩, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hh0, hh1, hh2, hh3, hh4, hh5⟩
    rw [eval_mulBlockValid N x h hht]
    rw [hh0, hh1, hh2, hh4, hh5]
    exact ⟨hh3, hblocks _ hh3⟩

theorem eval_mulEq (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 14) :
    (satCircuit N).evalGate x g = true ↔
      getField (satW N) (gatePay (satW N) g.val) 0 *
        getField (satW N) (gatePay (satW N) g.val) 1 =
      getField (satW N) (gatePay (satW N) g.val) 2 := by
  have hk : (satCircuit N).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  set W := satW N; set p := gatePay W g.val
  set a := getField W p 0; set b := getField W p 1; set c := getField W p 2
  have hW5 : 5 ≤ W := satW_ge_five N
  have ha : a < 2 ^ W := getField_lt W p 0
  have hb : b < 2 ^ W := getField_lt W p 1
  have hc : c < 2 ^ W := getField_lt W p 2
  have hK : 2 * W ≤ satB W * satB W := Nat.le_of_lt (satB_sq_gt_two_W W)
  have hBpos : 0 < satB W := by rw [satB_eq_pow]; exact Nat.two_pow_pos _
  rw [(satCircuit N).evalGate_orGate x hk, mul_eq_iff_carry_chain ha hb hc hK]
  constructor
  · rintro ⟨h, hwire, hev⟩
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_14 ht, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, hh0, hh1, hh2, _⟩
    rw [eval_mulGlobalCheck N x h hht] at hev
    rw [hh0, hh1, hh2] at hev
    rcases hev with ⟨h0, hB, hblocks⟩
    let blk : (t : ℕ) → t < satB W → ℕ → ℕ := fun t htB => (hblocks t htB).choose
    have hblk : ∀ t (htB : t < satB W),
        blk t htB 0 = extractCarry W (gatePay W h.val >>> (4 * W)) t ∧
        blk t htB (satB W) = extractCarry W (gatePay W h.val >>> (4 * W)) (t + 1) ∧
        ∀ j < satB W,
          blk t htB j ≤ W ∧ blk t htB (j + 1) ≤ W ∧
          colSum W a b ((t <<< satShB W) + j) + blk t htB j =
            ((c >>> ((t <<< satShB W) + j)) &&& 1) + 2 * blk t htB (j + 1) :=
      fun t htB => (hblocks t htB).choose_spec
    let γ : ℕ → ℕ := fun k =>
      if hk : k < satB W * satB W then
        blk (k / satB W) (Nat.div_lt_of_lt_mul hk) (k % satB W)
      else 0
    refine ⟨γ, ?_, ?_, ?_⟩
    · have h0lt : 0 < satB W * satB W := Nat.mul_pos hBpos hBpos
      simp only [γ, h0lt, ↓reduceDIte, Nat.zero_div, Nat.zero_mod]
      rw [(hblk 0 hBpos).1, h0]
    · simp [γ]
    · intro k hklt
      set t := k / satB W
      set j := k % satB W
      have htB : t < satB W := Nat.div_lt_of_lt_mul hklt
      have hjB : j < satB W := Nat.mod_lt k hBpos
      have hdm : satB W * t + j = k := Nat.div_add_mod k (satB W)
      have hkeq : (t <<< satShB W) + j = k := by
        rw [Nat.shiftLeft_eq, ← satB_eq_pow, Nat.mul_comm]; exact hdm
      have hγk : γ k = blk t htB j := by simp only [γ, hklt, ↓reduceDIte]; rfl
      have hγk1 : γ (k + 1) = blk t htB (j + 1) := by
        by_cases hjlast : j + 1 < satB W
        · have hk1lt : k + 1 < satB W * satB W := by
            have h1 : (t + 1) * satB W ≤ satB W * satB W := Nat.mul_le_mul_right _ htB
            rw [Nat.add_mul, one_mul, Nat.mul_comm t] at h1; omega
          simp only [γ, hk1lt, ↓reduceDIte]
          have hk_eq : k + 1 = (j + 1) + satB W * t := by omega
          have hdiv1 : (k + 1) / satB W = t := by
            rw [hk_eq, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hjlast, Nat.zero_add]
          have hmod1 : (k + 1) % satB W = j + 1 := by
            rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjlast]
          simp only [hdiv1, hmod1]
        · have hjeq : j + 1 = satB W := by omega
          have hk1_eq : k + 1 = satB W * (t + 1) := by rw [Nat.mul_succ]; omega
          by_cases htlast : t + 1 < satB W
          · have hk1lt : k + 1 < satB W * satB W := by
              rw [hk1_eq]; exact Nat.mul_lt_mul_of_pos_left htlast hBpos
            simp only [γ, hk1lt, ↓reduceDIte]
            have hdiv1 : (k + 1) / satB W = t + 1 := by
              rw [hk1_eq, Nat.mul_div_cancel_left _ hBpos]
            have hmod1 : (k + 1) % satB W = 0 := by
              rw [hk1_eq, Nat.mul_mod_right]
            have h1 : blk ((k + 1) / satB W) (Nat.div_lt_of_lt_mul hk1lt) ((k + 1) % satB W) =
                blk (t + 1) htlast 0 := by simp only [hdiv1, hmod1]
            rw [h1, (hblk (t + 1) htlast).1, hjeq, (hblk t htB).2.1]
          · have hteq : t + 1 = satB W := by omega
            have hk1eq : k + 1 = satB W * satB W := by rw [hk1_eq, hteq]
            simp only [γ, hk1eq, lt_irrefl, ↓reduceDIte]
            rw [hjeq, (hblk t htB).2.1, hteq, hB]
      rw [hγk, hγk1]
      have hst := (hblk t htB).2.2 j hjB
      rw [hkeq] at hst
      exact hst
  · rintro ⟨γ, hγ0, hγK, hsteps⟩
    have hγL : ∀ t ≤ satB W, γ (t * satB W) < 2 ^ satL W := by
      intro t ht
      by_cases htB : t < satB W
      · have hlt : t * satB W < satB W * satB W := Nat.mul_lt_mul_of_pos_right htB hBpos
        exact lt_of_le_of_lt (hsteps _ hlt).1 (satL_spec W)
      · have hteq : t = satB W := by omega
        rw [hteq, hγK]; exact Nat.two_pow_pos _
    set car := packCarries W (fun t => γ (t * satB W))
    have hcarLt : car < 2 ^ (10 * W) := packCarries_lt hW5 hγL
    have h0Lt : 0 < 2 ^ W := Nat.two_pow_pos W
    have hpayLt : packCar W a b c 0 car < 2 ^ satPayBits W := packCar_lt ha hb hc h0Lt hcarLt
    let h : Fin (satCircuit N).size := mkFinGate N 11 (packCar W a b c 0 car) (by decide) hpayLt
    refine ⟨h, ?_, ?_⟩
    · change satWire N h.val g.val = true
      rw [satWire_eq_14 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hpayLt,
        gatePay_mkGate hpayLt, getField_packCar_0 ha hb hc h0Lt, getField_packCar_1 ha hb hc h0Lt,
        getField_packCar_2 ha hb hc h0Lt, getField_packCar_3 ha hb hc h0Lt]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [eval_mulGlobalCheck N x h (gateTag_mkGate hpayLt), mkFinGate_val, gatePay_mkGate hpayLt,
        getField_packCar_0 ha hb hc h0Lt, getField_packCar_1 ha hb hc h0Lt,
        getField_packCar_2 ha hb hc h0Lt, packCar_shr ha hb hc h0Lt]
      refine ⟨by rw [extractCarry_packCarries hγL (Nat.zero_le _), Nat.zero_mul, hγ0],
        by rw [extractCarry_packCarries hγL le_rfl, hγK], fun t htB => ?_⟩
      have htB' : t < satB W := htB
      refine ⟨fun j => γ (t * satB W + j),
        by dsimp only; rw [extractCarry_packCarries hγL (by omega), Nat.add_zero],
        by dsimp only; rw [extractCarry_packCarries hγL (by omega), Nat.succ_mul],
        fun j hjB => ?_⟩
      have hjB' : j < satB W := hjB
      have hk_eq : (t <<< satShB W) + j = t * satB W + j := by
        rw [Nat.shiftLeft_eq, ← satB_eq_pow]
      have hklt : t * satB W + j < satB W * satB W := by
        have : (t + 1) * satB W ≤ satB W * satB W := Nat.mul_le_mul_right _ htB'
        rw [Nat.add_mul, one_mul] at this; omega
      change γ (t * satB W + j) ≤ W ∧ γ (t * satB W + (j + 1)) ≤ W ∧
        colSum W a b ((t <<< satShB W) + j) + γ (t * satB W + j) =
          ((c >>> ((t <<< satShB W) + j)) &&& 1) + 2 * γ (t * satB W + (j + 1))
      rw [hk_eq, show t * satB W + (j + 1) = (t * satB W + j) + 1 by omega]
      exact hsteps (t * satB W + j) hklt

theorem eval_notMulEq (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 15) :
    (satCircuit N).evalGate x g = true ↔
      getField (satW N) (gatePay (satW N) g.val) 0 *
        getField (satW N) (gatePay (satW N) g.val) 1 ≠
      getField (satW N) (gatePay (satW N) g.val) 2 := by
  have hk : (satCircuit N).kind g = .notGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  set W := satW N; set p := gatePay W g.val
  set a := getField W p 0; set b := getField W p 1; set c := getField W p 2
  have ha := getField_lt W p 0; have hb := getField_lt W p 1; have hc := getField_lt W p 2
  have hp3 : pack3 W a b c < 2 ^ (3 * W) := pack3_lt ha hb hc
  have hpayLt : pack3 W a b c < 2 ^ satPayBits W := lt_of_lt_of_le hp3 (pow_le_payBits (by omega))
  let h0 : Fin (satCircuit N).size := mkFinGate N 14 (pack3 W a b c) (by decide) hpayLt
  have huniq : ∀ h : Fin (satCircuit N).size, (satCircuit N).wire h g = true ↔ h = h0 := by
    intro h
    change satWire N h.val g.val = true ↔ h = h0
    rw [satWire_eq_15 ht, decide_eq_true_eq]
    constructor
    · rintro ⟨hht, hhi, hh0, hh1, hh2⟩
      apply Fin.ext
      change h.val = mkGate W 14 (pack3 W a b c)
      rw [← mkGate_reconstruct W h.val, hht, pay_eq_pack3 hhi, hh0, hh1, hh2]
    · rintro rfl
      rw [mkFinGate_val, gateTag_mkGate hpayLt, gatePay_mkGate hpayLt]
      exact ⟨rfl, shr_eq_zero_of_lt hp3, getField_pack3_0 ha hb, getField_pack3_1 ha hb, getField_pack3_2 ha hb hc⟩
  rw [(satCircuit N).evalGate_notGate_unique x hk huniq]
  have hev := eval_mulEq N x h0 (gateTag_mkGate hpayLt)
  rw [mkFinGate_val, gatePay_mkGate hpayLt, getField_pack3_0 ha hb, getField_pack3_1 ha hb, getField_pack3_2 ha hb hc] at hev
  rw [Bool.not_eq_true']
  cases hval : (satCircuit N).evalGate x h0 <;> simp_all [a, b, c]

theorem eval_divides (N : ℕ) (x : Fin N → Bool) (g : Fin (satCircuit N).size)
    (ht : gateTag (satW N) g.val = 16)
    (hs : 1 ≤ getField (satW N) (gatePay (satW N) g.val) 0) :
    (satCircuit N).evalGate x g = true ↔
      ∃ m, getField (satW N) (gatePay (satW N) g.val) 0 * m =
        getField (satW N) (gatePay (satW N) g.val) 1 := by
  have hk : (satCircuit N).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [ht]; rfl
  set W := satW N; set p := gatePay W g.val
  set s := getField W p 0; set L := getField W p 1
  have hsLt := getField_lt W p 0; have hLLt := getField_lt W p 1
  rw [(satCircuit N).evalGate_orGate x hk]
  constructor
  · rintro ⟨h, hwire, hev⟩
    change satWire N h.val g.val = true at hwire
    rw [satWire_eq_16 ht, decide_eq_true_eq] at hwire
    rcases hwire with ⟨hht, _, hh0, hh2⟩
    rw [eval_mulEq N x h hht] at hev
    rw [hh0, hh2] at hev
    exact ⟨getField W (gatePay W h.val) 1, hev⟩
  · rintro ⟨m, hm⟩
    have hmLt : m < 2 ^ W := by
      have : m ≤ s * m := Nat.le_mul_of_pos_left m hs
      omega
    have hp3 : pack3 W s m L < 2 ^ (3 * W) := pack3_lt hsLt hmLt hLLt
    have hpayLt : pack3 W s m L < 2 ^ satPayBits W := lt_of_lt_of_le hp3 (pow_le_payBits (by omega))
    let h : Fin (satCircuit N).size := mkFinGate N 14 (pack3 W s m L) (by decide) hpayLt
    refine ⟨h, ?_, ?_⟩
    · change satWire N h.val g.val = true
      rw [satWire_eq_16 ht, decide_eq_true_eq, mkFinGate_val, gateTag_mkGate hpayLt, gatePay_mkGate hpayLt]
      exact ⟨rfl, shr_eq_zero_of_lt hp3, getField_pack3_0 hsLt hmLt, getField_pack3_2 hsLt hmLt hLLt⟩
    · rw [eval_mulEq N x h (gateTag_mkGate hpayLt), mkFinGate_val, gatePay_mkGate hpayLt,
        getField_pack3_0 hsLt hmLt, getField_pack3_1 hsLt hmLt, getField_pack3_2 hsLt hmLt hLLt]
      exact hm


end Mathproof.FortnowGrochow
