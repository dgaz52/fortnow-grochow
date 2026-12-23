module

public import Canonization.CircuitValidation

@[expose] public section

set_option maxHeartbeats 1500000
namespace Mathproof.FortnowGrochow

/-- Main circuit evaluation theorem: `satCircuit` computes `f_SAT` on every bitstring `z`. -/
theorem satCircuit_eval (z : Bits) :
    (satCircuit z.length).evalCircuit (bitsToInput z) = f_SAT z := by
  let N := z.length; let W := satW N
  have h0P : 0 < 2 ^ satPayBits W := Nat.two_pow_pos _
  -- Split on whether `z` is a valid anchor/witness record
  by_cases hvalid : ∃ n d, isValidRecordFor z n d
  · obtain ⟨n, d, hnd⟩ := hvalid
    have hpt : 2 * n + d + 3 ≤ N := by
      rcases hnd with ⟨_, ⟨x', t, hx', hz, _, _⟩ | ⟨x', w, hx', hz, _, _⟩⟩
      · have := congrArg List.length hz; simp [header_length, hx'] at this; dsimp [N]; omega
      · have := congrArg List.length hz; simp [header_length, hx'] at this; dsimp [N]; omega
    have hex_hdr : ∃ x, x.length = n ∧ f_SAT z = false :: header x d ∧
        (∀ i, 1 ≤ i → i < 2 * n + d + 3 →
          (false :: header x d)[i]? = z[i]?) := by
      rcases hnd with ⟨hd1, ⟨x, tail, hxLen, hz_eq, hzero, hlen⟩ | ⟨x, w, hxLen, hz_eq, hwle, heval⟩⟩
      · refine ⟨x, hxLen, ?_, fun i hi1 hi2 => ?_⟩
        · rw [hz_eq]; simp [f_SAT, hd1, hzero, hlen, hxLen]
        · have hidx : i < (false :: header x d).length := by simp [header_length, hxLen]; omega
          rw [hz_eq, List.getElem?_append_left hidx]
      · refine ⟨x, hxLen, ?_, fun i hi1 hi2 => ?_⟩
        · rw [hz_eq]; simp [f_SAT, hd1, hwle, heval, hxLen]
        · have hidx : i - 1 < (header x d).length := by simp [header_length, hxLen]; omega
          rw [hz_eq]
          cases i with
          | zero => omega
          | succ k =>
            simp only [List.cons_append, List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by omega : k < (header x d).length)]
    obtain ⟨x, hxLen, hf_eq, hbit_eq⟩ := hex_hdr
    have houtLen : (f_SAT z).length = 2 * n + d + 3 := by
      rw [hf_eq]; simp [header_length, hxLen]
    apply (satCircuit N).evalCircuit_eq_of_spec (bitsToInput z) (f_SAT z)
    · change (f_SAT z).length ≤ N + 1; omega
    · intro i
      rw [houtLen]
      set g := (satCircuit N).maskGate i
      have hiW : i.val < 2 ^ satW N := lt_two_pow_satW i.isLt
      have hiP : i.val < 2 ^ satPayBits (satW N) := lt_payBits_of_lt_W hiW
      have hgt : gateTag (satW N) g.val = 25 := gateTag_mkGate hiP
      have hgp : gatePay (satW N) g.val = i.val := gatePay_mkGate hiP
      have hgf0 : getField (satW N) (gatePay (satW N) g.val) 0 = i.val := by rw [hgp, getField_zero_of_lt hiW]
      have hk : (satCircuit N).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [hgt]; rfl
      rw [Bool.eq_iff_iff, (satCircuit N).evalGate_orGate (bitsToInput z) hk, decide_eq_true_eq]
      by_cases hi0 : i.val = 0
      · constructor
        · intro _; omega
        · intro _
          let h1 := mkFinGate N 1 0 (by decide) h0P
          refine ⟨h1, ?_, eval_constTrue N _ h1 (gateTag_mkGate h0P)⟩
          change satWire N h1.val g.val = true
          rw [satWire_eq_25 hgt, if_pos (by rw [hgf0]; exact hi0), decide_eq_true_eq,
            mkFinGate_val, gateTag_mkGate h0P, gatePay_mkGate h0P]
          exact ⟨rfl, rfl⟩
      · constructor
        · rintro ⟨h, hwire, hev⟩
          change satWire N h.val g.val = true at hwire
          rw [satWire_eq_25 hgt, if_neg (by rw [hgf0]; exact hi0), decide_eq_true_eq, hgf0] at hwire
          rcases hwire with ⟨hht, _⟩ | ⟨hht, _, hilt, _⟩
          · rw [eval_notAnyValid z h hht] at hev
            exact absurd ⟨n, d, hnd⟩ hev
          · rw [eval_validPair z h hht] at hev
            obtain ⟨hn_eq, hd_eq⟩ := isValidRecordFor_unique hev hnd
            rw [hn_eq, hd_eq] at hilt; exact hilt
        · intro hilt
          have hnW : n < 2 ^ satW N := lt_two_pow_satW (by omega)
          have hdW : d < 2 ^ satW N := lt_two_pow_satW (by omega)
          have hp2 : pack2 (satW N) n d < 2 ^ (2 * satW N) := pack2_lt hnW hdW
          have hp2Lt : pack2 (satW N) n d < 2 ^ satPayBits (satW N) := lt_of_lt_of_le hp2 (pow_le_payBits (by omega))
          let h := mkFinGate N 19 (pack2 (satW N) n d) (by decide) hp2Lt
          refine ⟨h, ?_, ?_⟩
          · change satWire N h.val g.val = true
            rw [satWire_eq_25 hgt, if_neg (by rw [hgf0]; exact hi0), decide_eq_true_eq, hgf0,
              mkFinGate_val, gateTag_mkGate hp2Lt, gatePay_mkGate hp2Lt,
              getField_pack2_0 hnW, getField_pack2_1 hnW hdW]
            right; exact ⟨rfl, shr_eq_zero_of_lt hp2, hilt, hpt⟩
          · rw [eval_validPair z h (gateTag_mkGate hp2Lt), mkFinGate_val, gatePay_mkGate hp2Lt,
              getField_pack2_0 hnW, getField_pack2_1 hnW hdW]
            exact hnd
    · intro i hi
      set g := (satCircuit N).valGate i
      have hiW : i.val < 2 ^ satW N := lt_two_pow_satW i.isLt
      have hiP : i.val < 2 ^ satPayBits (satW N) := lt_payBits_of_lt_W hiW
      have hgt : gateTag (satW N) g.val = 24 := gateTag_mkGate hiP
      have hgp : gatePay (satW N) g.val = i.val := gatePay_mkGate hiP
      have hgf0 : getField (satW N) (gatePay (satW N) g.val) 0 = i.val := by rw [hgp, getField_zero_of_lt hiW]
      have hk : (satCircuit N).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [hgt]; rfl
      rw [Bool.eq_iff_iff, (satCircuit N).evalGate_orGate (bitsToInput z) hk]
      by_cases hi0 : i.val = 0
      · have hout0 : (f_SAT z)[i.val]'hi = false := by simp [hf_eq, hi0]
        rw [hout0]; simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
        intro h hwire hev
        change satWire N h.val g.val = true at hwire
        rw [satWire_eq_24 hgt, if_pos (by rw [hgf0]; exact hi0), decide_eq_true_eq] at hwire
        rw [eval_notAnyValid z h hwire.1] at hev
        exact hev ⟨n, d, hnd⟩
      · have hilt : i.val < 2 * n + d + 3 := by omega
        have houti : (f_SAT z)[i.val]'hi = z[i.val]'(by omega) := by
          have hb := hbit_eq i.val (by omega) hilt
          rw [← hf_eq, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i.val < z.length)] at hb
          exact Option.some.inj hb
        rw [houti]
        constructor
        · rintro ⟨h, hwire, hev⟩
          change satWire N h.val g.val = true at hwire
          rw [satWire_eq_24 hgt, if_neg (by rw [hgf0]; exact hi0), decide_eq_true_eq, hgf0] at hwire
          rcases hwire with ⟨hht, _, _⟩ | ⟨hht, _, hh0⟩
          · have hev' := (eval_invalidBitTerm z h hht).mp hev
            exact absurd ⟨n, d, hnd⟩ hev'.2.2.1
          · have hev' := (eval_validBitTerm z h hht).mp hev
            dsimp only at hev'; rw [hh0] at hev'
            have hzi := hev'.2.2.2.2
            rw [List.getElem?_eq_getElem (by omega : i.val < z.length)] at hzi
            exact Option.some.inj hzi
        · intro hzi
          have hnW : n < 2 ^ satW N := lt_two_pow_satW (by omega)
          have hdW : d < 2 ^ satW N := lt_two_pow_satW (by omega)
          have hp3 : pack3 (satW N) i.val n d < 2 ^ (3 * satW N) := pack3_lt hiW hnW hdW
          have hp3Lt : pack3 (satW N) i.val n d < 2 ^ satPayBits (satW N) := lt_of_lt_of_le hp3 (pow_le_payBits (by omega))
          let h := mkFinGate N 21 (pack3 (satW N) i.val n d) (by decide) hp3Lt
          refine ⟨h, ?_, ?_⟩
          · change satWire N h.val g.val = true
            rw [satWire_eq_24 hgt, if_neg (by rw [hgf0]; exact hi0), decide_eq_true_eq, hgf0,
              mkFinGate_val, gateTag_mkGate hp3Lt, gatePay_mkGate hp3Lt, getField_pack3_0 hiW hnW]
            right; exact ⟨rfl, shr_eq_zero_of_lt hp3, rfl⟩
          · rw [eval_validBitTerm z h (gateTag_mkGate hp3Lt)]
            dsimp only; rw [mkFinGate_val, gatePay_mkGate hp3Lt, getField_pack3_0 hiW hnW,
              getField_pack3_1 hiW hnW, getField_pack3_2 hiW hnW hdW]
            exact ⟨by omega, hilt, hpt, hnd, by rw [List.getElem?_eq_getElem (by omega), hzi]⟩
  · -- Invalid case: `f_SAT z = true :: z`
    have hf_eq : f_SAT z = true :: z := by
      cases z with
      | nil => rfl
      | cons b rest =>
        cases b
        · simp only [f_SAT]
          cases hp : parseHeader rest with
          | none => rfl
          | some triple =>
            rcases triple with ⟨x, d, tail⟩
            simp only []
            split
            · rename_i hcond
              have hrest := (parseHeader_eq_some_iff rest x d tail).mp hp
              exfalso; exact hvalid ⟨x.length, d, hcond.1, Or.inl ⟨x, tail, rfl, by rw [hrest]; rfl, hcond.2.1, hcond.2.2⟩⟩
            · rfl
        · simp only [f_SAT]
          cases hp : parseHeader rest with
          | none => rfl
          | some triple =>
            rcases triple with ⟨x, d, w⟩
            simp only []
            split
            · rename_i hcond
              have hrest := (parseHeader_eq_some_iff rest x d w).mp hp
              exfalso; exact hvalid ⟨x.length, d, hcond.1, Or.inr ⟨x, w, rfl, by rw [hrest]; rfl, hcond.2.1, hcond.2.2⟩⟩
            · rfl
    have houtLen : (f_SAT z).length = N + 1 := by rw [hf_eq]; rfl
    apply (satCircuit N).evalCircuit_eq_of_spec (bitsToInput z) (f_SAT z)
    · change (f_SAT z).length ≤ N + 1; omega
    · intro i
      rw [houtLen, decide_eq_true (show i.val < N + 1 from i.isLt)]
      set g := (satCircuit N).maskGate i
      have hiW : i.val < 2 ^ satW N := lt_two_pow_satW i.isLt
      have hiP : i.val < 2 ^ satPayBits (satW N) := lt_payBits_of_lt_W hiW
      have hgt : gateTag (satW N) g.val = 25 := gateTag_mkGate hiP
      have hgp : gatePay (satW N) g.val = i.val := gatePay_mkGate hiP
      have hgf0 : getField (satW N) (gatePay (satW N) g.val) 0 = i.val := by rw [hgp, getField_zero_of_lt hiW]
      have hk : (satCircuit N).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [hgt]; rfl
      rw [(satCircuit N).evalGate_orGate (bitsToInput z) hk]
      by_cases hi0 : i.val = 0
      · let h1 := mkFinGate N 1 0 (by decide) h0P
        refine ⟨h1, ?_, eval_constTrue N _ h1 (gateTag_mkGate h0P)⟩
        change satWire N h1.val g.val = true
        rw [satWire_eq_25 hgt, if_pos (by rw [hgf0]; exact hi0), decide_eq_true_eq,
          mkFinGate_val, gateTag_mkGate h0P, gatePay_mkGate h0P]
        exact ⟨rfl, rfl⟩
      · let hNot := mkFinGate N 22 0 (by decide) h0P
        refine ⟨hNot, ?_, (eval_notAnyValid z hNot (gateTag_mkGate h0P)).mpr hvalid⟩
        change satWire N hNot.val g.val = true
        rw [satWire_eq_25 hgt, if_neg (by rw [hgf0]; exact hi0), decide_eq_true_eq,
          mkFinGate_val, gateTag_mkGate h0P, gatePay_mkGate h0P]
        left; exact ⟨rfl, rfl⟩
    · intro i hi
      set g := (satCircuit N).valGate i
      have hiW : i.val < 2 ^ satW N := lt_two_pow_satW i.isLt
      have hiP : i.val < 2 ^ satPayBits (satW N) := lt_payBits_of_lt_W hiW
      have hgt : gateTag (satW N) g.val = 24 := gateTag_mkGate hiP
      have hgp : gatePay (satW N) g.val = i.val := gatePay_mkGate hiP
      have hgf0 : getField (satW N) (gatePay (satW N) g.val) 0 = i.val := by rw [hgp, getField_zero_of_lt hiW]
      have hk : (satCircuit N).kind g = .orGate := by rw [satCircuit_kind]; unfold satKind; dsimp only; rw [hgt]; rfl
      rw [Bool.eq_iff_iff, (satCircuit N).evalGate_orGate (bitsToInput z) hk]
      by_cases hi0 : i.val = 0
      · have hout0 : (f_SAT z)[i.val]'hi = true := by simp [hf_eq, hi0]
        rw [hout0]; simp only [iff_true]
        let hNot := mkFinGate N 22 0 (by decide) h0P
        refine ⟨hNot, ?_, (eval_notAnyValid z hNot (gateTag_mkGate h0P)).mpr hvalid⟩
        change satWire N hNot.val g.val = true
        rw [satWire_eq_24 hgt, if_pos (by rw [hgf0]; exact hi0), decide_eq_true_eq,
          mkFinGate_val, gateTag_mkGate h0P, gatePay_mkGate h0P]
        exact ⟨rfl, rfl⟩
      · have hiN : i.val ≤ N := Nat.le_of_lt_succ i.isLt
        have houti : (f_SAT z)[i.val]'hi = z[i.val - 1]'(by omega) := by
          have hb : (f_SAT z)[i.val]? = z[i.val - 1]? := by
            rw [hf_eq]
            have hsucc : i.val = (i.val - 1) + 1 := by omega
            conv_lhs => rw [hsucc]
            rfl
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i.val - 1 < z.length)] at hb
          exact Option.some.inj hb
        rw [houti]
        constructor
        · rintro ⟨h, hwire, hev⟩
          change satWire N h.val g.val = true at hwire
          rw [satWire_eq_24 hgt, if_neg (by rw [hgf0]; exact hi0), decide_eq_true_eq, hgf0] at hwire
          rcases hwire with ⟨hht, _, hh0⟩ | ⟨hht, _, _⟩
          · have hev' := (eval_invalidBitTerm z h hht).mp hev
            dsimp only at hev'; rw [hh0] at hev'
            have hzi := hev'.2.2.2
            rw [List.getElem?_eq_getElem (by omega : i.val - 1 < z.length)] at hzi
            exact Option.some.inj hzi
          · have hev' := (eval_validBitTerm z h hht).mp hev
            exact absurd ⟨_, _, hev'.2.2.2.1⟩ hvalid
        · intro hzi
          let h := mkFinGate N 23 i.val (by decide) hiP
          refine ⟨h, ?_, ?_⟩
          · change satWire N h.val g.val = true
            rw [satWire_eq_24 hgt, if_neg (by rw [hgf0]; exact hi0), decide_eq_true_eq, hgf0,
              mkFinGate_val, gateTag_mkGate hiP, gatePay_mkGate hiP, getField_zero_of_lt hiW]
            left; exact ⟨rfl, by simpa [one_mul] using shr_eq_zero_of_lt (W := satW N) (k := 1) (by simpa using hiW), rfl⟩
          · rw [eval_invalidBitTerm z h (gateTag_mkGate hiP)]
            dsimp only; rw [mkFinGate_val, gatePay_mkGate hiP, getField_zero_of_lt hiW]
            exact ⟨by omega, hiN, hvalid, by rw [List.getElem?_eq_getElem (by omega), hzi]⟩


end Mathproof.FortnowGrochow
