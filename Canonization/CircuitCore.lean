module

public import Canonization.Basic
public import Canonization.Encodings
public import Canonization.SATCore
public import Canonization.FixedSATDefs
public import Canonization.LogSpaceAC0

@[expose] public section


/-!
# DLOGTIME-Uniform `AC^0` Circuit Family for `f_SAT`

Constructs a concrete `DLOGTIMEUniformAC0Family` of constant depth (`D = 12`),
polynomial size, with concrete bit-costed `DLogTimeMachine` uniformity witnesses
for all 8 Direct Connection Language queries computing `f_SAT : Bits → Bits`,
and proves `f_SAT_in_DLOGTIMEUniformAC0 : InDLOGTIMEUniformAC0 f_SAT`.
-/

set_option maxHeartbeats 1500000
namespace Mathproof.FortnowGrochow

/-! ## Section 1: Bit-Packing Parameters and Arithmetic Bounds -/

/-- Field bit-width `W(N) = ⌊log₂(N + 1)⌋ + 5`. -/
def satW (N : ℕ) : ℕ := Nat.log2 (N + 1) + 5

/-- Carry bit-width bound `L(W) = ⌊log₂ W⌋ + 1`. -/
def satL (W : ℕ) : ℕ := Nat.log2 W + 1

/-- Power-of-two carry slot shift `shM(W) = ⌊log₂(L(W))⌋ + 1`. -/
def satShM (W : ℕ) : ℕ := Nat.log2 (satL W) + 1

/-- Carry slot bit-width `M(W) = 2 ^ shM(W)`. -/
def satM (W : ℕ) : ℕ := 1 <<< satShM W

/-- Block size shift `shB(W) = (L(W) + 2) / 2`. -/
def satShB (W : ℕ) : ℕ := (satL W + 2) / 2

/-- Block size `B(W) = 2 ^ shB(W)`. -/
def satB (W : ℕ) : ℕ := 1 <<< satShB W

/-- Field stride `2 ^ W`. -/
def satStride (W : ℕ) : ℕ := 1 <<< W

/-- Number of gate tags in `satCircuit`. -/
def satNumTags : ℕ := 26

/-- Payload bit-width `14 * W`. -/
def satPayBits (W : ℕ) : ℕ := 14 * W

/-- Pack `(tag, pay)` into a single gate index `tag * 2^(14*W) + pay`. -/
def mkGate (W tag pay : ℕ) : ℕ := (tag <<< satPayBits W) + pay

/-- Extract the gate tag `g >>> (14 * W)`. -/
def gateTag (W g : ℕ) : ℕ := g >>> satPayBits W

/-- Extract the gate payload `g &&& ((1 <<< (14 * W)) - 1)`. -/
def gatePay (W g : ℕ) : ℕ := g &&& ((1 <<< satPayBits W) - 1)

/-- Extract the `idx`-th `W`-bit field from a payload. -/
def getField (W pay idx : ℕ) : ℕ := (pay >>> (idx * W)) &&& ((1 <<< W) - 1)

/-- Extract carry `j` (masked to `L` bits) from a packed carry word. -/
def extractCarry (W carries j : ℕ) : ℕ :=
  (carries >>> (j <<< satShM W)) &&& ((1 <<< satL W) - 1)

theorem satW_ge_five (N : ℕ) : 5 ≤ satW N := by
  unfold satW; omega

theorem satW_le_clog (N : ℕ) : satW N ≤ Nat.clog 2 (N + 2) + 5 := by
  unfold satW
  have h1 : Nat.log2 (N + 1) ≤ Nat.clog 2 (N + 2) := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_le_clog 2 (N + 1)).trans (Nat.clog_mono_right 2 (by omega))
  omega

theorem two_pow_log2_le_self {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 (by omega)

theorem self_lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

theorem two_pow_satW_gt (N : ℕ) : 16 * (N + 1) < 2 ^ satW N := by
  unfold satW
  have h := self_lt_two_pow_log2_succ (N + 1)
  have hpow : 2 ^ (Nat.log2 (N + 1) + 5) = 16 * 2 ^ (Nat.log2 (N + 1) + 1) := by
    rw [show Nat.log2 (N + 1) + 5 = (Nat.log2 (N + 1) + 1) + 4 by omega, pow_add]
    ring
  omega

theorem two_pow_satW_le (N : ℕ) : 2 ^ satW N ≤ 32 * (N + 1) := by
  unfold satW
  have h := two_pow_log2_le_self (show 1 ≤ N + 1 by omega)
  have hpow : 2 ^ (Nat.log2 (N + 1) + 5) = 32 * 2 ^ Nat.log2 (N + 1) := by
    rw [pow_add]; ring
  omega

theorem satW_lt_two_pow (W : ℕ) : W < 2 ^ W := Nat.lt_two_pow_self

theorem satL_spec (W : ℕ) : W < 2 ^ satL W :=
  self_lt_two_pow_log2_succ W

theorem two_pow_satL_le {W : ℕ} (hW : 1 ≤ W) : 2 ^ satL W ≤ 2 * W := by
  unfold satL
  rw [pow_succ']
  have h := two_pow_log2_le_self hW
  omega

theorem two_pow_satL_lt_two_pow {W : ℕ} (hW : 5 ≤ W) : 2 ^ satL W < 2 ^ W := by
  have h1 := two_pow_satL_le (by omega : 1 ≤ W)
  have h2 : ∀ k, 5 ≤ k → 2 * k < 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk5 : k = 4
      · subst hk5; decide
      · have := ih (by omega)
        rw [pow_succ']
        omega
  exact lt_of_le_of_lt h1 (h2 W hW)

theorem satB_eq_pow (W : ℕ) : satB W = 2 ^ satShB W := by
  simp [satB, Nat.shiftLeft_eq]

theorem satM_eq_pow (W : ℕ) : satM W = 2 ^ satShM W := by
  simp [satM, Nat.shiftLeft_eq]

theorem satStride_eq_pow (W : ℕ) : satStride W = 2 ^ W := by
  simp [satStride, Nat.shiftLeft_eq]

theorem satB_sq_gt_two_W (W : ℕ) : 2 * W < satB W * satB W := by
  rw [satB_eq_pow, ← pow_add]
  have h1 : satL W + 1 ≤ satShB W + satShB W := by
    unfold satShB; omega
  have h2 : 2 ^ (satL W + 1) ≤ 2 ^ (satShB W + satShB W) :=
    Nat.pow_le_pow_right (by decide) h1
  have h3 : 2 * W < 2 ^ (satL W + 1) := by
    rw [pow_succ']
    have := satL_spec W
    omega
  omega

theorem satB_sq_lt_two_pow {W : ℕ} (hW : 5 ≤ W) : satB W * satB W < 2 ^ W := by
  rw [satB_eq_pow, ← pow_add]
  have h1 : satShB W + satShB W ≤ satL W + 2 := by
    unfold satShB; omega
  have h2 : 2 ^ (satShB W + satShB W) ≤ 2 ^ (satL W + 2) :=
    Nat.pow_le_pow_right (by decide) h1
  have h3 : 2 ^ (satL W + 2) = 4 * 2 ^ satL W := by rw [pow_add]; ring
  have h4 := two_pow_satL_le (by omega : 1 ≤ W)
  by_cases h5' : W = 5
  · subst h5'; decide
  · by_cases h6' : W = 6
    · subst h6'; decide
    · have h7 : ∀ k, 7 ≤ k → 8 * k < 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk7 : k = 6
          · subst hk7; decide
          · have := ih (by omega)
            rw [pow_succ']
            omega
      have := h7 W (by omega)
      omega

theorem satL_lt_satM (W : ℕ) : satL W < satM W := by
  rw [satM_eq_pow]
  exact self_lt_two_pow_log2_succ (satL W)

theorem satM_le_two_satL (W : ℕ) : satM W ≤ 2 * satL W := by
  rw [satM_eq_pow]
  unfold satShM
  rw [pow_succ']
  have hpos : 1 ≤ satL W := by unfold satL; omega
  have h := two_pow_log2_le_self hpos
  omega

theorem satCarryBits_le {W : ℕ} (hW : 5 ≤ W) : (satB W + 1) * satM W ≤ 10 * W := by
  have hM := satM_le_two_satL W
  have hL_le : (satB W + 1) * satL W ≤ 5 * W := by
    rw [satB_eq_pow]
    set L := satL W
    have hWge : 2 ^ (L - 1) ≤ W := by
      have : L - 1 = Nat.log2 W := by unfold L satL; omega
      rw [this]
      exact two_pow_log2_le_self (by omega)
    have hLge : 3 ≤ L := by
      unfold L satL
      have : 2 ≤ Nat.log2 W := by
        have h4 : 4 ≤ W := by omega
        have := log2_le_of_le h4
        have : Nat.log2 4 = 2 := by decide
        omega
      omega
    have hsh : satShB W = (L + 2) / 2 := rfl
    rw [hsh]
    -- Prove `(2^((L+2)/2) + 1) * L ≤ 5 * 2^(L-1)` for all `L ≥ 3` by strong induction
    have hkey : ∀ l, 3 ≤ l → (2 ^ ((l + 2) / 2) + 1) * l ≤ 5 * 2 ^ (l - 1) := by
      intro l
      induction l using Nat.strongRecOn with
      | ind l ih =>
        intro hl
        match l with
        | 3 => decide
        | 4 => decide
        | l' + 5 =>
          have hih := ih (l' + 3) (by omega) (by omega)
          have hpow1 : 2 ^ ((l' + 5 + 2) / 2) = 2 * 2 ^ ((l' + 3 + 2) / 2) := by
            rw [show (l' + 5 + 2) / 2 = (l' + 3 + 2) / 2 + 1 by omega, pow_succ']
          have hpow2 : 2 ^ (l' + 5 - 1) = 4 * 2 ^ (l' + 3 - 1) := by
            rw [show l' + 5 - 1 = (l' + 3 - 1) + 2 by omega, pow_add]; ring
          rw [hpow1, hpow2]
          have hm1 : 2 * 2 ^ ((l' + 3 + 2) / 2) + 1 ≤ 2 * (2 ^ ((l' + 3 + 2) / 2) + 1) := by omega
          have hm2 : l' + 5 ≤ 2 * (l' + 3) := by omega
          calc (2 * 2 ^ ((l' + 3 + 2) / 2) + 1) * (l' + 5)
              ≤ (2 * (2 ^ ((l' + 3 + 2) / 2) + 1)) * (2 * (l' + 3)) := Nat.mul_le_mul hm1 hm2
            _ = 4 * ((2 ^ ((l' + 3 + 2) / 2) + 1) * (l' + 3)) := by ring
            _ ≤ 4 * (5 * 2 ^ (l' + 3 - 1)) := Nat.mul_le_mul_left 4 hih
            _ = 5 * (4 * 2 ^ (l' + 3 - 1)) := by ring
    have := hkey L hLge
    nlinarith
  nlinarith

theorem and_pow_two_sub_one (x k : ℕ) : x &&& ((1 <<< k) - 1) = x % 2 ^ k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

theorem gateTag_mkGate {W tag pay : ℕ} (hpay : pay < 2 ^ satPayBits W) :
    gateTag W (mkGate W tag pay) = tag := by
  unfold gateTag mkGate
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hpay, Nat.add_zero]

theorem gatePay_mkGate {W tag pay : ℕ} (hpay : pay < 2 ^ satPayBits W) :
    gatePay W (mkGate W tag pay) = pay := by
  unfold gatePay mkGate
  rw [and_pow_two_sub_one, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hpay]

theorem mkGate_lt_size {W tag pay : ℕ} (htag : tag < satNumTags)
    (hpay : pay < 2 ^ satPayBits W) :
    mkGate W tag pay < satNumTags * 2 ^ satPayBits W := by
  unfold mkGate
  rw [Nat.shiftLeft_eq]
  have hle : tag + 1 ≤ satNumTags := htag
  have h1 : (tag + 1) * 2 ^ satPayBits W ≤ satNumTags * 2 ^ satPayBits W :=
    Nat.mul_le_mul_right _ hle
  rw [Nat.add_mul, one_mul] at h1
  omega

theorem mkGate_reconstruct (W g : ℕ) :
    mkGate W (gateTag W g) (gatePay W g) = g := by
  unfold mkGate gateTag gatePay
  rw [and_pow_two_sub_one, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  exact Nat.div_add_mod g (2 ^ satPayBits W)

theorem gatePay_lt (W g : ℕ) : gatePay W g < 2 ^ satPayBits W := by
  unfold gatePay
  rw [and_pow_two_sub_one]
  exact Nat.mod_lt g (Nat.two_pow_pos _)

theorem gateTag_lt {W g : ℕ} (hg : g < satNumTags * 2 ^ satPayBits W) :
    gateTag W g < satNumTags := by
  unfold gateTag
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)

theorem getField_lt (W pay idx : ℕ) : getField W pay idx < 2 ^ W := by
  unfold getField
  rw [and_pow_two_sub_one]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem extractCarry_lt (W carries j : ℕ) : extractCarry W carries j < 2 ^ satL W := by
  unfold extractCarry
  rw [and_pow_two_sub_one]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-! ## Section 2: Exact Multiplication via Column Sums and Block Carries -/

/-- Reverse the lowest `len` bits of `x`. -/
def bitRevAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | len + 1, x, acc => bitRevAux len (x / 2) (2 * acc + x % 2)

/-- Reverse the lowest `len` bits of `x`. -/
def bitRev (len x : ℕ) : ℕ := bitRevAux len x 0

/-- Popcount (number of `1` bits) of a natural number. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)
termination_by n => n

/-- Column sum `S_k(a, b) = ∑_{i+j=k} a_i b_j` for `a, b < 2^W` and `k < B^2`. -/
def colSum (W a b k : ℕ) : ℕ :=
  if k < 2 * W then popcount (a &&& bitRev (k + 1) b) else 0

theorem bitRevAux_testBit (len x acc i : ℕ) :
    (bitRevAux len x acc).testBit i =
      if i < len then x.testBit (len - 1 - i)
      else acc.testBit (i - len) := by
  induction len generalizing x acc i with
  | zero => simp [bitRevAux]
  | succ len ih =>
    simp only [bitRevAux, ih]
    by_cases hi : i < len
    · have hi' : i < len + 1 := by omega
      simp only [hi, hi', ↓reduceIte]
      rw [Nat.testBit_div_two]
      congr 1; omega
    · by_cases heq : i = len
      · subst heq
        simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Nat.sub_self]
        rw [show i + 1 - 1 - i = 0 by omega, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
      · have hgt : ¬ (i < len + 1) := by omega
        simp only [hi, hgt, ↓reduceIte]
        have hpos : i - len = (i - (len + 1)) + 1 := by omega
        rw [hpos, Nat.testBit_succ]
        have hdiv : (2 * acc + x % 2) / 2 = acc := by omega
        rw [hdiv]

theorem bitRev_testBit (len x i : ℕ) :
    (bitRev len x).testBit i = (decide (i < len) && x.testBit (len - 1 - i)) := by
  unfold bitRev
  rw [bitRevAux_testBit]
  by_cases hi : i < len <;> simp [hi]

theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount]

theorem popcount_eq (n : ℕ) : popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => simp [popcount_zero]
  | succ n => rw [popcount]

theorem popcount_eq_sum (n K : ℕ) (hK : n < 2 ^ K) :
    popcount n = ∑ i ∈ Finset.range K, if n.testBit i then 1 else 0 := by
  induction K generalizing n with
  | zero =>
    have hn : n = 0 := by simp at hK; exact hK
    subst hn; simp [popcount_zero]
  | succ K ih =>
    rw [popcount_eq, Finset.sum_range_succ']
    have hdiv : n / 2 < 2 ^ K := by
      rw [pow_succ'] at hK; omega
    rw [ih (n / 2) hdiv]
    have h0 : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [h0, Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_succ]

theorem popcount_le_of_lt_pow {n K : ℕ} (hK : n < 2 ^ K) : popcount n ≤ K := by
  rw [popcount_eq_sum n K hK]
  calc ∑ i ∈ Finset.range K, (if n.testBit i then 1 else 0)
      ≤ ∑ _i ∈ Finset.range K, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = K := by simp

theorem colSum_le_W {W a b k : ℕ} (ha : a < 2 ^ W) : colSum W a b k ≤ W := by
  unfold colSum
  split_ifs
  · apply popcount_le_of_lt_pow
    exact lt_of_le_of_lt Nat.and_le_left ha
  · exact Nat.zero_le W

theorem colSum_eq_sum {W a b k : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    colSum W a b k =
      ∑ i ∈ Finset.range W, ∑ j ∈ Finset.range W,
        if i + j = k ∧ a.testBit i ∧ b.testBit j then 1 else 0 := by
  unfold colSum
  by_cases hk : k < 2 * W
  · simp only [hk, ↓reduceIte]
    have hlt : (a &&& bitRev (k + 1) b) < 2 ^ W := lt_of_le_of_lt Nat.and_le_left ha
    rw [popcount_eq_sum _ W hlt]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.testBit_and, bitRev_testBit]
    by_cases hik : i ≤ k
    · have hilt : i < k + 1 := by omega
      have hsub : k + 1 - 1 - i = k - i := by omega
      simp only [hilt, decide_true, Bool.true_and, hsub]
      by_cases hki : k - i < W
      · rw [Finset.sum_eq_single (k - i)]
        · have heq : i + (k - i) = k := by omega
          simp [heq]
        · intro j _ hne
          have : i + j ≠ k := by omega
          simp [this]
        · intro hmem; exact absurd (Finset.mem_range.mpr hki) hmem
      · have hbf : b.testBit (k - i) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        have : i + j ≠ k := by omega
        simp [this]
    · have hilt : ¬ (i < k + 1) := by omega
      simp only [hilt, decide_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have : i + j ≠ k := by omega
      simp [this]
  · simp only [hk, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hi hj
    have : i + j ≠ k := by omega
    simp [this]

theorem sum_testBit_two_pow {n K : ℕ} (hK : n < 2 ^ K) :
    ∑ i ∈ Finset.range K, (if n.testBit i then 1 else 0) * 2 ^ i = n := by
  induction K generalizing n with
  | zero =>
    have hn : n = 0 := by simp at hK; exact hK
    subst hn; simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have hdiv : n / 2 < 2 ^ K := by rw [pow_succ'] at hK; omega
    have h0 : (if n.testBit 0 then 1 else 0) * 2 ^ 0 = n % 2 := by
      rw [Nat.testBit_zero, pow_zero, mul_one]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [h0]
    have hsum : ∑ i ∈ Finset.range K, (if n.testBit (i + 1) then 1 else 0) * 2 ^ (i + 1) =
        2 * ∑ i ∈ Finset.range K, (if (n / 2).testBit i then 1 else 0) * 2 ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_succ, pow_succ']
      ring
    rw [hsum, ih hdiv]
    omega

theorem sum_colSum_two_pow {W a b K : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hK : 2 * W ≤ K) :
    ∑ k ∈ Finset.range K, colSum W a b k * 2 ^ k = a * b := by
  have h1 : ∑ k ∈ Finset.range K, colSum W a b k * 2 ^ k =
      ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range W, ∑ j ∈ Finset.range W,
        (if i + j = k ∧ a.testBit i ∧ b.testBit j then 1 else 0) * 2 ^ k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [colSum_eq_sum ha hb, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∑ i ∈ Finset.range W, ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range W,
        (if i + j = k ∧ a.testBit i ∧ b.testBit j then 1 else 0) * 2 ^ k =
      ∑ i ∈ Finset.range W, ∑ j ∈ Finset.range W,
        ((if a.testBit i then 1 else 0) * 2 ^ i) * ((if b.testBit j then 1 else 0) * 2 ^ j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hij : i + j < K := by omega
    rw [Finset.sum_eq_single (i + j)]
    · rw [pow_add]
      cases a.testBit i <;> cases b.testBit j <;> simp
    · intro k _ hne
      simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hij) hmem
  rw [h2, ← Finset.sum_mul_sum, sum_testBit_two_pow ha, sum_testBit_two_pow hb]

/-- Carry-chain characterization of `a * b = c` on `W`-bit numbers over `K = B^2` columns. -/
theorem mul_eq_iff_carry_chain {W a b c K : ℕ}
    (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hK : 2 * W ≤ K) :
    a * b = c ↔
      ∃ γ : ℕ → ℕ, γ 0 = 0 ∧ γ K = 0 ∧
        (∀ k < K, γ k ≤ W ∧ γ (k + 1) ≤ W ∧
          colSum W a b k + γ k = ((c >>> k) &&& 1) + 2 * γ (k + 1)) := by
  have hbit : ∀ k, ((c >>> k) &&& 1) = if c.testBit k then 1 else 0 := by
    intro k
    rw [Nat.testBit, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (c >>> k) with h | h <;> simp [h]
  constructor
  · intro heq
    let γ : ℕ → ℕ := Nat.rec 0 fun k prev => (colSum W a b k + prev) / 2
    let rem : ℕ → ℕ := fun k => (colSum W a b k + γ k) % 2
    have hγ_le : ∀ k, γ k ≤ W := by
      intro k
      induction k with
      | zero => exact Nat.zero_le W
      | succ k ih =>
        change (colSum W a b k + γ k) / 2 ≤ W
        have hcS := colSum_le_W (b := b) (k := k) ha
        omega
    have hsum_rem : ∀ n,
        ∑ j ∈ Finset.range n, colSum W a b j * 2 ^ j =
          ∑ j ∈ Finset.range n, rem j * 2 ^ j + γ n * 2 ^ n := by
      intro n
      induction n with
      | zero => simp [γ]
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hstep : colSum W a b n + γ n = rem n + 2 * γ (n + 1) := by
          dsimp [rem, γ]; omega
        have hmul : (colSum W a b n + γ n) * 2 ^ n = (rem n + 2 * γ (n + 1)) * 2 ^ n :=
          congrArg (· * 2 ^ n) hstep
        rw [pow_succ']
        linarith
    have hrem_lt : ∀ n, ∑ j ∈ Finset.range n, rem j * 2 ^ j < 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ']
        have hr : rem n ≤ 1 := by dsimp [rem]; omega
        have : rem n * 2 ^ n ≤ 2 ^ n := by
          simpa [one_mul] using Nat.mul_le_mul_right (2 ^ n) hr
        omega
    have hmod : ∀ n, n ≤ K →
        (∑ j ∈ Finset.range n, colSum W a b j * 2 ^ j) % 2 ^ n = c % 2 ^ n := by
      intro n hn
      have hsplit : ∑ j ∈ Finset.range K, colSum W a b j * 2 ^ j =
          ∑ j ∈ Finset.range n, colSum W a b j * 2 ^ j +
            (∑ j ∈ Finset.range (K - n), colSum W a b (n + j) * 2 ^ j) * 2 ^ n := by
        have hKeq : K = n + (K - n) := by omega
        conv_lhs => rw [hKeq, Finset.sum_range_add]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]; ring
      rw [sum_colSum_two_pow ha hb hK, heq] at hsplit
      rw [hsplit, Nat.add_mul_mod_self_right]
    have hrem_eq : ∀ k < K, rem k = ((c >>> k) &&& 1) := by
      intro k hk
      have hm := hmod (k + 1) (by omega)
      rw [hsum_rem (k + 1), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hrem_lt (k + 1))] at hm
      rw [Finset.sum_range_succ] at hm
      have hdiv := congrArg (· / 2 ^ k) hm
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (hrem_lt k), Nat.zero_add] at hdiv
      rw [hdiv, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_pow_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (Nat.mod_lt c (Nat.two_pow_pos k)), Nat.zero_add]
    have hγK : γ K = 0 := by
      have hKsum := hsum_rem K
      rw [sum_colSum_two_pow ha hb hK, heq] at hKsum
      have hcK : c < 2 ^ K := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
      have hge : γ K * 2 ^ K ≤ c := by omega
      rcases Nat.eq_zero_or_pos (γ K) with h0 | hpos
      · exact h0
      · have : 2 ^ K ≤ γ K * 2 ^ K := Nat.le_mul_of_pos_left _ hpos
        omega
    refine ⟨γ, rfl, hγK, fun k hk => ⟨hγ_le k, hγ_le (k + 1), ?_⟩⟩
    rw [← hrem_eq k hk]
    dsimp [rem, γ]; omega
  · rintro ⟨γ, h0, hK0, hsteps⟩
    -- Telescope `∑_{k < K} (colSum k + γ k) * 2^k = ∑_{k < K} (bit c k + 2 * γ (k+1)) * 2^k`
    have htele : ∀ n, n ≤ K →
        ∑ k ∈ Finset.range n, colSum W a b k * 2 ^ k + γ 0 =
          ∑ k ∈ Finset.range n, ((c >>> k) &&& 1) * 2 ^ k + γ n * 2 ^ n := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hih := ih (by omega)
        have hs := (hsteps n (by omega)).2.2
        have hmul : (colSum W a b n + γ n) * 2 ^ n =
            (((c >>> n) &&& 1) + 2 * γ (n + 1)) * 2 ^ n := congrArg (· * 2 ^ n) hs
        rw [pow_succ']
        linarith
    have hKeq := htele K le_rfl
    rw [h0, hK0, zero_mul, Nat.add_zero, Nat.add_zero] at hKeq
    rw [sum_colSum_two_pow ha hb hK] at hKeq
    have hcK : c < 2 ^ K := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
    have hcSum : ∑ k ∈ Finset.range K, ((c >>> k) &&& 1) * 2 ^ k = c := by
      calc ∑ k ∈ Finset.range K, ((c >>> k) &&& 1) * 2 ^ k
          = ∑ k ∈ Finset.range K, (if c.testBit k then 1 else 0) * 2 ^ k := by
            apply Finset.sum_congr rfl; intro k _; rw [hbit k]
        _ = c := sum_testBit_two_pow hcK
    rw [hcSum] at hKeq
    exact hKeq

/-- Pack `B + 1` carry values `f 0, ..., f B` (each `< 2^L`) into a single `< 2^(10*W)` word. -/
def packCarries (W : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (satB W + 1), f j * 2 ^ (j * satM W)

theorem packCarries_lt {W : ℕ} (hW : 5 ≤ W) {f : ℕ → ℕ}
    (hf : ∀ j ≤ satB W, f j < 2 ^ satL W) :
    packCarries W f < 2 ^ (10 * W) := by
  have hMlt : ∀ j ≤ satB W, f j < 2 ^ satM W := fun j hj =>
    lt_of_lt_of_le (hf j hj) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (satL_lt_satM W)))
  have hgen : ∀ n, n ≤ satB W + 1 →
      ∑ j ∈ Finset.range n, f j * 2 ^ (j * satM W) < 2 ^ (n * satM W) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, one_mul, pow_add]
      have hih := ih (by omega)
      have hfn : f n + 1 ≤ 2 ^ satM W := hMlt n (by omega)
      have hmul : (f n + 1) * 2 ^ (n * satM W) ≤ 2 ^ satM W * 2 ^ (n * satM W) :=
        Nat.mul_le_mul_right _ hfn
      rw [Nat.add_mul, one_mul, Nat.mul_comm (2 ^ satM W)] at hmul
      omega
  have h1 := hgen (satB W + 1) le_rfl
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (satCarryBits_le hW))

theorem extractCarry_packCarries {W : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j ≤ satB W, f j < 2 ^ satL W) {j : ℕ} (hj : j ≤ satB W) :
    extractCarry W (packCarries W f) j = f j := by
  unfold extractCarry packCarries
  rw [and_pow_two_sub_one, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← satM_eq_pow]
  have hMlt : ∀ i ≤ satB W, f i < 2 ^ satM W := fun i hi =>
    lt_of_lt_of_le (hf i hi) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (satL_lt_satM W)))
  have hsplit : ∑ i ∈ Finset.range (satB W + 1), f i * 2 ^ (i * satM W) =
      (∑ i ∈ Finset.range j, f i * 2 ^ (i * satM W)) +
        (f j + (∑ i ∈ Finset.range (satB W - j),
          f (j + 1 + i) * 2 ^ ((i + 1) * satM W))) * 2 ^ (j * satM W) := by
    have h1 : satB W + 1 = j + (satB W + 1 - j) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add]
    congr 1
    have h2 : satB W + 1 - j = 1 + (satB W - j) := by omega
    rw [h2, Finset.sum_range_add, Finset.sum_range_one, Nat.add_zero, Nat.add_mul]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show j + (1 + i) = j + 1 + i by omega]
    have hexp : (j + 1 + i) * satM W = (i + 1) * satM W + j * satM W := by ring
    rw [hexp, pow_add]; ring
  have hlow : ∑ i ∈ Finset.range j, f i * 2 ^ (i * satM W) < 2 ^ (j * satM W) := by
    have hgen : ∀ n, n ≤ j →
        ∑ i ∈ Finset.range n, f i * 2 ^ (i * satM W) < 2 ^ (n * satM W) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_mul, one_mul, pow_add]
        have hih := ih (by omega)
        have hfn : f n + 1 ≤ 2 ^ satM W := hMlt n (by omega)
        have hmul : (f n + 1) * 2 ^ (n * satM W) ≤ 2 ^ satM W * 2 ^ (n * satM W) :=
          Nat.mul_le_mul_right _ hfn
        rw [Nat.add_mul, one_mul, Nat.mul_comm (2 ^ satM W)] at hmul
        omega
    exact hgen j le_rfl
  rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hhi_dvd : 2 ^ satL W ∣ ∑ i ∈ Finset.range (satB W - j),
      f (j + 1 + i) * 2 ^ ((i + 1) * satM W) := by
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_right
    have hle : satL W ≤ (i + 1) * satM W := by
      have h1 := satL_lt_satM W
      have h2 : satM W ≤ (i + 1) * satM W := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact Nat.pow_dvd_pow 2 hle
  rcases hhi_dvd with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf j hj)]

/-! ## Section 3: Bit-Level Characterizations of Headers, `ofBitsMSB`, and 3-CNF -/

theorem ofBitsMSB_lt_pow (bs : Bits) : ofBitsMSB bs < 2 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [ofBitsMSB]
  | append_singleton u bit ih =>
    rw [ofBitsMSB_append_singleton, List.length_append, List.length_singleton, pow_succ']
    cases bit <;> simp <;> omega

theorem ofBitsMSB_eq_iff {W : ℕ} (bs : Bits) {j : ℕ} (hj : j < 2 ^ W) :
    ofBitsMSB bs = j ↔
      (bs.length < W → j >>> bs.length = 0) ∧
      ∀ off (hoff : off < bs.length),
        let bitPos := bs.length - 1 - off
        bs[off] = if bitPos < W then ((j >>> bitPos) &&& 1 == 1) else false := by
  have htest : ∀ u : Bits, ∀ k : ℕ,
      (ofBitsMSB u).testBit k =
        if hk : k < u.length then u[u.length - 1 - k]'(by omega) else false := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro k; simp [ofBitsMSB]
    | append_singleton u bit ih =>
      intro k
      rw [ofBitsMSB_append_singleton]
      cases k with
      | zero =>
        rw [Nat.testBit_zero]
        simp only [List.length_append, List.length_singleton, Nat.lt_add_one_iff, Nat.zero_le,
          ↓reduceDIte, Nat.add_sub_cancel_right, Nat.sub_zero, List.getElem_append_right le_rfl,
          Nat.sub_self, List.getElem_cons_zero]
        cases bit <;> simp
      | succ k =>
        rw [Nat.testBit_succ]
        have hdiv : (2 * ofBitsMSB u + if bit then 1 else 0) / 2 = ofBitsMSB u := by
          cases bit
          · simp
          · simp; omega
        rw [hdiv, ih k]
        simp only [List.length_append, List.length_singleton]
        by_cases hk : k < u.length
        · have hk' : k + 1 < u.length + 1 := by omega
          simp only [hk, hk', ↓reduceDIte]
          have hlt : u.length - 1 - k < u.length := by omega
          have hidx : u.length + 1 - 1 - (k + 1) = u.length - 1 - k := by omega
          rw [List.getElem_append_left (by omega : u.length + 1 - 1 - (k + 1) < u.length)]
          congr 1; omega
        · have hk' : ¬ (k + 1 < u.length + 1) := by omega
          simp [hk, hk']
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · intro _
      rw [← heq, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (ofBitsMSB_lt_pow bs)
    · intro off hoff
      have hbit := htest bs (bs.length - 1 - off)
      rw [heq] at hbit
      have hlt : bs.length - 1 - off < bs.length := by omega
      have hidx : bs.length - 1 - (bs.length - 1 - off) = off := by omega
      simp only [hlt, ↓reduceDIte, hidx] at hbit
      rw [← hbit]
      by_cases hW : bs.length - 1 - off < W
      · simp only [hW, ↓reduceIte, Nat.testBit, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one (j >>> (bs.length - 1 - off)) with h | h <;> simp [h]
      · simp only [hW, ↓reduceIte]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
  · rintro ⟨hhi, hall⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [htest bs k]
    by_cases hk : k < bs.length
    · simp only [hk, ↓reduceDIte]
      have hspec := hall (bs.length - 1 - k) (by omega)
      have hidx : bs.length - 1 - (bs.length - 1 - k) = k := by omega
      simp only [hidx] at hspec
      rw [hspec]
      by_cases hW : k < W
      · simp only [hW, ↓reduceIte, Nat.testBit, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one (j >>> k) with h | h <;> simp [h]
      · simp only [hW, ↓reduceIte]
        symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
    · simp only [hk, ↓reduceDIte]
      by_cases hW : bs.length < W
      · have hdiv0 := hhi hW
        rw [Nat.shiftRight_eq_div_pow] at hdiv0
        have hjlt : j < 2 ^ bs.length := by
          by_contra hge
          have : 1 ≤ j / 2 ^ bs.length := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
          omega
        symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hjlt (Nat.pow_le_pow_right (by decide) (by omega)))
      · symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))

theorem parseUnary_bit_iff (u : Bits) (k : ℕ) :
    (∃ rest, parseUnary u = some (k, rest)) ↔
      k < u.length ∧
      (∀ i, i < k → u[i]? = some true) ∧
      u[k]? = some false := by
  constructor
  · rintro ⟨rest, h⟩
    have hu := (parseUnary_eq_some_iff u k rest).mp h
    subst hu
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro i hi
      simp [unary, List.append_assoc, List.getElem?_append_left (by simp; omega : i < (List.replicate k true).length), hi]
    · simp [unary, List.append_assoc]
  · rintro ⟨hk, hones, hzero⟩
    refine ⟨u.drop (k + 1), (parseUnary_eq_some_iff u k (u.drop (k + 1))).mpr ?_⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · rw [hones i hi]
      simp [unary, List.append_assoc, List.getElem?_append_left (by simp; omega : i < (List.replicate k true).length), hi]
    · by_cases heq : i = k
      · rw [heq, hzero]
        simp [unary, List.append_assoc]
      · have hgt : k + 1 ≤ i := by omega
        have hlen : (unary k).length ≤ i := by simp; omega
        rw [List.getElem?_append_right hlen, unary_length, List.getElem?_drop]
        congr 1; omega

theorem parseHeader_bit_iff (z : Bits) (n d : ℕ) (hd : 1 ≤ d) :
    (∃ x tail, x.length = n ∧ z.drop 1 = header x d ++ tail) ↔
      2 * n + d + 3 ≤ z.length ∧
      (∀ i, 1 ≤ i → i ≤ n → z[i]? = some true) ∧
      z[n + 1]? = some false ∧
      (∀ i, 2 * n + 2 ≤ i → i ≤ 2 * n + d + 1 → z[i]? = some true) ∧
      z[2 * n + d + 2]? = some false := by
  have hhdr_get : ∀ (x tail : Bits) (j : ℕ),
      (header x d ++ tail)[j]? =
        if j < x.length then some true
        else if j = x.length then some false
        else if j < 2 * x.length + 1 then x[j - (x.length + 1)]?
        else if j < 2 * x.length + d + 1 then some true
        else if j = 2 * x.length + d + 1 then some false
        else tail[j - (2 * x.length + d + 2)]? := by
    intro x tail j
    unfold header unary
    simp only [List.append_assoc]
    by_cases h1 : j < x.length
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [h1]
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      by_cases h2 : j = x.length
      · subst h2; simp
      · simp only [h2, ↓reduceIte]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_singleton]
        by_cases h3 : j < 2 * x.length + 1
        · simp only [h3, ↓reduceIte]
          rw [List.getElem?_append_left (by omega)]
          rw [show j - x.length - 1 = j - (x.length + 1) by omega]
        · simp only [h3, ↓reduceIte]
          rw [List.getElem?_append_right (by omega)]
          by_cases h4 : j < 2 * x.length + d + 1
          · simp only [h4, ↓reduceIte]
            rw [List.getElem?_append_left (by simp; omega)]
            simp [show j - x.length - 1 - x.length < d by omega]
          · simp only [h4, ↓reduceIte]
            rw [List.getElem?_append_right (by simp; omega)]
            simp only [List.length_replicate]
            by_cases h5 : j = 2 * x.length + d + 1
            · simp only [h5, ↓reduceIte, show 2 * x.length + d + 1 - x.length - 1 - x.length - d = 0 by omega]
              rfl
            · simp only [h5, ↓reduceIte]
              rw [List.getElem?_append_right (by simp; omega)]
              simp only [List.length_singleton]
              congr 1; omega
  constructor
  · rintro ⟨x, tail, hx, hdrop⟩
    have hlen : z.length = 1 + (header x d ++ tail).length := by
      have h1 := congrArg List.length hdrop
      simp only [List.length_drop, List.length_append, header_length, hx] at h1 ⊢
      omega
    have hget : ∀ i, 1 ≤ i → z[i]? = (header x d ++ tail)[i - 1]? := by
      intro i hi
      have := congrArg (fun l => l[i - 1]?) hdrop
      rw [List.getElem?_drop, show 1 + (i - 1) = i by omega] at this
      exact this
    refine ⟨by simp [hlen, header_length, hx]; omega, ?_, ?_, ?_, ?_⟩
    · intro i hi1 hin
      rw [hget i hi1, hhdr_get, hx, if_pos (by omega)]
    · rw [hget (n + 1) (by omega), hhdr_get, hx, if_neg (by omega), if_pos (by omega)]
    · intro i hi1 hi2
      rw [hget i (by omega), hhdr_get, hx, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    · rw [hget (2 * n + d + 2) (by omega), hhdr_get, hx, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rintro ⟨hlen, h1, h2, h3, h4⟩
    let x := (z.drop (n + 2)).take n
    let tail := z.drop (2 * n + d + 3)
    have hx : x.length = n := by simp [x]; omega
    refine ⟨x, tail, hx, ?_⟩
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, hhdr_get, hx]
    by_cases hi1 : i < n
    · rw [if_pos hi1]; exact h1 (1 + i) (by omega) (by omega)
    · rw [if_neg hi1]
      by_cases hi2 : i = n
      · rw [if_pos hi2, hi2, show 1 + n = n + 1 by omega]; exact h2
      · rw [if_neg hi2]
        by_cases hi3 : i < 2 * n + 1
        · rw [if_pos hi3]
          simp only [x, List.getElem?_take_of_lt (by omega : i - (n + 1) < n), List.getElem?_drop]
          congr 1; omega
        · rw [if_neg hi3]
          by_cases hi4 : i < 2 * n + d + 1
          · rw [if_pos hi4]; exact h3 (1 + i) (by omega) (by omega)
          · rw [if_neg hi4]
            by_cases hi5 : i = 2 * n + d + 1
            · rw [if_pos hi5, hi5, show 1 + (2 * n + d + 1) = 2 * n + d + 2 by omega]; exact h4
            · rw [if_neg hi5]
              simp only [tail, List.getElem?_drop]
              congr 1; omega

theorem decodeClauses3_iff (b : ℕ) (hb : 1 ≤ b) (body w : Bits) :
    (∃ φ, decodeClauses3 b body.length body = some φ ∧ φ.all (evalClause3 w) = true) ↔
      (∃ m, 3 * (b + 1) * m = body.length ∧
        ∀ c p, p < body.length → 3 * (b + 1) * c = p →
          ∃ r < 3, ∃ s : Bool, ∃ j < w.length,
            body[p + r * (b + 1)]? = some s ∧
            w[j]? = some s ∧
            ofBitsMSB ((body.drop (p + r * (b + 1) + 1)).take b) = j) := by
  have hfuel_indep : ∀ n (bs : Bits), bs.length = n → ∀ fuel1 fuel2,
      bs.length ≤ fuel1 → bs.length ≤ fuel2 →
      decodeClauses3 b fuel1 bs = decodeClauses3 b fuel2 bs := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro bs hbs fuel1 fuel2 h1 h2
      cases bs with
      | nil => cases fuel1 <;> cases fuel2 <;> rfl
      | cons s rest =>
        cases fuel1 with
        | zero => simp at h1
        | succ f1 =>
          cases fuel2 with
          | zero => simp at h2
          | succ f2 =>
            simp only [decodeClauses3, bind]
            cases hd1 : decodeLit3 b (s :: rest) with
            | none => rfl
            | some p1 =>
              rcases p1 with ⟨l1, r1⟩
              simp only [Option.bind_some]
              cases hd2 : decodeLit3 b r1 with
              | none => rfl
              | some p2 =>
                rcases p2 with ⟨l2, r2⟩
                simp only [Option.bind_some]
                cases hd3 : decodeLit3 b r2 with
                | none => rfl
                | some p3 =>
                  rcases p3 with ⟨l3, r3⟩
                  simp only [Option.bind_some]
                  have hdecLen : ∀ {bs r : Bits} {l : Lit3}, decodeLit3 b bs = some (l, r) →
                      bs.length = b + 1 + r.length := by
                    intro bs r l hd
                    cases bs with
                    | nil => simp [decodeLit3] at hd
                    | cons _ rs =>
                      simp only [decodeLit3] at hd
                      split at hd
                      · simp only [Option.some.injEq, Prod.mk.injEq] at hd
                        rcases hd with ⟨_, rfl⟩
                        simp only [List.length_cons, List.length_drop]; omega
                      · simp at hd
                  have hlen1 := hdecLen hd1
                  have hlen2 := hdecLen hd2
                  have hlen3 := hdecLen hd3
                  have hr3 : r3.length < n := by omega
                  simp only [List.length_cons] at h1 h2 hlen1
                  rw [ih r3.length hr3 r3 rfl f1 f2 (by omega) (by omega)]
  induction hlen : body.length using Nat.strongRecOn generalizing body with
  | ind n ih =>
    subst hlen
    cases body with
    | nil =>
      constructor
      · intro _
        exact ⟨0, by simp, fun _ _ hp _ => by simp at hp⟩
      · intro _
        exact ⟨[], rfl, rfl⟩
    | cons bit rest =>
      have hdecode_step : ∀ (bs : Bits),
          decodeLit3 b bs =
            if h : b + 1 ≤ bs.length then
              some ((bs[0]'(by omega), ofBitsMSB ((bs.drop 1).take b)), bs.drop (b + 1))
            else none := by
        intro bs
        cases bs with
        | nil => simp [decodeLit3]
        | cons s rs =>
          simp only [decodeLit3, List.length_cons, List.drop_succ_cons, List.drop_zero,
            List.getElem_cons_zero]
          by_cases h : b ≤ rs.length
          · have h' : b + 1 ≤ rs.length + 1 := by omega
            simp [h, h']
          · have h' : ¬ (b + 1 ≤ rs.length + 1) := by omega
            simp [h, h']
      have hlit_sat : ∀ (l : Lit3),
          evalLit3 w l = true ↔ ∃ j < w.length, w[j]? = some l.1 ∧ l.2 = j := by
        intro l
        unfold evalLit3
        cases hw : w[l.2]? with
        | none =>
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro j hj _ heq
          subst heq
          rw [List.getElem?_eq_getElem hj] at hw
          cases hw
        | some bit' =>
          simp only [beq_iff_eq]
          constructor
          · intro hbit
            have hlt : l.2 < w.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hw
              cases hw
            exact ⟨l.2, hlt, by rw [hw, hbit], rfl⟩
          · rintro ⟨j, _, hwj, heq⟩
            rw [heq, hwj] at hw
            exact (Option.some.inj hw).symm
      constructor
      · rintro ⟨φ, hdec, hall⟩
        rw [show (bit :: rest).length = rest.length + 1 from rfl] at hdec
        simp only [decodeClauses3, bind] at hdec
        rw [hdecode_step] at hdec
        split_ifs at hdec with h1
        · simp only [Option.bind_some] at hdec
          rw [hdecode_step] at hdec
          split_ifs at hdec with h2
          · simp only [Option.bind_some] at hdec
            rw [hdecode_step] at hdec
            split_ifs at hdec with h3
            · simp only [Option.bind_some] at hdec
              have hlen_ge : 3 * (b + 1) ≤ (bit :: rest).length := by
                simp only [List.length_drop] at h2 h3; omega
              set r3 := (bit :: rest).drop (3 * (b + 1))
              have hr3_eq : (((bit :: rest).drop (b + 1)).drop (b + 1)).drop (b + 1) = r3 := by
                simp only [r3, List.drop_drop]; congr 1; omega
              rw [hr3_eq] at hdec
              have hr3_len : r3.length < (bit :: rest).length := by
                simp only [r3, List.length_drop]; omega
              rw [hfuel_indep r3.length r3 rfl rest.length r3.length
                (by simp only [r3, List.length_drop, List.length_cons]; omega) le_rfl] at hdec
              cases hrec : decodeClauses3 b r3.length r3 with
              | none => simp [hrec] at hdec
              | some φ' =>
                simp only [hrec, Option.bind_some, Option.some.injEq] at hdec
                subst hdec
                simp only [List.all_cons, Bool.and_eq_true] at hall
                obtain ⟨m', hm', hcl'⟩ := (ih r3.length hr3_len r3 rfl).mp ⟨φ', hrec, hall.2⟩
                refine ⟨m' + 1, ?_, ?_⟩
                · rw [Nat.mul_succ]; simp only [r3, List.length_drop] at hm'; omega
                · intro c p hp hcp
                  cases c with
                  | zero =>
                    have hp0 : p = 0 := by omega
                    subst hp0
                    have hcl0 := hall.1
                    simp only [evalClause3, Bool.or_eq_true] at hcl0
                    rcases hcl0 with (hl0 | hl1) | hl2
                    · obtain ⟨j, hj, hwj, hidx⟩ := (hlit_sat _).mp hl0
                      refine ⟨0, by omega, (bit :: rest)[0], j, hj, ?_, hwj, ?_⟩
                      · simp
                      · simpa using hidx
                    · obtain ⟨j, hj, hwj, hidx⟩ := (hlit_sat _).mp hl1
                      have hlt1 : b + 1 < (bit :: rest).length := by omega
                      refine ⟨1, by omega, ((bit :: rest).drop (b + 1))[0]'(by simp only [List.length_drop]; omega), j, hj, ?_, hwj, ?_⟩
                      · rw [Nat.zero_add, one_mul, List.getElem?_eq_getElem hlt1]; simp
                      · simp only [List.drop_drop] at hidx ⊢
                        have heq1 : 0 + 1 * (b + 1) + 1 = b + 1 + 1 := by omega
                        rw [heq1]; exact hidx
                    · obtain ⟨j, hj, hwj, hidx⟩ := (hlit_sat _).mp hl2
                      have hlt2 : 2 * (b + 1) < (bit :: rest).length := by omega
                      refine ⟨2, by omega, (((bit :: rest).drop (b + 1)).drop (b + 1))[0]'(by simp only [List.length_drop]; omega), j, hj, ?_, hwj, ?_⟩
                      · rw [Nat.zero_add, List.getElem?_eq_getElem hlt2]
                        simp only [Option.some.injEq, List.drop_drop, List.getElem_drop, Nat.add_zero]
                        congr 1; omega
                      · simp only [List.drop_drop] at hidx ⊢
                        have heq2 : 0 + 2 * (b + 1) + 1 = (b + 1) + (b + 1) + 1 := by omega
                        rw [heq2]; exact hidx
                  | succ c' =>
                    rw [Nat.mul_succ] at hcp
                    have hp_ge : 3 * (b + 1) ≤ p := by omega
                    have hp' : p - 3 * (b + 1) < r3.length := by simp only [r3, List.length_drop]; omega
                    have hcp' : 3 * (b + 1) * c' = p - 3 * (b + 1) := by omega
                    obtain ⟨r, hr, s, j, hj, hget, hwj, hidx⟩ := hcl' c' (p - 3 * (b + 1)) hp' hcp'
                    refine ⟨r, hr, s, j, hj, ?_, hwj, ?_⟩
                    · simp only [r3, List.getElem?_drop] at hget
                      rw [show 3 * (b + 1) + (p - 3 * (b + 1) + r * (b + 1)) = p + r * (b + 1) by omega] at hget
                      exact hget
                    · simp only [r3, List.drop_drop] at hidx
                      rw [show 3 * (b + 1) + (p - 3 * (b + 1) + r * (b + 1) + 1) = p + r * (b + 1) + 1 by omega] at hidx
                      exact hidx
            · simp at hdec
          · simp at hdec
        · simp at hdec
      · rintro ⟨m, hm, hcl⟩
        cases m with
        | zero => simp at hm
        | succ m' =>
          rw [Nat.mul_succ] at hm
          have hlen_ge : 3 * (b + 1) ≤ (bit :: rest).length := by omega
          set r3 := (bit :: rest).drop (3 * (b + 1))
          have hr3_len : r3.length < (bit :: rest).length := by simp only [r3, List.length_drop]; omega
          have hr3_cond : ∃ m, 3 * (b + 1) * m = r3.length ∧
              ∀ c p, p < r3.length → 3 * (b + 1) * c = p →
                ∃ r < 3, ∃ s : Bool, ∃ j < w.length,
                  r3[p + r * (b + 1)]? = some s ∧
                  w[j]? = some s ∧
                  ofBitsMSB ((r3.drop (p + r * (b + 1) + 1)).take b) = j := by
            refine ⟨m', by simp only [r3, List.length_drop]; omega, ?_⟩
            intro c p hp hcp
            have hp' : 3 * (b + 1) + p < (bit :: rest).length := by simp only [r3, List.length_drop] at hp; omega
            have hcp' : 3 * (b + 1) * (c + 1) = 3 * (b + 1) + p := by rw [Nat.mul_succ]; omega
            obtain ⟨r, hr, s, j, hj, hget, hwj, hidx⟩ := hcl (c + 1) (3 * (b + 1) + p) hp' hcp'
            refine ⟨r, hr, s, j, hj, ?_, hwj, ?_⟩
            · simp only [r3, List.getElem?_drop]
              rw [show 3 * (b + 1) + (p + r * (b + 1)) = 3 * (b + 1) + p + r * (b + 1) by omega]
              exact hget
            · simp only [r3, List.drop_drop]
              rw [show 3 * (b + 1) + (p + r * (b + 1) + 1) = 3 * (b + 1) + p + r * (b + 1) + 1 by omega]
              exact hidx
          obtain ⟨φ', hdec', hall'⟩ := (ih r3.length hr3_len r3 rfl).mpr hr3_cond
          let l1 : Lit3 := ((bit :: rest)[0], ofBitsMSB (((bit :: rest).drop 1).take b))
          let l2 : Lit3 := (((bit :: rest).drop (b + 1))[0]'(by simp only [List.length_drop]; omega),
            ofBitsMSB ((((bit :: rest).drop (b + 1)).drop 1).take b))
          let l3 : Lit3 := ((((bit :: rest).drop (b + 1)).drop (b + 1))[0]'(by simp only [List.length_drop]; omega),
            ofBitsMSB (((((bit :: rest).drop (b + 1)).drop (b + 1)).drop 1).take b))
          refine ⟨(l1, l2, l3) :: φ', ?_, ?_⟩
          · rw [show (bit :: rest).length = rest.length + 1 from rfl]
            simp only [decodeClauses3, bind]
            rw [hdecode_step, dif_pos (by omega), Option.bind_some]
            rw [hdecode_step, dif_pos (by simp only [List.length_drop]; omega), Option.bind_some]
            rw [hdecode_step, dif_pos (by simp only [List.length_drop]; omega), Option.bind_some]
            have hr3_eq : (((bit :: rest).drop (b + 1)).drop (b + 1)).drop (b + 1) = r3 := by
              simp only [r3, List.drop_drop]; congr 1; omega
            rw [hr3_eq, hfuel_indep r3.length r3 rfl rest.length r3.length
              (by simp only [r3, List.length_drop, List.length_cons]; omega) le_rfl, hdec']
            rfl
          · simp only [List.all_cons, Bool.and_eq_true]
            refine ⟨?_, hall'⟩
            obtain ⟨r, hr, s, j, hj, hget, hwj, hidx⟩ := hcl 0 0 (by omega) (by simp)
            simp only [evalClause3, Bool.or_eq_true]
            match r with
            | 0 =>
              left; left
              rw [hlit_sat l1]
              have hs : l1.1 = s := by simpa [l1] using hget
              exact ⟨j, hj, by rw [hs]; exact hwj, by simpa [l1] using hidx⟩
            | 1 =>
              left; right
              rw [hlit_sat l2]
              have hlt1 : b + 1 < (bit :: rest).length := by omega
              have hs : l2.1 = s := by
                simp only [Nat.zero_add, one_mul, List.getElem?_eq_getElem hlt1, Option.some.injEq] at hget
                simpa [l2] using hget
              refine ⟨j, hj, by rw [hs]; exact hwj, ?_⟩
              simp only [l2, List.drop_drop]
              have heq1 : b + 1 + 1 = 0 + 1 * (b + 1) + 1 := by omega
              rw [heq1]; exact hidx
            | 2 =>
              right
              rw [hlit_sat l3]
              have hlt2 : 2 * (b + 1) < (bit :: rest).length := by omega
              have hs : l3.1 = s := by
                simp only [Nat.zero_add, List.getElem?_eq_getElem hlt2, Option.some.injEq] at hget
                simp only [l3, List.drop_drop, List.getElem_drop, Nat.add_zero]
                simpa [show b + 1 + (b + 1) = 2 * (b + 1) by omega] using hget
              refine ⟨j, hj, by rw [hs]; exact hwj, ?_⟩
              simp only [l3, List.drop_drop]
              have heq2 : (b + 1) + (b + 1) + 1 = 0 + 2 * (b + 1) + 1 := by omega
              rw [heq2]; exact hidx
            | r' + 3 => omega

/-! ## Section 4: The Concrete 12-Layer Circuit `satCircuit` and Evaluation Correctness -/

/-- Pack fields into a payload word. -/
def pack2 (W a b : ℕ) : ℕ := a + (b <<< W)
def pack3 (W a b c : ℕ) : ℕ := a + (b <<< W) + (c <<< (2 * W))
def pack4 (W a b c d : ℕ) : ℕ := a + (b <<< W) + (c <<< (2 * W)) + (d <<< (3 * W))
def pack5 (W a b c d e : ℕ) : ℕ := a + (b <<< W) + (c <<< (2 * W)) + (d <<< (3 * W)) + (e <<< (4 * W))
def pack6 (W a b c d e f : ℕ) : ℕ :=
  a + (b <<< W) + (c <<< (2 * W)) + (d <<< (3 * W)) + (e <<< (4 * W)) + (f <<< (5 * W))
def packCar (W a b c d car : ℕ) : ℕ :=
  a + (b <<< W) + (c <<< (2 * W)) + (d <<< (3 * W)) + (car <<< (4 * W))

theorem shift_add_div_pow {W a hi : ℕ} (ha : a < 2 ^ W) :
    (a + (hi <<< W)) >>> W = hi := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos W),
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem shift_add_mod_pow {W a hi : ℕ} (ha : a < 2 ^ W) :
    (a + (hi <<< W)) &&& ((1 <<< W) - 1) = a := by
  rw [and_pow_two_sub_one, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem pack2_lt {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    pack2 W a b < 2 ^ (2 * W) := by
  unfold pack2; rw [Nat.shiftLeft_eq, show 2 * W = W + W by omega, pow_add]
  have : (b + 1) * 2 ^ W ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, one_mul] at this; omega

theorem pack3_lt {W a b c : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) :
    pack3 W a b c < 2 ^ (3 * W) := by
  have h2 := pack2_lt ha hb
  change pack2 W a b + (c <<< (2 * W)) < 2 ^ (3 * W)
  rw [Nat.shiftLeft_eq, show 3 * W = W + 2 * W by omega, pow_add]
  have : (c + 1) * 2 ^ (2 * W) ≤ 2 ^ W * 2 ^ (2 * W) := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, one_mul] at this; omega

theorem pack4_lt {W a b c d : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    pack4 W a b c d < 2 ^ (4 * W) := by
  have h3 := pack3_lt ha hb hc
  change pack3 W a b c + (d <<< (3 * W)) < 2 ^ (4 * W)
  rw [Nat.shiftLeft_eq, show 4 * W = W + 3 * W by omega, pow_add]
  have : (d + 1) * 2 ^ (3 * W) ≤ 2 ^ W * 2 ^ (3 * W) := Nat.mul_le_mul_right _ hd
  rw [Nat.add_mul, one_mul] at this; omega

theorem pack5_lt {W a b c d e : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W)
    (hd : d < 2 ^ W) (he : e < 2 ^ W) : pack5 W a b c d e < 2 ^ (5 * W) := by
  have h4 := pack4_lt ha hb hc hd
  change pack4 W a b c d + (e <<< (4 * W)) < 2 ^ (5 * W)
  rw [Nat.shiftLeft_eq, show 5 * W = W + 4 * W by omega, pow_add]
  have : (e + 1) * 2 ^ (4 * W) ≤ 2 ^ W * 2 ^ (4 * W) := Nat.mul_le_mul_right _ he
  rw [Nat.add_mul, one_mul] at this; omega

theorem pack6_lt {W a b c d e f : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W)
    (hd : d < 2 ^ W) (he : e < 2 ^ W) (hf : f < 2 ^ W) : pack6 W a b c d e f < 2 ^ (6 * W) := by
  have h5 := pack5_lt ha hb hc hd he
  change pack5 W a b c d e + (f <<< (5 * W)) < 2 ^ (6 * W)
  rw [Nat.shiftLeft_eq, show 6 * W = W + 5 * W by omega, pow_add]
  have : (f + 1) * 2 ^ (5 * W) ≤ 2 ^ W * 2 ^ (5 * W) := Nat.mul_le_mul_right _ hf
  rw [Nat.add_mul, one_mul] at this; omega

theorem packCar_lt {W a b c d car : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W)
    (hd : d < 2 ^ W) (hcar : car < 2 ^ (10 * W)) : packCar W a b c d car < 2 ^ satPayBits W := by
  have h4 := pack4_lt ha hb hc hd
  change pack4 W a b c d + (car <<< (4 * W)) < 2 ^ (14 * W)
  rw [Nat.shiftLeft_eq, show 14 * W = 10 * W + 4 * W by omega, pow_add]
  have : (car + 1) * 2 ^ (4 * W) ≤ 2 ^ (10 * W) * 2 ^ (4 * W) := Nat.mul_le_mul_right _ hcar
  rw [Nat.add_mul, one_mul] at this; omega

theorem pow_le_payBits {W k : ℕ} (hk : k ≤ 14) : 2 ^ (k * W) ≤ 2 ^ satPayBits W :=
  Nat.pow_le_pow_right (by decide) (by unfold satPayBits; exact Nat.mul_le_mul_right W hk)

theorem getField_add_shift_hi {W lo hi idx k : ℕ} (_hlo : lo < 2 ^ (k * W)) (hidx : idx < k) :
    getField W (lo + (hi <<< (k * W))) idx = getField W lo idx := by
  unfold getField
  rw [and_pow_two_sub_one, and_pow_two_sub_one, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hk : k * W = (k - idx) * W + idx * W := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hidx)]
  rw [hk, pow_add, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  have h1 : 1 ≤ k - idx := by omega
  have hdvd : 2 ^ W ∣ 2 ^ ((k - idx) * W) :=
    Nat.pow_dvd_pow 2 (by simpa [one_mul] using Nat.mul_le_mul_right W h1)
  rcases hdvd with ⟨q, hq⟩
  rw [hq, show hi * (2 ^ W * q) = (hi * q) * 2 ^ W by ring, Nat.add_mul_mod_self_right]

theorem getField_add_shift_eq {W lo hi k : ℕ} (hlo : lo < 2 ^ (k * W)) (hhi : hi < 2 ^ W) :
    getField W (lo + (hi <<< (k * W))) k = hi := by
  unfold getField
  rw [and_pow_two_sub_one, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.mod_eq_of_lt hhi]

theorem shr_eq_zero_of_lt {W pay k : ℕ} (h : pay < 2 ^ (k * W)) : pay >>> (k * W) = 0 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h

theorem pay_eq_pack1 {W pay : ℕ} (hhi : pay >>> W = 0) : pay = getField W pay 0 := by
  unfold getField
  rw [Nat.zero_mul, Nat.shiftRight_zero, and_pow_two_sub_one]
  rw [Nat.shiftRight_eq_div_pow] at hhi
  have hlt : pay < 2 ^ W := by
    by_contra hge
    have : 1 ≤ pay / 2 ^ W := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    omega
  exact (Nat.mod_eq_of_lt hlt).symm

theorem pay_eq_pack2 {W pay : ℕ} (hhi : pay >>> (2 * W) = 0) :
    pay = pack2 W (getField W pay 0) (getField W pay 1) := by
  unfold pack2 getField
  rw [Nat.zero_mul, one_mul, Nat.shiftRight_zero, and_pow_two_sub_one, and_pow_two_sub_one,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.shiftRight_eq_div_pow] at hhi
  have hlt : pay / 2 ^ W < 2 ^ W := by
    have hlt2 : pay < 2 ^ (2 * W) := by
      by_contra hge
      have : 1 ≤ pay / 2 ^ (2 * W) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
      omega
    rw [show 2 * W = W + W by omega, pow_add] at hlt2
    exact Nat.div_lt_of_lt_mul hlt2
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm, Nat.mod_add_div]

theorem pay_eq_pack3 {W pay : ℕ} (hhi : pay >>> (3 * W) = 0) :
    pay = pack3 W (getField W pay 0) (getField W pay 1) (getField W pay 2) := by
  have hdiv : (pay % 2 ^ (2 * W)) >>> (2 * W) = 0 :=
    shr_eq_zero_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  have h2 := pay_eq_pack2 hdiv
  have hlt3 : pay < 2 ^ (3 * W) := by
    rw [Nat.shiftRight_eq_div_pow] at hhi
    by_contra hge
    have : 1 ≤ pay / 2 ^ (3 * W) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    omega
  have hq : pay / 2 ^ (2 * W) < 2 ^ W := by
    rw [show 3 * W = 2 * W + W by omega, pow_add] at hlt3
    exact Nat.div_lt_of_lt_mul hlt3
  have hf2 : getField W pay 2 = pay / 2 ^ (2 * W) := by
    unfold getField; rw [and_pow_two_sub_one, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hq]
  have hf0 : getField W (pay % 2 ^ (2 * W)) 0 = getField W pay 0 := by
    unfold getField; simp only [Nat.zero_mul, Nat.shiftRight_zero, and_pow_two_sub_one]
    have hdvd : 2 ^ W ∣ 2 ^ (2 * W) := Nat.pow_dvd_pow 2 (by omega)
    exact Nat.mod_mod_of_dvd pay hdvd
  have hf1 : getField W (pay % 2 ^ (2 * W)) 1 = getField W pay 1 := by
    unfold getField; simp only [one_mul, and_pow_two_sub_one, Nat.shiftRight_eq_div_pow]
    rw [show 2 * W = W + W by omega, pow_add, Nat.mod_mul_left_div_self, Nat.mod_mod]
  rw [hf0, hf1] at h2
  change pay = pack2 W (getField W pay 0) (getField W pay 1) + (getField W pay 2 <<< (2 * W))
  rw [← h2, hf2, Nat.shiftLeft_eq, Nat.mul_comm (pay / 2 ^ (2 * W)), Nat.mod_add_div]

/-- Layer of each gate tag (`0..25`), bounded by `D = 12`. -/
def satLayerTag (tag : ℕ) : Fin 13 :=
  match tag with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨0, by decide⟩
  | 4 => ⟨1, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨2, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨2, by decide⟩
  | 10 => ⟨2, by decide⟩
  | 11 => ⟨3, by decide⟩
  | 12 => ⟨3, by decide⟩
  | 13 => ⟨3, by decide⟩
  | 14 => ⟨4, by decide⟩
  | 15 => ⟨5, by decide⟩
  | 16 => ⟨5, by decide⟩
  | 17 => ⟨6, by decide⟩
  | 18 => ⟨7, by decide⟩
  | 19 => ⟨8, by decide⟩
  | 20 => ⟨9, by decide⟩
  | 21 => ⟨9, by decide⟩
  | 22 => ⟨10, by decide⟩
  | 23 => ⟨11, by decide⟩
  | 24 => ⟨12, by decide⟩
  | 25 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Gate kind of gate `g` in `satCircuit N`. -/
def satKind (N : ℕ) (g : Fin (satNumTags * 2 ^ satPayBits (satW N))) : GateKind N :=
  let W := satW N
  let tag := gateTag W g.val
  let pay := gatePay W g.val
  match tag with
  | 0 => .const false
  | 1 => .const true
  | 2 =>
      let i := getField W pay 0
      if hi : i < N then .input ⟨i, hi⟩ else .const false
  | 3 =>
      let a := getField W pay 0
      let b := getField W pay 1
      let c := getField W pay 2
      let k := getField W pay 3
      let gIn := getField W pay 4
      let gOut := getField W pay 5
      .const (decide (gIn ≤ W ∧ gOut ≤ W ∧ colSum W a b k + gIn = ((c >>> k) &&& 1) + 2 * gOut))
  | 4 => .notGate
  | 5 => .andGate
  | 6 => .orGate
  | 7 => .andGate
  | 8 => .andGate
  | 9 => .andGate
  | 10 => .andGate
  | 11 => .andGate
  | 12 => .orGate
  | 13 => .andGate
  | 14 => .orGate
  | 15 => .notGate
  | 16 => .orGate
  | 17 => .orGate
  | 18 => .andGate
  | 19 => .orGate
  | 20 => .orGate
  | 21 => .andGate
  | 22 => .notGate
  | 23 => .andGate
  | 24 => .orGate
  | 25 => .orGate
  | _ => .const false

/-- Wire relation `satWire N hVal gVal` (from `h` to `g`) in `satCircuit N`. -/
def satWire (N hVal gVal : ℕ) : Bool :=
  let W := satW N
  let B := satB W
  let shB := satShB W
  let hTag := gateTag W hVal
  let hPay := gatePay W hVal
  let gTag := gateTag W gVal
  let gPay := gatePay W gVal
  let h0 := getField W hPay 0
  let h1 := getField W hPay 1
  let h2 := getField W hPay 2
  let h3 := getField W hPay 3
  let h4 := getField W hPay 4
  let h5 := getField W hPay 5
  let g0 := getField W gPay 0
  let g1 := getField W gPay 1
  let g2 := getField W gPay 2
  let g3 := getField W gPay 3
  let g4 := getField W gPay 4
  let g5 := getField W gPay 5
  let hCar := hPay >>> (4 * W)
  let gCar := gPay >>> (4 * W)
  match gTag with
  | 4 => decide (hTag = 2 ∧ hPay = g0)
  | 5 =>
      if g3 < B then
        let j := h3 &&& (B - 1)
        decide (hTag = 3 ∧ hPay >>> (6 * W) = 0 ∧
          h0 = g0 ∧ h1 = g1 ∧ h2 = g2 ∧ (h3 >>> shB) = g3 ∧
          h4 = extractCarry W gCar j ∧ h5 = extractCarry W gCar (j + 1))
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 6 =>
      decide (g3 < B ∧ hTag = 5 ∧
        h0 = g0 ∧ h1 = g1 ∧ h2 = g2 ∧ h3 = g3 ∧
        extractCarry W hCar 0 = g4 ∧ extractCarry W hCar B = g5)
  | 7 =>
      if 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N then
        decide ((hTag = 2 ∧ hPay >>> W = 0 ∧
            ((1 ≤ h0 ∧ h0 ≤ g0) ∨ (2 * g0 + 2 ≤ h0 ∧ h0 ≤ 2 * g0 + g1 + 1))) ∨
          (hTag = 4 ∧ hPay >>> W = 0 ∧ (h0 = g0 + 1 ∨ h0 = 2 * g0 + g1 + 2)))
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 8 =>
      decide (hTag = 4 ∧ hPay >>> W = 0 ∧ 2 * g0 + g1 + 3 ≤ h0 ∧ h0 < N)
  | 9 =>
      if 1 ≤ g1 ∧ g1 < g0 ∧ 2 * g0 + 2 ≤ N then
        decide ((hTag = 2 ∧ hPay >>> W = 0 ∧ g0 + 2 ≤ h0 ∧ h0 < g0 + 2 + g1) ∨
          (hTag = 4 ∧ hPay >>> W = 0 ∧ h0 = g0 + 2 + g1))
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 10 =>
      let r := g4 / 2
      let s := g4 % 2
      let posTail := 2 * g0 + g1 + 3
      let posLit := g0 + 2 + (g2 + 1) + g3 + r * (g2 + 1)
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
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 11 =>
      if extractCarry W gCar 0 = 0 ∧ extractCarry W gCar B = 0 then
        decide (hTag = 6 ∧ hPay >>> (6 * W) = 0 ∧
          h0 = g0 ∧ h1 = g1 ∧ h2 = g2 ∧ h3 < B ∧
          h4 = extractCarry W gCar h3 ∧ h5 = extractCarry W gCar (h3 + 1))
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 12 =>
      decide (hTag = 10 ∧ hPay >>> (6 * W) = 0 ∧ h0 = g0 ∧ h1 = g1 ∧ h2 = g2 ∧ h3 = g3)
  | 13 =>
      if 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ N - (2 * g0 + g1 + 3) = satPadLen g0 g1 then
        decide ((hTag = 4 ∧ hPay = 0) ∨
          (hTag = 7 ∧ hPay >>> (2 * W) = 0 ∧ h0 = g0 ∧ h1 = g1) ∨
          (hTag = 8 ∧ hPay >>> (2 * W) = 0 ∧ h0 = g0 ∧ h1 = g1))
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 14 =>
      decide (hTag = 11 ∧ h0 = g0 ∧ h1 = g1 ∧ h2 = g2 ∧ h3 = 0)
  | 15 =>
      decide (hTag = 14 ∧ hPay >>> (3 * W) = 0 ∧ h0 = g0 ∧ h1 = g1 ∧ h2 = g2)
  | 16 =>
      decide (hTag = 14 ∧ hPay >>> (3 * W) = 0 ∧ h0 = g0 ∧ h2 = g1)
  | 17 =>
      decide ((hTag = 15 ∧ hPay >>> (3 * W) = 0 ∧ h0 = 3 * (g2 + 1) ∧ h1 = g3 ∧ h2 = g4) ∨
        (hTag = 12 ∧ hPay >>> (4 * W) = 0 ∧ h0 = g0 ∧ h1 = g1 ∧ h2 = g2 ∧ h3 = g4))
  | 18 =>
      if 1 ≤ g1 ∧ 2 * g0 + g1 + 3 ≤ N ∧ N - (2 * g0 + g1 + 3) ≤ g0 ∧ 1 ≤ g2 ∧ g2 < g0 then
        decide ((hTag = 2 ∧ hPay = 0) ∨
          (hTag = 7 ∧ hPay >>> (2 * W) = 0 ∧ h0 = g0 ∧ h1 = g1) ∨
          (hTag = 9 ∧ hPay >>> (2 * W) = 0 ∧ h0 = g0 ∧ h1 = g2) ∨
          (hTag = 16 ∧ hPay >>> (2 * W) = 0 ∧ h0 = 3 * (g2 + 1) ∧ h1 = g0 - (g2 + 1)) ∨
          (hTag = 17 ∧ hPay >>> (5 * W) = 0 ∧ h0 = g0 ∧ h1 = g1 ∧ h2 = g2 ∧
            h3 < g0 ∧ h4 < g0 - (g2 + 1)))
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 19 =>
      decide ((hTag = 13 ∧ hPay >>> (2 * W) = 0 ∧ h0 = g0 ∧ h1 = g1) ∨
        (hTag = 18 ∧ hPay >>> (3 * W) = 0 ∧ h0 = g0 ∧ h1 = g1))
  | 20 =>
      decide (hTag = 19 ∧ hPay >>> (2 * W) = 0)
  | 21 =>
      if 1 ≤ g0 ∧ g0 < 2 * g1 + g2 + 3 ∧ 2 * g1 + g2 + 3 ≤ N then
        decide ((hTag = 19 ∧ hPay >>> (2 * W) = 0 ∧ h0 = g1 ∧ h1 = g2) ∨
          (hTag = 2 ∧ hPay >>> W = 0 ∧ h0 = g0))
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 22 =>
      decide (hTag = 20 ∧ hPay = 0)
  | 23 =>
      if 1 ≤ g0 ∧ g0 ≤ N then
        decide ((hTag = 22 ∧ hPay = 0) ∨ (hTag = 2 ∧ hPay >>> W = 0 ∧ h0 = g0 - 1))
      else
        decide (hTag = 0 ∧ hPay = 0)
  | 24 =>
      if g0 = 0 then
        decide (hTag = 22 ∧ hPay = 0)
      else
        decide ((hTag = 23 ∧ hPay >>> W = 0 ∧ h0 = g0) ∨
          (hTag = 21 ∧ hPay >>> (3 * W) = 0 ∧ h0 = g0))
  | 25 =>
      if g0 = 0 then
        decide (hTag = 1 ∧ hPay = 0)
      else
        decide ((hTag = 22 ∧ hPay = 0) ∨
          (hTag = 19 ∧ hPay >>> (2 * W) = 0 ∧ g0 < 2 * h0 + h1 + 3 ∧ 2 * h0 + h1 + 3 ≤ N))
  | _ => false

theorem of_ite_decide {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : (if p then decide q else decide r) = true) : q ∨ r := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact Or.inl (of_decide_eq_true h)
  · rw [if_neg hp] at h; exact Or.inr (of_decide_eq_true h)

theorem satWire_layer (N hVal gVal : ℕ) (hw : satWire N hVal gVal = true) :
    (satLayerTag (gateTag (satW N) hVal)).val < (satLayerTag (gateTag (satW N) gVal)).val := by
  unfold satWire at hw
  dsimp only at hw
  generalize hgt : gateTag (satW N) gVal = gt at hw ⊢
  generalize hht : gateTag (satW N) hVal = ht at hw ⊢
  match gt with
  | 0 | 1 | 2 | 3 => cases hw
  | 4 =>
    have hw' := of_decide_eq_true hw; rw [hw'.1]; decide
  | 5 =>
    rcases of_ite_decide hw with hw' | hw' <;> (rw [hw'.1]; decide)
  | 6 =>
    have hw' := of_decide_eq_true hw; rw [hw'.2.1]; decide
  | 7 =>
    rcases of_ite_decide hw with (⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ <;> decide
  | 8 =>
    have hw' := of_decide_eq_true hw; rw [hw'.1]; decide
  | 9 =>
    rcases of_ite_decide hw with (⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ <;> decide
  | 10 =>
    rcases of_ite_decide hw with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, _⟩ <;> decide
  | 11 =>
    rcases of_ite_decide hw with hw' | hw' <;> (rw [hw'.1]; decide)
  | 12 =>
    have hw' := of_decide_eq_true hw; rw [hw'.1]; decide
  | 13 =>
    rcases of_ite_decide hw with (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ <;> decide
  | 14 =>
    have hw' := of_decide_eq_true hw; rw [hw'.1]; decide
  | 15 =>
    have hw' := of_decide_eq_true hw; rw [hw'.1]; decide
  | 16 =>
    have hw' := of_decide_eq_true hw; rw [hw'.1]; decide
  | 17 =>
    rcases of_decide_eq_true hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  | 18 =>
    rcases of_ite_decide hw with (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ <;> decide
  | 19 =>
    rcases of_decide_eq_true hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  | 20 =>
    have hw' := of_decide_eq_true hw; rw [hw'.1]; decide
  | 21 =>
    rcases of_ite_decide hw with (⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ <;> decide
  | 22 =>
    have hw' := of_decide_eq_true hw; rw [hw'.1]; decide
  | 23 =>
    rcases of_ite_decide hw with (⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ <;> decide
  | 24 =>
    rcases of_ite_decide hw with ⟨rfl, _⟩ | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> decide
  | 25 =>
    rcases of_ite_decide hw with ⟨rfl, _⟩ | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> decide
  | n + 26 => cases hw

/-- The concrete depth-12 layered circuit computing `f_SAT` on inputs of length `N`. -/
def satCircuit (N : ℕ) : LayeredCircuit N 12 where
  size := satNumTags * 2 ^ satPayBits (satW N)
  maxOut := N + 1
  kind := satKind N
  layer := fun g => satLayerTag (gateTag (satW N) g.val)
  wire := fun h g => satWire N h.val g.val
  wire_layer := fun g h hw => satWire_layer N h.val g.val hw
  valGate := fun i =>
    ⟨mkGate (satW N) 24 i.val,
      mkGate_lt_size (by decide)
        (lt_of_lt_of_le (lt_trans i.isLt (show N + 1 < 2 ^ satW N by have := two_pow_satW_gt N; omega))
          (by simpa [one_mul] using pow_le_payBits (W := satW N) (k := 1) (by omega)))⟩
  maskGate := fun i =>
    ⟨mkGate (satW N) 25 i.val,
      mkGate_lt_size (by decide)
        (lt_of_lt_of_le (lt_trans i.isLt (show N + 1 < 2 ^ satW N by have := two_pow_satW_gt N; omega))
          (by simpa [one_mul] using pow_le_payBits (W := satW N) (k := 1) (by omega)))⟩

/-- Helper to construct a `Fin (satCircuit N).size` gate from `(tag, pay)`. -/
def mkFinGate (N tag pay : ℕ) (htag : tag < satNumTags)
    (hpay : pay < 2 ^ satPayBits (satW N)) : Fin (satCircuit N).size :=
  ⟨mkGate (satW N) tag pay, mkGate_lt_size htag hpay⟩

@[simp] theorem mkFinGate_val (N tag pay : ℕ) (htag : tag < satNumTags)
    (hpay : pay < 2 ^ satPayBits (satW N)) :
    (mkFinGate N tag pay htag hpay).val = mkGate (satW N) tag pay := rfl

theorem satCircuit_kind (N : ℕ) (g : Fin (satCircuit N).size) :
    (satCircuit N).kind g = satKind N g := rfl

theorem lt_two_pow_satW {N i : ℕ} (hi : i < N + 1) : i < 2 ^ satW N :=
  lt_trans hi (by have := two_pow_satW_gt N; omega)

theorem lt_payBits_of_lt_W {W x : ℕ} (hx : x < 2 ^ W) : x < 2 ^ satPayBits W :=
  lt_of_lt_of_le hx (by simpa [one_mul] using pow_le_payBits (W := W) (k := 1) (by omega))

theorem shr_W_eq_zero {W x : ℕ} (hx : x < 2 ^ W) : x >>> W = 0 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hx

theorem satWire_eq_4 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 4) :
    satWire N hVal gVal =
      decide (gateTag (satW N) hVal = 2 ∧
        gatePay (satW N) hVal = getField (satW N) (gatePay (satW N) gVal) 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_5 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 5) :
    satWire N hVal gVal =
      if getField (satW N) (gatePay (satW N) gVal) 3 < satB (satW N) then
        decide (gateTag (satW N) hVal = 3 ∧ gatePay (satW N) hVal >>> (6 * satW N) = 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1 ∧
          getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 2 ∧
          (getField (satW N) (gatePay (satW N) hVal) 3 >>> satShB (satW N)) = getField (satW N) (gatePay (satW N) gVal) 3 ∧
          getField (satW N) (gatePay (satW N) hVal) 4 =
            extractCarry (satW N) (gatePay (satW N) gVal >>> (4 * satW N))
              (getField (satW N) (gatePay (satW N) hVal) 3 &&& (satB (satW N) - 1)) ∧
          getField (satW N) (gatePay (satW N) hVal) 5 =
            extractCarry (satW N) (gatePay (satW N) gVal >>> (4 * satW N))
              ((getField (satW N) (gatePay (satW N) hVal) 3 &&& (satB (satW N) - 1)) + 1))
      else decide (gateTag (satW N) hVal = 0 ∧ gatePay (satW N) hVal = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_6 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 6) :
    satWire N hVal gVal =
      decide (getField (satW N) (gatePay (satW N) gVal) 3 < satB (satW N) ∧
        gateTag (satW N) hVal = 5 ∧
        getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1 ∧
        getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 2 ∧
        getField (satW N) (gatePay (satW N) hVal) 3 = getField (satW N) (gatePay (satW N) gVal) 3 ∧
        extractCarry (satW N) (gatePay (satW N) hVal >>> (4 * satW N)) 0 = getField (satW N) (gatePay (satW N) gVal) 4 ∧
        extractCarry (satW N) (gatePay (satW N) hVal >>> (4 * satW N)) (satB (satW N)) = getField (satW N) (gatePay (satW N) gVal) 5) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_11 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 11) :
    satWire N hVal gVal =
      if extractCarry (satW N) (gatePay (satW N) gVal >>> (4 * satW N)) 0 = 0 ∧
         extractCarry (satW N) (gatePay (satW N) gVal >>> (4 * satW N)) (satB (satW N)) = 0 then
        decide (gateTag (satW N) hVal = 6 ∧ gatePay (satW N) hVal >>> (6 * satW N) = 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
          getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1 ∧
          getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 2 ∧
          getField (satW N) (gatePay (satW N) hVal) 3 < satB (satW N) ∧
          getField (satW N) (gatePay (satW N) hVal) 4 =
            extractCarry (satW N) (gatePay (satW N) gVal >>> (4 * satW N)) (getField (satW N) (gatePay (satW N) hVal) 3) ∧
          getField (satW N) (gatePay (satW N) hVal) 5 =
            extractCarry (satW N) (gatePay (satW N) gVal >>> (4 * satW N)) (getField (satW N) (gatePay (satW N) hVal) 3 + 1))
      else decide (gateTag (satW N) hVal = 0 ∧ gatePay (satW N) hVal = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_14 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 14) :
    satWire N hVal gVal =
      decide (gateTag (satW N) hVal = 11 ∧
        getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1 ∧
        getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 2 ∧
        getField (satW N) (gatePay (satW N) hVal) 3 = 0) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_15 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 15) :
    satWire N hVal gVal =
      decide (gateTag (satW N) hVal = 14 ∧ gatePay (satW N) hVal >>> (3 * satW N) = 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 1 = getField (satW N) (gatePay (satW N) gVal) 1 ∧
        getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 2) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satWire_eq_16 {N hVal gVal : ℕ} (ht : gateTag (satW N) gVal = 16) :
    satWire N hVal gVal =
      decide (gateTag (satW N) hVal = 14 ∧ gatePay (satW N) hVal >>> (3 * satW N) = 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 0 = getField (satW N) (gatePay (satW N) gVal) 0 ∧
        getField (satW N) (gatePay (satW N) hVal) 2 = getField (satW N) (gatePay (satW N) gVal) 1) := by
  unfold satWire; dsimp only; rw [ht]; rfl

theorem satCircuit_size_le (N : ℕ) :
    (satCircuit N).size ≤ (satNumTags * 32 ^ 14) * (N + 1) ^ 14 := by
  change satNumTags * 2 ^ (14 * satW N) ≤ (satNumTags * 32 ^ 14) * (N + 1) ^ 14
  have h1 : 2 ^ (14 * satW N) = (2 ^ satW N) ^ 14 := by rw [Nat.mul_comm, pow_mul]
  rw [h1]
  have h2 : (2 ^ satW N) ^ 14 ≤ (32 * (N + 1)) ^ 14 := Nat.pow_le_pow_left (two_pow_satW_le N) 14
  rw [mul_pow] at h2
  calc satNumTags * (2 ^ satW N) ^ 14
      ≤ satNumTags * (32 ^ 14 * (N + 1) ^ 14) := Nat.mul_le_mul_left _ h2
    _ = (satNumTags * 32 ^ 14) * (N + 1) ^ 14 := by ring

/-! ### Section 4b: Evaluation Correctness of `satCircuit` -/

theorem getField_zero_of_lt {W a : ℕ} (ha : a < 2 ^ W) : getField W a 0 = a := by
  unfold getField; rw [Nat.zero_mul, Nat.shiftRight_zero, and_pow_two_sub_one, Nat.mod_eq_of_lt ha]

theorem getField_pack2_0 {W a b : ℕ} (ha : a < 2 ^ W) : getField W (pack2 W a b) 0 = a := by
  unfold pack2
  have := getField_add_shift_hi (W := W) (lo := a) (hi := b) (idx := 0) (k := 1) (by simpa using ha) (by omega)
  simpa [getField_zero_of_lt ha] using this

theorem getField_pack2_1 {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) : getField W (pack2 W a b) 1 = b := by
  unfold pack2
  simpa using getField_add_shift_eq (W := W) (lo := a) (hi := b) (k := 1) (by simpa using ha) hb

theorem getField_pack3_0 {W a b c : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) : getField W (pack3 W a b c) 0 = a := by
  change getField W (pack2 W a b + (c <<< (2 * W))) 0 = a
  rw [getField_add_shift_hi (pack2_lt ha hb) (by omega), getField_pack2_0 ha]

theorem getField_pack3_1 {W a b c : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) : getField W (pack3 W a b c) 1 = b := by
  change getField W (pack2 W a b + (c <<< (2 * W))) 1 = b
  rw [getField_add_shift_hi (pack2_lt ha hb) (by omega), getField_pack2_1 ha hb]

theorem getField_pack3_2 {W a b c : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) : getField W (pack3 W a b c) 2 = c := by
  change getField W (pack2 W a b + (c <<< (2 * W))) 2 = c
  exact getField_add_shift_eq (pack2_lt ha hb) hc

theorem getField_pack4_0 {W a b c d : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) : getField W (pack4 W a b c d) 0 = a := by
  change getField W (pack3 W a b c + (d <<< (3 * W))) 0 = a
  rw [getField_add_shift_hi (pack3_lt ha hb hc) (by omega), getField_pack3_0 ha hb]

theorem getField_pack4_1 {W a b c d : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) : getField W (pack4 W a b c d) 1 = b := by
  change getField W (pack3 W a b c + (d <<< (3 * W))) 1 = b
  rw [getField_add_shift_hi (pack3_lt ha hb hc) (by omega), getField_pack3_1 ha hb]

theorem getField_pack4_2 {W a b c d : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) : getField W (pack4 W a b c d) 2 = c := by
  change getField W (pack3 W a b c + (d <<< (3 * W))) 2 = c
  rw [getField_add_shift_hi (pack3_lt ha hb hc) (by omega), getField_pack3_2 ha hb hc]

theorem getField_pack4_3 {W a b c d : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) : getField W (pack4 W a b c d) 3 = d := by
  change getField W (pack3 W a b c + (d <<< (3 * W))) 3 = d
  exact getField_add_shift_eq (pack3_lt ha hb hc) hd

theorem getField_pack5_0 {W a b c d e : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    getField W (pack5 W a b c d e) 0 = a := by
  change getField W (pack4 W a b c d + (e <<< (4 * W))) 0 = a
  rw [getField_add_shift_hi (pack4_lt ha hb hc hd) (by omega), getField_pack4_0 ha hb hc]

theorem getField_pack5_1 {W a b c d e : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    getField W (pack5 W a b c d e) 1 = b := by
  change getField W (pack4 W a b c d + (e <<< (4 * W))) 1 = b
  rw [getField_add_shift_hi (pack4_lt ha hb hc hd) (by omega), getField_pack4_1 ha hb hc]

theorem getField_pack5_2 {W a b c d e : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    getField W (pack5 W a b c d e) 2 = c := by
  change getField W (pack4 W a b c d + (e <<< (4 * W))) 2 = c
  rw [getField_add_shift_hi (pack4_lt ha hb hc hd) (by omega), getField_pack4_2 ha hb hc]

theorem getField_pack5_3 {W a b c d e : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    getField W (pack5 W a b c d e) 3 = d := by
  change getField W (pack4 W a b c d + (e <<< (4 * W))) 3 = d
  rw [getField_add_shift_hi (pack4_lt ha hb hc hd) (by omega), getField_pack4_3 ha hb hc hd]

theorem getField_pack5_4 {W a b c d e : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) (he : e < 2 ^ W) :
    getField W (pack5 W a b c d e) 4 = e := by
  change getField W (pack4 W a b c d + (e <<< (4 * W))) 4 = e
  exact getField_add_shift_eq (pack4_lt ha hb hc hd) he

theorem getField_pack6_0 {W a b c d e f : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) (he : e < 2 ^ W) :
    getField W (pack6 W a b c d e f) 0 = a := by
  change getField W (pack5 W a b c d e + (f <<< (5 * W))) 0 = a
  rw [getField_add_shift_hi (pack5_lt ha hb hc hd he) (by omega), getField_pack5_0 ha hb hc hd]

theorem getField_pack6_1 {W a b c d e f : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) (he : e < 2 ^ W) :
    getField W (pack6 W a b c d e f) 1 = b := by
  change getField W (pack5 W a b c d e + (f <<< (5 * W))) 1 = b
  rw [getField_add_shift_hi (pack5_lt ha hb hc hd he) (by omega), getField_pack5_1 ha hb hc hd]

theorem getField_pack6_2 {W a b c d e f : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) (he : e < 2 ^ W) :
    getField W (pack6 W a b c d e f) 2 = c := by
  change getField W (pack5 W a b c d e + (f <<< (5 * W))) 2 = c
  rw [getField_add_shift_hi (pack5_lt ha hb hc hd he) (by omega), getField_pack5_2 ha hb hc hd]

theorem getField_pack6_3 {W a b c d e f : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) (he : e < 2 ^ W) :
    getField W (pack6 W a b c d e f) 3 = d := by
  change getField W (pack5 W a b c d e + (f <<< (5 * W))) 3 = d
  rw [getField_add_shift_hi (pack5_lt ha hb hc hd he) (by omega), getField_pack5_3 ha hb hc hd]

theorem getField_pack6_4 {W a b c d e f : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) (he : e < 2 ^ W) :
    getField W (pack6 W a b c d e f) 4 = e := by
  change getField W (pack5 W a b c d e + (f <<< (5 * W))) 4 = e
  rw [getField_add_shift_hi (pack5_lt ha hb hc hd he) (by omega), getField_pack5_4 ha hb hc hd he]

theorem getField_pack6_5 {W a b c d e f : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) (he : e < 2 ^ W) (hf : f < 2 ^ W) :
    getField W (pack6 W a b c d e f) 5 = f := by
  change getField W (pack5 W a b c d e + (f <<< (5 * W))) 5 = f
  exact getField_add_shift_eq (pack5_lt ha hb hc hd he) hf

theorem packCar_shr {W a b c d car : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    packCar W a b c d car >>> (4 * W) = car := by
  change (pack4 W a b c d + (car <<< (4 * W))) >>> (4 * W) = car
  exact shift_add_div_pow (pack4_lt ha hb hc hd)

theorem getField_packCar_0 {W a b c d car : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    getField W (packCar W a b c d car) 0 = a := by
  change getField W (pack4 W a b c d + (car <<< (4 * W))) 0 = a
  rw [getField_add_shift_hi (pack4_lt ha hb hc hd) (by omega), getField_pack4_0 ha hb hc]

theorem getField_packCar_1 {W a b c d car : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    getField W (packCar W a b c d car) 1 = b := by
  change getField W (pack4 W a b c d + (car <<< (4 * W))) 1 = b
  rw [getField_add_shift_hi (pack4_lt ha hb hc hd) (by omega), getField_pack4_1 ha hb hc]

theorem getField_packCar_2 {W a b c d car : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    getField W (packCar W a b c d car) 2 = c := by
  change getField W (pack4 W a b c d + (car <<< (4 * W))) 2 = c
  rw [getField_add_shift_hi (pack4_lt ha hb hc hd) (by omega), getField_pack4_2 ha hb hc]

theorem getField_packCar_3 {W a b c d car : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    getField W (packCar W a b c d car) 3 = d := by
  change getField W (pack4 W a b c d + (car <<< (4 * W))) 3 = d
  rw [getField_add_shift_hi (pack4_lt ha hb hc hd) (by omega), getField_pack4_3 ha hb hc hd]


end Mathproof.FortnowGrochow
