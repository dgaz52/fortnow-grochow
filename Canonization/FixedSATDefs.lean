module

public import Canonization.Basic
public import Canonization.Encodings
public import Canonization.SATCore
public import Mathlib.Data.Nat.Log

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Fixed SAT Equivalence Relation `R_SAT`: Core Definitions

Defines the fixed equivalence relation `R_SAT` on `Bits` and its complete invariant `f_SAT`.
To ensure `f_SAT` is simultaneously computable in deterministic logspace (`FL`),
`DLOGTIME`-uniform `AC^0`, and `FP`, anchor records use power-of-two zero padding
of exact length `2 ^ (d * Nat.clog 2 (|x| + 2))`, which satisfies
`(|x| + 2)^d ≤ 2 ^ (d * Nat.clog 2 (|x| + 2)) ≤ (2 * (|x| + 2))^d`.
-/

namespace Mathproof.FortnowGrochow

/-- Power-of-two anchor padding length `2 ^ (d * ⌈log₂(|x| + 2)⌉)`. -/
def satPadLen (n d : ℕ) : ℕ :=
  2 ^ (d * Nat.clog 2 (n + 2))

/-- Anchor record for `R_SAT`: `0 h(x, d) 0^{2^{d · ⌈log₂(|x| + 2)⌉}}`. -/
def satAnchor (x : Bits) (d : ℕ) : Bits :=
  false :: header x d ++ List.replicate (satPadLen x.length d) false

/-- Witness record for `R_SAT`: `1 h(x, d) w`. -/
def satWitness (x : Bits) (d : ℕ) (w : Bits) : Bits :=
  witness x d w

/-- Complete invariant `f_SAT : Bits → Bits` for the fixed equivalence relation `R_SAT`. -/
def f_SAT (z : Bits) : Bits :=
  match z with
  | false :: rest =>
      match parseHeader rest with
      | some (x, d, tail) =>
          if 1 ≤ d ∧ isAllZero tail = true ∧ tail.length = satPadLen x.length d then
            false :: header x d
          else
            true :: z
      | none => true :: z
  | true :: rest =>
      match parseHeader rest with
      | some (x, d, w) =>
          if 1 ≤ d ∧ w.length ≤ x.length ∧ evalSAT x w = true then
            false :: header x d
          else
            true :: z
      | none => true :: z
  | [] => true :: []

/-- The fixed SAT equivalence relation `R_SAT = ker(f_SAT)`. -/
def R_SAT (x y : Bits) : Prop :=
  f_SAT x = f_SAT y

theorem R_SAT_equiv : Equivalence R_SAT where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

theorem satPadLen_ge_pow (n d : ℕ) : (n + 2) ^ d ≤ satPadLen n d := by
  unfold satPadLen
  rw [Nat.pow_mul']
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (n + 2)) d

theorem satPadLen_le_pow (n d : ℕ) : satPadLen n d ≤ (2 * (n + 2)) ^ d := by
  unfold satPadLen
  rw [Nat.pow_mul']
  have hlt : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by
    have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have hlt' : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 :=
      Nat.pow_pred_clog_lt_self (b := 2) (x := n + 2) (by omega)
    have heq : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
    omega
  exact Nat.pow_le_pow_left hlt d

theorem satAnchor_length (x : Bits) (d : ℕ) :
    (satAnchor x d).length = 2 * x.length + d + 3 + satPadLen x.length d := by
  simp [satAnchor, header_length]
  omega

end Mathproof.FortnowGrochow
