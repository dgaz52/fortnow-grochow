module
public import Mathlib.Tactic.Ring

public import Canonization.Basic
public import Canonization.OutputBounds
public import Canonization.Encodings
public import PlanarHom.StackTransfer
public import PlanarHom.MachineComposition
public import PlanarHom.OracleSubstitution
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Fortnow–Grochow Canonization: Pure Polynomial-Time Machines (Part 1)

Concrete finite-control multi-stack `FinTM2` / `PurePoly` machines for the pure
polynomial-time building blocks used in the Fortnow–Grochow relativization proof:

1. `firstBit` (`purePoly_firstBit`)
2. `extractWitness` (`purePoly_extractWitness`)
3. Fixed-exponent anchor builder `fun x => anchor x d` (`purePoly_mkAnchor`)
4. Fixed-padding anchor builder `fun x => fixedAnchor e x` (`purePoly_mkFixedAnchor`)
5. Prefix-verification prep (`purePoly_prefixVerifyPrep`) and post-processor
   (`purePoly_prefixVerifyPost`).
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition

/-! ### Section 0: Reusable `FinBitsPoly` Combinators and Framing Loops -/

section Helpers

/-- A `TM2ComputableInPolyTime` on `Bits` whose stack alphabets are all finite. -/
structure FinBitsPoly (f : Bits → Bits) where
  comp : TM2ComputableInPolyTime BitEncoding.bits.encode BitEncoding.bits.encode f
  fin : ∀ k, Fintype (comp.tm.Γ k)

private theorem FinBitsPoly.toPurePoly {f : Bits → Bits} (h : FinBitsPoly f) : PurePoly f :=
  ⟨PurePolyComputer.ofFinAlphabetComputer h.comp h.fin⟩

noncomputable def FinBitsPoly.compFun {f g : Bits → Bits}
    (hf : FinBitsPoly f) (hg : FinBitsPoly g) : FinBitsPoly (g ∘ f) where
  comp := composeComputers hf.comp hg.comp
  fin := @sequentialAlphabetFintype
    hf.comp.tm hg.comp.tm (hf.comp.outputAlphabet.trans hg.comp.inputAlphabet.symm)
    hf.fin hg.fin

def FinBitsPoly.ofEq {f g : Bits → Bits} (heq : ∀ x, f x = g x)
    (hg : FinBitsPoly g) : FinBitsPoly f := by
  have h : f = g := funext heq
  subst h
  exact hg

def frameBody : Bits → Bits
  | [] => []
  | b :: bs => true :: b :: frameBody bs

private theorem frameBody_append (a b : Bits) :
    frameBody (a ++ b) = frameBody a ++ frameBody b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [frameBody, ih]

private theorem frame_eq_frameBody (a : Bits) :
    BitEncoding.frame a = frameBody a ++ [false] := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [BitEncoding.frame, frameBody, ih]

/-- Total lossy unframer mirroring a 1-lookahead unframing loop on arbitrary bitstrings. -/
def unframeLossy : Bits → Bits × Bits
  | [] => ([], [])
  | false :: rest => ([], rest)
  | true :: [] => ([false], [])
  | true :: b :: rest =>
      let p := unframeLossy rest
      (b :: p.1, p.2)

private theorem unframeLossy_frame_append (a rest : Bits) :
    unframeLossy (BitEncoding.frame a ++ rest) = (a, rest) := by
  induction a with
  | nil => rfl
  | cons b bs ih => simp [BitEncoding.frame, unframeLossy, ih]

private theorem unframeLossy_fst_length_le (z : Bits) :
    (unframeLossy z).1.length ≤ z.length := by
  match z with
  | [] => simp [unframeLossy]
  | false :: rest => simp [unframeLossy]
  | true :: [] => simp [unframeLossy]
  | true :: b :: rest =>
      have ih := unframeLossy_fst_length_le rest
      simp only [unframeLossy, List.length_cons]
      omega

private theorem unframeLossy_snd_length_le (z : Bits) :
    (unframeLossy z).2.length ≤ z.length := by
  match z with
  | [] => simp [unframeLossy]
  | false :: rest => simp [unframeLossy]
  | true :: [] => simp [unframeLossy]
  | true :: b :: rest =>
      have ih := unframeLossy_snd_length_le rest
      simp only [unframeLossy, List.length_cons]
      omega

/-- Push a fixed bitstring `w` onto stack `j` in order (so `S j` becomes `w ++ S j`). -/
def pushWordStmt {K Λ σ : Type} (j : K) :
    Bits → Stmt (fun _ : K => Bool) Λ σ → Stmt (fun _ : K => Bool) Λ σ
  | [], next => next
  | b :: bs, next => pushWordStmt j bs (.push j (fun _ => b) next)

private theorem pushWordStmt_correct {K Λ σ : Type} [DecidableEq K] (j : K)
    (w : Bits) (next : Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : K → Bits) :
    stepAux (pushWordStmt j w next) v S =
      stepAux next v (Function.update S j (w ++ S j)) := by
  induction w generalizing next S with
  | nil =>
      simp [pushWordStmt, Function.update_eq_self]
  | cons b bs ih =>
      rw [pushWordStmt, ih]
      simp only [stepAux, Function.update_self, Function.update_idem, List.cons_append]

/-- Pop each bit `b` from `i` and push `b`, then `true`, onto `j`.
After `|S i| + 1` steps, `i` is empty and `j` has `frameBody (S i).reverse ++ S j`. -/
def frameTransferStmt {K Λ σ : Type} (i j : K) (loop next : Λ) :
    Stmt (fun _ : K => Bool) Λ (σ × Option Bool) :=
  .pop i (fun v a => (v.1, a))
    (.branch (fun v => v.2.isSome)
      (.push j (fun v => v.2.getD false)
        (.push j (fun _ => true)
          (.load (fun v => (v.1, none)) (.goto (fun _ => loop)))))
      (.goto (fun _ => next)))

def frameTransferStore {K : Type} [DecidableEq K] (i j : K) (S : K → Bits) : K → Bits :=
  Function.update (Function.update S i []) j (frameBody (S i).reverse ++ S j)

private theorem frameTransfer_run {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
    (i j : K) (hij : i ≠ j) (loop next : Λ)
    (hM : M loop = frameTransferStmt i j loop next)
    (v : σ) (r : Option Bool) (S : K → Bits) :
    (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[(S i).length + 1]
      (some ⟨some loop, (v, r), S⟩) =
      some ⟨some next, (v, none), frameTransferStore i j S⟩ := by
  generalize hS : S i = xs
  induction xs generalizing S r with
  | nil =>
      have hu1 : Function.update S i [] = S := by
        rw [← hS]; exact Function.update_eq_self i S
      have hu2 : frameTransferStore i j S = S := by
        simp [frameTransferStore, hS, frameBody, hu1, Function.update_eq_self]
      simp [hM, frameTransferStmt, hS, hu1, hu2]
  | cons a xs ih =>
      let S' := Function.update (Function.update S i xs) j (true :: a :: S j)
      have hs' : S' i = xs := by simp [S', Function.update_of_ne hij]
      have hstep : step M ⟨some loop, (v, r), S⟩ = some ⟨some loop, (v, none), S'⟩ := by
        simp [step, hM, frameTransferStmt, stepAux, hS, S', Function.update_of_ne hij.symm,
          Function.update_idem]
      rw [List.length_cons, Nat.add_assoc, Function.iterate_succ_apply]
      change (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[xs.length + 1]
        (step M ⟨some loop, (v, r), S⟩) = _
      rw [hstep, ih none S' hs']
      congr 2
      funext t
      by_cases htj : t = j
      · subst t
        simp [frameTransferStore, S', Function.update_of_ne hij, hS,
          List.reverse_cons, frameBody_append, frameBody, List.append_assoc]
      · by_cases hti : t = i
        · subst t
          simp [frameTransferStore, S', Function.update_of_ne htj]
        · simp [frameTransferStore, S', Function.update_of_ne htj, Function.update_of_ne hti]

/-- Unframe from `i` into `j` (reversed), implementing `unframeLossy` on all inputs. -/
def unframeTransferStmt {K Λ σ : Type} (i j : K) (loop next : Λ) :
    Stmt (fun _ : K => Bool) Λ (σ × Option Bool) :=
  .pop i (fun v a => (v.1, a))
    (.branch (fun v => v.2.getD false)
      (.pop i (fun v a => (v.1, a))
        (.push j (fun v => v.2.getD false)
          (.load (fun v => (v.1, none)) (.goto (fun _ => loop)))))
      (.load (fun v => (v.1, none)) (.goto (fun _ => next))))

private theorem unframeTransfer_run {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
    (i j : K) (hij : i ≠ j) (loop next : Λ)
    (hM : M loop = unframeTransferStmt i j loop next)
    (v : σ) (r : Option Bool) (S : K → Bits) :
    (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
        (unframeLossy (S i)).1.length + 1]
      (some ⟨some loop, (v, r), S⟩) =
      some ⟨some next, (v, none),
        Function.update (Function.update S i (unframeLossy (S i)).2) j
          ((unframeLossy (S i)).1.reverse ++ S j)⟩ := by
  generalize hS : S i = xs
  suffices ∀ n (xs : Bits) (S : K → Bits) (r : Option Bool),
      xs.length ≤ n → S i = xs →
      (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
          (unframeLossy xs).1.length + 1]
        (some ⟨some loop, (v, r), S⟩) =
        some ⟨some next, (v, none),
          Function.update (Function.update S i (unframeLossy xs).2) j
            ((unframeLossy xs).1.reverse ++ S j)⟩ by
    exact this xs.length xs S r (le_refl _) hS
  intro n
  induction n with
  | zero =>
      intro xs S r hlen hSi
      cases xs with
      | nil =>
          have hu : Function.update S i [] = S := by
            rw [← hSi]; exact Function.update_eq_self i S
          simp [hM, unframeTransferStmt, unframeLossy, hSi, hu, Function.update_eq_self]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs S r hlen hSi
      match xs with
      | [] =>
          have hu : Function.update S i [] = S := by
            rw [← hSi]; exact Function.update_eq_self i S
          simp [hM, unframeTransferStmt, unframeLossy, hSi, hu, Function.update_eq_self]
      | false :: rest =>
          simp [hM, unframeTransferStmt, unframeLossy, hSi, Function.update_of_ne hij.symm]
      | true :: [] =>
          let S' := Function.update (Function.update S i []) j (false :: S j)
          have hstep : step M ⟨some loop, (v, r), S⟩ = some ⟨some loop, (v, none), S'⟩ := by
            simp [step, hM, unframeTransferStmt, stepAux, hSi, S',
              Function.update_of_ne hij.symm, Function.update_idem]
          have hstep2 : step M ⟨some loop, (v, none), S'⟩ = some ⟨some next, (v, none), S'⟩ := by
            have hs' : S' i = [] := by simp [S', Function.update_of_ne hij]
            have hu : Function.update S' i [] = S' := by
              rw [← hs']; exact Function.update_eq_self i S'
            simp [step, hM, unframeTransferStmt, stepAux, hs', hu]
          simp only [unframeLossy, List.length_singleton, Function.iterate_succ_apply]
          change (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[1]
            (step M ⟨some loop, (v, r), S⟩) = _
          rw [hstep]
          simpa [S'] using hstep2
      | true :: b :: rest =>
          let S' := Function.update (Function.update S i rest) j (b :: S j)
          have hs' : S' i = rest := by simp [S', Function.update_of_ne hij]
          have hstep : step M ⟨some loop, (v, r), S⟩ = some ⟨some loop, (v, none), S'⟩ := by
            simp [step, hM, unframeTransferStmt, stepAux, hSi, S',
              Function.update_of_ne hij.symm, Function.update_idem]
          simp only [unframeLossy, List.length_cons]
          rw [Nat.add_assoc, Function.iterate_succ_apply]
          change (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
              (unframeLossy rest).1.length + 1]
            (step M ⟨some loop, (v, r), S⟩) = _
          rw [hstep, ih rest S' none (by simp at hlen; omega) hs']
          congr 2
          funext t
          by_cases htj : t = j
          · subst t
            simp [S', List.reverse_cons, List.append_assoc]
          · by_cases hti : t = i
            · subst t
              simp [S', Function.update_of_ne htj]
            · simp [S', Function.update_of_ne htj, Function.update_of_ne hti]

/-- Unframe from `i` and discard the framed word, implementing `unframeLossy` on all inputs. -/
def unframeDiscardStmt {K Λ σ : Type} (i : K) (loop next : Λ) :
    Stmt (fun _ : K => Bool) Λ (σ × Option Bool) :=
  .pop i (fun v a => (v.1, a))
    (.branch (fun v => v.2.getD false)
      (.pop i (fun v _ => (v.1, none)) (.goto (fun _ => loop)))
      (.load (fun v => (v.1, none)) (.goto (fun _ => next))))

private theorem unframeDiscard_run {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
    (i : K) (loop next : Λ)
    (hM : M loop = unframeDiscardStmt i loop next)
    (v : σ) (r : Option Bool) (S : K → Bits) :
    (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
        (unframeLossy (S i)).1.length + 1]
      (some ⟨some loop, (v, r), S⟩) =
      some ⟨some next, (v, none), Function.update S i (unframeLossy (S i)).2⟩ := by
  generalize hS : S i = xs
  suffices ∀ n (xs : Bits) (S : K → Bits) (r : Option Bool),
      xs.length ≤ n → S i = xs →
      (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
          (unframeLossy xs).1.length + 1]
        (some ⟨some loop, (v, r), S⟩) =
        some ⟨some next, (v, none), Function.update S i (unframeLossy xs).2⟩ by
    exact this xs.length xs S r (le_refl _) hS
  intro n
  induction n with
  | zero =>
      intro xs S r hlen hSi
      cases xs with
      | nil =>
          have hu : Function.update S i [] = S := by
            rw [← hSi]; exact Function.update_eq_self i S
          simp [hM, unframeDiscardStmt, unframeLossy, hSi, hu]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs S r hlen hSi
      match xs with
      | [] =>
          have hu : Function.update S i [] = S := by
            rw [← hSi]; exact Function.update_eq_self i S
          simp [hM, unframeDiscardStmt, unframeLossy, hSi, hu]
      | false :: rest =>
          simp [hM, unframeDiscardStmt, unframeLossy, hSi]
      | true :: [] =>
          let S' := Function.update S i []
          have hstep : step M ⟨some loop, (v, r), S⟩ = some ⟨some loop, (v, none), S'⟩ := by
            simp [step, hM, unframeDiscardStmt, stepAux, hSi, S', Function.update_idem]
          have hstep2 : step M ⟨some loop, (v, none), S'⟩ = some ⟨some next, (v, none), S'⟩ := by
            have hs' : S' i = [] := by simp [S']
            have hu : Function.update S' i [] = S' := by
              rw [← hs']; exact Function.update_eq_self i S'
            simp [step, hM, unframeDiscardStmt, stepAux, hs', hu]
          simp only [unframeLossy, List.length_singleton, Function.iterate_succ_apply]
          change (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[1]
            (step M ⟨some loop, (v, r), S⟩) = _
          rw [hstep]
          simpa [S'] using hstep2
      | true :: b :: rest =>
          let S' := Function.update S i rest
          have hs' : S' i = rest := by simp [S']
          have hstep : step M ⟨some loop, (v, r), S⟩ = some ⟨some loop, (v, none), S'⟩ := by
            simp [step, hM, unframeDiscardStmt, stepAux, hSi, S', Function.update_idem]
          simp only [unframeLossy, List.length_cons]
          rw [Nat.add_assoc, Function.iterate_succ_apply]
          change (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
              (unframeLossy rest).1.length + 1]
            (step M ⟨some loop, (v, r), S⟩) = _
          rw [hstep, ih rest S' none (by simp at hlen; omega) hs']
          simp [S', Function.update_idem]

/-- Unframe from `i` into two destinations `j` (exact bits, reversed) and `k` (all `true`). -/
def unframeTransferLenStmt {K Λ σ : Type} (i j k : K) (loop next : Λ) :
    Stmt (fun _ : K => Bool) Λ (σ × Option Bool) :=
  .pop i (fun v a => (v.1, a))
    (.branch (fun v => v.2.getD false)
      (.pop i (fun v a => (v.1, a))
        (.push j (fun v => v.2.getD false)
          (.push k (fun _ => true)
            (.load (fun v => (v.1, none)) (.goto (fun _ => loop))))))
      (.load (fun v => (v.1, none)) (.goto (fun _ => next))))

private theorem unframeTransferLen_run {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt (fun _ : K => Bool) Λ (σ × Option Bool))
    (i j k : K) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (loop next : Λ)
    (hM : M loop = unframeTransferLenStmt i j k loop next)
    (v : σ) (r : Option Bool) (S : K → Bits) :
    (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
        (unframeLossy (S i)).1.length + 1]
      (some ⟨some loop, (v, r), S⟩) =
      some ⟨some next, (v, none),
        Function.update
          (Function.update (Function.update S i (unframeLossy (S i)).2) j
            ((unframeLossy (S i)).1.reverse ++ S j))
          k (List.replicate (unframeLossy (S i)).1.length true ++ S k)⟩ := by
  generalize hS : S i = xs
  suffices ∀ n (xs : Bits) (S : K → Bits) (r : Option Bool),
      xs.length ≤ n → S i = xs →
      (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
          (unframeLossy xs).1.length + 1]
        (some ⟨some loop, (v, r), S⟩) =
        some ⟨some next, (v, none),
          Function.update
            (Function.update (Function.update S i (unframeLossy xs).2) j
              ((unframeLossy xs).1.reverse ++ S j))
            k (List.replicate (unframeLossy xs).1.length true ++ S k)⟩ by
    exact this xs.length xs S r (le_refl _) hS
  intro n
  induction n with
  | zero =>
      intro xs S r hlen hSi
      cases xs with
      | nil =>
          have hu : Function.update S i [] = S := by
            rw [← hSi]; exact Function.update_eq_self i S
          simp [hM, unframeTransferLenStmt, unframeLossy, hSi, hu, Function.update_eq_self]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs S r hlen hSi
      match xs with
      | [] =>
          have hu : Function.update S i [] = S := by
            rw [← hSi]; exact Function.update_eq_self i S
          simp [hM, unframeTransferLenStmt, unframeLossy, hSi, hu, Function.update_eq_self]
      | false :: rest =>
          simp only [unframeLossy, List.length_nil, List.reverse_nil, List.nil_append,
            List.replicate_zero, Nat.zero_add, Function.iterate_one, Option.bind_some,
            step, hM, unframeTransferLenStmt, stepAux, hSi, List.head?_cons,
            Option.getD_some, Bool.cond_false, List.tail_cons]
          congr 2
          funext t
          by_cases htk : t = k
          · subst t; simp [Function.update_of_ne hik.symm]
          · by_cases htj : t = j
            · subst t; simp [Function.update_of_ne htk, Function.update_of_ne hij.symm]
            · simp [Function.update_of_ne htk, Function.update_of_ne htj]
      | true :: [] =>
          let S' := Function.update (Function.update (Function.update S i []) j (false :: S j))
            k (true :: S k)
          have hstep : step M ⟨some loop, (v, r), S⟩ = some ⟨some loop, (v, none), S'⟩ := by
            simp [step, hM, unframeTransferLenStmt, stepAux, hSi, S',
              Function.update_of_ne hij.symm, Function.update_of_ne hik.symm,
              Function.update_of_ne hjk.symm, Function.update_idem]
          have hstep2 : step M ⟨some loop, (v, none), S'⟩ = some ⟨some next, (v, none), S'⟩ := by
            have hs' : S' i = [] := by
              simp [S', Function.update_of_ne hij, Function.update_of_ne hik]
            have hu : Function.update S' i [] = S' := by
              rw [← hs']; exact Function.update_eq_self i S'
            simp [step, hM, unframeTransferLenStmt, stepAux, hs', hu]
          simp only [unframeLossy, List.length_singleton, Function.iterate_succ_apply]
          change (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[1]
            (step M ⟨some loop, (v, r), S⟩) = _
          rw [hstep]
          simpa [S'] using hstep2
      | true :: b :: rest =>
          let S' := Function.update (Function.update (Function.update S i rest) j (b :: S j))
            k (true :: S k)
          have hs' : S' i = rest := by
            simp [S', Function.update_of_ne hij, Function.update_of_ne hik]
          have hstep : step M ⟨some loop, (v, r), S⟩ = some ⟨some loop, (v, none), S'⟩ := by
            simp [step, hM, unframeTransferLenStmt, stepAux, hSi, S',
              Function.update_of_ne hij.symm, Function.update_of_ne hik.symm,
              Function.update_of_ne hjk.symm, Function.update_idem]
          simp only [unframeLossy, List.length_cons]
          rw [Nat.add_assoc, Function.iterate_succ_apply]
          change (fun c : Option (Cfg (fun _ : K => Bool) Λ (σ × Option Bool)) => c.bind (step M))^[
              (unframeLossy rest).1.length + 1]
            (step M ⟨some loop, (v, r), S⟩) = _
          rw [hstep, ih rest S' none (by simp at hlen; omega) hs']
          congr 2
          funext t
          by_cases htk : t = k
          · subst t
            simp [S', List.replicate_succ']
          · by_cases htj : t = j
            · subst t
              simp [S', Function.update_of_ne htk, List.reverse_cons, List.append_assoc]
            · by_cases hti : t = i
              · subst t
                simp [S', Function.update_of_ne htk, Function.update_of_ne htj]
              · simp [S', Function.update_of_ne htk, Function.update_of_ne htj,
                  Function.update_of_ne hti]

end Helpers

/-! ### Section 1: `firstBit` -/

/-- Return the first bit of `z`, or `[false]` if `z` is empty. -/
def firstBit (z : Bits) : Bits :=
  match z with
  | b :: _ => [b]
  | [] => [false]

namespace FirstBitMachine

inductive Stack | inp | out deriving DecidableEq, Fintype
inductive Label | read | clear | halt deriving DecidableEq, Fintype

def program : Label → Stmt (fun _ : Stack => Bool) Label (Unit × Option Bool)
    | .read =>
        .pop .inp (fun _ a => ((), a))
          (.push .out (fun v => v.2.getD false)
            (.load (fun _ => ((), none)) (.goto (fun _ => .clear))))
    | .clear => clearStmt .inp .clear .halt
    | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .inp
  k₁ := .out
  Λ := Label
  main := .read
  σ := Unit × Option Bool
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program

def store (xs ys : Bits) : Stack → Bits
  | .inp => xs
  | .out => ys

def initCfg (x : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨some .read, ((), none), store x []⟩

def haltCfg (y : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨none, ((), none), store [] y⟩

theorem initList_eq (x : Bits) : initList machine x = initCfg x := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem haltList_eq (y : Bits) : haltList machine y = haltCfg y := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem run (z : Bits) :
    (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[z.tail.length + 3]
      (some (initCfg z)) =
      some (haltCfg (firstBit z)) := by
  dsimp only [initCfg]
  have h1 : step program ⟨some .read, ((), none), store z []⟩ =
      some ⟨some .clear, ((), none), store z.tail (firstBit z)⟩ := by
    cases z with
    | nil =>
        simp only [program, step, stepAux, firstBit, store,
          List.head?_nil, List.tail_nil, Option.getD_none]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
    | cons b bs =>
        simp only [program, step, stepAux, firstBit, store,
          List.head?_cons, List.tail_cons, Option.getD_some]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
  rw [show z.tail.length + 3 = 1 + ((z.tail.length + 1) + 1) by omega]
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  change (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[1]
    ((fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[z.tail.length + 1]
      (step program ⟨some .read, ((), none), store z []⟩)) = _
  rw [h1]
  have h2 := clear_run program Stack.inp Label.clear Label.halt rfl () none
    (store z.tail (firstBit z))
  have h2' : (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[z.tail.length + 1]
      (some ⟨some .clear, ((), none), store z.tail (firstBit z)⟩) =
      some ⟨some .halt, ((), none), store [] (firstBit z)⟩ := by
    have hu : Function.update (store z.tail (firstBit z)) .inp [] = store [] (firstBit z) := by
      funext k; cases k <;> simp [store]
    simpa [store, hu] using h2
  rw [h2']
  rfl

noncomputable def computer :
    TM2ComputableInPolyTime BitEncoding.bits.encode BitEncoding.bits.encode firstBit where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 3
  outputsFun z := {
    steps := z.tail.length + 3
    evals_in_steps := by
      change (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[z.tail.length + 3]
        (some (initList machine (List.map id z))) =
        some (haltList machine (List.map id (firstBit z)))
      simp only [List.map_id, initList_eq, haltList_eq]; exact run z
    steps_le_m := by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        BitEncoding.bits, id_eq, List.length_tail]
      omega }

end FirstBitMachine

theorem purePoly_firstBit : PurePoly firstBit :=
  ⟨PurePolyComputer.ofFinAlphabetComputer FirstBitMachine.computer (fun _ => inferInstanceAs (Fintype Bool))⟩

/-! ### Section 2: `extractWitness` -/

/-- Extract the witness payload `w` from a witness record `1 h(x, d) w`, or `[]` otherwise. -/
def extractWitness (z : Bits) : Bits :=
  match z with
  | true :: rest =>
      match parseHeader rest with
      | some (_, _, w) => w
      | none => []
  | _ => []

namespace ExtractWitnessMachine

inductive Stack | inp | cnt deriving DecidableEq, Fintype
inductive Label | checkTag | readLen1 | skipX | readLen2 | clearInp | clearCnt | halt
  deriving DecidableEq, Fintype

def program : Label → Stmt (fun _ : Stack => Bool) Label (Unit × Option Bool)
    | .checkTag =>
        .pop .inp (fun _ a => ((), a))
          (.branch (fun v => v.2.getD false)
            (.load (fun _ => ((), none)) (.goto (fun _ => .readLen1)))
            (.load (fun _ => ((), none)) (.goto (fun _ => .clearInp))))
    | .readLen1 =>
        .pop .inp (fun _ a => ((), a))
          (.branch (fun v => v.2.isSome)
            (.branch (fun v => v.2.getD false)
              (.push .cnt (fun _ => true)
                (.load (fun _ => ((), none)) (.goto (fun _ => .readLen1))))
              (.load (fun _ => ((), none)) (.goto (fun _ => .skipX))))
            (.load (fun _ => ((), none)) (.goto (fun _ => .clearCnt))))
    | .skipX =>
        .pop .cnt (fun _ a => ((), a))
          (.branch (fun v => v.2.isSome)
            (.pop .inp (fun _ a => ((), a))
              (.branch (fun v => v.2.isSome)
                (.load (fun _ => ((), none)) (.goto (fun _ => .skipX)))
                (.load (fun _ => ((), none)) (.goto (fun _ => .clearCnt)))))
            (.load (fun _ => ((), none)) (.goto (fun _ => .readLen2))))
    | .readLen2 =>
        .pop .inp (fun _ a => ((), a))
          (.branch (fun v => v.2.isSome)
            (.branch (fun v => v.2.getD false)
              (.load (fun _ => ((), none)) (.goto (fun _ => .readLen2)))
              (.load (fun _ => ((), none)) (.goto (fun _ => .halt))))
            (.load (fun _ => ((), none)) (.goto (fun _ => .halt))))
    | .clearInp => clearStmt .inp .clearInp .halt
    | .clearCnt => clearStmt .cnt .clearCnt .halt
    | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .inp
  k₁ := .inp
  Λ := Label
  main := .checkTag
  σ := Unit × Option Bool
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program

def store (xs cs : Bits) : Stack → Bits
  | .inp => xs
  | .cnt => cs

def initCfg (x : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨some .checkTag, ((), none), store x []⟩

def haltCfg (y : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨none, ((), none), store y []⟩

theorem initList_eq (x : Bits) : initList machine x = initCfg x := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem haltList_eq (y : Bits) : haltList machine y = haltCfg y := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

abbrev iter (n : ℕ) :=
  (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[n]

theorem iter_add (n t : ℕ) (c) : iter (n + t) c = iter n (iter t c) :=
  Function.iterate_add_apply _ _ _ _

theorem iter_succ (n : ℕ) (c) : iter (n + 1) (some c) = iter n (step program c) :=
  Function.iterate_succ_apply _ _ _

theorem iter_one (c) : iter 1 (some c) = step program c := rfl

private theorem clearCnt_run (cs : Bits) :
    iter (cs.length + 2) (some ⟨some .clearCnt, ((), none), store [] cs⟩) =
      some (haltCfg []) := by
  have h := clear_run program Stack.cnt Label.clearCnt Label.halt rfl () none (store [] cs)
  have hu : Function.update (store [] cs) .cnt [] = store [] [] := by
    funext k; cases k <;> simp [store]
  rw [show cs.length + 2 = 1 + (cs.length + 1) by omega, iter_add]
  have h' : iter (cs.length + 1) (some ⟨some .clearCnt, ((), none), store [] cs⟩) =
      some ⟨some .halt, ((), none), store [] []⟩ := by
    simpa [iter, store, hu] using h
  rw [h']
  rfl

private theorem clearInp_run (xs : Bits) :
    iter (xs.length + 2) (some ⟨some .clearInp, ((), none), store xs []⟩) =
      some (haltCfg []) := by
  have h := clear_run program Stack.inp Label.clearInp Label.halt rfl () none (store xs [])
  have hu : Function.update (store xs []) .inp [] = store [] [] := by
    funext k; cases k <;> simp [store]
  rw [show xs.length + 2 = 1 + (xs.length + 1) by omega, iter_add]
  have h' : iter (xs.length + 1) (some ⟨some .clearInp, ((), none), store xs []⟩) =
      some ⟨some .halt, ((), none), store [] []⟩ := by
    simpa [iter, store, hu] using h
  rw [h']
  rfl

private theorem readLen2_run (xs : Bits) :
    ∃ t, t ≤ xs.length + 2 ∧
      iter t (some ⟨some .readLen2, ((), none), store xs []⟩) =
        some (haltCfg (match parseUnary xs with | some (_, w) => w | none => [])) := by
  induction xs with
  | nil =>
      refine ⟨2, by omega, ?_⟩
      have h1 : step program ⟨some .readLen2, ((), none), store [] []⟩ =
          some ⟨some .halt, ((), none), store [] []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [show (2 : ℕ) = 1 + 1 by rfl, iter_add]
      change iter 1 (step program ⟨some .readLen2, ((), none), store [] []⟩) = _
      rw [h1]
      simp [parseUnary]; rfl
  | cons b bs ih =>
      cases b with
      | false =>
          refine ⟨2, by simp, ?_⟩
          have h1 : step program ⟨some .readLen2, ((), none), store (false :: bs) []⟩ =
              some ⟨some .halt, ((), none), store bs []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show (2 : ℕ) = 1 + 1 by rfl, iter_add]
          change iter 1 (step program ⟨some .readLen2, ((), none), store (false :: bs) []⟩) = _
          rw [h1]
          simp [parseUnary]; rfl
      | true =>
          obtain ⟨t, ht, hrun⟩ := ih
          refine ⟨t + 1, by simp; omega, ?_⟩
          have h1 : step program ⟨some .readLen2, ((), none), store (true :: bs) []⟩ =
              some ⟨some .readLen2, ((), none), store bs []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program ⟨some .readLen2, ((), none), store (true :: bs) []⟩) = _
          rw [h1, hrun]
          cases hpu : parseUnary bs <;> simp [parseUnary, hpu]

private theorem skipX_run (xs cs : Bits) :
    ∃ t, t ≤ xs.length + cs.length + 3 ∧
      iter t (some ⟨some .skipX, ((), none), store xs cs⟩) =
        some (haltCfg (
          if cs.length ≤ xs.length then
            match parseUnary (xs.drop cs.length) with | some (_, w) => w | none => []
          else [])) := by
  induction cs generalizing xs with
  | nil =>
      obtain ⟨t, ht, hrun⟩ := readLen2_run xs
      refine ⟨t + 1, by simp; omega, ?_⟩
      have h1 : step program ⟨some .skipX, ((), none), store xs []⟩ =
          some ⟨some .readLen2, ((), none), store xs []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [iter_succ]
      change iter t (step program ⟨some .skipX, ((), none), store xs []⟩) = _
      rw [h1]
      simpa using hrun
  | cons c cs ih =>
      cases xs with
      | nil =>
          refine ⟨cs.length + 3, by simp, ?_⟩
          have h1 : step program ⟨some .skipX, ((), none), store [] (c :: cs)⟩ =
              some ⟨some .clearCnt, ((), none), store [] cs⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, List.head?_nil, Option.isSome_none,
              Bool.cond_false, List.tail_cons, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show cs.length + 3 = (cs.length + 2) + 1 by omega, iter_succ]
          change iter (cs.length + 2) (step program ⟨some .skipX, ((), none), store [] (c :: cs)⟩) = _
          rw [h1]
          simpa using clearCnt_run cs
      | cons x xs' =>
          obtain ⟨t, ht, hrun⟩ := ih xs'
          refine ⟨t + 1, by simp; omega, ?_⟩
          have h1 : step program ⟨some .skipX, ((), none), store (x :: xs') (c :: cs)⟩ =
              some ⟨some .skipX, ((), none), store xs' cs⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program ⟨some .skipX, ((), none), store (x :: xs') (c :: cs)⟩) = _
          rw [h1, hrun]
          simp

private theorem readLen1_run (xs cs : Bits) :
    ∃ t, t ≤ 2 * xs.length + cs.length + 4 ∧
      iter t (some ⟨some .readLen1, ((), none), store xs cs⟩) =
        some (haltCfg (
          match parseUnary xs with
          | some (n, rest) =>
              if n + cs.length ≤ rest.length then
                match parseUnary (rest.drop (n + cs.length)) with
                | some (_, w) => w
                | none => []
              else []
          | none => [])) := by
  induction xs generalizing cs with
  | nil =>
      refine ⟨cs.length + 3, by simp, ?_⟩
      have h1 : step program ⟨some .readLen1, ((), none), store [] cs⟩ =
          some ⟨some .clearCnt, ((), none), store [] cs⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [show cs.length + 3 = (cs.length + 2) + 1 by omega, iter_succ]
      change iter (cs.length + 2) (step program ⟨some .readLen1, ((), none), store [] cs⟩) = _
      rw [h1]
      simpa [parseUnary] using clearCnt_run cs
  | cons b bs ih =>
      cases b with
      | false =>
          obtain ⟨t, ht, hrun⟩ := skipX_run bs cs
          refine ⟨t + 1, by simp; omega, ?_⟩
          have h1 : step program ⟨some .readLen1, ((), none), store (false :: bs) cs⟩ =
              some ⟨some .skipX, ((), none), store bs cs⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program ⟨some .readLen1, ((), none), store (false :: bs) cs⟩) = _
          rw [h1]
          simpa [parseUnary] using hrun
      | true =>
          obtain ⟨t, ht, hrun⟩ := ih (true :: cs)
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readLen1, ((), none), store (true :: bs) cs⟩ =
              some ⟨some .readLen1, ((), none), store bs (true :: cs)⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program ⟨some .readLen1, ((), none), store (true :: bs) cs⟩) = _
          rw [h1, hrun]
          cases hpu : parseUnary bs with
          | none => simp [parseUnary, hpu]
          | some p =>
              rcases p with ⟨n, rest⟩
              have hlen : n + (true :: cs).length = (n + 1) + cs.length := by simp; omega
              simp only [parseUnary, hpu, Option.map_some, hlen]

theorem run (z : Bits) :
    ∃ t, t ≤ 2 * z.length + 5 ∧
      iter t (some (initCfg z)) = some (haltCfg (extractWitness z)) := by
  dsimp only [initCfg]
  cases z with
  | nil =>
      refine ⟨3, by simp, ?_⟩
      have h1 : step program ⟨some .checkTag, ((), none), store [] []⟩ =
          some ⟨some .clearInp, ((), none), store [] []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.getD_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [show (3 : ℕ) = 2 + 1 by rfl, iter_succ]
      change iter 2 (step program ⟨some .checkTag, ((), none), store [] []⟩) = _
      rw [h1]
      simpa [extractWitness] using clearInp_run []
  | cons b bs =>
      cases b with
      | false =>
          refine ⟨bs.length + 3, by simp; omega, ?_⟩
          have h1 : step program ⟨some .checkTag, ((), none), store (false :: bs) []⟩ =
              some ⟨some .clearInp, ((), none), store bs []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show bs.length + 3 = (bs.length + 2) + 1 by omega, iter_succ]
          change iter (bs.length + 2) (step program ⟨some .checkTag, ((), none), store (false :: bs) []⟩) = _
          rw [h1]
          simpa [extractWitness] using clearInp_run bs
      | true =>
          obtain ⟨t, ht, hrun⟩ := readLen1_run bs []
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .checkTag, ((), none), store (true :: bs) []⟩ =
              some ⟨some .readLen1, ((), none), store bs []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.getD_some, Bool.cond_true, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program ⟨some .checkTag, ((), none), store (true :: bs) []⟩) = _
          rw [h1, hrun]
          congr 2
          simp only [extractWitness, parseHeader, parsePair, List.length_nil, Nat.add_zero]
          cases hpu1 : parseUnary bs with
          | none => simp [hpu1]
          | some p =>
              rcases p with ⟨n, rest⟩
              simp only [hpu1, bind, Option.bind_some]
              split
              · cases hpu2 : parseUnary (rest.drop n) <;> simp [hpu2]
              · simp

noncomputable def computer :
    TM2ComputableInPolyTime BitEncoding.bits.encode BitEncoding.bits.encode extractWitness where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  outputsFun z :=
    let h := run z
    { steps := Classical.choose h
      evals_in_steps := by
        change iter (Classical.choose h) (some (initList machine (List.map id z))) =
          some (haltList machine (List.map id (extractWitness z)))
        simp only [List.map_id, initList_eq, haltList_eq]; exact (Classical.choose_spec h).2
      steps_le_m := by
        have hle := (Classical.choose_spec h).1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, BitEncoding.bits, id_eq]
        exact hle }

end ExtractWitnessMachine

theorem purePoly_extractWitness : PurePoly extractWitness :=
  ⟨PurePolyComputer.ofFinAlphabetComputer ExtractWitnessMachine.computer (fun _ => inferInstanceAs (Fintype Bool))⟩

/-! ### Section 3: Fixed-Exponent Anchor Builders `mkAnchor d` and `mkFixedAnchor e` -/

namespace AnchorPowerMachines

/-- Step 0: `x ↦ frame x ++ frame (replicate (x.length + 2) false) ++ [false]`. -/
def initPowFn (x : Bits) : Bits :=
  BitEncoding.frame x ++ BitEncoding.frame (List.replicate (x.length + 2) false) ++ [false]

namespace InitPow

inductive Stack | inp | xRev | baseRev | out deriving DecidableEq, Fintype
inductive Label | copy | pushAccAndBase2 | emitBase | emitXEnd | emitX | halt
  deriving DecidableEq, Fintype

def program : Label → Stmt (fun _ : Stack => Bool) Label (Unit × Option Bool)
    | .copy => transfer₂Stmt .inp .xRev .baseRev id id (fun _ => false) .copy .pushAccAndBase2
    | .pushAccAndBase2 =>
        pushWordStmt .out [true, false, true, false, false, false]
          (.goto (fun _ => .emitBase))
    | .emitBase => frameTransferStmt .baseRev .out .emitBase .emitXEnd
    | .emitXEnd => .push .out (fun _ => false) (.goto (fun _ => .emitX))
    | .emitX => frameTransferStmt .xRev .out .emitX .halt
    | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .inp
  k₁ := .out
  Λ := Label
  main := .copy
  σ := Unit × Option Bool
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program

def store (a b c d : Bits) : Stack → Bits
  | .inp => a
  | .xRev => b
  | .baseRev => c
  | .out => d

def initCfg (x : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨some .copy, ((), none), store x [] [] []⟩

def haltCfg (y : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨none, ((), none), store [] [] [] y⟩

theorem initList_eq (x : Bits) : initList machine x = initCfg x := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem haltList_eq (y : Bits) : haltList machine y = haltCfg y := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

abbrev iter (n : ℕ) :=
  (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[n]

theorem iter_add (n t : ℕ) (c) : iter (n + t) c = iter n (iter t c) :=
  Function.iterate_add_apply _ _ _ _

theorem iter_succ (n : ℕ) (c) : iter (n + 1) (some c) = iter n (step program c) :=
  Function.iterate_succ_apply _ _ _

theorem iter_one (c) : iter 1 (some c) = step program c := rfl

theorem run (x : Bits) :
    iter (3 * x.length + 6) (some (initCfg x)) =
      some (haltCfg (initPowFn x)) := by
  dsimp only [initCfg]
  have h1 := transfer₂_run program Stack.inp Stack.xRev Stack.baseRev
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) id id (fun _ => false)
    Label.copy Label.pushAccAndBase2 rfl () none (store x [] [] [])
  have hs1 : transfer₂Store Stack.inp Stack.xRev Stack.baseRev id (fun _ => false)
      (store x [] [] []) = store [] x.reverse (List.replicate x.length false) [] := by
    funext k; cases k <;> simp [transfer₂Store, transferStore, store]
  have hr1 : iter (x.length + 1) (some ⟨some .copy, ((), none), store x [] [] []⟩) =
      some ⟨some .pushAccAndBase2, ((), none),
        store [] x.reverse (List.replicate x.length false) []⟩ := by
    simpa [iter, store, hs1] using h1
  have hr2 : step program ⟨some .pushAccAndBase2, ((), none),
      store [] x.reverse (List.replicate x.length false) []⟩ =
      some ⟨some .emitBase, ((), none),
        store [] x.reverse (List.replicate x.length false)
          [true, false, true, false, false, false]⟩ := by
    simp only [program, step]
    rw [pushWordStmt_correct]
    simp only [stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store]
  have h3 := frameTransfer_run program Stack.baseRev Stack.out (by intro h; cases h)
    Label.emitBase Label.emitXEnd rfl () none
    (store [] x.reverse (List.replicate x.length false) [true, false, true, false, false, false])
  have hs3 : frameTransferStore Stack.baseRev Stack.out
      (store [] x.reverse (List.replicate x.length false) [true, false, true, false, false, false]) =
      store [] x.reverse [] (BitEncoding.frame (List.replicate (x.length + 2) false) ++ [false]) := by
    funext k; cases k <;> simp [frameTransferStore, store]
    rw [frame_eq_frameBody,
      show List.replicate (x.length + 2) false =
        List.replicate x.length false ++ [false, false] from List.replicate_add _ _ _,
      frameBody_append]
    simp [frameBody, List.append_assoc]
  have hr3 : iter (x.length + 1)
      (some ⟨some .emitBase, ((), none),
        store [] x.reverse (List.replicate x.length false)
          [true, false, true, false, false, false]⟩) =
      some ⟨some .emitXEnd, ((), none),
        store [] x.reverse [] (BitEncoding.frame (List.replicate (x.length + 2) false) ++ [false])⟩ := by
    simpa [iter, store, hs3] using h3
  have hr4 : step program
      ⟨some .emitXEnd, ((), none),
        store [] x.reverse [] (BitEncoding.frame (List.replicate (x.length + 2) false) ++ [false])⟩ =
      some ⟨some .emitX, ((), none),
        store [] x.reverse []
          (false :: (BitEncoding.frame (List.replicate (x.length + 2) false) ++ [false]))⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store]
  have h5 := frameTransfer_run program Stack.xRev Stack.out (by intro h; cases h)
    Label.emitX Label.halt rfl () none
    (store [] x.reverse []
      (false :: (BitEncoding.frame (List.replicate (x.length + 2) false) ++ [false])))
  have hs5 : frameTransferStore Stack.xRev Stack.out
      (store [] x.reverse []
        (false :: (BitEncoding.frame (List.replicate (x.length + 2) false) ++ [false]))) =
      store [] [] [] (initPowFn x) := by
    funext k; cases k <;> simp [frameTransferStore, store, initPowFn, frame_eq_frameBody,
      List.append_assoc]
  have hr5 : iter (x.length + 1)
      (some ⟨some .emitX, ((), none),
        store [] x.reverse []
          (false :: (BitEncoding.frame (List.replicate (x.length + 2) false) ++ [false]))⟩) =
      some ⟨some .halt, ((), none), store [] [] [] (initPowFn x)⟩ := by
    simpa [iter, store, hs5] using h5
  rw [show 3 * x.length + 6 =
      ((((1 + (x.length + 1)) + 1) + (x.length + 1)) + 1) + (x.length + 1) by omega]
  rw [iter_add, hr1, iter_add, iter_one, hr2, iter_add, hr3, iter_add, iter_one, hr4,
    iter_add, hr5]
  rfl

noncomputable def finPoly : FinBitsPoly initPowFn where
  comp := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 6
    outputsFun x := {
      steps := 3 * x.length + 6
      evals_in_steps := by
        change iter (3 * x.length + 6) (some (initList machine (List.map id x))) =
          some (haltList machine (List.map id (initPowFn x)))
        simp only [List.map_id, initList_eq, haltList_eq]; exact run x
      steps_le_m := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, BitEncoding.bits, id_eq]
        omega } }
  fin _ := by dsimp [machine]; exact inferInstanceAs (Fintype Bool)

end InitPow

/-- Step 1: multiply the unary accumulator length by `base.length`. -/
def mulPowStepFn (z : Bits) : Bits :=
  let p1 := unframeLossy z
  let p2 := unframeLossy p1.2
  BitEncoding.frame p1.1 ++ BitEncoding.frame p2.1 ++
    List.replicate (p2.1.length * p2.2.length) false

namespace MulPowStep

inductive Stack | inp | xRev | baseRev | baseSave | accTmp | res
  deriving DecidableEq, Fintype
inductive Label
  | parseX | parseBase | outerLoop | innerCopy | innerRestore
  | clearAcc | restoreBase | moveRes | emitBaseEnd | emitBase | emitXEnd | emitX | halt
  deriving DecidableEq, Fintype

def program : Label → Stmt (fun _ : Stack => Bool) Label (Unit × Option Bool)
    | .parseX => unframeTransferStmt .inp .xRev .parseX .parseBase
    | .parseBase => unframeTransferStmt .inp .baseRev .parseBase .outerLoop
    | .outerLoop =>
        .pop .baseRev (fun _ a => ((), a))
          (.branch (fun v => v.2.isSome)
            (.push .baseSave (fun v => v.2.getD false)
              (.load (fun _ => ((), none)) (.goto (fun _ => .innerCopy))))
            (.load (fun _ => ((), none)) (.goto (fun _ => .clearAcc))))
    | .innerCopy =>
        transfer₂Stmt .inp .accTmp .res id id (fun _ => false) .innerCopy .innerRestore
    | .innerRestore => transferStmt .accTmp .inp id id .innerRestore .outerLoop
    | .clearAcc => clearStmt .inp .clearAcc .restoreBase
    | .restoreBase => transferStmt .baseSave .baseRev id id .restoreBase .moveRes
    | .moveRes => transferStmt .res .inp id id .moveRes .emitBaseEnd
    | .emitBaseEnd => .push .inp (fun _ => false) (.goto (fun _ => .emitBase))
    | .emitBase => frameTransferStmt .baseRev .inp .emitBase .emitXEnd
    | .emitXEnd => .push .inp (fun _ => false) (.goto (fun _ => .emitX))
    | .emitX => frameTransferStmt .xRev .inp .emitX .halt
    | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .inp
  k₁ := .inp
  Λ := Label
  main := .parseX
  σ := Unit × Option Bool
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program

def store (sInp sXRev sBRev sBSave sATmp sRes : Bits) : Stack → Bits
  | .inp => sInp
  | .xRev => sXRev
  | .baseRev => sBRev
  | .baseSave => sBSave
  | .accTmp => sATmp
  | .res => sRes

def initCfg (x : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨some .parseX, ((), none), store x [] [] [] [] []⟩

def haltCfg (y : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨none, ((), none), store y [] [] [] [] []⟩

theorem initList_eq (x : Bits) : initList machine x = initCfg x := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem haltList_eq (y : Bits) : haltList machine y = haltCfg y := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

abbrev iter (n : ℕ) :=
  (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[n]

theorem iter_add (n t : ℕ) (c) : iter (n + t) c = iter n (iter t c) :=
  Function.iterate_add_apply _ _ _ _

theorem iter_succ (n : ℕ) (c) : iter (n + 1) (some c) = iter n (step program c) :=
  Function.iterate_succ_apply _ _ _

theorem iter_one (c) : iter 1 (some c) = step program c := rfl

private theorem outerLoop_run (acc xRev bRev bSave res : Bits) :
    iter (bRev.length * (2 * acc.length + 3) + 1)
      (some ⟨some .outerLoop, ((), none), store acc xRev bRev bSave [] res⟩) =
      some ⟨some .clearAcc, ((), none),
        store acc xRev [] (bRev.reverse ++ bSave) []
          (List.replicate (bRev.length * acc.length) false ++ res)⟩ := by
  induction bRev generalizing bSave res with
  | nil =>
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, List.reverse_nil, List.nil_append,
        List.replicate_zero]
      change step program ⟨some .outerLoop, ((), none), store acc xRev [] bSave [] res⟩ = _
      simp only [program, step, stepAux, store, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
      funext k; cases k <;> simp [store]
  | cons b bs ih =>
      have h1 : step program ⟨some .outerLoop, ((), none),
          store acc xRev (b :: bs) bSave [] res⟩ =
          some ⟨some .innerCopy, ((), none), store acc xRev bs (b :: bSave) [] res⟩ := by
        simp only [program, step, stepAux, store, List.head?_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      have h2 := transfer₂_run program Stack.inp Stack.accTmp Stack.res
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) id id (fun _ => false)
        Label.innerCopy Label.innerRestore rfl () none
        (store acc xRev bs (b :: bSave) [] res)
      have hs2 : transfer₂Store Stack.inp Stack.accTmp Stack.res id (fun _ => false)
          (store acc xRev bs (b :: bSave) [] res) =
          store [] xRev bs (b :: bSave) acc.reverse (List.replicate acc.length false ++ res) := by
        funext k; cases k <;> simp [transfer₂Store, transferStore, store]
      have hr2 : iter (acc.length + 1)
          (some ⟨some .innerCopy, ((), none), store acc xRev bs (b :: bSave) [] res⟩) =
          some ⟨some .innerRestore, ((), none),
            store [] xRev bs (b :: bSave) acc.reverse
              (List.replicate acc.length false ++ res)⟩ := by
        simpa [iter, store, hs2] using h2
      have h3 := transfer_run program Stack.accTmp Stack.inp (by intro h; cases h) id id
        Label.innerRestore Label.outerLoop rfl () none
        (store [] xRev bs (b :: bSave) acc.reverse (List.replicate acc.length false ++ res))
      have hs3 : transferStore Stack.accTmp Stack.inp id
          (store [] xRev bs (b :: bSave) acc.reverse (List.replicate acc.length false ++ res)) =
          store acc xRev bs (b :: bSave) [] (List.replicate acc.length false ++ res) := by
        funext k; cases k <;> simp [transferStore, store]
      have hr3 : iter (acc.length + 1)
          (some ⟨some .innerRestore, ((), none),
            store [] xRev bs (b :: bSave) acc.reverse
              (List.replicate acc.length false ++ res)⟩) =
          some ⟨some .outerLoop, ((), none),
            store acc xRev bs (b :: bSave) [] (List.replicate acc.length false ++ res)⟩ := by
        simpa [iter, store, hs3] using h3
      have hsteps : (b :: bs).length * (2 * acc.length + 3) + 1 =
          (((bs.length * (2 * acc.length + 3) + 1) + (acc.length + 1)) + (acc.length + 1)) + 1 := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      rw [hsteps, iter_add, iter_one, h1, iter_add, hr2, iter_add, hr3,
        ih (b :: bSave) (List.replicate acc.length false ++ res)]
      congr 2; funext k; cases k <;> simp [store, List.reverse_cons, List.append_assoc]
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_mul, Nat.one_mul]

theorem run (z : Bits) :
    let p1 := unframeLossy z
    let p2 := unframeLossy p1.2
    let x := p1.1
    let b := p2.1
    let acc := p2.2
    let steps :=
      (x.length + 1) + (b.length + 1) + (b.length * (2 * acc.length + 3) + 1) +
      (acc.length + 1) + (b.length + 1) + (b.length * acc.length + 1) +
      1 + (b.length + 1) + 1 + (x.length + 1) + 1
    iter steps (some (initCfg z)) = some (haltCfg (mulPowStepFn z)) := by
  intro p1 p2 x b acc steps
  dsimp only [initCfg]
  have h1 := unframeTransfer_run program Stack.inp Stack.xRev (by intro h; cases h)
    Label.parseX Label.parseBase rfl () none (store z [] [] [] [] [])
  have hs1 : Function.update (Function.update (store z [] [] [] [] []) .inp p1.2) .xRev
      (x.reverse ++ []) = store p1.2 x.reverse [] [] [] [] := by
    funext k; cases k <;> simp [store]
  have hr1 : iter (x.length + 1) (some ⟨some .parseX, ((), none), store z [] [] [] [] []⟩) =
      some ⟨some .parseBase, ((), none), store p1.2 x.reverse [] [] [] []⟩ := by
    dsimp only [store] at h1
    rw [hs1] at h1
    exact h1
  have h2 := unframeTransfer_run program Stack.inp Stack.baseRev (by intro h; cases h)
    Label.parseBase Label.outerLoop rfl () none (store p1.2 x.reverse [] [] [] [])
  have hs2 : Function.update (Function.update (store p1.2 x.reverse [] [] [] []) .inp acc) .baseRev
      (b.reverse ++ []) = store acc x.reverse b.reverse [] [] [] := by
    funext k; cases k <;> simp [store]
  have hr2 : iter (b.length + 1)
      (some ⟨some .parseBase, ((), none), store p1.2 x.reverse [] [] [] []⟩) =
      some ⟨some .outerLoop, ((), none), store acc x.reverse b.reverse [] [] []⟩ := by
    dsimp only [store] at h2
    rw [hs2] at h2
    exact h2
  have hr3 : iter (b.length * (2 * acc.length + 3) + 1)
      (some ⟨some .outerLoop, ((), none), store acc x.reverse b.reverse [] [] []⟩) =
      some ⟨some .clearAcc, ((), none),
        store acc x.reverse [] b [] (List.replicate (b.length * acc.length) false)⟩ := by
    simpa using outerLoop_run acc x.reverse b.reverse [] []
  have h4 := clear_run program Stack.inp Label.clearAcc Label.restoreBase rfl () none
    (store acc x.reverse [] b [] (List.replicate (b.length * acc.length) false))
  have hs4 : Function.update
      (store acc x.reverse [] b [] (List.replicate (b.length * acc.length) false)) .inp [] =
      store [] x.reverse [] b [] (List.replicate (b.length * acc.length) false) := by
    funext k; cases k <;> simp [store]
  have hr4 : iter (acc.length + 1)
      (some ⟨some .clearAcc, ((), none),
        store acc x.reverse [] b [] (List.replicate (b.length * acc.length) false)⟩) =
      some ⟨some .restoreBase, ((), none),
        store [] x.reverse [] b [] (List.replicate (b.length * acc.length) false)⟩ := by
    simpa [iter, store, hs4] using h4
  have h5 := transfer_run program Stack.baseSave Stack.baseRev (by intro h; cases h) id id
    Label.restoreBase Label.moveRes rfl () none
    (store [] x.reverse [] b [] (List.replicate (b.length * acc.length) false))
  have hs5 : transferStore Stack.baseSave Stack.baseRev id
      (store [] x.reverse [] b [] (List.replicate (b.length * acc.length) false)) =
      store [] x.reverse b.reverse [] [] (List.replicate (b.length * acc.length) false) := by
    funext k; cases k <;> simp [transferStore, store]
  have hr5 : iter (b.length + 1)
      (some ⟨some .restoreBase, ((), none),
        store [] x.reverse [] b [] (List.replicate (b.length * acc.length) false)⟩) =
      some ⟨some .moveRes, ((), none),
        store [] x.reverse b.reverse [] [] (List.replicate (b.length * acc.length) false)⟩ := by
    simpa [iter, store, hs5] using h5
  have h6 := transfer_run program Stack.res Stack.inp (by intro h; cases h) id id
    Label.moveRes Label.emitBaseEnd rfl () none
    (store [] x.reverse b.reverse [] [] (List.replicate (b.length * acc.length) false))
  have hs6 : transferStore Stack.res Stack.inp id
      (store [] x.reverse b.reverse [] [] (List.replicate (b.length * acc.length) false)) =
      store (List.replicate (b.length * acc.length) false) x.reverse b.reverse [] [] [] := by
    funext k; cases k <;> simp [transferStore, store]
  have hr6 : iter (b.length * acc.length + 1)
      (some ⟨some .moveRes, ((), none),
        store [] x.reverse b.reverse [] [] (List.replicate (b.length * acc.length) false)⟩) =
      some ⟨some .emitBaseEnd, ((), none),
        store (List.replicate (b.length * acc.length) false) x.reverse b.reverse [] [] []⟩ := by
    simpa [iter, store, hs6] using h6
  have hr7 : step program
      ⟨some .emitBaseEnd, ((), none),
        store (List.replicate (b.length * acc.length) false) x.reverse b.reverse [] [] []⟩ =
      some ⟨some .emitBase, ((), none),
        store (false :: List.replicate (b.length * acc.length) false)
          x.reverse b.reverse [] [] []⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store]
  have h8 := frameTransfer_run program Stack.baseRev Stack.inp (by intro h; cases h)
    Label.emitBase Label.emitXEnd rfl () none
    (store (false :: List.replicate (b.length * acc.length) false) x.reverse b.reverse [] [] [])
  have hs8 : frameTransferStore Stack.baseRev Stack.inp
      (store (false :: List.replicate (b.length * acc.length) false) x.reverse b.reverse [] [] []) =
      store (BitEncoding.frame b ++ List.replicate (b.length * acc.length) false)
        x.reverse [] [] [] [] := by
    funext k; cases k <;> simp [frameTransferStore, store, frame_eq_frameBody, List.append_assoc]
  have hr8 : iter (b.length + 1)
      (some ⟨some .emitBase, ((), none),
        store (false :: List.replicate (b.length * acc.length) false)
          x.reverse b.reverse [] [] []⟩) =
      some ⟨some .emitXEnd, ((), none),
        store (BitEncoding.frame b ++ List.replicate (b.length * acc.length) false)
          x.reverse [] [] [] []⟩ := by
    simpa [iter, store, hs8] using h8
  have hr9 : step program
      ⟨some .emitXEnd, ((), none),
        store (BitEncoding.frame b ++ List.replicate (b.length * acc.length) false)
          x.reverse [] [] [] []⟩ =
      some ⟨some .emitX, ((), none),
        store (false :: (BitEncoding.frame b ++ List.replicate (b.length * acc.length) false))
          x.reverse [] [] [] []⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store]
  have h10 := frameTransfer_run program Stack.xRev Stack.inp (by intro h; cases h)
    Label.emitX Label.halt rfl () none
    (store (false :: (BitEncoding.frame b ++ List.replicate (b.length * acc.length) false))
      x.reverse [] [] [] [])
  have hs10 : frameTransferStore Stack.xRev Stack.inp
      (store (false :: (BitEncoding.frame b ++ List.replicate (b.length * acc.length) false))
        x.reverse [] [] [] []) =
      store (mulPowStepFn z) [] [] [] [] [] := by
    funext k; cases k <;> simp [frameTransferStore, store, mulPowStepFn, p1, p2, x, b, acc,
      frame_eq_frameBody, List.append_assoc]
  have hr10 : iter (x.length + 1)
      (some ⟨some .emitX, ((), none),
        store (false :: (BitEncoding.frame b ++ List.replicate (b.length * acc.length) false))
          x.reverse [] [] [] []⟩) =
      some ⟨some .halt, ((), none), store (mulPowStepFn z) [] [] [] [] []⟩ := by
    simpa [iter, store, hs10] using h10
  have hsplit : steps =
      ((((((((((1 + (x.length + 1)) + 1) + (b.length + 1)) + 1) + (b.length * acc.length + 1)) +
        (b.length + 1)) + (acc.length + 1)) + (b.length * (2 * acc.length + 3) + 1)) +
          (b.length + 1)) + (x.length + 1)) := by
    dsimp only [steps]; omega
  rw [hsplit]
  rw [iter_add, hr1, iter_add, hr2, iter_add, hr3, iter_add, hr4, iter_add, hr5, iter_add, hr6]
  rw [iter_add, iter_one, hr7, iter_add, hr8, iter_add, iter_one, hr9, iter_add, hr10]
  rfl

noncomputable def finPoly : FinBitsPoly mulPowStepFn where
  comp := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + Polynomial.C 20
    outputsFun z :=
      let p1 := unframeLossy z
      let p2 := unframeLossy p1.2
      let x := p1.1
      let b := p2.1
      let acc := p2.2
      let steps :=
        (x.length + 1) + (b.length + 1) + (b.length * (2 * acc.length + 3) + 1) +
        (acc.length + 1) + (b.length + 1) + (b.length * acc.length + 1) +
        1 + (b.length + 1) + 1 + (x.length + 1) + 1
      { steps := steps
        evals_in_steps := by
          change iter steps (some (initList machine (List.map id z))) =
            some (haltList machine (List.map id (mulPowStepFn z)))
          simp only [List.map_id, initList_eq, haltList_eq]; exact run z
        steps_le_m := by
          have hx : x.length ≤ z.length := unframeLossy_fst_length_le z
          have hr1 : p1.2.length ≤ z.length := unframeLossy_snd_length_le z
          have hb : b.length ≤ z.length := (unframeLossy_fst_length_le p1.2).trans hr1
          have hacc : acc.length ≤ z.length := (unframeLossy_snd_length_le p1.2).trans hr1
          have hmul : b.length * acc.length ≤ z.length * z.length :=
            Nat.mul_le_mul hb hacc
          have hmul2 : b.length * (2 * acc.length + 3) =
              2 * (b.length * acc.length) + 3 * b.length := by ring
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, BitEncoding.bits, id_eq, sq]
          dsimp only [steps]
          omega } }
  fin _ := by dsimp [machine]; exact inferInstanceAs (Fintype Bool)

end MulPowStep

/-- Step 2: finalize `frame x ++ frame base ++ acc` into `false :: unary x.length ++ x ++ mid ++ acc`. -/
def finishAnchorPrefixFn (mid : Bits) (z : Bits) : Bits :=
  let p1 := unframeLossy z
  let p2 := unframeLossy p1.2
  false :: unary p1.1.length ++ p1.1 ++ mid ++ p2.2

namespace FinishAnchorPrefix

inductive Stack | inp | xRev | xLen deriving DecidableEq, Fintype
inductive Label | parseX | skipBase | pushMid | emitX | pushZero | emitXLen | pushTag | halt
  deriving DecidableEq, Fintype

def program (mid : Bits) : Label → Stmt (fun _ : Stack => Bool) Label (Unit × Option Bool)
    | .parseX => unframeTransferLenStmt .inp .xRev .xLen .parseX .skipBase
    | .skipBase => unframeDiscardStmt .inp .skipBase .pushMid
    | .pushMid => pushWordStmt .inp mid (.goto (fun _ => .emitX))
    | .emitX => transferStmt .xRev .inp id id .emitX .pushZero
    | .pushZero => .push .inp (fun _ => false) (.goto (fun _ => .emitXLen))
    | .emitXLen => transferStmt .xLen .inp id id .emitXLen .pushTag
    | .pushTag => .push .inp (fun _ => false) (.goto (fun _ => .halt))
    | .halt => .halt

def machine (mid : Bits) : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .inp
  k₁ := .inp
  Λ := Label
  main := .parseX
  σ := Unit × Option Bool
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program mid

def store (a b c : Bits) : Stack → Bits
  | .inp => a
  | .xRev => b
  | .xLen => c

def initCfg (x : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨some .parseX, ((), none), store x [] []⟩

def haltCfg (y : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨none, ((), none), store y [] []⟩

theorem initList_eq (mid : Bits) (x : Bits) : initList (machine mid) x = initCfg x := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem haltList_eq (mid : Bits) (y : Bits) : haltList (machine mid) y = haltCfg y := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

abbrev iter (mid : Bits) (n : ℕ) :=
  (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step (program mid)))^[n]

theorem iter_add (mid : Bits) (n t : ℕ) (c) : iter mid (n + t) c = iter mid n (iter mid t c) :=
  Function.iterate_add_apply _ _ _ _

theorem iter_succ (mid : Bits) (n : ℕ) (c) : iter mid (n + 1) (some c) = iter mid n (step (program mid) c) :=
  Function.iterate_succ_apply _ _ _

theorem iter_one (mid : Bits) (c) : iter mid 1 (some c) = step (program mid) c := rfl

theorem run (mid z : Bits) :
    let p1 := unframeLossy z
    let p2 := unframeLossy p1.2
    let x := p1.1
    let b := p2.1
    let steps := (x.length + 1) + (b.length + 1) + 1 + (x.length + 1) + 1 + (x.length + 1) + 1 + 1
    iter mid steps (some (initCfg z)) =
      some (haltCfg (finishAnchorPrefixFn mid z)) := by
  intro p1 p2 x b steps
  dsimp only [initCfg]
  have h1 := unframeTransferLen_run (program mid) Stack.inp Stack.xRev Stack.xLen
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) Label.parseX Label.skipBase rfl () none (store z [] [])
  have hs1 : Function.update (Function.update (Function.update (store z [] []) .inp p1.2) .xRev
      (x.reverse ++ [])) .xLen (List.replicate x.length true ++ []) =
      store p1.2 x.reverse (List.replicate x.length true) := by
    funext k; cases k <;> simp [store]
  have hr1 : iter mid (x.length + 1) (some ⟨some .parseX, ((), none), store z [] []⟩) =
      some ⟨some .skipBase, ((), none), store p1.2 x.reverse (List.replicate x.length true)⟩ := by
    dsimp only [store] at h1
    rw [hs1] at h1
    exact h1
  have h2 := unframeDiscard_run (program mid) Stack.inp Label.skipBase Label.pushMid rfl () none
    (store p1.2 x.reverse (List.replicate x.length true))
  have hs2 : Function.update (store p1.2 x.reverse (List.replicate x.length true)) .inp p2.2 =
      store p2.2 x.reverse (List.replicate x.length true) := by
    funext k; cases k <;> simp [store]
  have hr2 : iter mid (b.length + 1)
      (some ⟨some .skipBase, ((), none), store p1.2 x.reverse (List.replicate x.length true)⟩) =
      some ⟨some .pushMid, ((), none), store p2.2 x.reverse (List.replicate x.length true)⟩ := by
    simpa [iter, store, p2, b, hs2] using h2
  have hr3 : step (program mid)
      ⟨some .pushMid, ((), none), store p2.2 x.reverse (List.replicate x.length true)⟩ =
      some ⟨some .emitX, ((), none),
        store (mid ++ p2.2) x.reverse (List.replicate x.length true)⟩ := by
    simp only [program, step]
    rw [pushWordStmt_correct]
    simp only [stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store]
  have h4 := transfer_run (program mid) Stack.xRev Stack.inp (by intro h; cases h) id id
    Label.emitX Label.pushZero rfl () none
    (store (mid ++ p2.2) x.reverse (List.replicate x.length true))
  have hs4 : transferStore Stack.xRev Stack.inp id
      (store (mid ++ p2.2) x.reverse (List.replicate x.length true)) =
      store (x ++ mid ++ p2.2) [] (List.replicate x.length true) := by
    funext k; cases k <;> simp [transferStore, store, List.append_assoc]
  have hr4 : iter mid (x.length + 1)
      (some ⟨some .emitX, ((), none),
        store (mid ++ p2.2) x.reverse (List.replicate x.length true)⟩) =
      some ⟨some .pushZero, ((), none),
        store (x ++ mid ++ p2.2) [] (List.replicate x.length true)⟩ := by
    simpa [iter, store, hs4] using h4
  have hr5 : step (program mid)
      ⟨some .pushZero, ((), none),
        store (x ++ mid ++ p2.2) [] (List.replicate x.length true)⟩ =
      some ⟨some .emitXLen, ((), none),
        store (false :: (x ++ mid ++ p2.2)) [] (List.replicate x.length true)⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store]
  have h6 := transfer_run (program mid) Stack.xLen Stack.inp (by intro h; cases h) id id
    Label.emitXLen Label.pushTag rfl () none
    (store (false :: (x ++ mid ++ p2.2)) [] (List.replicate x.length true))
  have hs6 : transferStore Stack.xLen Stack.inp id
      (store (false :: (x ++ mid ++ p2.2)) [] (List.replicate x.length true)) =
      store (unary x.length ++ x ++ mid ++ p2.2) [] [] := by
    funext k; cases k <;> simp [transferStore, store, unary, List.append_assoc]
  have hr6 : iter mid (x.length + 1)
      (some ⟨some .emitXLen, ((), none),
        store (false :: (x ++ mid ++ p2.2)) [] (List.replicate x.length true)⟩) =
      some ⟨some .pushTag, ((), none),
        store (unary x.length ++ x ++ mid ++ p2.2) [] []⟩ := by
    dsimp only [store] at h6
    simp only [List.length_replicate, Function.id_comp] at h6
    rw [hs6] at h6
    exact h6
  have hr7 : step (program mid)
      ⟨some .pushTag, ((), none),
        store (unary x.length ++ x ++ mid ++ p2.2) [] []⟩ =
      some ⟨some .halt, ((), none), store (finishAnchorPrefixFn mid z) [] []⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store, finishAnchorPrefixFn, p1, p2, x]
  have hsplit : steps =
      (((((((1 + 1) + (x.length + 1)) + 1) + (x.length + 1)) + 1) + (b.length + 1)) + (x.length + 1)) := by
    dsimp only [steps]; omega
  rw [hsplit]
  rw [iter_add, hr1, iter_add, hr2, iter_add, iter_one, hr3, iter_add, hr4, iter_add, iter_one,
    hr5, iter_add, hr6, iter_add, iter_one, hr7]
  rfl

noncomputable def finPoly (mid : Bits) : FinBitsPoly (finishAnchorPrefixFn mid) where
  comp := {
    tm := machine mid
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 8
    outputsFun z :=
      let p1 := unframeLossy z
      let p2 := unframeLossy p1.2
      let steps :=
        (p1.1.length + 1) + (p2.1.length + 1) + 1 + (p1.1.length + 1) + 1 + (p1.1.length + 1) + 1 + 1
      { steps := steps
        evals_in_steps := by
          change iter mid steps (some (initList (machine mid) (List.map id z))) =
            some (haltList (machine mid) (List.map id (finishAnchorPrefixFn mid z)))
          simp only [List.map_id, initList_eq, haltList_eq]; exact run mid z
        steps_le_m := by
          have hx : p1.1.length ≤ z.length := unframeLossy_fst_length_le z
          have hb : p2.1.length ≤ z.length :=
            (unframeLossy_fst_length_le p1.2).trans (unframeLossy_snd_length_le z)
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, BitEncoding.bits, id_eq]
          dsimp only [steps]
          omega } }
  fin _ := by dsimp [machine]; exact inferInstanceAs (Fintype Bool)

end FinishAnchorPrefix

/-- Composed `d`-fold unary power builder:
`x ↦ frame x ++ frame (replicate (x.length + 2) false) ++ replicate ((x.length + 2)^d) false`. -/
noncomputable def powStateFinPoly :
    ∀ d : ℕ, FinBitsPoly (fun x : Bits =>
      BitEncoding.frame x ++ BitEncoding.frame (List.replicate (x.length + 2) false) ++
        List.replicate ((x.length + 2) ^ d) false)
  | 0 => InitPow.finPoly
  | d + 1 =>
      FinBitsPoly.ofEq
        (fun x => by
          simp only [Function.comp_apply, mulPowStepFn, List.append_assoc,
            unframeLossy_frame_append, List.length_replicate]
          rw [Nat.pow_succ, Nat.mul_comm])
        ((powStateFinPoly d).compFun MulPowStep.finPoly)

end AnchorPowerMachines

theorem purePoly_mkAnchor (d : ℕ) : PurePoly (fun x => anchor x d) := by
  refine (FinBitsPoly.ofEq (fun x => ?_)
    ((AnchorPowerMachines.powStateFinPoly d).compFun
      (AnchorPowerMachines.FinishAnchorPrefix.finPoly (unary d)))).toPurePoly
  simp only [Function.comp_apply, AnchorPowerMachines.finishAnchorPrefixFn,
    List.append_assoc, unframeLossy_frame_append, anchor, header]
  simp [List.append_assoc]

theorem purePoly_mkFixedAnchor (e : ℕ) : PurePoly (fun x => fixedAnchor e x) := by
  refine (FinBitsPoly.ofEq (fun x => ?_)
    ((AnchorPowerMachines.powStateFinPoly e).compFun
      (AnchorPowerMachines.FinishAnchorPrefix.finPoly [false]))).toPurePoly
  simp only [Function.comp_apply, AnchorPowerMachines.finishAnchorPrefixFn,
    List.append_assoc, unframeLossy_frame_append, fixedAnchor, List.replicate_succ,
    List.singleton_append]

/-! ### Section 4: `prefixVerifyPost` -/

/-- Post-processor for `V_Π`: accepts iff `w = true :: rest` and `unframe rest` yields
a first bit `true`. -/
def prefixVerifyPost (w : Bits) : Bits :=
  match w with
  | true :: rest =>
      match BitEncoding.unframe rest with
      | some (ans, _) => match ans with | true :: _ => [true] | _ => [false]
      | none => [false]
  | _ => [false]

namespace PrefixVerifyPostMachine

inductive Stack | inp | out deriving DecidableEq, Fintype
inductive Label | checkFirst | checkTag0 | checkBit0 | scanFrame | emitTrue | emitFalse | clearInp | halt
  deriving DecidableEq, Fintype

def program : Label → Stmt (fun _ : Stack => Bool) Label (Unit × Option Bool)
    | .checkFirst =>
        .pop .inp (fun _ a => ((), a))
          (.branch (fun v => v.2.getD false)
            (.load (fun _ => ((), none)) (.goto (fun _ => .checkTag0)))
            (.load (fun _ => ((), none)) (.goto (fun _ => .emitFalse))))
    | .checkTag0 =>
        .pop .inp (fun _ a => ((), a))
          (.branch (fun v => v.2.getD false)
            (.load (fun _ => ((), none)) (.goto (fun _ => .checkBit0)))
            (.load (fun _ => ((), none)) (.goto (fun _ => .emitFalse))))
    | .checkBit0 =>
        .pop .inp (fun _ a => ((), a))
          (.branch (fun v => v.2.getD false)
            (.load (fun _ => ((), none)) (.goto (fun _ => .scanFrame)))
            (.load (fun _ => ((), none)) (.goto (fun _ => .emitFalse))))
    | .scanFrame =>
        .pop .inp (fun _ a => ((), a))
          (.branch (fun v => v.2.isSome)
            (.branch (fun v => v.2.getD false)
              (.pop .inp (fun _ a => ((), a))
                (.branch (fun v => v.2.isSome)
                  (.load (fun _ => ((), none)) (.goto (fun _ => .scanFrame)))
                  (.load (fun _ => ((), none)) (.goto (fun _ => .emitFalse)))))
              (.load (fun _ => ((), none)) (.goto (fun _ => .emitTrue))))
            (.load (fun _ => ((), none)) (.goto (fun _ => .emitFalse))))
    | .emitTrue => .push .out (fun _ => true) (.goto (fun _ => .clearInp))
    | .emitFalse => .push .out (fun _ => false) (.goto (fun _ => .clearInp))
    | .clearInp => clearStmt .inp .clearInp .halt
    | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .inp
  k₁ := .out
  Λ := Label
  main := .checkFirst
  σ := Unit × Option Bool
  initialState := ((), none)
  Γk₀Fin := inferInstance
  m := program

def store (xs ys : Bits) : Stack → Bits
  | .inp => xs
  | .out => ys

def initCfg (x : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨some .checkFirst, ((), none), store x []⟩

def haltCfg (y : Bits) : Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool) :=
  ⟨none, ((), none), store [] y⟩

theorem initList_eq (x : Bits) : initList machine x = initCfg x := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem haltList_eq (y : Bits) : haltList machine y = haltCfg y := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

abbrev iter (n : ℕ) :=
  (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Unit × Option Bool)) => c.bind (step program))^[n]

theorem iter_add (n t : ℕ) (c) : iter (n + t) c = iter n (iter t c) :=
  Function.iterate_add_apply _ _ _ _

theorem iter_succ (n : ℕ) (c) : iter (n + 1) (some c) = iter n (step program c) :=
  Function.iterate_succ_apply _ _ _

theorem iter_one (c) : iter 1 (some c) = step program c := rfl

private theorem clearInp_run (xs : Bits) (b : Bool) :
    iter (xs.length + 2) (some ⟨some .clearInp, ((), none), store xs [b]⟩) =
      some (haltCfg [b]) := by
  have h := clear_run program Stack.inp Label.clearInp Label.halt rfl () none (store xs [b])
  have hu : Function.update (store xs [b]) .inp [] = store [] [b] := by
    funext k; cases k <;> simp [store]
  rw [show xs.length + 2 = 1 + (xs.length + 1) by omega, iter_add]
  have h' : iter (xs.length + 1) (some ⟨some .clearInp, ((), none), store xs [b]⟩) =
      some ⟨some .halt, ((), none), store [] [b]⟩ := by
    simpa [iter, store, hu] using h
  rw [h']
  rfl

private theorem emitFalse_run (xs : Bits) :
    iter (xs.length + 3) (some ⟨some .emitFalse, ((), none), store xs []⟩) =
      some (haltCfg [false]) := by
  have h1 : step program ⟨some .emitFalse, ((), none), store xs []⟩ =
      some ⟨some .clearInp, ((), none), store xs [false]⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store]
  rw [show xs.length + 3 = (xs.length + 2) + 1 by omega, iter_succ]
  change iter (xs.length + 2) (step program _) = _
  rw [h1]
  exact clearInp_run xs false

private theorem emitTrue_run (xs : Bits) :
    iter (xs.length + 3) (some ⟨some .emitTrue, ((), none), store xs []⟩) =
      some (haltCfg [true]) := by
  have h1 : step program ⟨some .emitTrue, ((), none), store xs []⟩ =
      some ⟨some .clearInp, ((), none), store xs [true]⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [store]
  rw [show xs.length + 3 = (xs.length + 2) + 1 by omega, iter_succ]
  change iter (xs.length + 2) (step program _) = _
  rw [h1]
  exact clearInp_run xs true

private theorem scanFrame_run (xs : Bits) :
    ∃ t, t ≤ xs.length + 4 ∧
      iter t (some ⟨some .scanFrame, ((), none), store xs []⟩) =
        some (haltCfg [(BitEncoding.unframe xs).isSome]) := by
  suffices ∀ n (xs : Bits), xs.length ≤ n →
      ∃ t, t ≤ xs.length + 4 ∧
        iter t (some ⟨some .scanFrame, ((), none), store xs []⟩) =
          some (haltCfg [(BitEncoding.unframe xs).isSome]) from
    this xs.length xs (le_refl _)
  intro n
  induction n with
  | zero =>
      intro xs hlen
      cases xs with
      | nil =>
          refine ⟨4, by simp, ?_⟩
          have h1 : step program ⟨some .scanFrame, ((), none), store [] []⟩ =
              some ⟨some .emitFalse, ((), none), store [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_nil,
              Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show (4 : ℕ) = 3 + 1 by rfl, iter_succ]
          change iter 3 (step program _) = _
          rw [h1]
          simpa [BitEncoding.unframe] using emitFalse_run []
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs hlen
      match xs with
      | [] =>
          refine ⟨4, by simp, ?_⟩
          have h1 : step program ⟨some .scanFrame, ((), none), store [] []⟩ =
              some ⟨some .emitFalse, ((), none), store [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_nil,
              Option.isSome_none, Bool.cond_false, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show (4 : ℕ) = 3 + 1 by rfl, iter_succ]
          change iter 3 (step program _) = _
          rw [h1]
          simpa [BitEncoding.unframe] using emitFalse_run []
      | false :: rest =>
          refine ⟨rest.length + 4, by simp, ?_⟩
          have h1 : step program ⟨some .scanFrame, ((), none), store (false :: rest) []⟩ =
              some ⟨some .emitTrue, ((), none), store rest []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show rest.length + 4 = (rest.length + 3) + 1 by omega, iter_succ]
          change iter (rest.length + 3) (step program _) = _
          rw [h1]
          simpa [BitEncoding.unframe] using emitTrue_run rest
      | true :: [] =>
          refine ⟨4, by simp, ?_⟩
          have h1 : step program ⟨some .scanFrame, ((), none), store [true] []⟩ =
              some ⟨some .emitFalse, ((), none), store [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
              Function.update_self, List.head?_nil, Option.isSome_none, Bool.cond_false,
              List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show (4 : ℕ) = 3 + 1 by rfl, iter_succ]
          change iter 3 (step program _) = _
          rw [h1]
          simpa [BitEncoding.unframe] using emitFalse_run []
      | true :: b :: rest =>
          obtain ⟨t, ht, hrun⟩ := ih rest (by simp at hlen; omega)
          refine ⟨t + 1, by simp; omega, ?_⟩
          have h1 : step program ⟨some .scanFrame, ((), none), store (true :: b :: rest) []⟩ =
              some ⟨some .scanFrame, ((), none), store rest []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
              Function.update_self]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1, hrun]
          congr 2
          cases hu : BitEncoding.unframe rest <;> simp [BitEncoding.unframe, hu]

theorem run (w : Bits) :
    ∃ t, t ≤ w.length + 7 ∧
      iter t (some (initCfg w)) = some (haltCfg (prefixVerifyPost w)) := by
  dsimp only [initCfg]
  match w with
  | [] =>
      refine ⟨4, by simp, ?_⟩
      have h1 : step program ⟨some .checkFirst, ((), none), store [] []⟩ =
          some ⟨some .emitFalse, ((), none), store [] []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.getD_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [show (4 : ℕ) = 3 + 1 by rfl, iter_succ]
      change iter 3 (step program _) = _
      rw [h1]
      simpa [prefixVerifyPost] using emitFalse_run []
  | false :: rest =>
      refine ⟨rest.length + 4, by simp, ?_⟩
      have h1 : step program ⟨some .checkFirst, ((), none), store (false :: rest) []⟩ =
          some ⟨some .emitFalse, ((), none), store rest []⟩ := by
        simp only [program, step, stepAux, store, List.head?_cons,
          Option.getD_some, Bool.cond_false, List.tail_cons]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [show rest.length + 4 = (rest.length + 3) + 1 by omega, iter_succ]
      change iter (rest.length + 3) (step program _) = _
      rw [h1]
      simpa [prefixVerifyPost] using emitFalse_run rest
  | true :: rest =>
      have h1 : step program ⟨some .checkFirst, ((), none), store (true :: rest) []⟩ =
          some ⟨some .checkTag0, ((), none), store rest []⟩ := by
        simp only [program, step, stepAux, store, List.head?_cons,
          Option.getD_some, Bool.cond_true, List.tail_cons]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      match rest with
      | [] =>
          refine ⟨5, by simp, ?_⟩
          have h2 : step program ⟨some .checkTag0, ((), none), store [] []⟩ =
              some ⟨some .emitFalse, ((), none), store [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_nil,
              Option.getD_none, Bool.cond_false, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show (5 : ℕ) = (3 + 1) + 1 by rfl, iter_add, iter_one, h1, iter_add, iter_one, h2]
          simpa [prefixVerifyPost, BitEncoding.unframe] using emitFalse_run []
      | false :: bs =>
          refine ⟨bs.length + 5, by simp, ?_⟩
          have h2 : step program ⟨some .checkTag0, ((), none), store (false :: bs) []⟩ =
              some ⟨some .emitFalse, ((), none), store bs []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show bs.length + 5 = ((bs.length + 3) + 1) + 1 by omega,
            iter_add, iter_one, h1, iter_add, iter_one, h2]
          simpa [prefixVerifyPost, BitEncoding.unframe] using emitFalse_run bs
      | true :: [] =>
          refine ⟨6, by simp, ?_⟩
          have h2 : step program ⟨some .checkTag0, ((), none), store [true] []⟩ =
              some ⟨some .checkBit0, ((), none), store [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.getD_some, Bool.cond_true, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          have h3 : step program ⟨some .checkBit0, ((), none), store [] []⟩ =
              some ⟨some .emitFalse, ((), none), store [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_nil,
              Option.getD_none, Bool.cond_false, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show (6 : ℕ) = ((3 + 1) + 1) + 1 by rfl,
            iter_add, iter_one, h1, iter_add, iter_one, h2, iter_add, iter_one, h3]
          simpa [prefixVerifyPost, BitEncoding.unframe] using emitFalse_run []
      | true :: false :: bs =>
          refine ⟨bs.length + 6, by simp, ?_⟩
          have h2 : step program ⟨some .checkTag0, ((), none), store (true :: false :: bs) []⟩ =
              some ⟨some .checkBit0, ((), none), store (false :: bs) []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.getD_some, Bool.cond_true, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          have h3 : step program ⟨some .checkBit0, ((), none), store (false :: bs) []⟩ =
              some ⟨some .emitFalse, ((), none), store bs []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show bs.length + 6 = (((bs.length + 3) + 1) + 1) + 1 by omega,
            iter_add, iter_one, h1, iter_add, iter_one, h2, iter_add, iter_one, h3]
          rw [emitFalse_run bs]
          congr 2
          cases hu : BitEncoding.unframe bs <;> simp [prefixVerifyPost, BitEncoding.unframe, hu]
      | true :: true :: bs =>
          obtain ⟨t, ht, hrun⟩ := scanFrame_run bs
          refine ⟨t + 3, by simp; omega, ?_⟩
          have h2 : step program ⟨some .checkTag0, ((), none), store (true :: true :: bs) []⟩ =
              some ⟨some .checkBit0, ((), none), store (true :: bs) []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.getD_some, Bool.cond_true, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          have h3 : step program ⟨some .checkBit0, ((), none), store (true :: bs) []⟩ =
              some ⟨some .scanFrame, ((), none), store bs []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.getD_some, Bool.cond_true, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [show t + 3 = ((t + 1) + 1) + 1 by omega,
            iter_add, iter_one, h1, iter_add, iter_one, h2, iter_add, iter_one, h3, hrun]
          congr 2
          cases hu : BitEncoding.unframe bs <;> simp [prefixVerifyPost, BitEncoding.unframe, hu]

noncomputable def computer :
    TM2ComputableInPolyTime BitEncoding.bits.encode BitEncoding.bits.encode prefixVerifyPost where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 7
  outputsFun w :=
    let h := run w
    { steps := Classical.choose h
      evals_in_steps := by
        change iter (Classical.choose h) (some (initList machine (List.map id w))) =
          some (haltList machine (List.map id (prefixVerifyPost w)))
        simp only [List.map_id, initList_eq, haltList_eq]; exact (Classical.choose_spec h).2
      steps_le_m := by
        have hle := (Classical.choose_spec h).1
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          BitEncoding.bits, id_eq]
        exact hle }

end PrefixVerifyPostMachine

theorem purePoly_prefixVerifyPost : PurePoly prefixVerifyPost :=
  ⟨PurePolyComputer.ofFinAlphabetComputer PrefixVerifyPostMachine.computer (fun _ => inferInstanceAs (Fintype Bool))⟩

/-! ### Section 5: `prefixVerifyPrep` -/

/-- Branch condition for the prefix-verification oracle query in Step 4. -/
def prefixVerifyBranch (z : Bits) : Bool :=
  match parsePair z with
  | some (q, s) =>
      match parseHeader q with
      | some (x, m, p) => decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m)
      | none => false
  | none => false

/-- Oracle query word for the prefix-verification verifier in Step 4. -/
def prefixVerifyQuery (z : Bits) : Bits :=
  match parsePair z with
  | some (q, s) =>
      match parseHeader q with
      | some (x, _, p) => pairCode x (p ++ s)
      | none => []
  | none => []

namespace PrefixVerifyPrepMachine

inductive Stack | inp | zRev | work | qLen | q | xLen | xRev | mLen | pRev | sRev | out
  deriving DecidableEq, Fintype

inductive Label
  | copyInp | revWork
  | readQLen | splitQ | revQ
  | readXLen | readX | readM
  | cmpMX | drainXLen | scanP | scanS | checkMEmpty | clearMLen
  | emitZ | emitFrameEnd | emitS | emitP | emitX | emitXSep | emitXLen | emitBranch
  | failClearWork | failClearQLen | failClearQ | failClearXLen | failClearXRev | failClearMLen
  | failEmitZ | failEmitEnd | failEmitBranch
  | halt
  deriving DecidableEq, Fintype

def program : Label → Stmt (fun _ : Stack => Bool) Label (Bool × Option Bool)
    | .copyInp => transfer₂Stmt .inp .zRev .q id id id .copyInp .revWork
    | .revWork => transferStmt .q .work id id .revWork .readQLen
    | .readQLen =>
        .pop .work (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.branch (fun v => v.2.getD false)
              (.push .qLen (fun _ => true)
                (.load (fun v => (v.1, none)) (.goto (fun _ => .readQLen))))
              (.load (fun v => (v.1, none)) (.goto (fun _ => .splitQ))))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .failClearWork))))
    | .splitQ =>
        .pop .qLen (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.pop .work (fun v a => (v.1, a))
              (.branch (fun v => v.2.isSome)
                (.push .q (fun v => v.2.getD false)
                  (.load (fun v => (v.1, none)) (.goto (fun _ => .splitQ))))
                (.load (fun v => (v.1, none)) (.goto (fun _ => .failClearWork)))))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .revQ))))
    | .revQ => transferStmt .q .qLen id id .revQ .readXLen
    | .readXLen =>
        .pop .qLen (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.branch (fun v => v.2.getD false)
              (.push .q (fun _ => true)
                (.load (fun v => (v.1, none)) (.goto (fun _ => .readXLen))))
              (.load (fun v => (v.1, none)) (.goto (fun _ => .readX))))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .failClearWork))))
    | .readX =>
        .pop .q (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.pop .qLen (fun v a => (v.1, a))
              (.branch (fun v => v.2.isSome)
                (.push .xRev (fun v => v.2.getD false)
                  (.push .xLen (fun _ => true)
                    (.load (fun v => (v.1, none)) (.goto (fun _ => .readX)))))
                (.load (fun v => (v.1, none)) (.goto (fun _ => .failClearWork)))))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .readM))))
    | .readM =>
        .pop .qLen (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.branch (fun v => v.2.getD false)
              (.push .mLen (fun _ => true)
                (.load (fun v => (v.1, none)) (.goto (fun _ => .readM))))
              (.load (fun _ => (true, none)) (.goto (fun _ => .cmpMX))))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .failClearWork))))
    -- At cmpMX: var = (true, none), qLen = p, work = s, xRev = x.reverse,
    -- xLen = replicate x.length true, mLen = replicate m true, q = [].
    | .cmpMX =>
        .pop .mLen (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.push .q (fun _ => true)
              (.pop .xLen (fun v a => (v.1, a))
                (.branch (fun v => v.2.isSome)
                  (.push .pRev (fun _ => true)
                    (.load (fun v => (v.1, none)) (.goto (fun _ => .cmpMX))))
                  (.load (fun _ => (false, none)) (.goto (fun _ => .cmpMX))))))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .drainXLen))))
    -- Restore xLen by moving pRev (the matched prefix of xLen) back onto xLen!
    | .drainXLen => transferStmt .pRev .xLen id id .drainXLen .scanP
    -- Now q = replicate m true, qLen = p, work = s, pRev = [], sRev = [].
    | .scanP =>
        .pop .qLen (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.push .pRev (fun v => v.2.getD false)
              (.pop .q (fun v a => (v.1, a))
                (.branch (fun v => v.2.isSome)
                  (.load (fun v => (v.1, none)) (.goto (fun _ => .scanP)))
                  (.load (fun _ => (false, none)) (.goto (fun _ => .scanP))))))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .scanS))))
    | .scanS =>
        .pop .work (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.push .sRev (fun v => v.2.getD false)
              (.pop .q (fun v a => (v.1, a))
                (.branch (fun v => v.2.isSome)
                  (.load (fun v => (v.1, none)) (.goto (fun _ => .scanS)))
                  (.load (fun _ => (false, none)) (.goto (fun _ => .scanS))))))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .checkMEmpty))))
    | .checkMEmpty =>
        .pop .q (fun v a => (v.1, a))
          (.branch (fun v => v.2.isSome)
            (.load (fun _ => (false, none)) (.goto (fun _ => .clearMLen)))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .emitZ))))
    | .clearMLen => clearStmt .q .clearMLen .emitZ
    | .emitZ => transferStmt .zRev .out id id .emitZ .emitFrameEnd
    | .emitFrameEnd => .push .out (fun _ => false) (.goto (fun _ => .emitS))
    | .emitS => frameTransferStmt .sRev .out .emitS .emitP
    | .emitP => frameTransferStmt .pRev .out .emitP .emitX
    | .emitX => frameTransferStmt .xRev .out .emitX .emitXSep
    | .emitXSep =>
        .push .out (fun _ => false)
          (.push .out (fun _ => true) (.goto (fun _ => .emitXLen)))
    | .emitXLen => frameTransferStmt .xLen .out .emitXLen .emitBranch
    | .emitBranch =>
        .push .out (fun v => v.1)
          (.load (fun _ => (false, none)) (.goto (fun _ => .halt)))
    -- Failure cleanup: clear work, qLen, q, xLen, xRev, mLen (pRev, sRev, inp, out are empty).
    | .failClearWork => clearStmt .work .failClearWork .failClearQLen
    | .failClearQLen => clearStmt .qLen .failClearQLen .failClearQ
    | .failClearQ => clearStmt .q .failClearQ .failClearXLen
    | .failClearXLen => clearStmt .xLen .failClearXLen .failClearXRev
    | .failClearXRev => clearStmt .xRev .failClearXRev .failClearMLen
    | .failClearMLen => clearStmt .mLen .failClearMLen .failEmitZ
    | .failEmitZ => transferStmt .zRev .out id id .failEmitZ .failEmitEnd
    | .failEmitEnd => .push .out (fun _ => false) (.goto (fun _ => .failEmitBranch))
    | .failEmitBranch =>
        .push .out (fun _ => false)
          (.load (fun _ => (false, none)) (.goto (fun _ => .halt)))
    | .halt => .halt

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  k₀ := .inp
  k₁ := .out
  Λ := Label
  main := .copyInp
  σ := Bool × Option Bool
  initialState := (false, none)
  Γk₀Fin := inferInstance
  m := program

def store (sInp sZRev sWork sQLen sQ sXLen sXRev sMLen sPRev sSRev sOut : Bits) : Stack → Bits
  | .inp => sInp
  | .zRev => sZRev
  | .work => sWork
  | .qLen => sQLen
  | .q => sQ
  | .xLen => sXLen
  | .xRev => sXRev
  | .mLen => sMLen
  | .pRev => sPRev
  | .sRev => sSRev
  | .out => sOut

def initCfg (x : Bits) : Cfg (fun _ : Stack => Bool) Label (Bool × Option Bool) :=
  ⟨some .copyInp, (false, none), store x [] [] [] [] [] [] [] [] [] []⟩

def haltCfg (y : Bits) : Cfg (fun _ : Stack => Bool) Label (Bool × Option Bool) :=
  ⟨none, (false, none), store [] [] [] [] [] [] [] [] [] [] y⟩

theorem initList_eq (x : Bits) : initList machine x = initCfg x := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem haltList_eq (y : Bits) : haltList machine y = haltCfg y := by
  apply PlanarHom.OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

abbrev iter (n : ℕ) :=
  (fun c : Option (Cfg (fun _ : Stack => Bool) Label (Bool × Option Bool)) => c.bind (step program))^[n]

theorem iter_add (n t : ℕ) (c) : iter (n + t) c = iter n (iter t c) :=
  Function.iterate_add_apply _ _ _ _

theorem iter_succ (n : ℕ) (c) : iter (n + 1) (some c) = iter n (step program c) :=
  Function.iterate_succ_apply _ _ _

theorem iter_one (c) : iter 1 (some c) = step program c := rfl

private theorem fail_run (z w ql q xl xr ml : Bits) (ok : Bool) :
    ∃ t, t ≤ w.length + ql.length + q.length + xl.length + xr.length + ml.length + z.length + 11 ∧
      iter t (some ⟨some .failClearWork, (ok, none),
        store [] z.reverse w ql q xl xr ml [] [] []⟩) =
        some (haltCfg (false :: BitEncoding.frame [] ++ z)) := by
  let S0 := store [] z.reverse w ql q xl xr ml [] [] []
  let S1 := store [] z.reverse [] ql q xl xr ml [] [] []
  let S2 := store [] z.reverse [] [] q xl xr ml [] [] []
  let S3 := store [] z.reverse [] [] [] xl xr ml [] [] []
  let S4 := store [] z.reverse [] [] [] [] xr ml [] [] []
  let S5 := store [] z.reverse [] [] [] [] [] ml [] [] []
  let S5b := store [] z.reverse [] [] [] [] [] [] [] [] []
  let S6 := store [] [] [] [] [] [] [] [] [] [] z
  let S7 := store [] [] [] [] [] [] [] [] [] [] (false :: z)
  let S8 := store [] [] [] [] [] [] [] [] [] [] (false :: false :: z)
  have h1 : iter (w.length + 1) (some ⟨some .failClearWork, (ok, none), S0⟩) =
      some ⟨some .failClearQLen, (ok, none), S1⟩ := by
    have h := clear_run program Stack.work Label.failClearWork Label.failClearQLen rfl ok none S0
    have hu : Function.update S0 .work [] = S1 := by funext k; cases k <;> simp [S0, S1, store]
    simpa [iter, S0, store, hu] using h
  have h2 : iter (ql.length + 1) (some ⟨some .failClearQLen, (ok, none), S1⟩) =
      some ⟨some .failClearQ, (ok, none), S2⟩ := by
    have h := clear_run program Stack.qLen Label.failClearQLen Label.failClearQ rfl ok none S1
    have hu : Function.update S1 .qLen [] = S2 := by funext k; cases k <;> simp [S1, S2, store]
    simpa [iter, S1, store, hu] using h
  have h3 : iter (q.length + 1) (some ⟨some .failClearQ, (ok, none), S2⟩) =
      some ⟨some .failClearXLen, (ok, none), S3⟩ := by
    have h := clear_run program Stack.q Label.failClearQ Label.failClearXLen rfl ok none S2
    have hu : Function.update S2 .q [] = S3 := by funext k; cases k <;> simp [S2, S3, store]
    simpa [iter, S2, store, hu] using h
  have h4 : iter (xl.length + 1) (some ⟨some .failClearXLen, (ok, none), S3⟩) =
      some ⟨some .failClearXRev, (ok, none), S4⟩ := by
    have h := clear_run program Stack.xLen Label.failClearXLen Label.failClearXRev rfl ok none S3
    have hu : Function.update S3 .xLen [] = S4 := by funext k; cases k <;> simp [S3, S4, store]
    simpa [iter, S3, store, hu] using h
  have h5 : iter (xr.length + 1) (some ⟨some .failClearXRev, (ok, none), S4⟩) =
      some ⟨some .failClearMLen, (ok, none), S5⟩ := by
    have h := clear_run program Stack.xRev Label.failClearXRev Label.failClearMLen rfl ok none S4
    have hu : Function.update S4 .xRev [] = S5 := by funext k; cases k <;> simp [S4, S5, store]
    simpa [iter, S4, store, hu] using h
  have h5b : iter (ml.length + 1) (some ⟨some .failClearMLen, (ok, none), S5⟩) =
      some ⟨some .failEmitZ, (ok, none), S5b⟩ := by
    have h := clear_run program Stack.mLen Label.failClearMLen Label.failEmitZ rfl ok none S5
    have hu : Function.update S5 .mLen [] = S5b := by funext k; cases k <;> simp [S5, S5b, store]
    simpa [iter, S5, store, hu] using h
  have h6 : iter (z.length + 1) (some ⟨some .failEmitZ, (ok, none), S5b⟩) =
      some ⟨some .failEmitEnd, (ok, none), S6⟩ := by
    have h := transfer_run program Stack.zRev Stack.out (by intro h; cases h) id id
      Label.failEmitZ Label.failEmitEnd rfl ok none S5b
    have hu : transferStore Stack.zRev Stack.out id S5b = S6 := by
      funext k; cases k <;> simp [transferStore, S5b, S6, store]
    simpa [iter, S5b, store, hu] using h
  have h7 : step program ⟨some .failEmitEnd, (ok, none), S6⟩ =
      some ⟨some .failEmitBranch, (ok, none), S7⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [S6, S7, store]
  have h8 : step program ⟨some .failEmitBranch, (ok, none), S7⟩ =
      some ⟨some .halt, (false, none), S8⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [S7, S8, store]
  refine ⟨(((((((((1 + 1) + 1) + (z.length + 1)) + (ml.length + 1)) + (xr.length + 1)) +
      (xl.length + 1)) + (q.length + 1)) + (ql.length + 1)) + (w.length + 1)), by omega, ?_⟩
  rw [iter_add, h1, iter_add, h2, iter_add, h3, iter_add, h4, iter_add, h5, iter_add, h5b,
    iter_add, h6, iter_add, iter_one, h7, iter_add, iter_one, h8]
  rfl

private theorem emit_run (z x p s : Bits) (ok : Bool) :
    iter (z.length + s.length + p.length + 2 * x.length + 9)
      (some ⟨some .emitZ, (ok, none),
        store [] z.reverse [] [] [] (List.replicate x.length true) x.reverse [] p.reverse s.reverse []⟩) =
      some (haltCfg (ok :: BitEncoding.frame (pairCode x (p ++ s)) ++ z)) := by
  let S0 := store [] z.reverse [] [] [] (List.replicate x.length true) x.reverse [] p.reverse s.reverse []
  let S1 := store [] [] [] [] [] (List.replicate x.length true) x.reverse [] p.reverse s.reverse z
  let S2 := store [] [] [] [] [] (List.replicate x.length true) x.reverse [] p.reverse s.reverse (false :: z)
  let S3 := store [] [] [] [] [] (List.replicate x.length true) x.reverse [] p.reverse []
    (frameBody s ++ false :: z)
  let S4 := store [] [] [] [] [] (List.replicate x.length true) x.reverse [] [] []
    (frameBody (p ++ s) ++ false :: z)
  let S5 := store [] [] [] [] [] (List.replicate x.length true) [] [] [] []
    (frameBody (x ++ p ++ s) ++ false :: z)
  let S6 := store [] [] [] [] [] (List.replicate x.length true) [] [] [] []
    (true :: false :: (frameBody (x ++ p ++ s) ++ false :: z))
  let S7 := store [] [] [] [] [] [] [] [] [] []
    (BitEncoding.frame (pairCode x (p ++ s)) ++ z)
  let S8 := store [] [] [] [] [] [] [] [] [] []
    (ok :: BitEncoding.frame (pairCode x (p ++ s)) ++ z)
  have h1 : iter (z.length + 1) (some ⟨some .emitZ, (ok, none), S0⟩) =
      some ⟨some .emitFrameEnd, (ok, none), S1⟩ := by
    have h := transfer_run program Stack.zRev Stack.out (by intro h; cases h) id id
      Label.emitZ Label.emitFrameEnd rfl ok none S0
    have hu : transferStore Stack.zRev Stack.out id S0 = S1 := by
      funext k; cases k <;> simp [transferStore, S0, S1, store]
    simpa [iter, S0, store, hu] using h
  have h2 : step program ⟨some .emitFrameEnd, (ok, none), S1⟩ =
      some ⟨some .emitS, (ok, none), S2⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [S1, S2, store]
  have h3 : iter (s.length + 1) (some ⟨some .emitS, (ok, none), S2⟩) =
      some ⟨some .emitP, (ok, none), S3⟩ := by
    have h := frameTransfer_run program Stack.sRev Stack.out (by intro h; cases h)
      Label.emitS Label.emitP rfl ok none S2
    have hu : frameTransferStore Stack.sRev Stack.out S2 = S3 := by
      funext k; cases k <;> simp [frameTransferStore, S2, S3, store]
    simpa [iter, S2, store, hu] using h
  have h4 : iter (p.length + 1) (some ⟨some .emitP, (ok, none), S3⟩) =
      some ⟨some .emitX, (ok, none), S4⟩ := by
    have h := frameTransfer_run program Stack.pRev Stack.out (by intro h; cases h)
      Label.emitP Label.emitX rfl ok none S3
    have hu : frameTransferStore Stack.pRev Stack.out S3 = S4 := by
      funext k; cases k <;> simp [frameTransferStore, S3, S4, store, frameBody_append,
        List.append_assoc]
    simpa [iter, S3, store, hu] using h
  have h5 : iter (x.length + 1) (some ⟨some .emitX, (ok, none), S4⟩) =
      some ⟨some .emitXSep, (ok, none), S5⟩ := by
    have h := frameTransfer_run program Stack.xRev Stack.out (by intro h; cases h)
      Label.emitX Label.emitXSep rfl ok none S4
    have hu : frameTransferStore Stack.xRev Stack.out S4 = S5 := by
      funext k; cases k <;> simp [frameTransferStore, S4, S5, store, frameBody_append,
        List.append_assoc]
    simpa [iter, S4, store, hu] using h
  have h6 : step program ⟨some .emitXSep, (ok, none), S5⟩ =
      some ⟨some .emitXLen, (ok, none), S6⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [S5, S6, store]
  have h7 : iter (x.length + 1) (some ⟨some .emitXLen, (ok, none), S6⟩) =
      some ⟨some .emitBranch, (ok, none), S7⟩ := by
    have h := frameTransfer_run program Stack.xLen Stack.out (by intro h; cases h)
      Label.emitXLen Label.emitBranch rfl ok none S6
    have hu : frameTransferStore Stack.xLen Stack.out S6 = S7 := by
      funext k; cases k <;> simp [frameTransferStore, S6, S7, store, pairCode, unary,
        frame_eq_frameBody, frameBody_append, frameBody, List.append_assoc]
    dsimp only [S6, store] at h
    simp only [List.length_replicate] at h
    rw [hu] at h
    exact h
  have h8 : step program ⟨some .emitBranch, (ok, none), S7⟩ =
      some ⟨some .halt, (false, none), S8⟩ := by
    simp only [program, step, stepAux]
    congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
    funext k; cases k <;> simp [S7, S8, store]
  rw [show z.length + s.length + p.length + 2 * x.length + 9 =
      ((((((((1 + 1) + (x.length + 1)) + 1) + (x.length + 1)) + (p.length + 1)) +
        (s.length + 1)) + 1) + (z.length + 1)) by omega]
  rw [iter_add, h1, iter_add, iter_one, h2, iter_add, h3, iter_add, h4, iter_add, h5,
    iter_add, iter_one, h6, iter_add, h7, iter_add, iter_one, h8]
  rfl

private theorem cmpMX_run (z s p x : Bits) (xl mAcc mRem pAcc : Bits) (ok : Bool) :
    iter (mRem.length + 1)
      (some ⟨some .cmpMX, (ok, none), store [] z.reverse s p mAcc xl x.reverse mRem pAcc [] []⟩) =
      some ⟨some .drainXLen, (ok && decide (mRem.length ≤ xl.length), none),
        store [] z.reverse s p (List.replicate mRem.length true ++ mAcc)
          (xl.drop mRem.length) x.reverse []
          (List.replicate (min mRem.length xl.length) true ++ pAcc) [] []⟩ := by
  induction mRem generalizing xl mAcc pAcc ok with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, decide_true, Bool.and_true, List.replicate_zero,
        List.nil_append, List.drop_zero, Nat.zero_min]
      rw [iter_one]
      simp only [program, step, stepAux, store, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
      funext k; cases k <;> simp [store]
  | cons a as ih =>
      cases xl with
      | nil =>
          have h1 : step program
              ⟨some .cmpMX, (ok, none),
                store [] z.reverse s p mAcc [] x.reverse (a :: as) pAcc [] []⟩ =
              some ⟨some .cmpMX, (false, none),
                store [] z.reverse s p (true :: mAcc) [] x.reverse as pAcc [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, List.head?_nil, Option.isSome_none,
              Bool.cond_false, List.tail_cons, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [List.length_cons, Nat.add_assoc, iter_succ]
          change iter (as.length + 1) (step program _) = _
          rw [h1, ih [] (true :: mAcc) pAcc false]
          congr 2
          · simp
          · funext k; cases k <;> simp [store, List.replicate_succ']
      | cons b bs =>
          have h1 : step program
              ⟨some .cmpMX, (ok, none),
                store [] z.reverse s p mAcc (b :: bs) x.reverse (a :: as) pAcc [] []⟩ =
              some ⟨some .cmpMX, (ok, none),
                store [] z.reverse s p (true :: mAcc) bs x.reverse as (true :: pAcc) [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [List.length_cons, Nat.add_assoc, iter_succ]
          change iter (as.length + 1) (step program _) = _
          rw [h1, ih bs (true :: mAcc) (true :: pAcc) ok]
          congr 2

          · funext k; cases k <;> simp [store, List.replicate_succ', Nat.succ_min_succ]

private theorem scanP_run (z s x : Bits) (pRem qRem pAcc : Bits) (ok : Bool) :
    iter (pRem.length + 1)
      (some ⟨some .scanP, (ok, none),
        store [] z.reverse s pRem qRem (List.replicate x.length true) x.reverse [] pAcc [] []⟩) =
      some ⟨some .scanS, (ok && decide (pRem.length ≤ qRem.length), none),
        store [] z.reverse s [] (qRem.drop pRem.length)
          (List.replicate x.length true) x.reverse [] (pRem.reverse ++ pAcc) [] []⟩ := by
  induction pRem generalizing qRem pAcc ok with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, decide_true, Bool.and_true, List.drop_zero,
        List.reverse_nil, List.nil_append]
      rw [iter_one]
      simp only [program, step, stepAux, store, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
      funext k; cases k <;> simp [store]
  | cons a as ih =>
      cases qRem with
      | nil =>
          have h1 : step program
              ⟨some .scanP, (ok, none),
                store [] z.reverse s (a :: as) [] (List.replicate x.length true) x.reverse [] pAcc [] []⟩ =
              some ⟨some .scanP, (false, none),
                store [] z.reverse s as [] (List.replicate x.length true) x.reverse [] (a :: pAcc) [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.head?_nil,
              Option.isSome_none, Bool.cond_false, List.tail_cons, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [List.length_cons, Nat.add_assoc, iter_succ]
          change iter (as.length + 1) (step program _) = _
          rw [h1, ih [] (a :: pAcc) false]
          congr 2
          · simp
          · funext k; cases k <;> simp [store, List.reverse_cons, List.append_assoc]
      | cons b bs =>
          have h1 : step program
              ⟨some .scanP, (ok, none),
                store [] z.reverse s (a :: as) (b :: bs) (List.replicate x.length true) x.reverse [] pAcc [] []⟩ =
              some ⟨some .scanP, (ok, none),
                store [] z.reverse s as bs (List.replicate x.length true) x.reverse [] (a :: pAcc) [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [List.length_cons, Nat.add_assoc, iter_succ]
          change iter (as.length + 1) (step program _) = _
          rw [h1, ih bs (a :: pAcc) ok]
          congr 2
          · simp


private theorem scanS_run (z p x : Bits) (sRem qRem sAcc : Bits) (ok : Bool) :
    iter (sRem.length + 1)
      (some ⟨some .scanS, (ok, none),
        store [] z.reverse sRem [] qRem (List.replicate x.length true) x.reverse [] p.reverse sAcc []⟩) =
      some ⟨some .checkMEmpty, (ok && decide (sRem.length ≤ qRem.length), none),
        store [] z.reverse [] [] (qRem.drop sRem.length)
          (List.replicate x.length true) x.reverse [] p.reverse (sRem.reverse ++ sAcc) []⟩ := by
  induction sRem generalizing qRem sAcc ok with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, decide_true, Bool.and_true, List.drop_zero,
        List.reverse_nil, List.nil_append]
      rw [iter_one]
      simp only [program, step, stepAux, store, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
      funext k; cases k <;> simp [store]
  | cons a as ih =>
      cases qRem with
      | nil =>
          have h1 : step program
              ⟨some .scanS, (ok, none),
                store [] z.reverse (a :: as) [] [] (List.replicate x.length true) x.reverse [] p.reverse sAcc []⟩ =
              some ⟨some .scanS, (false, none),
                store [] z.reverse as [] [] (List.replicate x.length true) x.reverse [] p.reverse (a :: sAcc) []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.head?_nil,
              Option.isSome_none, Bool.cond_false, List.tail_cons, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [List.length_cons, Nat.add_assoc, iter_succ]
          change iter (as.length + 1) (step program _) = _
          rw [h1, ih [] (a :: sAcc) false]
          congr 2
          · simp
          · funext k; cases k <;> simp [store, List.reverse_cons, List.append_assoc]
      | cons b bs =>
          have h1 : step program
              ⟨some .scanS, (ok, none),
                store [] z.reverse (a :: as) [] (b :: bs) (List.replicate x.length true) x.reverse [] p.reverse sAcc []⟩ =
              some ⟨some .scanS, (ok, none),
                store [] z.reverse as [] bs (List.replicate x.length true) x.reverse [] p.reverse (a :: sAcc) []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [List.length_cons, Nat.add_assoc, iter_succ]
          change iter (as.length + 1) (step program _) = _
          rw [h1, ih bs (a :: sAcc) ok]
          congr 2
          · simp


private theorem afterHeader_run (z s x p : Bits) (m : ℕ) :
    ∃ t, t ≤ z.length + 3 * m + 2 * x.length + 2 * p.length + 2 * s.length + 20 ∧
      iter t (some ⟨some .cmpMX, (true, none),
        store [] z.reverse s p [] (List.replicate x.length true) x.reverse
          (List.replicate m true) [] [] []⟩) =
        some (haltCfg
          (decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m) ::
            BitEncoding.frame (pairCode x (p ++ s)) ++ z)) := by
  have h1 := cmpMX_run z s p x (List.replicate x.length true) [] (List.replicate m true) [] true
  have h1' : iter (m + 1)
      (some ⟨some .cmpMX, (true, none),
        store [] z.reverse s p [] (List.replicate x.length true) x.reverse
          (List.replicate m true) [] [] []⟩) =
      some ⟨some .drainXLen, (decide (m ≤ x.length), none),
        store [] z.reverse s p (List.replicate m true)
          (List.replicate (x.length - m) true) x.reverse []
          (List.replicate (min m x.length) true) [] []⟩ := by
    simpa [List.drop_replicate] using h1
  let ok1 := decide (m ≤ x.length)
  have h2 := transfer_run program Stack.pRev Stack.xLen (by intro h; cases h) id id
    Label.drainXLen Label.scanP rfl ok1 none
    (store [] z.reverse s p (List.replicate m true)
      (List.replicate (x.length - m) true) x.reverse []
      (List.replicate (min m x.length) true) [] [])
  have hs2 : transferStore Stack.pRev Stack.xLen id
      (store [] z.reverse s p (List.replicate m true)
        (List.replicate (x.length - m) true) x.reverse []
        (List.replicate (min m x.length) true) [] []) =
      store [] z.reverse s p (List.replicate m true)
        (List.replicate x.length true) x.reverse [] [] [] [] := by
    funext k; cases k <;> simp [transferStore, store]
    omega
  have hr2 : iter (min m x.length + 1)
      (some ⟨some .drainXLen, (ok1, none),
        store [] z.reverse s p (List.replicate m true)
          (List.replicate (x.length - m) true) x.reverse []
          (List.replicate (min m x.length) true) [] []⟩) =
      some ⟨some .scanP, (ok1, none),
        store [] z.reverse s p (List.replicate m true)
          (List.replicate x.length true) x.reverse [] [] [] []⟩ := by
    simpa [iter, store, hs2] using h2
  have h3 := scanP_run z s x p (List.replicate m true) [] ok1
  have hr3 : iter (p.length + 1)
      (some ⟨some .scanP, (ok1, none),
        store [] z.reverse s p (List.replicate m true)
          (List.replicate x.length true) x.reverse [] [] [] []⟩) =
      some ⟨some .scanS, (ok1 && decide (p.length ≤ m), none),
        store [] z.reverse s [] (List.replicate (m - p.length) true)
          (List.replicate x.length true) x.reverse [] p.reverse [] []⟩ := by
    simpa [List.drop_replicate] using h3
  let ok2 := ok1 && decide (p.length ≤ m)
  have h4 := scanS_run z p x s (List.replicate (m - p.length) true) [] ok2
  have hr4 : iter (s.length + 1)
      (some ⟨some .scanS, (ok2, none),
        store [] z.reverse s [] (List.replicate (m - p.length) true)
          (List.replicate x.length true) x.reverse [] p.reverse [] []⟩) =
      some ⟨some .checkMEmpty, (ok2 && decide (s.length ≤ m - p.length), none),
        store [] z.reverse [] [] (List.replicate (m - p.length - s.length) true)
          (List.replicate x.length true) x.reverse [] p.reverse s.reverse []⟩ := by
    simpa [List.drop_replicate] using h4
  let ok3 := ok2 && decide (s.length ≤ m - p.length)
  cases hrem : m - p.length - s.length with
  | zero =>
      have h5 : step program
          ⟨some .checkMEmpty, (ok3, none),
            store [] z.reverse [] [] []
              (List.replicate x.length true) x.reverse [] p.reverse s.reverse []⟩ =
          some ⟨some .emitZ, (ok3, none),
            store [] z.reverse [] [] []
              (List.replicate x.length true) x.reverse [] p.reverse s.reverse []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      have hok : ok3 = decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m) := by
        apply Bool.eq_iff_iff.mpr
        simp only [ok3, ok2, ok1, Bool.and_eq_true, decide_eq_true_eq]
        omega
      refine ⟨(((((z.length + s.length + p.length + 2 * x.length + 9) +
          1) + (s.length + 1)) + (p.length + 1)) + (min m x.length + 1)) + (m + 1),
        by omega, ?_⟩
      rw [iter_add, h1', iter_add, hr2, iter_add, hr3, iter_add, hr4, hrem, List.replicate_zero,
        iter_add, iter_one, h5, emit_run, hok]
  | succ k =>
      have h5 : step program
          ⟨some .checkMEmpty, (ok3, none),
            store [] z.reverse [] [] (List.replicate (k + 1) true)
              (List.replicate x.length true) x.reverse [] p.reverse s.reverse []⟩ =
          some ⟨some .clearMLen, (false, none),
            store [] z.reverse [] [] (List.replicate k true)
              (List.replicate x.length true) x.reverse [] p.reverse s.reverse []⟩ := by
        simp only [program, step, stepAux, store, List.replicate_succ,
          List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext j; cases j <;> simp [store]
      have h6 := clear_run program Stack.q Label.clearMLen Label.emitZ rfl false none
        (store [] z.reverse [] [] (List.replicate k true)
          (List.replicate x.length true) x.reverse [] p.reverse s.reverse [])
      have hs6 : Function.update
          (store [] z.reverse [] [] (List.replicate k true)
            (List.replicate x.length true) x.reverse [] p.reverse s.reverse []) .q [] =
          store [] z.reverse [] [] []
            (List.replicate x.length true) x.reverse [] p.reverse s.reverse [] := by
        funext j; cases j <;> simp [store]
      have hr6 : iter (k + 1)
          (some ⟨some .clearMLen, (false, none),
            store [] z.reverse [] [] (List.replicate k true)
              (List.replicate x.length true) x.reverse [] p.reverse s.reverse []⟩) =
          some ⟨some .emitZ, (false, none),
            store [] z.reverse [] [] []
              (List.replicate x.length true) x.reverse [] p.reverse s.reverse []⟩ := by
        simpa [iter, store, hs6] using h6
      have hok : false = decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m) := by
        symm
        simp only [decide_eq_false_iff_not]
        omega
      refine ⟨((((((z.length + s.length + p.length + 2 * x.length + 9) +
          (k + 1)) + 1) + (s.length + 1)) + (p.length + 1)) + (min m x.length + 1)) + (m + 1),
        by omega, ?_⟩
      rw [iter_add, h1', iter_add, hr2, iter_add, hr3, iter_add, hr4, hrem, iter_add, iter_one,
        h5, iter_add, hr6, emit_run, hok]

private theorem readM_run (z s x : Bits) (rem : Bits) (m : ℕ) :
    ∃ t, t ≤ z.length + 4 * rem.length + 3 * m + 2 * x.length + 2 * s.length + 25 ∧
      iter t (some ⟨some .readM, (false, none),
        store [] z.reverse s rem [] (List.replicate x.length true) x.reverse
          (List.replicate m true) [] [] []⟩) =
        some (haltCfg (
          match parseUnary rem with
          | some (d, p) =>
              decide (m + d ≤ x.length ∧ p.length ≤ m + d ∧ s.length + p.length = m + d) ::
                BitEncoding.frame (pairCode x (p ++ s)) ++ z
          | none => false :: BitEncoding.frame [] ++ z)) := by
  induction rem generalizing m with
  | nil =>
      obtain ⟨t, ht, hrun⟩ := fail_run z s [] [] (List.replicate x.length true) x.reverse
        (List.replicate m true) false
      refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
      have h1 : step program ⟨some .readM, (false, none),
          store [] z.reverse s [] [] (List.replicate x.length true) x.reverse
            (List.replicate m true) [] [] []⟩ =
          some ⟨some .failClearWork, (false, none),
            store [] z.reverse s [] [] (List.replicate x.length true) x.reverse
              (List.replicate m true) [] [] []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [iter_succ]
      change iter t (step program _) = _
      rw [h1]
      simpa [parseUnary] using hrun
  | cons b bs ih =>
      cases b with
      | false =>
          obtain ⟨t, ht, hrun⟩ := afterHeader_run z s x bs m
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readM, (false, none),
              store [] z.reverse s (false :: bs) [] (List.replicate x.length true) x.reverse
                (List.replicate m true) [] [] []⟩ =
              some ⟨some .cmpMX, (true, none),
                store [] z.reverse s bs [] (List.replicate x.length true) x.reverse
                  (List.replicate m true) [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1]
          simpa [parseUnary] using hrun
      | true =>
          obtain ⟨t, ht, hrun⟩ := ih (m + 1)
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readM, (false, none),
              store [] z.reverse s (true :: bs) [] (List.replicate x.length true) x.reverse
                (List.replicate m true) [] [] []⟩ =
              some ⟨some .readM, (false, none),
                store [] z.reverse s bs [] (List.replicate x.length true) x.reverse
                  (List.replicate (m + 1) true) [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
              List.replicate_succ]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1, hrun]
          cases hpu : parseUnary bs with
          | none => simp [parseUnary, hpu]
          | some p =>
              rcases p with ⟨d, tail⟩
              have hlen : (m + 1) + d = m + (d + 1) := by omega
              simp only [parseUnary, hpu, Option.map_some, hlen]

private theorem readX_run (z s : Bits) (rem cnt xAcc : Bits) :
    ∃ t, t ≤ z.length + 4 * rem.length + 5 * cnt.length + 2 * xAcc.length + 2 * s.length + 26 ∧
      iter t (some ⟨some .readX, (false, none),
        store [] z.reverse s rem cnt (List.replicate xAcc.length true) xAcc [] [] [] []⟩) =
        some (haltCfg (
          if cnt.length ≤ rem.length then
            match parseUnary (rem.drop cnt.length) with
            | some (m, p) =>
                let x := xAcc.reverse ++ rem.take cnt.length
                decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m) ::
                  BitEncoding.frame (pairCode x (p ++ s)) ++ z
            | none => false :: BitEncoding.frame [] ++ z
          else false :: BitEncoding.frame [] ++ z)) := by
  induction cnt generalizing rem xAcc with
  | nil =>
      obtain ⟨t, ht, hrun⟩ := readM_run z s xAcc.reverse rem 0
      refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
      have h1 : step program ⟨some .readX, (false, none),
          store [] z.reverse s rem [] (List.replicate xAcc.length true) xAcc [] [] [] []⟩ =
          some ⟨some .readM, (false, none),
            store [] z.reverse s rem [] (List.replicate xAcc.length true) xAcc [] [] [] []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [iter_succ]
      change iter t (step program _) = _
      rw [h1]
      simpa using hrun
  | cons c cs ih =>
      cases rem with
      | nil =>
          obtain ⟨t, ht, hrun⟩ := fail_run z s [] cs (List.replicate xAcc.length true) xAcc [] false
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readX, (false, none),
              store [] z.reverse s [] (c :: cs) (List.replicate xAcc.length true) xAcc [] [] [] []⟩ =
              some ⟨some .failClearWork, (false, none),
                store [] z.reverse s [] cs (List.replicate xAcc.length true) xAcc [] [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, List.head?_nil, Option.isSome_none,
              Bool.cond_false, List.tail_cons, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1]
          simpa using hrun
      | cons b bs =>
          obtain ⟨t, ht, hrun⟩ := ih bs (b :: xAcc)
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readX, (false, none),
              store [] z.reverse s (b :: bs) (c :: cs) (List.replicate xAcc.length true) xAcc [] [] [] []⟩ =
              some ⟨some .readX, (false, none),
                store [] z.reverse s bs cs (List.replicate (b :: xAcc).length true) (b :: xAcc) [] [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
              List.length_cons, List.replicate_succ]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1, hrun]
          simp [List.reverse_cons, List.append_assoc]

private theorem readXLen_run (z s : Bits) (rem cnt : Bits) :
    ∃ t, t ≤ z.length + 6 * rem.length + 5 * cnt.length + 2 * s.length + 27 ∧
      iter t (some ⟨some .readXLen, (false, none),
        store [] z.reverse s rem cnt [] [] [] [] [] []⟩) =
        some (haltCfg (
          match parseUnary rem with
          | some (n, afterU) =>
              if n + cnt.length ≤ afterU.length then
                match parseUnary (afterU.drop (n + cnt.length)) with
                | some (m, p) =>
                    let x := afterU.take (n + cnt.length)
                    decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m) ::
                      BitEncoding.frame (pairCode x (p ++ s)) ++ z
                | none => false :: BitEncoding.frame [] ++ z
              else false :: BitEncoding.frame [] ++ z
          | none => false :: BitEncoding.frame [] ++ z)) := by
  induction rem generalizing cnt with
  | nil =>
      obtain ⟨t, ht, hrun⟩ := fail_run z s [] cnt [] [] [] false
      refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
      have h1 : step program ⟨some .readXLen, (false, none),
          store [] z.reverse s [] cnt [] [] [] [] [] []⟩ =
          some ⟨some .failClearWork, (false, none),
            store [] z.reverse s [] cnt [] [] [] [] [] []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [iter_succ]
      change iter t (step program _) = _
      rw [h1]
      simpa [parseUnary] using hrun
  | cons b bs ih =>
      cases b with
      | false =>
          obtain ⟨t, ht, hrun⟩ := readX_run z s bs cnt []
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readXLen, (false, none),
              store [] z.reverse s (false :: bs) cnt [] [] [] [] [] []⟩ =
              some ⟨some .readX, (false, none),
                store [] z.reverse s bs cnt [] [] [] [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1]
          simpa [parseUnary] using hrun
      | true =>
          obtain ⟨t, ht, hrun⟩ := ih (true :: cnt)
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readXLen, (false, none),
              store [] z.reverse s (true :: bs) cnt [] [] [] [] [] []⟩ =
              some ⟨some .readXLen, (false, none),
                store [] z.reverse s bs (true :: cnt) [] [] [] [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1, hrun]
          cases hpu : parseUnary bs with
          | none => simp [parseUnary, hpu]
          | some p =>
              rcases p with ⟨n, afterU⟩
              have hlen : n + (true :: cnt).length = (n + 1) + cnt.length := by simp; omega
              simp only [parseUnary, hpu, Option.map_some, hlen]

private theorem afterSplitQ_run (z s q : Bits) :
    ∃ t, t ≤ z.length + 7 * q.length + 2 * s.length + 28 ∧
      iter t (some ⟨some .revQ, (false, none),
        store [] z.reverse s [] q.reverse [] [] [] [] [] []⟩) =
        some (haltCfg (
          match parseHeader q with
          | some (x, m, p) =>
              decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m) ::
                BitEncoding.frame (pairCode x (p ++ s)) ++ z
          | none => false :: BitEncoding.frame [] ++ z)) := by
  have h1 := transfer_run program Stack.q Stack.qLen (by intro h; cases h) id id
    Label.revQ Label.readXLen rfl false none
    (store [] z.reverse s [] q.reverse [] [] [] [] [] [])
  have hs1 : transferStore Stack.q Stack.qLen id
      (store [] z.reverse s [] q.reverse [] [] [] [] [] []) =
      store [] z.reverse s q [] [] [] [] [] [] [] := by
    funext k; cases k <;> simp [transferStore, store]
  have hr1 : iter (q.length + 1)
      (some ⟨some .revQ, (false, none),
        store [] z.reverse s [] q.reverse [] [] [] [] [] []⟩) =
      some ⟨some .readXLen, (false, none),
        store [] z.reverse s q [] [] [] [] [] [] []⟩ := by
    simpa [iter, store, hs1] using h1
  obtain ⟨t, ht, hrun⟩ := readXLen_run z s q []
  refine ⟨t + (q.length + 1), by simp at ht ⊢; omega, ?_⟩
  rw [iter_add, hr1, hrun]
  congr 2
  simp only [parseHeader, parsePair, List.length_nil, Nat.add_zero]
  cases hpu1 : parseUnary q with
  | none => simp [hpu1]
  | some p =>
      rcases p with ⟨n, afterU⟩
      simp only [hpu1, bind, Option.bind_some]
      split
      · cases hpu2 : parseUnary (afterU.drop n) <;> simp [hpu2]
      · simp

private theorem splitQ_run (z : Bits) (w cnt qAcc : Bits) :
    ∃ t, t ≤ z.length + 8 * cnt.length + 7 * qAcc.length + 2 * w.length + 29 ∧
      iter t (some ⟨some .splitQ, (false, none),
        store [] z.reverse w cnt qAcc [] [] [] [] [] []⟩) =
        some (haltCfg (
          if cnt.length ≤ w.length then
            let q := qAcc.reverse ++ w.take cnt.length
            let s := w.drop cnt.length
            match parseHeader q with
            | some (x, m, p) =>
                decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m) ::
                  BitEncoding.frame (pairCode x (p ++ s)) ++ z
            | none => false :: BitEncoding.frame [] ++ z
          else false :: BitEncoding.frame [] ++ z)) := by
  induction cnt generalizing w qAcc with
  | nil =>
      obtain ⟨t, ht, hrun⟩ := afterSplitQ_run z w qAcc.reverse
      refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
      have h1 : step program ⟨some .splitQ, (false, none),
          store [] z.reverse w [] qAcc [] [] [] [] [] []⟩ =
          some ⟨some .revQ, (false, none),
            store [] z.reverse w [] qAcc [] [] [] [] [] []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [iter_succ]
      change iter t (step program _) = _
      rw [h1]
      simpa using hrun
  | cons c cs ih =>
      cases w with
      | nil =>
          obtain ⟨t, ht, hrun⟩ := fail_run z [] cs qAcc [] [] [] false
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .splitQ, (false, none),
              store [] z.reverse [] (c :: cs) qAcc [] [] [] [] [] []⟩ =
              some ⟨some .failClearWork, (false, none),
                store [] z.reverse [] cs qAcc [] [] [] [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, List.head?_nil, Option.isSome_none,
              Bool.cond_false, List.tail_cons, List.tail_nil]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1]
          simpa using hrun
      | cons b bs =>
          obtain ⟨t, ht, hrun⟩ := ih bs (b :: qAcc)
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .splitQ, (false, none),
              store [] z.reverse (b :: bs) (c :: cs) qAcc [] [] [] [] [] []⟩ =
              some ⟨some .splitQ, (false, none),
                store [] z.reverse bs cs (b :: qAcc) [] [] [] [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1, hrun]
          simp [List.reverse_cons, List.append_assoc]

private theorem readQLen_run (z : Bits) (w cnt : Bits) :
    ∃ t, t ≤ z.length + 9 * w.length + 8 * cnt.length + 30 ∧
      iter t (some ⟨some .readQLen, (false, none),
        store [] z.reverse w cnt [] [] [] [] [] [] []⟩) =
        some (haltCfg (
          match parseUnary w with
          | some (n, afterU) =>
              if n + cnt.length ≤ afterU.length then
                let q := afterU.take (n + cnt.length)
                let s := afterU.drop (n + cnt.length)
                match parseHeader q with
                | some (x, m, p) =>
                    decide (m ≤ x.length ∧ p.length ≤ m ∧ s.length + p.length = m) ::
                      BitEncoding.frame (pairCode x (p ++ s)) ++ z
                | none => false :: BitEncoding.frame [] ++ z
              else false :: BitEncoding.frame [] ++ z
          | none => false :: BitEncoding.frame [] ++ z)) := by
  induction w generalizing cnt with
  | nil =>
      obtain ⟨t, ht, hrun⟩ := fail_run z [] cnt [] [] [] [] false
      refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
      have h1 : step program ⟨some .readQLen, (false, none),
          store [] z.reverse [] cnt [] [] [] [] [] [] []⟩ =
          some ⟨some .failClearWork, (false, none),
            store [] z.reverse [] cnt [] [] [] [] [] [] []⟩ := by
        simp only [program, step, stepAux, store, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil]
        congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
        funext k; cases k <;> simp [store]
      rw [iter_succ]
      change iter t (step program _) = _
      rw [h1]
      simpa [parseUnary] using hrun
  | cons b bs ih =>
      cases b with
      | false =>
          obtain ⟨t, ht, hrun⟩ := splitQ_run z bs cnt []
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readQLen, (false, none),
              store [] z.reverse (false :: bs) cnt [] [] [] [] [] [] []⟩ =
              some ⟨some .splitQ, (false, none),
                store [] z.reverse bs cnt [] [] [] [] [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1]
          simpa [parseUnary] using hrun
      | true =>
          obtain ⟨t, ht, hrun⟩ := ih (true :: cnt)
          refine ⟨t + 1, by simp at ht ⊢; omega, ?_⟩
          have h1 : step program ⟨some .readQLen, (false, none),
              store [] z.reverse (true :: bs) cnt [] [] [] [] [] [] []⟩ =
              some ⟨some .readQLen, (false, none),
                store [] z.reverse bs (true :: cnt) [] [] [] [] [] [] []⟩ := by
            simp only [program, step, stepAux, store, List.head?_cons,
              Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
            congr 1; apply PlanarHom.OracleSubstitution.cfg_ext <;> try rfl
            funext k; cases k <;> simp [store]
          rw [iter_succ]
          change iter t (step program _) = _
          rw [h1, hrun]
          cases hpu : parseUnary bs with
          | none => simp [parseUnary, hpu]
          | some p =>
              rcases p with ⟨n, afterU⟩
              have hlen : n + (true :: cnt).length = (n + 1) + cnt.length := by simp; omega
              simp only [parseUnary, hpu, Option.map_some, hlen]

theorem run (z : Bits) :
    ∃ t, t ≤ 12 * z.length + 32 ∧
      iter t (some (initCfg z)) =
        some (haltCfg
          (prefixVerifyBranch z :: BitEncoding.frame (prefixVerifyQuery z) ++ z)) := by
  dsimp only [initCfg]
  have h1 := transfer₂_run program Stack.inp Stack.zRev Stack.q
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) id id id Label.copyInp Label.revWork rfl false none
    (store z [] [] [] [] [] [] [] [] [] [])
  have hs1 : transfer₂Store Stack.inp Stack.zRev Stack.q id id
      (store z [] [] [] [] [] [] [] [] [] []) =
      store [] z.reverse [] [] z.reverse [] [] [] [] [] [] := by
    funext k; cases k <;> simp [transfer₂Store, transferStore, store]
  have hr1 : iter (z.length + 1)
      (some ⟨some .copyInp, (false, none), store z [] [] [] [] [] [] [] [] [] []⟩) =
      some ⟨some .revWork, (false, none),
        store [] z.reverse [] [] z.reverse [] [] [] [] [] []⟩ := by
    simpa [iter, store, hs1] using h1
  have h2 := transfer_run program Stack.q Stack.work (by intro h; cases h) id id
    Label.revWork Label.readQLen rfl false none
    (store [] z.reverse [] [] z.reverse [] [] [] [] [] [])
  have hs2 : transferStore Stack.q Stack.work id
      (store [] z.reverse [] [] z.reverse [] [] [] [] [] []) =
      store [] z.reverse z [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> simp [transferStore, store]
  have hr2 : iter (z.length + 1)
      (some ⟨some .revWork, (false, none),
        store [] z.reverse [] [] z.reverse [] [] [] [] [] []⟩) =
      some ⟨some .readQLen, (false, none),
        store [] z.reverse z [] [] [] [] [] [] [] []⟩ := by
    simpa [iter, store, hs2] using h2
  obtain ⟨t, ht, hrun⟩ := readQLen_run z z []
  refine ⟨t + ((z.length + 1) + (z.length + 1)), by simp at ht ⊢; omega, ?_⟩
  rw [iter_add, iter_add, hr1, hr2, hrun]
  congr 2
  simp only [prefixVerifyBranch, prefixVerifyQuery, parsePair, List.length_nil, Nat.add_zero]
  cases hpu : parseUnary z with
  | none => simp [hpu]
  | some p =>
      rcases p with ⟨n, afterU⟩
      simp only [hpu, bind, Option.bind_some]
      split
      · cases hph : parseHeader (afterU.take n) <;> simp [hph]
      · simp

noncomputable def computer :
    TM2ComputableInPolyTime BitEncoding.bits.encode BitEncoding.bits.encode
      (fun z => prefixVerifyBranch z :: BitEncoding.frame (prefixVerifyQuery z) ++ z) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 12 * Polynomial.X + Polynomial.C 32
  outputsFun z :=
    let h := run z
    { steps := Classical.choose h
      evals_in_steps := by
        change iter (Classical.choose h) (some (initList machine (List.map id z))) =
          some (haltList machine
            (List.map id (prefixVerifyBranch z :: BitEncoding.frame (prefixVerifyQuery z) ++ z)))
        simp only [List.map_id, initList_eq, haltList_eq]; exact (Classical.choose_spec h).2
      steps_le_m := by
        have hle := (Classical.choose_spec h).1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, BitEncoding.bits, id_eq]
        exact hle }

end PrefixVerifyPrepMachine

theorem purePoly_prefixVerifyPrep :
    PurePoly (fun z =>
      prefixVerifyBranch z :: BitEncoding.frame (prefixVerifyQuery z) ++ z) :=
  ⟨PurePolyComputer.ofFinAlphabetComputer PrefixVerifyPrepMachine.computer (fun _ => inferInstanceAs (Fintype Bool))⟩

end Mathproof.FortnowGrochow
