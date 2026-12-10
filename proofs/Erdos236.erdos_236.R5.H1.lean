import OMAReductions.R_Erdos236_erdos_236_R5
-- Step Erdos236.erdos_236.R5.H1: hypothesis H1 of reduction Erdos236.erdos_236.R5
-- Credit: @MatEE404
-- H1 := ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →     (∀ p : ℕ, p.Prime → p ≤ Nat.log 2 (Nat.log 2 n + 1) / 4 →         ∃ a : ℕ, (n : ZMod (Nat.minFac (2 ^ p - 1))) = (2 : ZMod (Nat.minFac (2 ^ p - 1))) ^ a) →     C * Erdos236.f n ≤ Nat.log 2 n
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos236_erdos_236_R5.H1 states the same proposition as OMA.R_Erdos236_erdos_236_R3.H1,
-- solved in proofs/Erdos236.erdos_236.R3.H1.lean (LTS 4f38022). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/proofs/Erdos236.erdos_236.R3.H1.lean (via LTS Wiki)

/-!
Erdos236.erdos_236.R3.H1

The reduction file itself proves this hypothesis as `H1_proven`.
-/

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R5.H1 :=
  OMA.R_Erdos236_erdos_236_R5.H1_proven
