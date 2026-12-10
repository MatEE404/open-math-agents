import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R3
-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R2.H2.R3
-- Credit: @MatEE404
-- H1 := ∀ n k p : ℕ, p.Prime → k < n →     (Nat.descFactorial n (k + 1)).factorization p =       ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R3.H1 states the same proposition as OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R3.H1,
-- solved in proofs/Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R3.H1.lean (LTS 4f38022). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/proofs/Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R3.H1.lean (via LTS Wiki)

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R3.H1 := by

  intro n k p hp hkn
  have hpos : ∀ i ∈ range (k + 1), n - i ≠ 0 := by
    intro i hi
    have : i < k + 1 := mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod hpos, Finsupp.finset_sum_apply]
  refine sum_congr rfl fun i hi => ?_
  exact Nat.factorization_def (n - i) hp
