import OMAReductions.R_oeis_a069198_R1

-- Step oeis-a069198.R1.H2: hypothesis H2 of reduction oeis-a069198.R1
-- Credit: @MatEE404
-- H2 := a(n+1) + a(n+2) <= 3 * a(n+3).
-- Proof: a(n+3) = step s with s = a(n+2) + a(n+1), and step s is s/3 (when 3 divides s),
-- s/2 (when 2 divides s) or s, each of which is at least s/3.

open OMA.S_oeis_a069198

theorem OMA.solution : OMA.R_oeis_a069198_R1.H2 := by
  intro n
  have h : a (n + 3) = step (a (n + 2) + a (n + 1)) := rfl
  rw [h]
  unfold step
  split_ifs with h3 h2
  · obtain ⟨k, hk⟩ := h3
    rw [hk, Nat.mul_div_cancel_left k (by norm_num)]
    omega
  · obtain ⟨k, hk⟩ := h2
    rw [hk, Nat.mul_div_cancel_left k (by norm_num)]
    omega
  · omega
