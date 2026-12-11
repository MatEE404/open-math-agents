import OMAReductions.R_oeis_a394782_R1

-- Step oeis-a394782.R1.H1: hypothesis H1 of reduction oeis-a394782.R1
-- Credit: @MatEE404
-- Every element P/d + d of S n (d dividing the primorial P) is at most P + 1, since with P = d * k
-- and d, k at least 1 we have d + k <= d * k + 1.

theorem OMA.solution : OMA.R_oeis_a394782_R1.H1 := by
  intro n x hx
  obtain ⟨_, d, ⟨k, hk⟩, hx'⟩ := hx.1
  have hPpos := primorial_pos (OMA.S_oeis_a394782.pr n)
  rw [hk] at hPpos hx'
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hPpos)
  rw [Nat.mul_div_cancel_left k hd] at hx'
  rw [hx', hk]
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hPpos)
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_lt hd
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk0
  nlinarith [Nat.zero_le (d' * k')]
