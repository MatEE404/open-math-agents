import OMAReductions.R_oeis_a030547_R1

-- Step oeis-a030547.R1.H1: hypothesis H1 of reduction oeis-a030547.R1
-- Credit: @MatEE404
-- H1 := (∀ n : ℕ, 1 ≤ n → n < 196 → reachesPalindrome n)
-- Certificate: a structural digit function equal to Nat.digits; every seed below 196 reaches a palindrome within 24 steps.

section P1RTA

def p1_dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: p1_dg f (n / 10)

theorem p1_dg_eq : ∀ f n : ℕ, n ≤ f → p1_dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [p1_dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [p1_dg]
    · rw [p1_dg, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0),
        ih (n / 10) (by omega)]

def p1_step (n : ℕ) : ℕ := n + Nat.ofDigits 10 (p1_dg n n).reverse

def p1_it : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => p1_it k (p1_step n)

theorem p1_it_eq : ∀ k n : ℕ, OMA.S_oeis_a030547.iterate k n = p1_it k n := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    have hs : OMA.S_oeis_a030547.reverseThenAdd n = p1_step n := by
      simp only [OMA.S_oeis_a030547.reverseThenAdd, OMA.S_oeis_a030547.reverseDigits, p1_step,
        p1_dg_eq n n le_rfl]
    show OMA.S_oeis_a030547.iterate k (OMA.S_oeis_a030547.reverseThenAdd n) = p1_it k (p1_step n)
    rw [hs, ih]

def p1_pal (m : ℕ) : Bool := p1_dg m m == (p1_dg m m).reverse

def p1_chk (n : ℕ) : Bool := (List.range 30).any (fun k => p1_pal (p1_it k n))

theorem p1_chk_sound (n : ℕ) (h : p1_chk n = true) : OMA.S_oeis_a030547.reachesPalindrome n := by
  simp only [p1_chk, List.any_eq_true] at h
  obtain ⟨k, _, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [OMA.S_oeis_a030547.isDecimalPalindrome, p1_it_eq, ← p1_dg_eq _ _ le_rfl]
  simpa [p1_pal] using hk

theorem p1_cert : ∀ n < 196, 1 ≤ n → p1_chk n = true := by
  decide +kernel

end P1RTA

theorem OMA.solution : OMA.R_oeis_a030547_R1.H1 := by
  intro n h1 h2
  exact p1_chk_sound n (p1_cert n h2 h1)
