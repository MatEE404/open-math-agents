import OMAStatements.S_oeis_a308344
import Mathlib

-- Problem: A308344: a(n) = (A001359(n+1)^2 - 1)/24, where A001359 = lesser of twin primes; or: pentagonal numbers (A000326) whose indices are twin ran
-- Upstream: formal-conjectures statements/oeis-a308344.lean:0 (declaration OMA.S_oeis_a308344.main)
-- Credit: @MatEE404 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A308344Proof
open OMA.S_oeis_a308344

instance decLTP : DecidablePred IsLesserTwinPrime :=
  fun p => inferInstanceAs (Decidable (p.Prime ∧ (p + 2).Prime))
instance decTR : DecidablePred IsTwinRank :=
  fun m => inferInstanceAs (Decidable (1 ≤ m ∧ (6 * m - 1).Prime ∧ (6 * m + 1).Prime))

lemma np3 {n : ℕ} (h3 : n % 3 = 0) (hn : 3 < n) : ¬ n.Prime := by
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h3)
  omega

lemma np2 {n : ℕ} (h2 : n % 2 = 0) (hn : 2 < n) : ¬ n.Prime := by
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h2)
  omega

lemma ltp_cases {p : ℕ} (h : IsLesserTwinPrime p) : p = 3 ∨ ∃ k, 1 ≤ k ∧ p + 1 = 6 * k := by
  obtain ⟨hp, hp2⟩ := h
  by_cases h3 : p = 3
  · exact Or.inl h3
  right
  have hge := hp.two_le
  have hne2 : p ≠ 2 := by
    rintro rfl
    exact np2 (n := 2 + 2) (by norm_num) (by norm_num) hp2
  have h2 : p % 2 ≠ 0 := fun hd => by
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hd)
    omega
  have h3' : p % 3 ≠ 0 := fun hd => by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hd)
    omega
  have h3'' : (p + 2) % 3 ≠ 0 := fun hd => by
    have := hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hd)
    omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ p = 6 * q + r :=
    ⟨p / 6, p % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod p 6).symm⟩
  have hr5 : r = 5 := by interval_cases r <;> omega
  subst hr5
  exact ⟨q + 1, by omega, by omega⟩

lemma ltp_six (k : ℕ) (hk : 1 ≤ k) : IsLesserTwinPrime (6 * k - 1) ↔ IsTwinRank k := by
  unfold IsLesserTwinPrime IsTwinRank
  have e : 6 * k - 1 + 2 = 6 * k + 1 := by omega
  rw [e]
  constructor
  · rintro ⟨a, b⟩; exact ⟨hk, a, b⟩
  · rintro ⟨_, a, b⟩; exact ⟨a, b⟩

lemma count_six (p : ℕ → Prop) [DecidablePred p] (x : ℕ) :
    Nat.count p (x + 6) = Nat.count p x + (if p x then 1 else 0) + (if p (x + 1) then 1 else 0)
      + (if p (x + 2) then 1 else 0) + (if p (x + 3) then 1 else 0)
      + (if p (x + 4) then 1 else 0) + (if p (x + 5) then 1 else 0) := by
  rw [show x + 6 = x + 5 + 1 from rfl, Nat.count_succ, show x + 5 = x + 4 + 1 from rfl,
    Nat.count_succ, show x + 4 = x + 3 + 1 from rfl, Nat.count_succ,
    show x + 3 = x + 2 + 1 from rfl, Nat.count_succ, show x + 2 = x + 1 + 1 from rfl,
    Nat.count_succ, Nat.count_succ]

lemma count_ltp (k : ℕ) (hk : 1 ≤ k) :
    Nat.count IsLesserTwinPrime (6 * k - 1) = Nat.count IsTwinRank k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have e : 6 * (k + 1) - 1 = (6 * k - 1) + 6 := by omega
    rw [e, count_six, ih, Nat.count_succ IsTwinRank k]
    have h1 : ¬ IsLesserTwinPrime (6 * k - 1 + 1) := fun h => np2 (by omega) (by omega) h.1
    have h2 : ¬ IsLesserTwinPrime (6 * k - 1 + 2) := fun h => np3 (by omega) (by omega) h.2
    have h3 : ¬ IsLesserTwinPrime (6 * k - 1 + 3) := fun h => np2 (by omega) (by omega) h.1
    have h4 : ¬ IsLesserTwinPrime (6 * k - 1 + 4) := fun h => np3 (by omega) (by omega) h.1
    have h5 : ¬ IsLesserTwinPrime (6 * k - 1 + 5) := fun h => np2 (by omega) (by omega) h.1
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    by_cases ht : IsTwinRank k
    · rw [if_pos ((ltp_six k hk).2 ht), if_pos ht]
    · rw [if_neg (fun h => ht ((ltp_six k hk).1 h)), if_neg ht]

end A308344Proof

open A308344Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a308344.main := by
  intro n hn
  unfold OMA.S_oeis_a308344.A001359 OMA.S_oeis_a308344.A002822
  rw [show n + 1 - 1 = n by omega]
  by_cases hm : Nat.nth OMA.S_oeis_a308344.IsTwinRank (n - 1) = 0
  · rw [hm]
    have hL : Nat.nth OMA.S_oeis_a308344.IsLesserTwinPrime n = 0 := by
      by_contra hP
      have hmem := Nat.nth_mem_of_ne_zero hP
      have hcnt : Nat.count OMA.S_oeis_a308344.IsLesserTwinPrime
          (Nat.nth OMA.S_oeis_a308344.IsLesserTwinPrime n) = n :=
        Nat.count_nth (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hP hf)
      rcases ltp_cases hmem with h3 | ⟨k, hk, hk6⟩
      · rw [h3] at hcnt
        have : Nat.count OMA.S_oeis_a308344.IsLesserTwinPrime 3 = 0 := by decide
        omega
      · have e : Nat.nth OMA.S_oeis_a308344.IsLesserTwinPrime n = 6 * k - 1 := by omega
        rw [e, count_ltp k hk] at hcnt
        rw [e] at hmem
        have htr : OMA.S_oeis_a308344.IsTwinRank k := (ltp_six k hk).1 hmem
        have hc := Nat.nth_count htr
        rw [show Nat.count OMA.S_oeis_a308344.IsTwinRank k = n - 1 by omega] at hc
        rw [hc] at hm
        omega
    rw [hL]
    simp [OMA.S_oeis_a308344.A000326]
  · have htr := Nat.nth_mem_of_ne_zero hm
    have hcnt : Nat.count OMA.S_oeis_a308344.IsTwinRank
        (Nat.nth OMA.S_oeis_a308344.IsTwinRank (n - 1)) = n - 1 :=
      Nat.count_nth (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hm hf)
    obtain ⟨m, hmd⟩ : ∃ m, Nat.nth OMA.S_oeis_a308344.IsTwinRank (n - 1) = m := ⟨_, rfl⟩
    rw [hmd] at htr hcnt ⊢
    have hm1 : 1 ≤ m := htr.1
    have hP := (ltp_six m hm1).2 htr
    have hc := count_ltp m hm1
    rw [hcnt, show n - 1 + 1 = n by omega] at hc
    have hn' := Nat.nth_count hP
    rw [hc] at hn'
    rw [hn']
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    unfold OMA.S_oeis_a308344.A000326
    have e1 : 6 * (j + 1) - 1 = 6 * j + 5 := by omega
    have e2 : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
    have hsq : (6 * j + 5) ^ 2 = 12 * ((j + 1) * (3 * j + 2)) + 1 := by ring
    rw [e1, e2, hsq, Nat.add_sub_cancel, show (24 : ℕ) = 12 * 2 by norm_num,
      Nat.mul_div_mul_left _ _ (by norm_num : 0 < 12)]
