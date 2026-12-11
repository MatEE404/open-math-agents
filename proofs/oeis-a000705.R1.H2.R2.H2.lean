import OMAReductions.R_oeis_a000705_R1_H2_R2
import Mathlib

-- Step oeis-a000705.R1.H2.R2.H2: hypothesis H2 of reduction oeis-a000705.R1.H2.R2
-- Credit: @MatEE404
-- Rational exponent eps = r/s: p^r * a^s = (a+1)^s with a, a+1 coprime forces a = 1 and then p = 2;
-- the same holds for q, so p = q, a contradiction.

namespace OMA.N1_a000705_rational

lemma nat_core {p a r s : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hs : s ≠ 0)
    (h : p ^ r * a ^ s = (a + 1) ^ s) : p = 2 := by
  have hcop0 : Nat.Coprime a (a + 1) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_one_right a
  have hcop : Nat.Coprime (a ^ s) ((a + 1) ^ s) := Nat.Coprime.pow s s hcop0
  have hdvd : a ^ s ∣ (a + 1) ^ s := ⟨p ^ r, by rw [← h, Nat.mul_comm]⟩
  have h1 : a ^ s = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
  have ha1 : a = 1 := by
    rcases Nat.pow_eq_one.mp h1 with h | h
    · exact h
    · exact absurd h hs
  subst ha1
  have h2 : p ^ r = 2 ^ s := by simpa using h
  have hp2 : p ∣ 2 ^ s := by
    rw [← h2]
    exact dvd_pow_self p hr
  have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow hp2
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2'

lemma real_core {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (t : ℚ) (ht : 0 < t)
    (h : (p : ℝ) ^ (t : ℝ) = ((a : ℝ) + 1) / (a : ℝ)) : p = 2 := by
  have hnum : 0 < t.num := Rat.num_pos.mpr ht
  obtain ⟨r, hr⟩ : ∃ r : ℕ, t.num = (r : ℤ) := ⟨t.num.toNat, (Int.toNat_of_nonneg hnum.le).symm⟩
  have hr0 : r ≠ 0 := by
    have h' : (0 : ℤ) < (r : ℤ) := hr ▸ hnum
    omega
  have hq : t * (t.den : ℚ) = (r : ℚ) := by
    rw [Rat.mul_den_eq_num, hr]
    all_goals push_cast
    all_goals rfl
  have hts : (t : ℝ) * (t.den : ℝ) = (r : ℝ) := by
    exact_mod_cast hq
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have key : (p : ℝ) ^ r = (((a : ℝ) + 1) / (a : ℝ)) ^ t.den := by
    rw [← h, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0, hts]
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have key2 : ((p ^ r * a ^ t.den : ℕ) : ℝ) = (((a + 1) ^ t.den : ℕ) : ℝ) := by
    push_cast
    rw [key, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ ha0)]
  have key3 : p ^ r * a ^ t.den = (a + 1) ^ t.den := by exact_mod_cast key2
  exact nat_core hp hr0 t.den_nz key3

end OMA.N1_a000705_rational

theorem OMA.solution : OMA.R_oeis_a000705_R1_H2_R2.H2 := by
  intro p q a b hp hq hpq ha hb ε hε _ hrat hpa hqb
  have hmem : ε ∈ Set.range ((↑) : ℚ → ℝ) := by
    by_contra hne
    exact hrat hne
  obtain ⟨t, rfl⟩ := hmem
  have ht : (0 : ℚ) < t := by exact_mod_cast hε
  have h1 := OMA.N1_a000705_rational.real_core hp ha t ht hpa
  have h2 := OMA.N1_a000705_rational.real_core hq hb t ht hqb
  exact hpq (h1.trans h2.symm)
