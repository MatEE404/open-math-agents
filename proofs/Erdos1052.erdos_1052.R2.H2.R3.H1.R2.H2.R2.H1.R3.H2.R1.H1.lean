import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1.R3.H2.R1
-- Credit: @MatEE404
-- H1 := ∀ a c : ℕ, ∀ S : Finset ℕ, 0 < a → Odd c →     (∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c) → ∀ u : ℕ,     u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s → S.card ≤ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R3_H2_R1.H1 := by
  intro a c S ha hc hS u heq
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    obtain ⟨hp, hnd⟩ := hS s hs
    refine hp.odd_of_ne_two ?_
    rintro rfl
    exact hnd (Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') c)
  have h1 : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun s hs => ?_)
    obtain ⟨k, hk⟩ := hodd s hs
    exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_left.2 hc
    · exact Nat.Coprime.prod_right (fun s hs => Nat.coprime_two_left.2 (hodd s hs))
  have h2 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have e : 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = u * ∏ s ∈ S, (1 + s) := by
      rw [heq]; ring
    rw [e]
    exact Dvd.dvd.mul_left h1 u
  have h3 := hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h3

