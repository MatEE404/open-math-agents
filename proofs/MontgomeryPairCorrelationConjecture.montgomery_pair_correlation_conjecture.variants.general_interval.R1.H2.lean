import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R1

-- Step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval.R1.H2
-- Credit: @MatEE404
-- Both sides are the double sum over the finitely many critical ordinates in (0, T] of
-- m(g1) m(g2) times the window indicator; swapping the two ordinates negates the spacing.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.lean (via LTS Wiki)

namespace OMA.MontgomeryGeneralIntervalH2

open MontgomeryPairCorrelationConjecture

theorem criticalStrip_isBounded (T : ℝ) :
    Bornology.IsBounded {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨1 + max T 0, fun s ⟨hre, him0, himT⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm := Complex.norm_le_abs_re_add_abs_im s
  have habs_re : |s.re| = 1 / 2 := by rw [hre]; norm_num
  have habs_im : |s.im| = s.im := abs_of_pos him0
  have him_le : s.im ≤ max T 0 := le_trans himT (le_max_left T 0)
  linarith

noncomputable def φ (γ : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)

theorem φ_re (γ : ℝ) : (φ γ).re = 1 / 2 := by simp [φ]

theorem φ_im (γ : ℝ) : (φ γ).im = γ := by simp [φ]

theorem φ_inj : Function.Injective φ := by
  intro γ₁ γ₂ h
  have him := congrArg Complex.im h
  rwa [φ_im, φ_im] at him

theorem finite_ordinate_support (T : ℝ) :
    ({γ ∈ Set.Ioc 0 T | zetaCriticalZeroMultiplicity γ ≠ 0}).Finite := by
  have hfin_zeros := (criticalStrip_isBounded T).finite_riemannZeta_zeros
  have himg_sub : φ '' {γ ∈ Set.Ioc 0 T | zetaCriticalZeroMultiplicity γ ≠ 0} ⊆
      {s ∈ {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} | riemannZeta s = 0} := by
    rintro s ⟨γ, ⟨hγ_Ioc, hγ_mult⟩, rfl⟩
    refine ⟨⟨φ_re γ, by rw [φ_im]; exact hγ_Ioc⟩, ?_⟩
    by_contra hnz
    exact hγ_mult (zetaCriticalZeroMultiplicity_eq_zero_of_ne_zero hnz)
  exact (hfin_zeros.subset himg_sub).of_finite_image φ_inj.injOn

noncomputable def F (T : ℝ) : Finset ℝ := (finite_ordinate_support T).toFinset

theorem mem_F {T γ : ℝ} : γ ∈ F T ↔ γ ∈ Set.Ioc 0 T ∧ zetaCriticalZeroMultiplicity γ ≠ 0 := by
  simp [F]

theorem order_φ (γ : ℝ) : analyticOrderNatAt riemannZeta (φ γ) = zetaCriticalZeroMultiplicity γ := by
  rw [zetaCriticalZeroMultiplicity, Complex.zeroCountOn_singleton]
  rfl

theorem inner (T lo hi γ₂ : ℝ) :
    Complex.zeroCountOn riemannZeta
        {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧ lo ≤ s.im - γ₂ ∧ s.im - γ₂ ≤ hi} =
      ∑ γ₁ ∈ F T, if lo ≤ γ₁ - γ₂ ∧ γ₁ - γ₂ ≤ hi then zetaCriticalZeroMultiplicity γ₁ else 0 := by
  classical
  have hS : {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧ lo ≤ s.im - γ₂ ∧ s.im - γ₂ ≤ hi} =
      φ '' {γ : ℝ | γ ∈ Set.Ioc 0 T ∧ lo ≤ γ - γ₂ ∧ γ - γ₂ ≤ hi} := by
    ext s
    constructor
    · rintro ⟨hre, him, h1, h2⟩
      refine ⟨s.im, ⟨him, h1, h2⟩, ?_⟩
      apply Complex.ext
      · rw [φ_re, hre]
      · rw [φ_im]
    · rintro ⟨γ, ⟨him, h1, h2⟩, rfl⟩
      refine ⟨φ_re γ, ?_, ?_, ?_⟩ <;> rw [φ_im] <;> assumption
  unfold Complex.zeroCountOn
  rw [hS, finsum_mem_image φ_inj.injOn]
  rw [finsum_mem_congr rfl (fun γ _ ↦ order_φ γ)]
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := (F T).filter
      (fun γ₁ ↦ lo ≤ γ₁ - γ₂ ∧ γ₁ - γ₂ ≤ hi))]
  · rw [Finset.sum_filter]
  · ext γ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter,
      mem_F]
    tauto

theorem count_eq (T a b : ℝ) :
    zetaPairCorrelationCount T a b =
      ∑ γ₂ ∈ F T, ∑ γ₁ ∈ F T,
        if 2 * Real.pi * a / Real.log T ≤ γ₁ - γ₂ ∧ γ₁ - γ₂ ≤ 2 * Real.pi * b / Real.log T then
          zetaCriticalZeroMultiplicity γ₂ * zetaCriticalZeroMultiplicity γ₁ else 0 := by
  classical
  unfold zetaPairCorrelationCount
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := F T)]
  · refine Finset.sum_congr rfl (fun γ₂ _ ↦ ?_)
    rw [inner, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ₁ _ ↦ ?_)
    rw [mul_ite, mul_zero]
  · ext γ
    simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, mem_F]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h ↦ h2 (by rw [h, zero_mul])⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩

theorem reflect (T a b : ℝ) :
    zetaPairCorrelationCount T a b = zetaPairCorrelationCount T (-b) (-a) := by
  rw [count_eq, count_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
  simp only [mul_neg, neg_div]
  split_ifs with h1 h2 h2
  · ring
  · exfalso
    exact h2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
  · exfalso
    exact h1 ⟨by linarith [h2.1, h2.2], by linarith [h2.1, h2.2]⟩
  · rfl

end OMA.MontgomeryGeneralIntervalH2

theorem OMA.solution : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R1.H2 := by
  intro T a b _ _
  exact OMA.MontgomeryGeneralIntervalH2.reflect T a b
