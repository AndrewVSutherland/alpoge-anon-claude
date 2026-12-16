module
public import P.DiophantineApplications.BinaryPolynomialValues.MulIdentity
public import P.DiophantineApplications.BinaryPolynomialValues.PowBound

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace AbsPosSubNeZeroTheory
open MvPolynomial

theorem oneLeCard_9 (a : ℝ) (ha : Irrational a) (hdegImpl : (minpoly ℚ a).natDegree = 2)
    (irrationalInProof : IrrationalMinpolyCondition) : ∃ InrInlCondition : ℝ, 0 ≤ InrInlCondition ∧ ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ InrInlCondition * (1 + l * (w + w)) := by
  obtain ⟨InrInlCondition, subfieldInvFun⟩ := irrationalInProof a 1 ha (by rw [hdegImpl])
  have hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ InrInlCondition * (1 + l * (w + w)) := by
    intro s t w l T hw hl hT
    have h := subfieldInvFun s t w l T hw hl hT
    simpa using h
  refine ⟨InrInlCondition, ?_, hR⟩
  have h := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
  simpa using h

theorem absSub (a b κ B u v : ℝ) (hvImpl : v ≤ 2 * B) (hκ : 0 ≤ κ) (hu : |u - a * v| ≤ κ * v) :
    |u - a * v - b| ≤ 2 * κ * B + |b| := by
  have h1 : |u - a * v - b| ≤ |u - a * v| + |b| := abs_sub _ _
  nlinarith

theorem countImpl (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ CsImpl Γ : ℝ) (hk : 2 ≤ k)
    (ha : Irrational a) (hdegImpl : (minpoly ℚ a).natDegree = 2) (sumBound : a' ≠ a) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 4) (lamInProof_90 : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (prodMulDistribHprod : MvPolynomialSupportCondition_2) (irrationalInProof : IrrationalMinpolyCondition) :
    ∃ C : ℝ, ∀ (y B : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → 1 ≤ B →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ CsImpl * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49) →
      (T.card : ℝ) ≤ C * y ^ 42 := by
  obtain ⟨InrInlCondition, hTailInProof_6, hR⟩ := oneLeCard_9 a ha hdegImpl irrationalInProof
  obtain ⟨K, B₀, Cc, hK, hcc⟩ :=
    mulIdentity_587 F k a b a' b' κ CsImpl Γ InrInlCondition hk sumBound hκ hκ₁ lamInProof_90 hsupp htop prodMulDistribHprod hR
  obtain ⟨C₄, hValueNonneg_45⟩ := powBoundInProof_622 (CsImpl / K) 17
  have hByIdentity_214 : 1 ≤ C₄ := by
    obtain ⟨J, -, hJImpl⟩ := hValueNonneg_45 1 le_rfl
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    linarith
  set l₀ : ℝ := max 1 B₀ with hl₀
  set w₀ : ℝ := 2 * κ * l₀ + |b| with hw₀
  have hLeMaxLeftIdentity_33 : 1 ≤ l₀ := le_max_left _ _
  have hIrrational : 0 ≤ w₀ := by positivity
  set A₁ : ℝ := InrInlCondition * (1 + l₀ * (w₀ + w₀))
  set A₂ : ℝ := InrInlCondition * (1 + 2 * K)
  set A₃ : ℝ := 2 * C₄ * max Cc 0
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hSumIdentity_5 : 0 ≤ A₃ := by positivity
  refine ⟨A₁ + A₂ + A₃, fun y B T hy hB hT => ?_⟩
  have hy0 : 0 < y := by linarith
  have hPowEqOneLePow_65 : 1 ≤ y ^ 42 := one_le_pow₀ hy
  have hB0 : 0 < B := by linarith
  by_cases hBs : B < B₀
  · have h1 : (T.card : ℝ) ≤ A₁ := by
      refine hR b (3 * B / 2) w₀ l₀ T hIrrational hLeMaxLeftIdentity_33 fun z hz => ?_
      obtain ⟨h1, h2, h3, -⟩ := hT z hz
      have hs := absSub a b κ B z.1 z.2 h2 hκ.le h3
      have hbasisInl : B ≤ l₀ := le_trans hBs.le (le_max_right _ _)
      refine ⟨by nlinarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  · push Not at hBs
    obtain ⟨J, hJ1, hJ2⟩ := hValueNonneg_45 y hy
    have hPowIdentity_155 : 0 < K * y ^ 32 := by positivity
    have hValuationGt : 0 < K * y ^ 32 / B := by positivity
    have hmainImpl := cardLeAdd_16 T (fun z => (z.1 : ℝ) - a * z.2 - b) (K * y ^ 32 / B)
      (InrInlCondition * (1 + 2 * K * y ^ 32)) (max Cc 0 * y ^ 41) J hValuationGt ?_ ?_ ?_
    · have hJImpl : ((J : ℝ) + 1) ≤ C₄ * y := hJ2
      have hPowEqPowLePowRight_94 : y ^ 32 ≤ y ^ 42 := pow_le_pow_right₀ hy (by norm_num)
      have hQ : 0 ≤ max Cc 0 * y ^ 41 := by positivity
      have e1 : InrInlCondition * (1 + 2 * K * y ^ 32) ≤ A₂ * y ^ 42 := by
        have : 1 + 2 * K * y ^ 32 ≤ (1 + 2 * K) * y ^ 42 := by nlinarith
        calc InrInlCondition * (1 + 2 * K * y ^ 32) ≤ InrInlCondition * ((1 + 2 * K) * y ^ 42) :=
              mul_le_mul_of_nonneg_left this hTailInProof_6
          _ = A₂ * y ^ 42 := by ring
      have e2 : 2 * ((J : ℝ) + 1) * (max Cc 0 * y ^ 41) ≤ A₃ * y ^ 42 := by
        calc 2 * ((J : ℝ) + 1) * (max Cc 0 * y ^ 41) ≤ 2 * (C₄ * y) * (max Cc 0 * y ^ 41) := by
              gcongr
          _ = A₃ * y ^ 42 := by ring
      have e3Impl : 0 ≤ A₁ * y ^ 42 := by positivity
      calc (T.card : ℝ) ≤ InrInlCondition * (1 + 2 * K * y ^ 32) + 2 * ((J : ℝ) + 1) * (max Cc 0 * y ^ 41) := by
            exact_mod_cast hmainImpl
        _ ≤ (A₁ + A₂ + A₃) * y ^ 42 := by nlinarith
    · intro z hz
      obtain ⟨h1, -, -, h4, -⟩ := hT z hz
      have hvImpl : (0 : ℝ) < z.2 := by linarith
      have hCs : 0 ≤ CsImpl * y ^ 49 := le_trans (by positivity) h4
      rw [show K * y ^ 32 / B * 2 ^ (J + 1) = K * y ^ 32 * 2 ^ (J + 1) / B by ring, lt_div_iff₀ hB0]
      have e1 : |(z.1 : ℝ) - a * z.2 - b| * B ≤ CsImpl * y ^ 49 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h4
      have e2 : CsImpl * y ^ 49 = CsImpl / K * y ^ 17 * (K * y ^ 32) := by
        field_simp
      have e3Impl : CsImpl / K * y ^ 17 * (K * y ^ 32) < 2 ^ (J + 1) * (K * y ^ 32) :=
        mul_lt_mul_of_pos_right hJ1 hPowIdentity_155
      linarith
    · refine le_trans (hR b (3 * B / 2) (K * y ^ 32 / B) B _ hValuationGt.le hB fun z hz => ?_) (le_of_eq ?_)
      · rw [Finset.mem_filter] at hz
        obtain ⟨h1, h2, -⟩ := hT z hz.1
        refine ⟨hz.2.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith
      · congr 1
        field_simp
        ring
    · intro σ hσ
      constructor
      · refine le_trans (hcc y B σ 1 _ hy hBs hB hσ (Or.inl rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _
      · refine le_trans (hcc y B σ (-1) _ hy hBs hB hσ (Or.inr rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _

end AbsPosSubNeZeroTheory
end Arithmetic.Deduction.BinaryValues
