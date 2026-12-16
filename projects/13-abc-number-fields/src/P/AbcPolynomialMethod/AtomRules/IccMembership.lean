import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition

namespace Arithmetic.AllDegreesForm
open NumberField

theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem iccMembership_7 {F : Type} [Field F] [NumberField F] {T : FinDecDepRulesData} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (hJImpl : 0 < J) (hV : AdmLogSmallMachineData T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, normFinrank (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have hLeadingCoeffIdentity := (hV.mvPolynomialIffValuation r hr f hf).2
  have hCardIdentity_10 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left hJImpl.le (by linarith)
  have h0 := logNonneg_3 (y r.z f.ϖ)
  exact ⟨div_nonneg h0 hJImpl.le, (div_le_one hJImpl).2 (by linarith)⟩

end Arithmetic.AllDegreesForm
