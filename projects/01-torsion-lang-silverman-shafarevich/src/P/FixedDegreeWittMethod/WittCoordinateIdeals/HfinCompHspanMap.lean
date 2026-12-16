import P.FixedDegreeWittMethod.WittCoordinateIdeals.PrimeCharPCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps

theorem hfinCompHspanMap : PrimeCharPCondition_59 → PrimeCharPCondition_43 → PrimeCharPCondition_62 → PrimeCharPCondition_65 →
    PrimeCharPCondition_60 → ArithmeticFixedDegreeCondition_2 := by
  intro hG hfinComp hPeriodPair hfinComp_2 hSE hSLImpl locInProof_62 hGNotMemIdeal p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ hBLtP hB hQ spacesInProof hspanImpl finrankLog_3 hidx htwImpl
  obtain ⟨G, h1, h2, h3, h4⟩ := hG locInProof_62 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ finrankLog_3 hidx
  rw [h1 ν]
  refine hSE hSLImpl p m c d K S ι κ η ν w 𝔅 k G hspanImpl ?_ h4
  refine hfinComp_2 hPeriodPair hGNotMemIdeal p m B d K _ ι (submoduleMvPolynomial_8 𝔅) G hBLtP hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine hfinComp p m B T K _ ι κ Q (Pt.map C x) (matrixWittVector_5 p m S ι κ) a k I ha spacesInProof htwImpl e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (submoduleMvPolynomial_8 𝔅).zero_mem)

end Arithmetic.FixedDegree
