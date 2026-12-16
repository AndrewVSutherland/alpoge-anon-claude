module
public import P.VojtaSharpForm.JacobianHeightDescent.SizeDimCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Fintype (card)

theorem dependentHlevel (frame : GermDerivationCondition_2) (types : OneMvPolynomialCondition) (submoduleLeSum : OneMatrixCondition)
    (readyInProof : MvPolynomialPolynomialCondition_5) (push : GermMvPolynomialCondition) (addLtCard : SizeDimCondition) : UnivDualConditionCondition := by
  intro integerSimpleLeRfl aevalXDependent aevalXDependent_2 aevalX_2 dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha algebraMapInProof_156
    hlevel hbasis hkill hind hSphereMembership
  obtain ⟨hs, hALeL, hL0Impl, hX, m, hFieldTermLeMul, hMulBound_53⟩ := algebraMapInProof_156
  obtain ⟨h1, h2, h3, h4, h5⟩ := addLtCard a L m X J ha hALeL hX hFieldTermLeMul
  have hJImpl : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) hFieldTermLeMul
  have ready : 𝒢.IntermediateFieldValMaskMaskData a X L 2 :=
    ((((aevalXDependent_2 ℚ 𝒢 a X L).2.2.2.2.2.2 (dimInProof a 9 * L) J ⟨hs, hALeL, hL0Impl, hX, m, hFieldTermLeMul, hMulBound_53⟩).2
      a L (dimInProof a 9 * L) hs hALeL hL0Impl).2.1 2) (by omega)
  obtain ⟨I, P, hI, hdetImpl, transcendentalAlgebraMap_9, hP⟩ :=
    frame aevalXDependent_2 aevalX_2 dependent 𝒢 a X L ι κ β f v u ready hlevel.1 hbasis hkill hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) hlevel.1.1
  obtain ⟨H, hH0, hHInProof_2, hTypesDim⟩ := submoduleLeSum integerSimpleLeRfl aevalXDependent types a X (L + dimInProof a 2)
    (2 * (m + 1) * size (One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) + dimInProof a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval u f) I P ha h3 hlevel.1.1 hX hJImpl (fun l => (hlevel.1.2 l).2)
    hlevel.2 hI hdetImpl hP h4 hSphereMembership
  obtain ⟨p, hp0, hPush_2, hAevalEqEval_2⟩ := push aevalXDependent_2 readyInProof 𝒢 a X L
    (One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2)) (dimInProof a 9 * L) m J β (f ∘ I) H hs hβ hALeL
    (by omega) h1 hX (fun b => (hlevel.1.2 (I b)).1) transcendentalAlgebraMap_9 hH0 hHInProof_2 hTypesDim h5
  exact hMulBound_53 p hp0 hPush_2 hAevalEqEval_2

end Arithmetic.V.SharpForm
