import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import P.AbcPolynomialMethod.VanishingRuleSystems.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

theorem leAddLeftLe (a N : ℕ) : 5 ≤ ExplicitBounds.CurvesImpl.explicitBoundsCurves_4 a N := Nat.le_add_left 5 _

theorem addBound_85 (a N : ℕ) : ExplicitBounds.CurvesImpl.explicitBoundsCurves a N + 1 ≤ ExplicitBounds.CurvesImpl.explicitBoundsCurves_4 a N := by
  unfold ExplicitBounds.CurvesImpl.explicitBoundsCurves_4
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem unfoldZeroLeLe (a N d : ℕ) : ExplicitBounds.CurvesImpl.explicitBoundsCurves_4 a N ≤ ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d := by
  unfold ExplicitBounds.CurvesImpl.explicitBoundsCurves_2
  nlinarith [Nat.zero_le (ExplicitBounds.CurvesImpl.explicitBoundsCurves_4 a N)]

theorem mulBoundInProof_61 (a N d : ℕ) : 2 * d * ExplicitBounds.CurvesImpl.explicitBoundsCurves_4 a N ≤ ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d := by
  unfold ExplicitBounds.CurvesImpl.explicitBoundsCurves_2
  nlinarith [Nat.zero_le (ExplicitBounds.CurvesImpl.explicitBoundsCurves_4 a N)]

theorem mulBoundInProof_32 (a N d : ℕ) : 5 * d ≤ ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d := by
  have := leAddLeftLe a N
  unfold ExplicitBounds.CurvesImpl.explicitBoundsCurves_2
  nlinarith

theorem leTransLe_2 (a N d : ℕ) : 5 ≤ ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d := le_trans (leAddLeftLe a N) (unfoldZeroLeLe a N d)

theorem formMonic {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hF : ExplicitBounds.CurvesImpl.NumberFieldFinrankCondition_117 continuousGtFderiv) (hA : ExplicitBounds.CurvesImpl.PrimeMvPolynomialCondition_30) (hP : ExplicitBounds.CurvesImpl.PrimeWittVectorCondition_28) {a N d J₀ Q : ℕ}
    (hO : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 (ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d) J₀ Q) :
    NumberFieldFinrankCondition_14 a N d ((continuousGtFderiv a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, matrixSubmoduleZMod, m0, z, realInProof_74, M, hJ0Impl, isCoprimeIdeal_4, inlInProof_57, hz, hρ, hnx, hγ, hM0Impl, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, hPDvdM, hkp, -, hvImpl⟩ := hO F hd J z (ExplicitBounds.CurvesImpl.mvPolynomialInProof_122 matrixSubmoduleZMod m0) (fun _ => 0) (fun _ => ExplicitBounds.CurvesImpl.explicitBoundsCurves a N + 1)
    (fun l => realInProof_74 * ExplicitBounds.CurvesImpl.explicitBoundsCurves_3 a l) (fun _ => d * ExplicitBounds.CurvesImpl.explicitBoundsCurves a N * realInProof_74) M hJ0Impl isCoprimeIdeal_4 hz hρ
    (fun j _ => ⟨le_trans (addBound_85 a N) (unfoldZeroLeLe a N d), hnx, by positivity, hγ⟩)
    hM0Impl hMk
  have hk : ExplicitBounds.CurvesImpl.explicitBoundsCurves_4 a N < p := lt_of_le_of_lt (unfoldZeroLeLe a N d) hkp
  obtain ⟨TwoFamGenSymData, differentiableAtInProof_33, hNeInProof⟩ := hP a N d (ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d) p σ matrixSubmoduleZMod m0 z realInProof_74 inlInProof_57 (mulBoundInProof_61 a N d) fun i => by
    obtain ⟨α', β', mvPolynomialInProof_1020, hSubMemIdeal, algebraMapInProof_152, h01Impl, hxz, hx, hm, logHeightLeFinrank⟩ := hp p (σ i) hPDvdM hkp
    exact hA a N p hk (matrixSubmoduleZMod.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' mvPolynomialInProof_1020 hSubMemIdeal algebraMapInProof_152 h01Impl hxz hx hm logHeightLeFinrank
  exact hNeInProof (hvImpl TwoFamGenSymData differentiableAtInProof_33)

end Arithmetic.D

namespace Arithmetic.D

def MvPolynomialTotalDegreeCondition_5 (B blockSizeImpl : ℕ → ℕ) (continuousGtFderiv : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  continuousGtFderiv a N d * (B (blockSizeImpl (ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d)) + (B (blockSizeImpl (ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d)) + 1) * blockSizeImpl (ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d) + 1)

theorem blockSizeInProof_2 {B blockSizeImpl : ℕ → ℕ} {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hB : CardCondition_5 B) (hO : BlockSizeCardCondition blockSizeImpl)
    (hF : ExplicitBounds.CurvesImpl.NumberFieldFinrankCondition_117 continuousGtFderiv) (hA : ExplicitBounds.CurvesImpl.PrimeMvPolynomialCondition_30) (hP : ExplicitBounds.CurvesImpl.PrimeWittVectorCondition_28) : ArithmeticCondition_5 (MvPolynomialTotalDegreeCondition_5 B blockSizeImpl continuousGtFderiv) := by
  intro a N d
  have h5 := leTransLe_2 a N d
  have lamInProof_92 := mulBoundInProof_32 a N d
  generalize hk : ExplicitBounds.CurvesImpl.explicitBoundsCurves_2 a N d = k at h5 lamInProof_92
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSizeImpl k := le_trans (by nlinarith) hs
  have hc : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 k (B (blockSizeImpl k)) ((B (blockSizeImpl k) + 1) * blockSizeImpl k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact formMonic hF hA hP hc

end Arithmetic.D
