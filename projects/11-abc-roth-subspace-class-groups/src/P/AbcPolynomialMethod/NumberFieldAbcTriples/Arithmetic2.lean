import P.AbcPolynomialMethod.CurveHouseBounds.Factorial
import P.AbcPolynomialMethod.CurveEquationsModP.Curves
import P.AbcPolynomialMethod.CurveEquationsModP.LamOneLe
import P.AbcPolynomialMethod.CurveEquationsModP.HdimLeCore
import P.AbcPolynomialMethod.NumberFieldAbcTriples.ExplicitBounds
import P.AbcPolynomialMethod.PowerBasisCoordinates.Arithmetic
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import P.NumberFieldHouses.EffectiveCurveHeights.DefsLam
import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialTotalDegreeCondition

noncomputable section

namespace ExplicitBounds.CurvesImpl

open Arithmetic Arithmetic.D

theorem formMonic {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hF : NumberFieldFinrankCondition_117 continuousGtFderiv) (hA : PrimeMvPolynomialCondition_30)
    (hP : PrimeWittVectorCondition_28) {a N d J₀ Q : ℕ}
    (hO : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 (explicitBoundsCurves_2 a N d) J₀ Q) :
    NumberFieldFinrankCondition_14 a N d ((continuousGtFderiv a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  obtain ⟨J, matrixSubmoduleZMod, m0, z, realInProof_74, M, hJ0Impl, isCoprimeIdeal_4, inlInProof_57, hz, hρ, hnx, hγ, hM0Impl, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst (lt_of_not_ge hlt)
  obtain ⟨p, _, σ, hPDvdM, hkp, -, hvImpl⟩ := hO F hd J z (mvPolynomialInProof_122 matrixSubmoduleZMod m0) (fun _ => 0)
    (fun _ => explicitBoundsCurves a N + 1) (fun l => realInProof_74 * explicitBoundsCurves_3 a l)
    (fun _ => d * explicitBoundsCurves a N * realInProof_74) M hJ0Impl isCoprimeIdeal_4 hz hρ
    (fun _ _ => ⟨(D.addBound_85 a N).trans
      (D.unfoldZeroLeLe a N d), hnx, by positivity, hγ⟩) hM0Impl hMk
  have hk : explicitBoundsCurves_4 a N < p :=
    (D.unfoldZeroLeLe a N d).trans_lt hkp
  obtain ⟨TwoFamGenSymData, differentiableAtInProof_33, hNeInProof⟩ := hP a N d (explicitBoundsCurves_2 a N d) p σ matrixSubmoduleZMod m0 z realInProof_74 inlInProof_57
    (D.mulBoundInProof_61 a N d) fun i => by
      obtain ⟨α', β', mvPolynomialInProof_1020, hSubMemIdeal, algebraMapInProof_152, h01Impl, hxz, hx, hm, logHeightLeFinrank⟩ := hp p (σ i) hPDvdM hkp
      exact hA a N p hk (matrixSubmoduleZMod.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β'
        mvPolynomialInProof_1020 hSubMemIdeal algebraMapInProof_152 h01Impl hxz hx hm logHeightLeFinrank
  exact hNeInProof (hvImpl TwoFamGenSymData differentiableAtInProof_33)

def blockSizeInProof_9 (B blockSizeImpl : ℕ → ℕ) (continuousGtFderiv : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  continuousGtFderiv a N d * (B (blockSizeImpl (explicitBoundsCurves_2 a N d)) +
    (B (blockSizeImpl (explicitBoundsCurves_2 a N d)) + 1) * blockSizeImpl (explicitBoundsCurves_2 a N d) + 1)

theorem blockSizeInProof_2 {B blockSizeImpl : ℕ → ℕ} {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hB : CardCondition_5 B)
    (hO : BlockSizeCardCondition blockSizeImpl)
    (hF : NumberFieldFinrankCondition_117 continuousGtFderiv) (hA : PrimeMvPolynomialCondition_30) (hP : PrimeWittVectorCondition_28) :
    ArithmeticCondition_5 (blockSizeInProof_9 B blockSizeImpl continuousGtFderiv) := by
  intro a N d
  have h5 := D.leTransLe_2 a N d
  have lamInProof_92 := D.mulBoundInProof_32 a N d
  generalize hk : explicitBoundsCurves_2 a N d = k at h5 lamInProof_92
  have hkkImpl : k ≤ blockSizeImpl k := le_trans (by nlinarith) (hO.1 k)
  have hc : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 k (B (blockSizeImpl k)) ((B (blockSizeImpl k) + 1) * blockSizeImpl k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by simp; omega) (by simp; omega) (by omega) (by norm_num)
      (by omega) (by omega)
      (hB _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by norm_num) (by omega)
        (by omega))
  subst hk
  exact formMonic hF hA hP hc

theorem submoduleMono_2 : PrimeMvPolynomialCondition_30 :=
  lamOneLe curvesInProof_3

def blockSizeFactorial (isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  blockSizeInProof_9 explicitBounds_48 DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 (factorialInProof_104 isAdicCompleteIdeal)

def arithmeticInProof_188 : ℕ → ℕ → ℕ → ℕ := blockSizeFactorial arithmeticInProof_37

theorem arithmeticCondition_38 : ArithmeticCondition_5 arithmeticInProof_188 :=
  blockSizeInProof_2 cardCondition_19 DiscrNeZeroZsmulEqMulTheory.arithmeticInProof_72 factorialInProof_152
    submoduleMono_2 hdimLeCore_2

theorem rangeInProof_3 : ArithmeticCondition_12 :=
  fun a N d => ⟨_, arithmeticCondition_38 a N d⟩

end ExplicitBounds.CurvesImpl
