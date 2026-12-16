import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial
import P.PureShimuraBounds.ZariskiClosureBounds.DenPosTransposeAdd
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds.SizeBounds.OptMemAlgebraicClosureIffTheory
open PureShimura Matrix PureShimura.InvariantKernel
open PureShimura.W (DenMatrixCondition)

theorem den {R m n : ℕ} (b : PureShimuraBounds.ContainsSpecialLinearImpl R) {s : Matrix (Fin m) (Fin n) ℚ} (h : (subringInProof_5 s).p R) : DenMatrixCondition (A 2 R) s :=
  (W.idealMvPowerSeries.den K.ForAllDataInProof.denIsIntegral (subringIffSubalgebra.1 h)).imp fun _ u => ⟨u.1, u.2.1.trans ((K.containsSpecialLinearIntermediate b _).trans (K.P.rBound_3 1 _)), u.2.2⟩
theorem submoduleCardGtLe {R : ℕ} (b : PureShimuraBounds.ContainsSpecialLinearImpl R) {D : Dt} (s : MatrixDerivationCondition D.L R) {y v : MatrixMvPolynomialCondition D.n ℝ} (h : MvPolynomialMatrixCondition ℝ R y) (h' : MvPolynomialMatrixCondition ℝ R v) : instValuationSubringMax D y v ≤ A 2 R := by
  have : K.submoduleInProof_25 (K.cardGt b) D.L 0 := ⟨s⟩
  have : K.CsImpl ℝ (K.cardGt b) y 0 := ⟨h⟩
  have : K.CsImpl ℝ (K.cardGt b) v 0 := ⟨h'⟩
  have a : IsAlgebraicSubringCondition (A 1 R) (instValuationSubringMax D y v) := AckLeAckLtAckRightTheory.subringMono (K.integralBound (K := ℝ) (K.cardGt b) 99 (b := instValuationSubringMax D y v) (by decide) ()) (K.cardGtMvPolynomial b 99)
  have := (K.ForAllDataInProof.denIsIntegral _ _ (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 Complex.ofRealHom a)).1
  rw [Complex.ofRealHom_eq_coe, Complex.norm_real] at this
  exact ((Real.le_norm_self _).trans this).trans (by exact_mod_cast lt_ack_right 6 (A 1 R))
variable [Sc]
theorem matrixGtSingle (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_7 ((subringInProof_5 D).depGt (Za y)) 4 subringInProof_5 fun K : ℕ => ∀ i, instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt (Pi.single i 1))) ≤ K :=
  .langSilvermanConjectureArithmetic (j := 2) (let ⟨K, h⟩ := (Set.finite_range fun i => instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt (Pi.single i 1)))).bddAbove
    (exists_nat_ge K).imp fun _ k i => (h ⟨i, rfl⟩).trans k) fun R b s => ⟨_, le_refl (A 2 R), fun i => submoduleCardGtLe b (submoduleIff_6.1 s.1).2.1 (isAlgebraicInProof_13.1 s.2)
      fun j => (Rat.cast_intCast (α := ℝ) _).symm.subst (motive := IsAlgebraicSubringCondition R) (AckLeAckLtAckRightTheory.subringInProof_14 (c := Pi.single (M := fun _ => ℤ) i 1 j.1) (by
        have := K.P.starIdentity b (k := 1)
        rw [Pi.single_apply]; split_ifs <;> simp [this]) (K.P.starIdentity b))⟩

end PureShimuraBounds.SizeBounds.OptMemAlgebraicClosureIffTheory
