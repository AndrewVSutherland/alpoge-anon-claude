import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa39
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa29
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
variable {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 : ℕ → ℕ}

def ComputableCondition_28 : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa30 (kappa29 B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2)

theorem computableInProof_6 : Computable arithmeticRoth_21 :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    coeffMemW (coeffMemW (computableGtPow (computableGtC 4) Computable.id) Computable.id) (coeffIdentity Computable.id (computableGtC 1))

theorem computableGtComputable
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableInProof_143 : Computable naturalInProof_49)
    (hH : NumberFieldFinrankCondition_25 IsUnitSubmonoidCondition) (hG : ArithmeticRothCondition_7) (hE : ComputableConditionArithmeticRoth)
    (h1 : NumberFieldFinitePlaceCondition_6) (h3 : NumberFieldFinrankCondition_31 C₃) (he : NumberFieldFinrankCondition_38 finitePlace_24) (hcb :
        MatrixMatrixCondition_4) (hdm : AbsoluteValueMatrixCondition_4)
    (hdu : AbsoluteValueMaxCondition_2) (hw : NumberFieldLinearIndependent) (h7 : NumberFieldFinrankCondition_32 C₇) (hrh :
        NumberFieldSubmoduleCondition_2) (hn : NumberFieldSubmoduleCondition_4)
    (hs : NumberFieldFinrankCondition_47 Cₛ) (hp : NumberFieldFinrankCondition_41 naturalInProof_49) : ComputableComputableCondition_3 :=
  ⟨fun p => matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 p.1 p.2.1 p.2.2.1 p.2.2.2, arithmeticRoth_21,
    computableGt_11 hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableInProof_143 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    computableInProof_6, computableCondition_4 hH hG hE h1 h3 he hcb hdm hdu hw h7 hrh hn hs hp⟩

theorem maxPrimrec
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableInProof_143 : Computable naturalInProof_49)
    (hH : NumberFieldFinrankCondition_25 IsUnitSubmonoidCondition) (hG : ArithmeticRothCondition_7) (hE : ComputableConditionArithmeticRoth)
    (h1 : NumberFieldFinitePlaceCondition_6) (h3 : NumberFieldFinrankCondition_31 C₃) (he : NumberFieldFinrankCondition_38 finitePlace_24) (hcb :
        MatrixMatrixCondition_4) (hdm : AbsoluteValueMatrixCondition_4)
    (hdu : AbsoluteValueMaxCondition_2) (hw : NumberFieldLinearIndependent) (h7 : NumberFieldFinrankCondition_32 C₇) (hrh :
        NumberFieldSubmoduleCondition_2) (hn : NumberFieldSubmoduleCondition_4)
    (hs : NumberFieldFinrankCondition_47 Cₛ) (hp : NumberFieldFinrankCondition_41 naturalInProof_49) (hF :
        NumberFieldAffineHeightCondition_2) : ComputableComputableCondition_2 :=
  ⟨fun p => max (matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 p.1 p.2.1 p.2.2.1 p.2.2.2) (arithmeticRoth_21 p.1),
    Primrec.nat_max.to_comp.comp
      (computableGt_11 hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableInProof_143 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computableInProof_6.comp Computable.fst),
    computableConditionGtMax hH hG hE h1 h3 he hcb hdm hdu hw h7 hrh hn hs hp hF⟩

theorem computableGtComputable_2
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (computableInProof_143 : Computable naturalInProof_49)
    (hH : NumberFieldFinrankCondition_25 IsUnitSubmonoidCondition) (hG : ArithmeticRothCondition_7) (hE : ComputableConditionCondition_2)
    (h1 : NumberFieldFinitePlaceCondition_6) (h3 : NumberFieldFinrankCondition_31 C₃) (he : NumberFieldFinrankCondition_38 finitePlace_24) (hcb :
        MatrixMatrixCondition_4) (hdm : AbsoluteValueMatrixCondition_4)
    (hdu : AbsoluteValueMaxCondition_2) (hw : NumberFieldLinearIndependent) (h7 : NumberFieldFinrankCondition_32 C₇) (hp :
        NumberFieldFinrankCondition_41 naturalInProof_49)
    (hsub : NumberFieldSubmoduleCondition_12) : ComputableComputableCondition :=
  ⟨fun p => kappa39 IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ naturalInProof_49 p.1 p.2.1 p.2.2,
    computableGt_11 (Cₛ := fun _ _ _ => 0) hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 (Computable.const 0) computableInProof_143 Computable.fst
      (coeffIdentity Computable.fst (computableGtC 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
          Computable.snd),
    computableCondition_2 hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end ExplicitBounds.SubspaceTheorem
