module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.ComputableFactorialCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

private theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrecInProof_66 : Primrec₂ arithmeticGenus :=
  primrecInProof.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (primrecInProof.comp (Primrec.const 27) (Primrec.nat_mul.comp Primrec.fst Primrec.snd)))
    Primrec.fst

private theorem primrecGtPow_6 : Primrec₂ corollariesInProof_5 :=
  Primrec.nat_mul.comp Primrec.fst
    (primrecInProof.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))

private theorem primrecInProof_35 : Primrec corollariesInProof_108 :=
  Primrec.nat_mul.comp (Primrec.const _) (primrecInProof.comp Primrec.id (Primrec.const 13))

theorem primrecToComp_6 : ComputableFactorialCondition_2 := by
  refine ⟨primrecInProof_35.to_comp, fun A hA => ?_⟩
  have hI : Computable (corollariesInProof_60 A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 43)
        (hA.comp Computable.id (Computable.const 3599)))
      (Computable.const 3800)
  have hH : Computable₂ (ackGt_4 A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 85) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hI.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  have hC : Computable₂ (ackGt_12 A) :=
    primrecInProof_66.to_comp.comp Computable.fst hH
  exact ⟨hI, hH, hC, primrecGtPow_6.to_comp.comp Computable.fst hC⟩

end Corollaries.WeierstrassCurveBaseChangeTheory
