import P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic2
import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc
import P.EffectiveVojtaInequality.RestrictionOfScalars.KeyTower
import P.EffectiveVojtaInequality.RestrictionOfScalars.CoeffIdentityComputable
import P.AbcPolynomialMethod.NumberFieldAbcTriples.ExplicitBounds

namespace ExplicitBounds.CurvesImpl

open Arithmetic Arithmetic.D Arithmetic.E

section
variable {α : Type} [Primcodable α]

private theorem computableGtSearchProcedure {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computableGt_231 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => explicitBoundsCurves (a x) (N x) :=
  coeffIdentity (coeffMemW (coeffMemW (coeffMemW (computableGtC 8) ha) (computableGtPow hN (computableGtC 2))) (coeffIdentity (coeffMemW ha hN) (computableGtC 2)))
    (coeffMemW (coeffMemW (computableGtC 2) ha) (computableGtSearchProcedure hN (computableGtC 1)))

theorem computableGt_154 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => explicitBoundsCurves_2 (a x) (N x) (d x) :=
  coeffMemW (coeffMemW (computableGtC 2) (coeffIdentity hd (computableGtC 1))) (coeffIdentity (coeffIdentity (computableGt_231 ha hN)
    (coeffMemW (coeffMemW (computableGtC 100) (computableGtPow ha (computableGtC 2))) (computableGtPow hN (computableGtC 4)))) (computableGtC 5))

theorem computableGtBlockSize_2 {B blockSizeImpl : ℕ → ℕ} {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable blockSizeImpl)
    (hComputableGt : Computable (fun q : ℕ × ℕ × ℕ => continuousGtFderiv q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => blockSizeInProof_9 B blockSizeImpl continuousGtFderiv (a x) (N x) (d x) := by
  have hs : Computable fun x => blockSizeImpl (explicitBoundsCurves_2 (a x) (N x) (d x)) :=
    hO.comp (computableGt_154 ha hN hd)
  have hb := hB.comp hs
  exact coeffMemW (hComputableGt.comp (ha.pair (hN.pair hd)))
    (coeffIdentity (coeffIdentity hb (coeffMemW (coeffIdentity hb (computableGtC 1)) hs)) (computableGtC 1))

private theorem computableGtFactorial_9 {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => factorialInProof_14 (a x) (N x) (d x) :=
  coeffMemW (coeffMemW (computableGtC 2) (computableGtPow (coeffIdentity hN (computableGtC 1)) (computableGtC 2))) (coeffIdentity (coeffIdentity (coeffMemW ha hN) hN) (computableGtC 1))

private theorem computableGt_254 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => arithmeticInProof_77 (a x) (N x) (d x) :=
  coeffIdentity hd (coeffMemW hN (coeffMemW ha (computableGtSearchProcedure hN (computableGtC 1))))

private theorem computableGt_45 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => arithmeticInProof_73 (a x) (N x) (d x) :=
  coeffMemW (coeffIdentity (coeffMemW ha hN) (computableGtC 2)) (coeffIdentity (coeffIdentity (computableGt_254 ha hN hd) hd) (computableGtC 2))

private theorem computableGt_277 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => arithmeticInProof_74 (a x) (N x) :=
  coeffIdentity (coeffMemW hN (computableGtSearchProcedure (coeffMemW ha hN) (computableGtC 1)))
    (coeffMemW hN (coeffMemW ha (computableGtSearchProcedure hN (computableGtC 1))))

private theorem computableGt_204 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => arithmeticInProof_31 (a x) (N x) (d x) := by
  have hS : Computable fun x => arithmeticInProof_36 (a x) (N x) :=
    coeffMemW (coeffMemW (computableGtC 64) (computableGtPow (coeffIdentity hN (computableGtC 1)) (computableGtC 6)))
      (computableGtPow (coeffIdentity (coeffMemW ha hN) (computableGtC 1)) (computableGtC 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    coeffMemW (coeffIdentity (coeffMemW (computableGtC k) hN) (computableGtC 1)) (coeffIdentity (coeffMemW (coeffMemW (computableGtC k) ha) hN) (computableGtC 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    coeffMemW (coeffIdentity (computableGtSearchProcedure hN (computableGtC 1)) (computableGtC 1)) (coeffIdentity (coeffMemW ha hN) (computableGtC 1))
  have hR : Computable fun x => explicitBounds_52 (a x) (N x) := coeffIdentity hN1 (hcols 2)
  have hY : Computable fun x => explicitBounds_58 (a x) (N x) := coeffIdentity hN1 hN1
  exact coeffIdentity (coeffMemW (coeffMemW hd (coeffIdentity (hcols 3) hR)) (coeffIdentity (coeffIdentity (coeffIdentity hS (hcols 3)) hR) (computableGtC 3)))
    (coeffMemW (coeffMemW hd (coeffIdentity (hcols 2) hY)) (coeffIdentity (coeffIdentity (coeffIdentity hS (hcols 2)) hY) (computableGtC 3)))

end

private theorem computableGt_161 : Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

theorem computableInProof_73 : Computable explicitBounds_48 :=
  primrecInProof_4.to_comp

theorem computableGtFactorial_22 (isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ)
    (hcqImpl : Computable fun q : ℕ × ℕ × ℕ => isAdicCompleteIdeal q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => factorialInProof_104 isAdicCompleteIdeal q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computableGt_161
  have hr := computableGtFactorial_9 (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_33 factorialInProof_14 q.1 q.2.1 q.2.2 :=
    coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW hr (coeffIdentity (coeffIdentity (computableGtC 1) hN) (computableGt_45 ha hN hd))) (computableGtC 1))
      (computableGt_254 ha hN hd)) (computableGt_45 ha hN hd)
  have hs := computableGt_277 ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_38 factorialInProof_14 q.1 q.2.1 q.2.2 :=
    coeffMemW (coeffMemW hd (coeffIdentity (coeffMemW (computableGtC 2) hs) (computableGtC 2)))
      (coeffIdentity (coeffIdentity (coeffMemW hr (coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW ha hN) hN) ha) (computableGtC 6))) (coeffMemW (computableGtC 2) hs))
        (computableGtC 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ => arithmeticAbelianHeights_9 factorialInProof_14 q.1 q.2.1 q.2.2 :=
    coeffMemW hd (coeffIdentity (coeffIdentity (computableGtC 1) (coeffMemW (computableGtC 4) (coeffMemW hN (coeffMemW ha (computableGtSearchProcedure hN (computableGtC 1))))))
      (coeffMemW (computableGtC 2) (coeffMemW hr (coeffIdentity hN (computableGtC 1)))))
  exact coeffMemW (coeffMemW (coeffIdentity (coeffIdentity hm (coeffMemW hcqImpl (coeffIdentity hm (computableGtC 1)))) (computableGtC 1))
      (coeffIdentity (coeffIdentity (coeffIdentity hg (computableGt_204 ha hN hd)) hp) (computableGtC 1)))
    (coeffIdentity (coeffMemW (computableGtC 4) (computableGt_231 ha hN)) (computableGtC 4))

theorem computableCondition_12 : ComputableCondition_14 := by
  obtain ⟨ha, hN, hd⟩ := computableGt_161
  have hcqImpl : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_37 q.1 q.2.1 q.2.2 :=
    coeffMemW (computableGtC 100) (computableGtPow (coeffIdentity (coeffIdentity (coeffMemW ha hN) hd) (computableGtC 2)) (computableGtC 3))
  exact ⟨arithmeticInProof_188, computableGtBlockSize_2 computableInProof_73
    (PosMatrixSubData.coeffIdentityComputable PosMatrixSubData.primrecUnpaired PosMatrixSubData.coeffIdentityPrimrec) (computableGtFactorial_22 _ hcqImpl) ha hN hd,
    arithmeticCondition_38⟩

end ExplicitBounds.CurvesImpl
