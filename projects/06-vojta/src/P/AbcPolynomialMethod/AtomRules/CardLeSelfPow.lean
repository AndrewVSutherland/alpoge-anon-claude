import P.AbcPolynomialMethod.AtomRules.RelGt
import P.AbcPolynomialMethod.AtomRules.WittVectorFrobeniusEquiv
import P.AbcPolynomialMethod.AtomRules.IccMembership
import P.AbcPolynomialMethod.AtomRules.EqZeroOrPos
import P.AbcPolynomialMethod.AtomRules.SumCondition2

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework Arithmetic.E Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem cardLeSelfPow : AbcStatementRelativeInequalityAt_3 := by
  intro D P hD hP F _ _ T J hOverEqArithmetic hOverBound hτ hJImpl
  have hk : 1 ≤ T.k := hOverEqArithmetic.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, hPolynomialIdentity_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := hD T.dep T.n k' hOverEqArithmetic.ne hOverEqArithmetic.dep
    (by have := hOverEqArithmetic.card.1; omega) (by have := hOverEqArithmetic.card.2.1; omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := eqZeroOrPosLeSelfPow T.k (D k') m s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  have hH : OrderReductionHypotheses T s m := ⟨hOverEqArithmetic, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolynomialIdentity_3, hsN, hmN⟩
  intro M hM hMJ
  have hJ0Impl : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((logNonneg_3 M).trans hMJ) (by exact_mod_cast hk)
  have monicInProof_38 : normFinrank M ≤ (m : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Impl)
  obtain ⟨q, hq, hq2Impl, hy⟩ := hP F T s m J hH hOverBound hJImpl M hM monicInProof_38
  have hIdealEqBy : 0 < J := primeCondition q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, inrInl_55, symplecticGroupInProof_19, hU, hLinearIndependentGt, hMinpolyIdentity_5, hCardEqLeAddRight,
    hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBound_4, hkp, hHatom⟩ := eqZeroOrPos_2 T.k (D k') m p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyIdentity_5 hCardEqLeAddRight
  refine ⟨p, hp, wittVectorFrobeniusEquiv p T.n τ, s.N * σ, hpq, isUnitInProof_37 inrInl_55, hkp, hkN, hPowBound_4,
    fun y' hy' => ?_⟩
  have hYDvdQ : ∀ v l', (q : WittVectorSubfieldCarrier p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    wittVectorIdentity_57 (hOverEqArithmetic.dep l').1 (hOverEqArithmetic.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have hY0Impl : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYDvdQ T.o l'
    rw [hV.zero, hV.small T.o hOverEqArithmetic.zero] at h
    simpa using h
  have primeCondition_24 := iccMembership_7 hτ hIdealEqBy hV
  have hRelGtIdentity := relGt_4 L hH primeCondition_24 ξ Z w σ _ hY0Impl (hR _ hYDvdQ)
  obtain ⟨hAlgebraMapNeZero, hDepHalfPos⟩ := hs p W ζ ξ σ l Z w y' symplecticGroupInProof_19 hU hLinearIndependentGt hHatom hCardEqLeAddRight
  have hRelDepIdentity : 0 < relDep_2 ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hAlgebraMapNeZero) (Nat.cast_nonneg _)
  have hatom : ∀ a : IhCases T.ι T.V, subalgebraMvPolynomial_2 (submoduleInProof_6.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := filterInProof.ruleForAllData T hOverEqArithmetic k' (by omega) r hr
  have hPowEqBy_10 : subalgebraMvPolynomial_2 r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ normFinrank (y r.z f.ϖ) / J * f.g ∧
      normFinrank (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨hd0Impl, hd1Impl⟩ := primeCondition_24 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hplImpl f hf
    have hk3 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg hd0Impl hg0,
      ((mul_le_mul hd1Impl hgk hg0 zero_le_one).trans_eq (one_mul _)).trans hk3⟩
  obtain ⟨hC0Impl, hC⟩ := sumCondition r.pl (fun f => normFinrank (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have hErrBound := eqZeroOrPos T.k (D k') m _ r.γ _ hk rfl hAlgebraMapNeZero hC0Impl hC hValueNonneg_24 hKBound_4
  have ht := filterInProof.sumCondition_2 r.pl (fun f => normFinrank (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (subInProof_57 ξ Z w σ s _ r.S) (subInProof_57 ξ Z w σ s _ f.P))
    (fun f => RealValuedLattice.rel (subInProof_57 ξ Z w σ s _ r.S)
      (subInProof_57 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => evalSubmoduleSubfield p T.dep (s.N * σ) y' r.S f.P)
    (fun f => evalSubmoduleSubfield p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RealValuedLattice.rel (subInProof_57 ξ Z w σ s _ r.S) (subInProof_57 ξ Z w σ s _ (r.K T.o)))
    (evalSubmoduleSubfield p T.dep (s.N * σ) y' r.S (r.K T.o)) (relDep_2 ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) hRelDepIdentity (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => by
      obtain ⟨-, -, hMatrixIdentity_10, hLeRflIdentity_9, hHatom_2⟩ := hplImpl f hf
      exact ⟨hDepHalfPos _ _ hS hMatrixIdentity_10 (by rw [hPowEqBy_10]; omega),
        hDepHalfPos _ _ hS hHatom_2 (by rw [hPowEqBy_10, hatom]; omega)⟩)
    (hRelGtIdentity r hr)
  exact ht.trans (add_le_add le_rfl hErrBound)

end Arithmetic.AllDegreesForm
