import P.CurvesOverFunctionFields.GaussValuations.MvPolynomialIdentity

noncomputable section

namespace Arithmetic.Parshin.Val

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped Classical

namespace TraceEqNegCharpolyNextCoeffProdTheory

theorem traceEqLinearMap {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K]
    (φ : K) : Algebra.trace L K φ = -(LinearMap.mulLeft L φ).charpoly.nextCoeff := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L (Module.finBasis L K),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
  rfl

end TraceEqNegCharpolyNextCoeffProdTheory

open TraceEqNegCharpolyNextCoeffProdTheory in
theorem isAlgClosedCharZero_3 : ArithmeticConditionCondition_37 := by
  intro hC hO hT k K _ _ _ _ X s b hb φ hφ c hc
  obtain ⟨hx, hfin, -, -, hy⟩ := hO k K X s b hb
  have : IsAlgClosed k := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := k) (F := K)
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (k := k) (F := K)
  have hIndexNeSubgroup : k⟮X.x⟯ ≠ ⊥ := by
    intro h
    have hmem : X.x ∈ k⟮X.x⟯ := mem_adjoin_simple_self k X.x
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)
  obtain ⟨hAlgebraMapLeT, -⟩ := hC.ratFunc_19 k K k⟮X.x⟯ hIndexNeSubgroup
  set L := k⟮X.x⟯ with hL
  set g : L := AdjoinSimple.gen k X.x with hgdef
  have hg : algebraMap L K g = X.x := AdjoinSimple.algebraMap_gen k X.x
  have hxc : ∀ a : k, X.x - algebraMap k K a ≠ 0 := fun a h =>
    hx (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hmapImpl : algebraMap L K (g - algebraMap k L c) = X.x - algebraMap k K c := by
    rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
  have hgcImpl : g - algebraMap k L c ≠ 0 := by
    intro h
    apply hxc c
    rw [← hmapImpl, h, map_zero]
  have : IrreducibleSubmoduleCondition k (RatFunc k) := (hC.ratFunc_50 k).1
  obtain ⟨-, hex, -⟩ := hC.ratFunc_40 k
  let e := RatFunc.algEquivOfTranscendental X.x hx
  have heX : e RatFunc.X = g := by
    rw [← RatFunc.algEquivOfTranscendental_symm_gen X.x hx]
    exact e.apply_symm_apply _
  let ψ : CommAlgebraMapNeTopData k (RatFunc k) L := ⟨e.toRingEquiv, RingEquiv.refl k, fun a => e.commutes a⟩
  obtain ⟨P₀, hP₀, huniq⟩ := hex c
  set P : PlaceImpl k L := P₀.injectiveIdentity_2 ψ with hPdef
  have hPc : P.valuationIdentity (g - algebraMap k L c) = 1 := by
    have h := (hC.ratFunc_12 k (RatFunc k) L ψ P₀ (RatFunc.X - algebraMap k (RatFunc k) c)).1
    have h' : ψ.σ (RatFunc.X - algebraMap k (RatFunc k) c) = g - algebraMap k L c := by
      show e (RatFunc.X - algebraMap k (RatFunc k) c) = _
      rw [map_sub, heX, AlgEquiv.commutes]
    rw [h', hP₀] at h
    exact h
  have hPlaceValuationIdentity : ∀ P' : PlaceImpl k L, P'.valuationIdentity (g - algebraMap k L c) = 1 → P' = P := by
    intro P' hP'
    have h := (hC.ratFunc_12 k L (RatFunc k) ψ.symm P' (g - algebraMap k L c)).1
    have h' : ψ.symm.σ (g - algebraMap k L c) = RatFunc.X - algebraMap k (RatFunc k) c := by
      show e.symm (g - algebraMap k L c) = _
      rw [map_sub, AlgEquiv.commutes, hgdef, RatFunc.algEquivOfTranscendental_symm_gen]
    rw [h', hP'] at h
    calc P' = (P'.injectiveIdentity_2 ψ.symm).injectiveIdentity_2 ψ := (PlaceImpl.injectiveIdentityEqQ ψ P').symm
      _ = P := by rw [huniq _ h]
  have hdownImpl : ∀ Q : PlaceImpl k K, Q.oneLeFinrank 1 (X.x - algebraMap k K c) → Q.finitePlaceEqFinrank L = P ∧ Q.hasDerivAtEqEta L = 1 := by
    intro Q hQ
    obtain ⟨-, -, hK, hK0, -⟩ := (hy Q).2 c hQ
    have h1 : Q.valuationIdentity (X.x - algebraMap k K c) = 1 := by
      have := hK0 hc
      omega
    have h2 := hC.ratFunc_28 k L K Q _ hgcImpl
    rw [hmapImpl, h1] at h2
    have hr : ((Q.hasDerivAtEqEta L : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
    have ho : (Q.finitePlaceEqFinrank L).valuationIdentity (g - algebraMap k L c) = 1 := by
      rw [hr, one_mul] at h2
      exact h2.symm
    exact ⟨hPlaceValuationIdentity _ ho, by exact_mod_cast hr⟩
  have hupImpl : ∀ Q : PlaceImpl k K, Q.finitePlaceEqFinrank L = P → Q.oneLeFinrank 1 (X.x - algebraMap k K c) := by
    intro Q hQ
    have h2 := hC.ratFunc_28 k L K Q _ hgcImpl
    rw [hmapImpl, hQ, hPc, mul_one] at h2
    refine Or.inr ?_
    rw [h2]
    rcases Nat.eq_zero_or_pos (Q.hasDerivAtEqEta L) with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero] at h2
      have hi : Q.oneLeFinrank 0 (X.x - algebraMap k K c)⁻¹ := Q.inrOrderIdentity hC (hxc c) h2
      have hSMembership_4 : (X.x - algebraMap k K c)⁻¹ ∈ Q.R := (hC.placeCondition_2 k K Q _).2 hi
      have hPR : (g - algebraMap k L c)⁻¹ ∈ P.R := by
        rw [← hQ]
        show (g - algebraMap k L c)⁻¹ ∈ Q.R.comap (algebraMap L K)
        rw [ValuationSubring.mem_comap, map_inv₀, hmapImpl]
        exact hSMembership_4
      have hgeImpl := (hC.placeCondition_2 k L P _).1 hPR
      rw [P.valuationIdentityIff (inv_ne_zero hgcImpl), P.orderIdentity hC.unfoldVAdd hgcImpl, hPc] at hgeImpl
      omega
    · exact_mod_cast h0
  have hreg : ∀ Q : PlaceImpl k K, Q.finitePlaceEqFinrank L = P → Q.oneLeFinrank 0 φ := fun Q hQ =>
    hφ Q ((hy Q).2 c (hupImpl Q hQ)).1
  obtain ⟨S, hS, hcoefImpl, aevalEqEvalEval⟩ := hC.ratFunc_35 k L K P φ hreg
  obtain ⟨S', hS', hsum⟩ := hC.ratFunc_26 k L K P
  have extInProof_4 : S' = S := Finset.ext fun Q => by rw [← hS', hS]
  have isDedekindDomainHeightOneSpectrum_8 : ∀ Q ∈ S, Q.hasDerivAtEqEta L = 1 := fun Q hQ => (hdownImpl Q (hupImpl Q ((hS Q).2 hQ))).2
  have hcard : S.card = finrank L K := by
    rw [← hsum, extInProof_4, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun Q hQ => (isDedekindDomainHeightOneSpectrum_8 Q hQ).symm
  have hdegImpl : (LinearMap.mulLeft L φ).charpoly.natDegree = finrank L K :=
    LinearMap.charpoly_natDegree _
  have hpos : 0 < finrank L K := Module.finrank_pos
  have hprodImpl : ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) ^ Q.hasDerivAtEqEta L = ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) :=
    Finset.prod_congr rfl fun Q hQ => by rw [isDedekindDomainHeightOneSpectrum_8 Q hQ, pow_one]
  rw [hprodImpl, hdegImpl] at aevalEqEvalEval
  have hcoImpl := congrArg (fun p => p.coeff (finrank L K - 1)) aevalEqEvalEval
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hcoImpl
  have hlt : finrank L K - 1 < finrank L K + 1 := by omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hlt, ↓reduceIte] at hcoImpl
  have hnd : (∏ Q ∈ S, (Polynomial.X - C (Q.val φ))).natDegree = finrank L K := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hnc := prod_X_sub_C_nextCoeff (s := S) (fun Q => Q.val φ)
  rw [nextCoeff_of_natDegree_pos (by omega), hnd] at hnc
  have htrImpl := traceEqLinearMap (L := L) φ
  rw [nextCoeff_of_natDegree_pos (by omega), hdegImpl] at htrImpl
  have hIs : aeval g (algebraicIndependentEqZero X φ) = Algebra.trace L K φ := (hT k K X φ hφ).1
  calc (algebraicIndependentEqZero X φ).eval c = P.val (aeval g (algebraicIndependentEqZero X φ)) := (mvPolynomialIdentity_3 hC P (Or.inr hPc.ge) _).symm
    _ = P.val (-(LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := by rw [hIs, htrImpl]
    _ = -P.val ((LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := P.mapNegNegMemEq hC (hcoefImpl _)
    _ = ∑ Q ∈ S, Q.val φ := by rw [hcoImpl, hnc, neg_neg]
    _ = ∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), y.val φ :=
      (finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ =>
        ⟨fun h => (hS Q).1 (hdownImpl Q h).1, fun h => hupImpl Q ((hS Q).2 h)⟩).symm

end Arithmetic.Parshin.Val
