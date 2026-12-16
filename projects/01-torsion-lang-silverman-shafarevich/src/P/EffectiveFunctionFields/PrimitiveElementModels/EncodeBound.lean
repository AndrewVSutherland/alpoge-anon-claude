module

public import P.EffectiveFunctionFields.PrimitiveElementModels.FinrankLeCard
public import P.EffectiveFunctionFields.PrimitiveElementModels.IsIntegralAdjoin

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic

open MvPolynomial Arithmetic.V.EffectiveForm Fintype EffectiveAlgebra.MinimalPrimTheory RedData

public theorem encodeBound : RedData := by
  intro hW G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u Z hw hcard hX cone
  classical
  obtain ⟨⟨⟨phiInProof_4, toSInProof, -, -, quotInProof_4, spanInProof_20, -, -, -, -, -, -⟩, -⟩, -, -, -, -, -⟩ := id hT
  obtain ⟨c0, hc0⟩ := hW E.K L s ρ n ι α β w θ u Z hX cone
  let E' : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i))
    (LiftCondition_3.isIntegralAdjoin_18 E L Z hX).1
  set lt : Option ι → L := LiftCondition_3.encodeBound Z w with hlt
  set d := cone.F.natDegree with hd
  have hs : 2 ≤ s := by have := cone.size.1; have := cone.ne_zero.1; have := cone.ne_zero.2.1; omega
  have hds : d ≤ s := cone.size.2.1.1
  have hns : n ≤ s := by have := cone.size.1; omega
  have hMvPolynomialEqZero : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have hPowEqPowLePowRight_42 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have toIntegerInProof : (s + 2) ^ 3 = s * (s * s) + 6 * (s * s) + 12 * s + 8 := by ring
  have h0 : AlgOfSize s E'.y 0 := by
    refine ⟨X none, fun h => ?_, boundedDegree_8 (by omega) (boundedDegreeMvPolynomial none), by simp⟩
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    simp at h1
  have hy1 : ∀ i, AlgOfSize (G s) E'.y (E'.y i) := (phiInProof_4 E' s 0 0 h0 h0).2.2.2.2.1
  have hMulEqAlgebraMap : ∀ o, AlgOfSize (G s) E'.y (lt o) := by
    rintro (_ | l)
    · exact hy1 none
    · exact algOfSize_4 (hG.valuationStrictBound_2 s).le (algOfSizeGtElim Z (hw.2.2 l))
  have hform : ∀ j, AlgOfSize (G (G s)) E'.y (formsEncodeBound cone j) := by
    intro j
    have icc_28 : ∀ q, Bounded (ρ + 3) (isHomogeneousEqEval_2 ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q => by
      simp only [isHomogeneousEqEval_2]
      exact boundedDegree_8 (by omega)
        (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeMvPolynomial _)) (boundedDegree_4 (boundedDegreeMvPolynomial _) ρ))
          (boundedDegreeMvPolynomial _))
    have htermImpl : ∀ q, Bounded (s + (ρ + 3)) (C (cone.ℓ j q) * isHomogeneousEqEval_2 ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q =>
      boundedDegree_3 (boundedDegreeMvPolynomial_4 _ (by have := cone.size.2.2.1 j q; have := @Nat.lt_two_pow_self s; omega)) (icc_28 q)
    have hsum := ((boundedDegree_2 (Option ι) (β × α × α) (s + (ρ + 3)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ _ fun q _ => htermImpl q).1
    refine (toSInProof E' (G s) (Option ι)).1 lt _ hMulEqAlgebraMap ⟨_, 1, boundedDegree_8 ?_ hsum, ?_, by simp, ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      have hc3 : Fintype.card β * (Fintype.card α * Fintype.card α) ≤ s * (s * s) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      nlinarith [hc3, hPowEqPowLePowRight_42, toIntegerInProof, hMvPolynomialEqZero]
    · simpa using boundedDegreeMvPolynomial_4 (σ := Option ι) (g := G s) 1 (by simp [Nat.one_le_two_pow])
    · simp [formsEncodeBound, LiftCondition_3.formsImpl, isHomogeneousEqEval_2, hlt]
  have hden : aeval lt (rename some cone.den) = algebraMap E.K L (aeval w cone.den) := by
    rw [aeval_rename, show lt ∘ some = algebraMap E.K L ∘ w from rfl, aeval_algebraMap_apply]
  have hpowImpl : ∀ i ≤ s, AlgOfSize (G (G s)) E'.y (cone.y ^ i) := by
    intro i hi
    have his : i * s ≤ G s := by
      have : i * s ≤ s * s := Nat.mul_le_mul_right s hi
      nlinarith [hPowEqPowLePowRight_42, toIntegerInProof, hMvPolynomialEqZero]
    refine (toSInProof E' (G s) (Option ι)).1 lt _ hMulEqAlgebraMap ⟨cone.Y ^ i, (rename some cone.den) ^ i,
      boundedDegree_8 his (boundedDegree_4 cone.size.2.2.2.1 i), boundedDegree_8 his (boundedDegree_4
        ((boundedDegree_2 ι (Option ι) s s cone.den cone.den).2.2.2.2.2.2.2.2.2.1 cone.size.2.2.2.2 some) i), ?_, ?_⟩
    · rw [map_pow, hden]
      exact pow_ne_zero _ ((map_ne_zero _).2 cone.ne_zero.2.2)
    · rw [map_pow, map_pow, hden, ← mul_pow, cone.residueNeEval.1]
  set g2 := G (G s) with hg2
  have hs2Impl : s + 2 ≤ g2 := hG.addLeMax 2 s
  have hτ : Fintype.card E'.τ ≤ g2 := by
    change Fintype.card (Option E.τ) ≤ g2
    rw [Fintype.card_option]
    have := hw.1
    omega
  have hFc : E'.FamImpl g2 (formsEncodeBound cone) := ⟨hτ, by rw [Fintype.card_fin]; omega, hform⟩
  have hFMemDep : E'.FamImpl g2 (fun i : Fin d => cone.y ^ (i : ℕ)) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun i => hpowImpl i (by have := i.2; omega)⟩
  have hAlgOfSizeIdentity_49 : ∀ o, AlgOfSize g2 E'.y (lt o) := fun o => algOfSize_4 (hG.valuationStrictBound_2 _).le (hMulEqAlgebraMap o)
  obtain ⟨F', hCone_19, hCone_20, hCone_22⟩ := monicEqNatDegree_6 cone
  have hmem : ∀ o, lt o ∈ Submodule.span (gen (formsEncodeBound cone)) (Set.range fun i : Fin d => cone.y ^ (i : ℕ)) :=
    fun o => submoduleMembership_19 _ hCone_19 hCone_20 hCone_22 (cone.residueNeEval.2 o)
  choose a ha hx using fun o =>
    spanInProof_20 E' g2 (Fin (n + 2)) (Fin d) (formsEncodeBound cone) _ (lt o) hFc hFMemDep (hAlgOfSizeIdentity_49 o) (hmem o)
  have hContinuousEqContinuousFderiv : E'.FamImpl (G g2) (formsEncodeBound cone) := ⟨hFc.1.trans (hG.valuationStrictBound_2 _).le, hFc.2.1.trans (hG.valuationStrictBound_2 _).le,
    fun j => algOfSize_4 (hG.valuationStrictBound_2 _).le (hFc.2.2 j)⟩
  choose p q hp hq hq0Impl hpq using fun o j =>
    quotInProof_4 E' (G g2) (Fin (n + 2)) (formsEncodeBound cone) (a o j) hContinuousEqContinuousFderiv (ha o j).2 (ha o j).1
  obtain ⟨D₀, hCone_24, hCone_32, hCone_28, hFactorialIdentity, hidImpl⟩ := polynomialNeNum (formsEncodeBound cone) cone.y lt a p q hp hq hq0Impl hpq hx
  have hN : Fintype.card (Option ι) * d + 1 ≤ G^[4] s := by
    have h1 : Fintype.card (Option ι) * d + 1 ≤ G s := by
      rw [Fintype.card_option]
      have := hw.2.1
      have : (Fintype.card ι + 1) * d ≤ (s + 1) * s := Nat.mul_le_mul (by omega) hds
      nlinarith [hPowEqPowLePowRight_42, toIntegerInProof, hMvPolynomialEqZero]
    exact h1.trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)
  have hPowBound_78 : G (G g2) = G^[4] s := rfl
  have hbig : (Fintype.card (Option ι) * d + 1) * G (G g2) + d ≤ G^[2000] s := by
    rw [hPowBound_78]
    exact hG.up (hG.add_memInProof (hG.up (hG.mulLeMax hN le_rfl) (by norm_num : 5 ≤ 6))
      (hds.trans (hG.bLePow 6 s))) (by norm_num)
  set m := D₀.totalDegree with hm
  have hDne : homogeneousComponent m D₀ ≠ 0 := mvPolynomialNeZero_5 hFactorialIdentity
  have isHomogeneousTotalDegree_4 : (homogeneousComponent m D₀).IsHomogeneous m := homogeneousComponent_isHomogeneous m D₀
  have hDt : (homogeneousComponent m D₀).totalDegree = m := isHomogeneousTotalDegree_4.totalDegree hDne
  set κ : Fin (n + 2) → E.K := fun j => LiftCondition_3.formsImpl cone.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
    with hκ
  have hfaImpl : formsEncodeBound cone = fun j => Z * algebraMap E.K L (κ j) := funext (algebraMapIdentity_89 cone)
  refine ⟨homogeneousComponent m D₀, fun o => finrankLeCard cone.wt (m + o.elim 1 fun _ => 0) (hCone_24 o),
    boundedDegree_8 hbig (boundedDegreeHomogeneousComponent hCone_32 m), fun o => ?_, hDne, by rw [hDt]; exact isHomogeneousTotalDegree_4,
    fun o i => ?_, fun o => ?_⟩
  · have h1 := polynomialNatDegreeLeIffCoeffEq_2 (wt := cone.wt) (j := m + o.elim 1 fun _ => 0) (hCone_28 o)
    exact ⟨h1.1.trans hbig, fun k => boundedDegree_8 hbig (h1.2 k)⟩
  · rw [coeffEqHomogeneousComponent_2]
    split_ifs with hi
    · right
      exact ⟨_, by rw [hDt, mul_comm i, Nat.sub_add_cancel hi], homogeneousComponent_isHomogeneous _ _⟩
    · left; rfl
  · have hlam : lt o = Z ^ (o.elim 1 fun _ => 0) * algebraMap E.K L (o.elim 1 w) := by
      cases o <;> simp [hlt, LiftCondition_3.encodeBound]
    have h1 := hidImpl o
    rw [hfaImpl, hc0, hlam] at h1
    have h2 := evalEqAeval_16 hX κ c0 (o.elim 1 w) cone.wt (o.elim 1 fun _ => 0) m D₀ (hCone_24 o) h1
    rw [derivationInProof_2, hfaImpl, hc0, hlam]
    exact h2

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic
