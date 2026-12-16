import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.RelNormSpanSingletonMulSpanSingleton
import P.ClassFieldTheory.ArtinReciprocity.UnitsValPowEqPowValEq
import P.ClassFieldTheory.ArtinReciprocity.RestrictNormalGal
import P.ClassFieldTheory.ArtinReciprocity.IdealEqIntermediateField
import P.ClassFieldTheory.ArtinReciprocity.IsCoprimeIffTop3
import P.ClassFieldTheory.ArtinReciprocity.IdealRelNorm
import P.ClassFieldTheory.ArtinReciprocity.IsComplex
import P.ClassFieldTheory.ArtinReciprocity.NormEqOne

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma powIffZMod {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma isCoprimeInProof_13 {R : Type} [CommRing R] (P A : Ideal R) (hP : P.IsMaximal)
    (h : ¬ A ≤ P) : IsCoprime P A := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hNeInProof
  exact h (le_sup_right.trans (hP.eq_of_le hNeInProof le_sup_left).ge)

private lemma mulNeBot_2 {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (hJImpl : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI hJImpl ⊢
  exact mul_ne_zero hI hJImpl

private lemma powNeBot {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (n : ℕ)
    (hI : I ≠ ⊥) : I ^ n ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI ⊢
  exact pow_ne_zero n hI

theorem galMapMul (hH : NumberFieldDifferentiableCondition) (h₁ : NumberFieldIsGaloisCondition_5) (h₂ : NumberFieldIsGaloisCondition_10)
    {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (hQ2Impl : 2 < Q) {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (galInProof_11 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1)
    (hunr : ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ IdealIsMaximalCondition K L p →
      ¬ IdealIsMaximalCondition K L' p)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (idealInProof_71 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K L p → m ≤ p)
    {x y : Ideal (𝓞 K)} (hx : x.IsMaximal) (hy : y.IsMaximal) (hxm : IsCoprime x m)
    (hymImpl : IsCoprime y m) (hxQ : (Q : 𝓞 K) ∉ x) (hyQ : (Q : 𝓞 K) ∉ y) (c : ℕ)
    (hσ : valuationBound_3 K L x = valuationBound_3 K L y ^ c)
    (ht : ((Ideal.absNorm x : ℕ) : ZMod Q) = ((Ideal.absNorm y : ℕ) : ZMod Q) ^ c)
    (hordImpl : orderOf (valuationBound_3 K L y) ∣ orderOf ((Ideal.absNorm y : ℕ) : ZMod Q)) :
    IdealIsCoprimeCondition K L m x (y ^ c) := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hAevalGtElim : 0 < Q := hQ.pos
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have hPowIdentity_262 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := hPowIdentity_262 a
    obtain ⟨j, hj⟩ := hPowIdentity_262 b
    refine gEqH_3 hζ galInProof_11 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hnr : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ¬ IdealIsMaximalCondition K L p := by
    intro p hp hpmImpl hr
    have hle := idealInProof_71 p hp hr
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at hpmImpl
    exact hp.ne_top hpmImpl
  have hxL := hnr x hx hxm
  have hyL := hnr y hy hymImpl
  have hLeAbsSelfIdentity_3 := hunr x hx hxQ hxL
  have hGal_2 := hunr y hy hyQ hyL
  obtain ⟨hxr, hxz⟩ := valuationBoundIdentity_30 hζ galInProof_11 hab hab' hx hxQ hxL hLeAbsSelfIdentity_3
  obtain ⟨hyr, hyz⟩ := valuationBoundIdentity_30 hζ galInProof_11 hab hab' hy hyQ hyL hGal_2
  have hValuationBoundEqIdeal : ∀ k : ℕ, valuationBound_3 K L' y ^ k • ζ = ζ ^ (Ideal.absNorm y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hyz, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (valuationBound_3 K L' y ^ k).restrictNormal L = valuationBound_3 K L y ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (valuationBound_3 K L' y ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) hyr
  have hxy : valuationBound_3 K L' x = valuationBound_3 K L' y ^ c := by
    refine gEqH_3 hζ galInProof_11 ?_ ?_
    · rw [hxr, hres, hσ]
    · rw [hxz, hValuationBoundEqIdeal, powIffZMod hζ hAevalGtElim, ht, Nat.cast_pow]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (valuationBound_3 K L' y) with hPInProof_3
  set E := IntermediateField.fixedField H with hBallIdentity_2
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have hmemH : ∀ g : Gal(L'/E), g.restrictScalars K ∈ H := by
    intro g
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have hRestrictScalarsIdentity_4 : ∀ (g : Gal(L'/E)) (n : ℕ), (g ^ n).restrictScalars K = (g.restrictScalars K) ^ n :=
    fun g n => map_pow (AlgEquiv.restrictScalarsHom K : Gal(L'/E) →* Gal(L'/K)) g n
  have hRestrictScalarsIdentity_2 : ∀ g : Gal(L'/E), g • ζ = (g.restrictScalars K) • ζ := fun g => rfl
  have hValuationBoundEqSubgroup : valuationBound_3 K L' x ∈ H := by rw [hxy]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c
  have hValuationBoundEqSubgroup_2 : valuationBound_3 K L' y ∈ H := Subgroup.mem_zpowers _
  obtain ⟨MvPolynomialCarrier_2, hPx, hIdealExistsMaximalIdealLiesOverOf_4⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') x
  obtain ⟨TotalDegreeMatrixCondition, hAlgebraicNumbersDivisibility, hIdealExistsMaximalIdealLiesOverOf_5⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') y
  have hUnderEqIdeal_4 : MvPolynomialCarrier_2.under (𝓞 K) = x := ((Ideal.liesOver_iff _ _).mp hIdealExistsMaximalIdealLiesOverOf_4).symm
  have hUnderEqIdeal_2 : TotalDegreeMatrixCondition.under (𝓞 K) = y := ((Ideal.liesOver_iff _ _).mp hIdealExistsMaximalIdealLiesOverOf_5).symm
  obtain ⟨hValuePos_32, hAlgebraMapIdentity_10, hFDivisibility⟩ := idealEqIntermediateField hab' H hx hLeAbsSelfIdentity_3 hValuationBoundEqSubgroup MvPolynomialCarrier_2 hUnderEqIdeal_4
  obtain ⟨hSqrtBound_2, hElimEqBy, matroidIsBaseIff⟩ := idealEqIntermediateField hab' H hy hGal_2 hValuationBoundEqSubgroup_2 TotalDegreeMatrixCondition hUnderEqIdeal_2
  have hValuationBoundIdentity_9 : ∀ g : Gal(L'/E), ∃ n : ℕ, g = valuationBound_3 E L' (TotalDegreeMatrixCondition.under (𝓞 E)) ^ n := by
    intro g
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).mpr (hmemH g)
    refine ⟨n, AlgEquiv.restrictScalars_injective K ?_⟩
    rw [hRestrictScalarsIdentity_4, matroidIsBaseIff]
    exact hn.symm
  have hGIdentity_5 : ∀ g : Gal(L'/E), g • ζ = ζ → g = 1 := by
    intro g hg
    obtain ⟨n, rfl⟩ := hValuationBoundIdentity_9 g
    rw [hRestrictScalarsIdentity_2, hRestrictScalarsIdentity_4, matroidIsBaseIff] at hg
    have h2 : ζ ^ (Ideal.absNorm y) ^ n = ζ ^ 1 := by rw [pow_one, ← hValuationBoundEqIdeal]; exact hg
    have h3 := (powIffZMod hζ hAevalGtElim _ _).mp h2
    rw [Nat.cast_pow, Nat.cast_one] at h3
    have h5 : valuationBound_3 K L y ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (hordImpl.trans (orderOf_dvd_of_pow_eq_one h3))
    have h6Impl : valuationBound_3 K L' y ^ n = 1 := by
      refine gEqH_3 hζ galInProof_11 ?_ ?_
      · rw [hres, h5]
        change (1 : Gal(L/K)) = AlgEquiv.restrictNormalHom L 1
        rw [map_one]
      · rw [hg, one_smul]
    refine AlgEquiv.restrictScalars_injective K ?_
    rw [hRestrictScalarsIdentity_4, matroidIsBaseIff, h6Impl]
    rfl
  have : IsCyclic Gal(L'/E) := ⟨⟨valuationBound_3 E L' (TotalDegreeMatrixCondition.under (𝓞 E)), fun g => by
    obtain ⟨n, rfl⟩ := hValuationBoundIdentity_9 g
    exact ⟨n, by simp⟩⟩⟩
  obtain ⟨hEqInProof_60, hExistsEtaleMvPolynomialHomCastAdd⟩ := existsInjective_3 (G := Gal(L'/E))
  obtain ⟨m₀, hm₀, hIntNorm_3, hkerImpl⟩ :=
    isCoprimeIffTop_4 hH h₁ h₂ hEqInProof_60 hExistsEtaleMvPolynomialHomCastAdd hQ hQ2Impl hζ hGIdentity_5
  set X := MvPolynomialCarrier_2.under (𝓞 E) with hAlgebraMapEqEval
  set Y := TotalDegreeMatrixCondition.under (𝓞 E) with hAlgebraMapEqAeval
  have hIsMaximalEqIdeal_3 : X.IsMaximal := Ideal.IsMaximal.under _ _
  have hIsMaximalEqIdeal_4 : Y.IsMaximal := Ideal.IsMaximal.under _ _
  have hx0 : x ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hx (NumberField.RingOfIntegers.not_isField K)
  have hy0 : y ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hy (NumberField.RingOfIntegers.not_isField K)
  have hClosedBallMembership : X ≠ ⊥ := fun h => hx0 (by rw [← hValuePos_32, h, Ideal.relNorm_bot])
  have hY0Impl : Y ≠ ⊥ := fun h => hy0 (by rw [← hSqrtBound_2, h, Ideal.relNorm_bot])
  have hXLeExp : X.under (𝓞 K) = x := by rw [hAlgebraMapEqEval, Ideal.under_under]; exact hUnderEqIdeal_4
  have hYLePow : Y.under (𝓞 K) = y := by rw [hAlgebraMapEqAeval, Ideal.under_under]; exact hUnderEqIdeal_2
  set matrixSumApply : Ideal (𝓞 E) := m₀ * Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) with idealSpan_53
  have hMulEqMulComm : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have hIdealDistinct_10 : matrixSumApply ≠ ⊥ := mulNeBot_2 _ _ (mulNeBot_2 _ _ hm₀ (by rwa [Ne, Ideal.span_singleton_eq_bot]))
    (Ideal.map_ne_bot_of_ne_bot hm)
  have hIdealIdentity_87 : matrixSumApply ≤ m₀ := Ideal.mul_le_left.trans Ideal.mul_le_left
  have hIdealIdentity_93 : matrixSumApply ≤ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left.trans Ideal.mul_le_right
  have hAlgebraMapEqIdeal : matrixSumApply ≤ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right
  have hIdealIsMaximal_2 : ∀ (P : Ideal (𝓞 E)) (p : Ideal (𝓞 K)), P.IsMaximal → p.IsMaximal →
      P.under (𝓞 K) = p → (Q : 𝓞 K) ∉ p → IsCoprime p m → ¬ IdealIsMaximalCondition E L' P →
      IsCoprime P matrixSumApply := by
    intro P p hP hp hPp hpQ hpmImpl primeInProof_32
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact isCoprimeInProof_13 P _ hP (fun h => primeInProof_32 ((hIntNorm_3 P hP).mp h))
    · refine isCoprimeInProof_13 P _ hP (fun h => hpQ ?_)
      rw [← hPp]
      show algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P
      rw [map_natCast]
      exact h (Ideal.mem_span_singleton_self _)
    · refine isCoprimeInProof_13 P _ hP (fun h => ?_)
      have hle : m ≤ p := by rw [← hPp]; exact Ideal.map_le_iff_le_comap.mp h
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at hpmImpl
      exact hp.ne_top hpmImpl
  have hXc : IsCoprime X matrixSumApply := hIdealIsMaximal_2 X x hIsMaximalEqIdeal_3 hx hXLeExp hxQ hxm hAlgebraMapIdentity_10
  have hLocGt : IsCoprime Y matrixSumApply := hIdealIsMaximal_2 Y y hIsMaximalEqIdeal_4 hy hYLePow hyQ hymImpl hElimEqBy
  have hValuationBoundIdentity_7 : valuationBound_3 E L' X = valuationBound_3 E L' Y ^ c :=
    AlgEquiv.restrictScalars_injective K (by rw [hFDivisibility, hRestrictScalarsIdentity_4, matroidIsBaseIff, hxy])
  have hValuationBoundIdentity_11 : valuationBound_3 E L' Y ^ orderOf (valuationBound_3 K L' y) = 1 :=
    AlgEquiv.restrictScalars_injective K (by rw [hRestrictScalarsIdentity_4, matroidIsBaseIff, pow_orderOf_eq_one]; rfl)
  have hPowEqValuationBound : ∀ n : ℕ, uniqueFactorizationMonoidInProof_2 E L' hEqInProof_60 (Y ^ n) = ((hEqInProof_60 (valuationBound_3 E L' Y ^ n) : ℂˣ) : ℂ) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, Units.val_one, Ideal.one_eq_top, topEqOne]
    | succ n ih =>
      rw [pow_succ, mulIdentity_87 hEqInProof_60 (powNeBot _ _ hY0Impl) hY0Impl, ih,
        valuationBoundIdentity_6 hEqInProof_60 hIsMaximalEqIdeal_4 hY0Impl, pow_succ, map_mul, Units.val_mul]
  have hr : 0 < orderOf (valuationBound_3 K L' y) := orderOf_pos _
  have hcrImpl : c + c * (orderOf (valuationBound_3 K L' y) - 1) = orderOf (valuationBound_3 K L' y) * c := by
    obtain ⟨s, hs⟩ : ∃ s, orderOf (valuationBound_3 K L' y) = s + 1 := ⟨orderOf (valuationBound_3 K L' y) - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel]
    ring
  have hkeyImpl : ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I matrixSumApply →
      uniqueFactorizationMonoidInProof_2 E L' hEqInProof_60 I = ((hEqInProof_60 (valuationBound_3 E L' Y ^ c) : ℂˣ) : ℂ) →
      IdealIsCoprimeCondition E L' matrixSumApply (I * Y ^ (c * (orderOf (valuationBound_3 K L' y) - 1))) ⊤ := by
    intro I hI hIc galInProof_15
    refine (hkerImpl matrixSumApply hIdealDistinct_10 hIdealIdentity_87 hIdealIdentity_93 _ (mulNeBot_2 _ _ hI (powNeBot _ _ hY0Impl))
      (IsCoprime.mul_left hIc (IsCoprime.pow_left hLocGt))).mp ?_
    rw [mulIdentity_87 hEqInProof_60 hI (powNeBot _ _ hY0Impl), galInProof_15, hPowEqValuationBound, ← Units.val_mul, ← map_mul,
      ← pow_add, hcrImpl, pow_mul, hValuationBoundIdentity_11, one_pow, map_one, Units.val_one]
  have hN1 := hkeyImpl X hClosedBallMembership hXc (by rw [valuationBoundIdentity_6 hEqInProof_60 hIsMaximalEqIdeal_3 hClosedBallMembership, hValuationBoundIdentity_7])
  have hN2 := hkeyImpl (Y ^ c) (powNeBot _ _ hY0Impl) (IsCoprime.pow_left hLocGt) (hPowEqValuationBound c)
  have hXY : IdealIsCoprimeCondition E L' matrixSumApply X (Y ^ c) :=
    AlgebraMapCondition_5.mulAssocMulRightCancel (powNeBot _ _ hY0Impl)
      (AlgebraMapCondition_5.heMulNeZero hN1 (AlgebraMapCondition_5.relNormInProof hN2))
  have hfin := idealRelNorm (K := K) (E := E) (L := L) (L' := L')
    (isComplexInProof hQ2Impl hζ) m hAlgebraMapEqIdeal hXY
  rwa [map_pow, hValuePos_32, hSqrtBound_2] at hfin

end

end ArtinReciprocity

end DeductionImpl
