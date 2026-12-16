module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.XRepAlgebraMap
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationEqOne
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationEqOne2
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ExistsZModMulVec
public import P.EllipticGaloisImages.FrobeniusAtPrimes.SummableExpConditionMul2
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ZModNeMulVec
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationFieldRange
public import P.EllipticGaloisImages.TateParameters.JInvIdentity
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationLeOne
public import P.EllipticGaloisImages.QExpansionPrinciple.EvalEqZero

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

open Classical in
theorem monicEqPolynomial (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, CorollariesCondition_2 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (algebraMapInProof_164 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = zModStdAddChar p)
    (hcmImpl : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → NullCondition A τ₀ τ₀ →
      (∃ x : M, ιM x = modularFormDiscriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = corollariesInProof_2 k p * periodPair_2 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : jInv (W s) = 0 ∨ jInv (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (tendstoAtTop_25 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (nullCondition_18 : NullCondition A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (hMulLeAdd : ιM j₀ = modularFormDiscriminant (τ₀ g))
    (hmatchImpl : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = corollariesInProof_2 k p * periodPair_2 k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (xRepAlgebraMap k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (hValuationIdentity_3 : NullCondition X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (naturalInProof_53 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → ZModDetCondition ψ ((k : ℤ) • X₀))
    (hValuationIdentity_14 : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1) :
    ∃ (Q : Polynomial (Polynomial M)) (evalIff_6 : M), Q.Monic ∧
      (∀ i k, w'.valuation M ((Q.coeff i).coeff k) ≤ 1) ∧ w'.valuation M evalIff_6 = 1 ∧
      (Q.map (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (jInv (W g)))))).eval
        (algebraMap L M ρ * evalIff_6) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z : ℍ) (ε : ℝ), ε < δ → dist z (τ₀ g) ≤ ε →
        ‖((Q.coeff i).map ιM).eval (modularFormDiscriminant z)‖ ≤ C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  have hValueNonneg_41 : 7 ≤ p := by omega
  have valuationInProof_87 := mulNotMemAsIdeal (Fact.out : p.Prime) hl hLBound hlpImpl q hq w hw w' hw'
  obtain ⟨⟨hMulBoundIdentity_2, hprim⟩, A, hAlgebraMapEqBy_6, hValuation_3, hAlgebraMapEqBy_11⟩ := fieldRangeLeOne ιM w' p hζ
  obtain ⟨H, hSubsemiring, hH⟩ := cardEqNullCondition_2 ψ hValuationIdentity_3 K₀ naturalInProof_53
  set μ₀ := N * K₀ with hμ₀
  set red : SL(2, ℤ) →* SL(2, ZMod p) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) with matrixSpecialLinearGroup_4
  have hred : ∀ γ : SL(2, ℤ),
      ((red γ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have algebraMapInProof_147 : ∀ (h : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → h.1.mulVec v ≠ 0 := by
    intro h v hvImpl e
    apply hvImpl
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel h,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  have hgs : ∀ i : Fin 2, i ≠ s → i = g := by
    intro i hi
    have h1 : i.val ≠ s.val := fun e => hi (Fin.ext e)
    have h2 : s.val ≠ g.val := fun e => hsg (Fin.ext e)
    have := i.isLt
    have := s.isLt
    have := g.isLt
    exact Fin.ext (by omega)
  have hJLeK : ∀ i, modularFormDiscriminant (τ i) = ιM (algebraMap L M (algebraMap K L (jInv (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, complexInProof_17, -⟩ := hτ i
    rw [jInvIdentity hT.periodPair_7 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) complexInProof_17,
      ← RingHom.comp_apply ιM, algebraMapInProof_164, jInv, jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  obtain ⟨c, hc, hjc⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ jInv (W s) = c := by
    rcases hjs with h | h
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨1728, Or.inr rfl, by rw [h]; norm_num⟩
  have hLeAntisymmIdentity : modularFormDiscriminant (τ s) = c := by rw [hJLeK, hjc, map_natCast, map_natCast, map_natCast]
  obtain ⟨g₀, hg₀⟩ := existsCIdentity hT.prodEqCard hc hLeAntisymmIdentity
  set k' := corollariesInProof_7 c with hk'
  set SubringCoeffCondition : Finset SL(2, ZMod p) :=
    Finset.univ.filter fun h => ∀ U : SL(2, ℤ), U • τ s = τ s → red U ≠ h with hSMembership_2
  have hZModDistinct_3 : ∀ h ∈ SubringCoeffCondition, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • τ s = τ s →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro h hh
    rw [hSMembership_2, Finset.mem_filter] at hh
    rw [hg₀]
    exact existsZModMulVec hValueNonneg_41 c g₀ h fun U hU e =>
      hh.2 U (by rw [hg₀]; exact hU) (Subtype.ext e)
  set subringMvPolynomial : Finset SL(2, ZMod p) := Finset.univ.filter fun h => h ≠ 1 ∧ h ≠ -1 with hAddIdentity_10
  have hZModNeMulVec : ∀ h ∈ subringMvPolynomial, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (h⁻¹).1.mulVec a ≠ a ∧
      (h⁻¹).1.mulVec a ≠ -a := by
    intro h hh
    rw [hAddIdentity_10, Finset.mem_filter] at hh
    refine zModNeMulVec h⁻¹ (inv_ne_one.2 hh.2.1) fun e => hh.2.2 ?_
    rw [← inv_inv h, e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! as hasImpl using hZModDistinct_3
  choose! elimMono hagImpl using hZModNeMulVec
  obtain ⟨hZMod_22, hZMod_24⟩ : ∃ hyInProof_2 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (hyInProof_2 v) = corollariesInProof_2 0 p * periodPair_2 0 p v (τ₀ g) := by
    choose! f hf using (hcmImpl (τ₀ g) A₀ hA₀ nullCondition_18).2 0
    exact ⟨f, hf⟩
  set hSfinToFinset : (Fin 2 → ZMod p) → M := fun v => algebraMap L M (xRepAlgebraMap k' p (W s) (e s v)) with zModAlgebraMap_3
  have hPeriodPairIdentity_6 : ∀ v, v ≠ 0 → ιM (hSfinToFinset v) = corollariesInProof_2 k' p * periodPair_2 k' p v (τ s) := by
    intro v hvImpl
    change (ιM.comp (algebraMap L M)) _ = _
    rw [algebraMapInProof_164]
    exact periodPairIdentity_3 ι p (W s) (e s) (he s) (τ s) (hτ s) (hΔ s) k' v hvImpl
  set kkImpl : Fin 2 → Fin 3 := fun i => if i = s then k' else 0 with hkkImpl
  set SSImpl : Fin 2 → Finset SL(2, ZMod p) := fun i => if i = s then SubringCoeffCondition else subringMvPolynomial with extInProof_4
  set aaImpl : Fin 2 → SL(2, ZMod p) → Fin 2 → ZMod p := fun i => if i = s then as else elimMono with haaImpl
  set countableMvPolynomial : Fin 2 → SL(2, ZMod p) → M := fun i h =>
    if i = s then hSfinToFinset ((h⁻¹).1.mulVec (as h)) else hZMod_22 ((h⁻¹).1.mulVec (elimMono h)) with hcM
  have hCoeffInProof_9 : ∀ i, ∀ h ∈ SSImpl i, aaImpl i h ≠ 0 ∧ (h⁻¹).1.mulVec (aaImpl i h) ≠ 0 ∧
      ιM (countableMvPolynomial i h) = corollariesInProof_2 (kkImpl i) p * periodPair_2 (kkImpl i) p ((h⁻¹).1.mulVec (aaImpl i h)) (τ₀ i) ∧
      w'.valuation M (countableMvPolynomial i h) ≤ 1 := by
    intro i h hh
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [extInProof_4, haaImpl, hcM, hkkImpl, ite_true] at hh ⊢
      have ha0 := (hasImpl h hh).1
      have hb0Impl := algebraMapInProof_147 h⁻¹ _ ha0
      have hC : IsIntegral ℤ (ιM.toIntAlgHom (hSfinToFinset ((h⁻¹).1.mulVec (as h)))) := by
        rw [RingHom.toIntAlgHom_apply, hPeriodPairIdentity_6 _ hb0Impl]
        refine isIntegralPeriodPair hT k' p ?_ hb0Impl
        rw [hLeAntisymmIdentity]
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (c : ℤ))
      refine ⟨ha0, hb0Impl, by rw [hPeriodPairIdentity_6 _ hb0Impl, tendstoAtTop_25], ?_⟩
      exact w'.valuation_le_one (K := M) (⟨_, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
    · rw [hgs i hi] at hh ⊢
      simp only [extInProof_4, haaImpl, hcM, hkkImpl, hsg.symm, ite_false] at hh ⊢
      have ha0 := (hagImpl h hh).1
      have hb0Impl := algebraMapInProof_147 h⁻¹ _ ha0
      exact ⟨ha0, hb0Impl, hZMod_24 _ hb0Impl, valuationLeOne_13 hT ιM p w' hl (τ₀ g) A₀ hA₀ nullCondition_18 0
        _ hb0Impl _ (hZMod_24 _ hb0Impl)⟩
  have frameCondition_2 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → red γ ∈ SSImpl i := by
    intro i γ hγ
    by_cases hi : i = s
    · rw [hi, tendstoAtTop_25] at hγ
      rw [hi]
      simp only [extInProof_4, ite_true]
      rw [hSMembership_2, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun U hU hIsOpenImmersionEqHU => hγ (γ * U⁻¹) ?_ ?_⟩
      · rw [← hred, map_mul, map_inv, hIsOpenImmersionEqHU, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      · rw [mul_smul, inv_smul_eq_iff.2 hU.symm]
    · rw [hgs i hi] at hγ ⊢
      simp only [extInProof_4, hsg.symm, ite_false]
      rw [hAddIdentity_10, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e => hγ γ ?_ rfl, fun e => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← hred, e]
        rfl
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ (fun a => Int.cast_neg a), ← hred,
          e, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_neg]
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ h ∈ SSImpl i,
    ((corollariesInProof_2 (kkImpl i) p : ℂ) * periodPair_2 (kkImpl i) p (aaImpl i h) z - ιM (countableMvPolynomial i h)) ^ μ₀ with hT'
  have hlev : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [← hred, map_inv, show red γ = 1 from Subtype.ext hγ, inv_one,
        Matrix.SpecialLinearGroup.coe_one]
    have e := periodPairZMod hT.symmetricInProof (kkImpl i) p (SSImpl i) (aaImpl i) (fun h => ιM (countableMvPolynomial i h)) μ₀ γ z
    simp only [h1, Matrix.one_mulVec] at e
    exact e
  have hexpImpl : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), MDiffHasSumCondition p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ ιM.fieldRange, valuationFieldRange ιM w' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := periodPairGt hT.symmetricInProof_2 (kkImpl i) A hAlgebraMapEqBy_6
      (SSImpl i) (fun h => (red γ⁻¹).1.mulVec (aaImpl i h)) (fun h hh => algebraMapInProof_147 _ _ (hCoeffInProof_9 i h hh).1)
      (fun h => ιM (countableMvPolynomial i h)) (fun h hh => hValuation_3 _ (hCoeffInProof_9 i h hh).2.2.2) μ₀
    refine ⟨B, φ, ?_, fun k => hAlgebraMapEqBy_11 _ (hφ k)⟩
    convert hE using 2 with z
    exact periodPairZMod hT.symmetricInProof (kkImpl i) p (SSImpl i) (aaImpl i) (fun h => ιM (countableMvPolynomial i h)) μ₀ γ z
  have finsuppSingle_53 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (γ • τ₀ i) ≤ ε → ‖T i z‖ ≤ C * ε ^ (N * H.card) := by
    intro i γ hγ
    have hh := frameCondition_2 i γ hγ
    obtain ⟨-, -, hcvImpl, -⟩ := hCoeffInProof_9 i _ hh
    have hPowEqMatrix := hT.symmetricInProof (kkImpl i) p γ (((red γ)⁻¹).1.mulVec (aaImpl i (red γ))) (τ₀ i)
    rw [← hred, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hPowEqMatrix
    rw [hSubsemiring]
    exact distLePeriodPair hT.symmetricInProof_2 (kkImpl i) (SSImpl i) (aaImpl i)
      (fun h hh' => (hCoeffInProof_9 i h hh').1) (fun h => ιM (countableMvPolynomial i h)) μ₀ hh (γ • τ₀ i) (by rw [hcvImpl, hPowEqMatrix])
  obtain ⟨Q₂, isMaximalInProof_12, hAevalEqHmono, hSymmetricHprim, hIsRootEqBy⟩ := evalEqZero_23 hT.symmetricInProof_3 hprim hR ψ hψ
    ιM.fieldRange ιM.mem_fieldRange_self (valuationFieldRange ιM w') (fieldRangeMemFieldRangeSelf ιM w') H hH
    (hlev 0) (hlev 1) (hexpImpl 0) (hexpImpl 1) (finsuppSingle_53 0) (finsuppSingle_53 1)
  set tt : Fin 2 → M := fun i => ∏ h ∈ SSImpl i,
    (algebraMap L M (xRepAlgebraMap (kkImpl i) p (W i) (e i (aaImpl i h))) - countableMvPolynomial i h) ^ μ₀ with httImpl
  have hAlgebraMapNeMapNeZero_3 : ∀ i, ιM (tt i) = T i (τ i) := by
    intro i
    simp only [httImpl, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [← RingHom.comp_apply ιM, algebraMapInProof_164,
      periodPairIdentity_3 ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) (kkImpl i) (aaImpl i h) (hCoeffInProof_9 i h hh).1]
  have htu : ∀ i, w'.valuation M (tt i) = 1 := by
    intro i
    simp only [httImpl, map_prod, map_pow]
    refine Finset.prod_eq_one fun h hh => ?_
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [extInProof_4, haaImpl, hcM, hkkImpl, ite_true] at hh ⊢
      obtain ⟨ha0, hab⟩ := hasImpl h hh
      rw [valuationEqOne_60 hT ιM p hValueNonneg_41 w' valuationInProof_87 c g₀ hSfinToFinset
        (fun v hvImpl => by rw [hPeriodPairIdentity_6 v hvImpl, hg₀]) (as h) _ ha0 (algebraMapInProof_147 h⁻¹ _ ha0)
        (fun U hU e => hab U (by rw [hg₀]; exact hU) e), one_pow]
    · rw [hgs i hi] at hh ⊢
      simp only [extInProof_4, haaImpl, hcM, hkkImpl, hsg.symm, ite_false] at hh ⊢
      obtain ⟨ha0, hNeInProof, hne'⟩ := hagImpl h hh
      obtain ⟨x, hx, hxv⟩ := hmatchImpl 0 (elimMono h) ha0
      have hxe : x = hZMod_22 (elimMono h) := ιM.injective (by rw [hx, hZMod_24 _ ha0])
      have hsep := valuationEqOne_30 hT ιM p hValueNonneg_41 w' valuationInProof_87 (τ₀ g) j₀ hMulLeAdd hValuationIdentity_14.1 hValuationIdentity_14.2 hZMod_22 hZMod_24
        (elimMono h) _ ha0 (algebraMapInProof_147 h⁻¹ _ ha0) (Ne.symm hNeInProof) (fun e => hne' (neg_eq_iff_eq_neg.2 e).symm)
      rw [hxe] at hxv
      have hd : algebraMap L M (xRepAlgebraMap 0 p (W g) (e g (elimMono h))) - hZMod_22 ((h⁻¹).1.mulVec (elimMono h)) =
          (hZMod_22 (elimMono h) - hZMod_22 ((h⁻¹).1.mulVec (elimMono h))) -
            (hZMod_22 (elimMono h) - algebraMap L M (xRepAlgebraMap 0 p (W g) (e g (elimMono h)))) := by
        ring
      rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv),
        hsep, one_pow]
  set eRImpl := ιM.rangeRestrictFieldEquiv with heR
  have hRangeRestrictFieldEquivApplySymm : ∀ k : ιM.fieldRange, ιM (eRImpl.symm k) = k := fun k =>
    congrArg Subtype.val (eRImpl.apply_symm_apply k)
  set maxNonnegative : M := algebraMap L M (algebraMap K L (jInv (W s))) with maxNonnegativeAlgebraMap
  have hValuationEqBy_31 : w'.valuation M maxNonnegative ≤ 1 := by
    have h := w'.valuation_le_one (K := M) (c : 𝓞 M)
    rw [maxNonnegativeAlgebraMap, hjc, map_natCast, map_natCast]
    simpa using h
  set X' : Fin 2 → Polynomial M := fun i => if i = s then Polynomial.C maxNonnegative else Polynomial.X with hX'
  set σ' : MvPolynomial (Fin 2) ιM.fieldRange →+* Polynomial M :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (eRImpl.symm : ιM.fieldRange →+* M)) X' with hσ'
  have hdegImpl : (Q₂.map σ').natDegree = Q₂.natDegree := isMaximalInProof_12.natDegree_map σ'
  refine ⟨Q₂.map σ', tt 0 * tt 1, isMaximalInProof_12.map σ', fun i k => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  ·
    set O := (w'.valuation M).integer
    have hPolynomialEqBy_3 : ∀ j, X' j ∈ Polynomial.lifts O.subtype := by
      intro j
      by_cases hj : j = s
      · simp only [hX', hj, ite_true]
        exact Polynomial.C_mem_lifts O.subtype ⟨maxNonnegative, hValuationEqBy_31⟩
      · simp only [hX', hj, ite_false]
        exact Polynomial.X_mem_lifts O.subtype
    have hmem : σ' (Q₂.coeff i) ∈ Polynomial.lifts O.subtype := by
      rw [(Q₂.coeff i).as_sum, map_sum]
      refine Subsemiring.sum_mem _ fun e _ => ?_
      rw [hσ', MvPolynomial.eval₂Hom_monomial]
      refine Subsemiring.mul_mem _ ?_ (Subsemiring.prod_mem _ fun j _ => Subsemiring.pow_mem _ (hPolynomialEqBy_3 j) _)
      have hvImpl : w'.valuation M (eRImpl.symm ((Q₂.coeff i).coeff e)) ≤ 1 :=
        (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 (hAevalEqHmono i e)
      exact Polynomial.C_mem_lifts O.subtype ⟨_, hvImpl⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem k
    rw [Polynomial.coeff_map, ← hy]
    exact y.2
  ·
    have h₁ : ∀ i, modularFormDiscriminant (τ i) ∈ ιM.fieldRange := fun i => by
      rw [hJLeK i]
      exact ιM.mem_fieldRange_self _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ ιM.fieldRange := by
      rw [← hAlgebraMapNeMapNeZero_3 0, ← hAlgebraMapNeMapNeZero_3 1, ← hρ, ← algebraMapInProof_164, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact ιM.mem_fieldRange_self _
    have hyv : algebraMap L M ρ * (tt 0 * tt 1) = (eRImpl.symm : ιM.fieldRange →+* M) ⟨_, hy⟩ := by
      apply ιM.injective
      rw [RingEquiv.coe_toRingHom, hRangeRestrictFieldEquivApplySymm]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, hAlgebraMapNeMapNeZero_3 0, hAlgebraMapNeMapNeZero_3 1, ← RingHom.comp_apply ιM, algebraMapInProof_164, hρ, mul_assoc]
    set Φ : MvPolynomial (Fin 2) ιM.fieldRange →+* M := MvPolynomial.eval₂Hom
      (eRImpl.symm : ιM.fieldRange →+* M) fun i => algebraMap L M (algebraMap K L (jInv (W i))) with hΦ
    have castAddCard : (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (jInv (W g))))).comp σ' = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hΦ]) fun j => ?_
      by_cases hj : j = s
      · rw [hj]
        simp [hσ', hΦ, hX', maxNonnegativeAlgebraMap]
      · rw [hgs j hj]
        simp [hσ', hΦ, hX', hsg.symm]
    have castAddCard_2 : (eRImpl.symm : ιM.fieldRange →+* M).comp (MvPolynomial.eval ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩]) = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hΦ]) fun j => ?_
      apply ιM.injective
      fin_cases j <;> simp [hΦ, hRangeRestrictFieldEquivApplySymm, hJLeK]
    rw [Polynomial.map_map, castAddCard, ← castAddCard_2, ← Polynomial.map_map, Polynomial.eval_map, hyv,
      Polynomial.eval₂_at_apply, hIsRootEqBy (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  ·
    obtain ⟨C, r₀, hr₀, hbdImpl⟩ := hSymmetricHprim i
    refine ⟨C, r₀, hr₀, fun z ε hε hz => ?_⟩
    have hε0 : 0 ≤ ε := dist_nonneg.trans hz
    set zzImpl : Fin 2 → ℍ := fun j => if j = s then τ₀ s else z with hzzImpl
    have hd : ∀ j, dist (zzImpl j) (τ₀ j) ≤ ε := by
      intro j
      by_cases hj : j = s
      · simp only [hzzImpl, hj, ite_true, dist_self]
        exact hε0
      · simp only [hzzImpl, hj, ite_false]
        rw [hgs j hj]
        exact hz
    have periodPair : ∀ j, (![modularFormDiscriminant (zzImpl 0), modularFormDiscriminant (zzImpl 1)] : Fin 2 → ℂ) j = modularFormDiscriminant (zzImpl j) := by
      intro j
      fin_cases j <;> rfl
    have hhom : (Polynomial.evalRingHom (modularFormDiscriminant z)).comp ((Polynomial.mapRingHom ιM).comp σ') =
        (MvPolynomial.eval ![modularFormDiscriminant (zzImpl 0), modularFormDiscriminant (zzImpl 1)]).comp (MvPolynomial.map ιM.fieldRange.subtype) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hRangeRestrictFieldEquivApplySymm]) fun j => ?_
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, periodPair]
      by_cases hj : j = s
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_true, hzzImpl, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, maxNonnegativeAlgebraMap, ← hJLeK, tendstoAtTop_25]
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_false, hzzImpl, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have hvalImpl : (((Q₂.map σ').coeff i).map ιM).eval (modularFormDiscriminant z) =
        MvPolynomial.eval ![modularFormDiscriminant (zzImpl 0), modularFormDiscriminant (zzImpl 1)] (MvPolynomial.map ιM.fieldRange.subtype (Q₂.coeff i)) := by
      rw [Polynomial.coeff_map]
      exact congrArg (fun φ => φ (Q₂.coeff i)) hhom
    rw [hvalImpl, hdegImpl]
    have h := hbdImpl (zzImpl 0) (zzImpl 1) ε hε (hd 0) (hd 1)
    rwa [hSubsemiring] at h

end Corollaries
