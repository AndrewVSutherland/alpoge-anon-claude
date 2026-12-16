module
public import P.FaltingsHeightBounds.GaussValuationResidues.HneHV

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

theorem hprimeHaveI : AbelianVarietyCondition_4 := by
  intro hLogBound_36 hprime mvPolynomialInProof_1019 hValuationSubringIdentity logHeightLeNum hgen _ M hM h8Impl K _ A σ Ω mvPowerSeriesPderiv hprimeInProof_4 L _ _ _ j i y algebraMapInProof_181 hy
    isOfFinAddOrderInProof_6
  obtain ⟨U, t, u, N, hexpImpl, hdetImpl, hkerImpl⟩ := hprimeInProof_4
  haveI : (idealMvPolynomial_3 L i Ω M).IsPrime := hprime A.dim M L i Ω mvPowerSeriesPderiv
  obtain ⟨hValuationBound, -, hindep⟩ := hValuationSubringIdentity K A σ U t u N M hM hexpImpl hdetImpl
  have hDimIdentity_13 : X (arithmeticAbelianHeights_5 hM) ∉ idealMvPolynomial_3 L i Ω M := mvPolynomialInProof_1019 A.dim M hM L i Ω mvPowerSeriesPderiv
  have hClosedBallMembership : mvPolynomialInProof_419 M L i Ω (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := fun h0 =>
    hDimIdentity_13 (by rw [← ringHomIdentity_6]; exact RingHom.mem_ker.2 h0)
  have hrep : ∀ c, FunctionFieldDimCondition M A i Ω (A.levelMapImpl u N M)
      (mvPolynomialInProof_419 M L i Ω (X c) / mvPolynomialInProof_419 M L i Ω (X (arithmeticAbelianHeights_5 hM))) := fun c =>
    mvPolynomialInProof_543 hLogBound_36 mvPowerSeriesPderiv hM hDimIdentity_13
      (logHeightLeNum M hM h8Impl K A σ Ω U t u N mvPowerSeriesPderiv ⟨hexpImpl, hdetImpl, hkerImpl⟩ L j i y algebraMapInProof_181 hy isOfFinAddOrderInProof_6 c)
  have hMvPolynomialDim_2 : ∀ P : MvPolynomial (CharZeroDerivationRankGermData A.dim M) L,
      aeval (fun c => mvPolynomialInProof_419 M L i Ω (X c) /
        mvPolynomialInProof_419 M L i Ω (X (arithmeticAbelianHeights_5 hM))) P ∈
        intermediateFieldInProof_4 hM (mvPolynomialInProof_419 M L i Ω) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
  have hex : ∀ f : A.functionField, ∃ x ∈ intermediateFieldInProof_4 hM (mvPolynomialInProof_419 M L i Ω),
      DimIsOpenCondition M A i Ω (A.levelMapImpl u N M) f x := by
    intro f
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    obtain ⟨submoduleInProof_24, -, hPolynomialGtAlgebraMap, hSubmodule_34, hSubmodule_30⟩ := isOpenNeZero (A := A) hLogBound_36 mvPowerSeriesPderiv hDimIdentity_13
      isOpen_univ Set.univ_nonempty
    obtain ⟨P, Q, e, h, V, hP, hQ, hHf_14, hV, hNeInProof, hf, hPQ⟩ :=
      hgen M hM h8Impl K A σ Ω U t u N mvPowerSeriesPderiv ⟨hexpImpl, hdetImpl, hkerImpl⟩ f submoduleInProof_24 hPolynomialGtAlgebraMap hSubmodule_34
    obtain ⟨m, w, diagonalFMembership, diagonalFMembershipMvPolynomial, hw, hPj, hQj, hTailInProof_2, hDiagonalFMembership⟩ := existsMvPolynomialLetI i P Q hP hQ
    let ρ := mvPolynomialInProof_419 M L i Ω
    let zc := arithmeticAbelianHeights_5 (g := A.dim) hM
    let D : (Fin A.dim → ℂ) → ℂ := evalInProof_14 i Ω M (X zc ^ e)
    have hD : ∀ z, evalInProof_14 i Ω M (X zc) z ≠ 0 → D z ≠ 0 := fun z hz => by
      have : D z = evalInProof_14 i Ω M (X zc) z ^ e := by simp [D, evalInProof_14]
      rw [this]
      exact pow_ne_zero _ hz
    have hMvPolynomialDim : ∀ (R : MvPolynomial (CharZeroDerivationRankGermData A.dim M) L) (V' : Set (Fin A.dim → ℂ)),
        (∀ z ∈ V', evalInProof_14 i Ω M (X zc) z ≠ 0) → MvPolynomialMvPolynomialCondition_10 M i Ω (ρ R / ρ (X zc) ^ e)
          (fun z => evalInProof_14 i Ω M R z / D z) V' :=
      fun R V' hV' => ⟨R, X zc ^ e, by rw [map_pow], fun z hz => ⟨hD z (hV' z hz), rfl⟩⟩
    let eisensteinSeriesUpperHalfPlane : Fin (m + m) → FractionRingMvPolynomialCarrier_4 M L i Ω :=
      Fin.append (fun j => ρ (diagonalFMembership j) / ρ (X zc) ^ e) (fun j => ρ (diagonalFMembershipMvPolynomial j) / ρ (X zc) ^ e)
    have hLevelMapEqBy : ∀ q, FunctionFieldDimCondition M A i Ω (A.levelMapImpl u N M) (eisensteinSeriesUpperHalfPlane q) := by
      intro q
      induction q using Fin.addCases with
      | left j =>
        simp only [eisensteinSeriesUpperHalfPlane, Fin.append_left]
        rw [powEqAeval_6 ρ hClosedBallMembership (hPj j)]
        exact aevalInProof_24 hrep _
      | right j =>
        simp only [eisensteinSeriesUpperHalfPlane, Fin.append_right]
        rw [powEqAeval_6 ρ hClosedBallMembership (hQj j)]
        exact aevalInProof_24 hrep _
    obtain ⟨n, a, rangeIdentity_3, hrv⟩ := subsetRflSuccMap _ eisensteinSeriesUpperHalfPlane hLevelMapEqBy
    have hyP : ∀ j, eisensteinSeriesUpperHalfPlane (Fin.castAdd m j) = ρ (diagonalFMembership j) / ρ (X zc) ^ e := fun j =>
      Fin.append_left _ _ j
    have hyQ : ∀ j, eisensteinSeriesUpperHalfPlane (Fin.natAdd m j) = ρ (diagonalFMembershipMvPolynomial j) / ρ (X zc) ^ e := fun j =>
      Fin.append_right _ _ j
    let bbImpl := Module.finBasis K L
    let d := Module.finrank K L
    let inlInProof_2 : Fin m → Fin d → A.functionField := fun j l =>
      ∑ k, algebraMap K A.functionField (bbImpl.repr (a (Fin.natAdd m j) k) l) * (f * rangeIdentity_3 k) +
        ∑ k, algebraMap K A.functionField (bbImpl.repr (-a (Fin.castAdd m j) k) l) * rangeIdentity_3 k
    let G : ((Fin A.dim → ℂ) → ℂ) → (Fin n → (Fin A.dim → ℂ) → ℂ) → Fin m → Fin d →
        (Fin A.dim → ℂ) → ℂ := fun hf' hh j l z =>
      ∑ k, σ (bbImpl.repr (a (Fin.natAdd m j) k) l) * (hf' z * hh k z) +
        ∑ k, σ (bbImpl.repr (-a (Fin.castAdd m j) k) l) * hh k z
    have hgEImpl : ∀ (V' : Set (Fin A.dim → ℂ)) (hf' : (Fin A.dim → ℂ) → ℂ)
        (hh : Fin n → (Fin A.dim → ℂ) → ℂ), A.ToOverOpensCondition (A.levelMapImpl u N M) f hf' V' →
        (∀ k, A.ToOverOpensCondition (A.levelMapImpl u N M) (rangeIdentity_3 k) (hh k) V') →
        ∀ j l, A.ToOverOpensCondition (A.levelMapImpl u N M) (inlInProof_2 j l) (G hf' hh j l) V' := by
      intro V' hf' hh hfv hhv j l
      exact ((A.algebraMapGtSum (A.levelMapImpl u N M) _ (fun k => f * rangeIdentity_3 k)
        (fun k z => hf' z * hh k z) fun k => hfv.mul A _ (hhv k)).add A _
        (A.algebraMapGtSum (A.levelMapImpl u N M) _ rangeIdentity_3 hh hhv)).congr A _ fun z _ => rfl
    have hHfDim : ∀ (hf' : (Fin A.dim → ℂ) → ℂ) (hh : Fin n → (Fin A.dim → ℂ) → ℂ) j z,
        ∑ l, i (bbImpl l) * G hf' hh j l z =
          hf' z * (∑ k, i (a (Fin.natAdd m j) k) * hh k z) -
            ∑ k, i (a (Fin.castAdd m j) k) * hh k z := by
      intro hf' hh j z
      simp only [G, mul_add, Finset.sum_add_distrib]
      rw [reprEqSum bbImpl σ i algebraMapInProof_181, reprEqSum bbImpl σ i algebraMapInProof_181 (fun k => -a (Fin.castAdd m j) k)]
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hzeroImpl : ∀ j l, inlInProof_2 j l = 0 := by
      obtain ⟨Vleft, hVleft, hV1, hne1, hh, hhv, hContDiffOnIdentity⟩ := hrv V hV hNeInProof
      let e' : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
      have hlinImpl : (letI := σ.toAlgebra; LinearIndependent K
          fun q : Fin (d * m) => i (bbImpl (e'.symm q).1) * w (e'.symm q).2) := by
        letI : Algebra L ℂ := i.toAlgebra
        letI : Algebra K ℂ := σ.toAlgebra
        haveI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun k => by
          simp only [RingHom.algebraMap_toAlgebra, ← algebraMapInProof_181, RingHom.comp_apply]
        have := (linearIndependent_smul bbImpl.linearIndependent hw).comp e'.symm e'.symm.injective
        convert this using 1
        funext q
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      have hY : ∀ j, ∀ z ∈ Vleft, (∑ k, i (a (Fin.castAdd m j) k) * hh k z) =
          evalInProof_14 i Ω M (diagonalFMembership j) z / D z ∧
          (∑ k, i (a (Fin.natAdd m j) k) * hh k z) = evalInProof_14 i Ω M (diagonalFMembershipMvPolynomial j) z / D z := by
        intro j z hz
        have h1 := hContDiffOnIdentity (Fin.castAdd m j)
        have h2 := hContDiffOnIdentity (Fin.natAdd m j)
        rw [hyP] at h1
        rw [hyQ] at h2
        exact ⟨h1.valueCons (hMvPolynomialDim _ _ fun z hz => hSubmodule_30 z (hHf_14 (hVleft hz))) z hz,
          h2.valueCons (hMvPolynomialDim _ _ fun z hz => hSubmodule_30 z (hHf_14 (hVleft hz))) z hz⟩
      have hallImpl := hindep _ (fun q => i (bbImpl (e'.symm q).1) * w (e'.symm q).2)
        (fun q => inlInProof_2 (e'.symm q).2 (e'.symm q).1) (fun q => G h hh (e'.symm q).2 (e'.symm q).1)
        Vleft hV1 hne1 hlinImpl (fun q => hgEImpl Vleft h hh (hf.mono A _ hVleft) hhv _ _) (fun z hz => by
          obtain ⟨hQz, botInProof_2⟩ := hPQ z (hVleft hz)
          have hDz := hD z (hSubmodule_30 z (hHf_14 (hVleft hz)))
          rw [show (∑ q, i (bbImpl (e'.symm q).1) * w (e'.symm q).2 *
              G h hh (e'.symm q).2 (e'.symm q).1 z) =
              ∑ p : Fin d × Fin m, i (bbImpl p.1) * w p.2 * G h hh p.2 p.1 z from
            e'.symm.sum_comp (fun p : Fin d × Fin m => i (bbImpl p.1) * w p.2 * G h hh p.2 p.1 z),
            Fintype.sum_prod_type, Finset.sum_comm]
          have hj : ∀ j, ∑ l, i (bbImpl l) * w j * G h hh j l z =
              w j * (h z * (evalInProof_14 i Ω M (diagonalFMembershipMvPolynomial j) z / D z) - evalInProof_14 i Ω M (diagonalFMembership j) z / D z) := by
            intro j
            rw [← ((hY j) z hz).1, ← ((hY j) z hz).2, ← hHfDim h hh j z, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_congr rfl fun j _ => hj j]
          have hPz : eval (fun c => expInProof_2 M Ω z c) P =
              ∑ j, w j * evalInProof_14 i Ω M (diagonalFMembership j) z := hTailInProof_2 _
          have hEvalIdentity_40 : eval (fun c => expInProof_2 M Ω z c) Q =
              ∑ j, w j * evalInProof_14 i Ω M (diagonalFMembershipMvPolynomial j) z := hDiagonalFMembership _
          have key : h z * eval (fun c => expInProof_2 M Ω z c) Q -
              eval (fun c => expInProof_2 M Ω z c) P = 0 := by
            rw [botInProof_2, div_mul_cancel₀ _ hQz, sub_self]
          rw [hPz, hEvalIdentity_40] at key
          have : ∑ j, w j * (h z * (evalInProof_14 i Ω M (diagonalFMembershipMvPolynomial j) z / D z) -
              evalInProof_14 i Ω M (diagonalFMembership j) z / D z) =
              (h z * ∑ j, w j * evalInProof_14 i Ω M (diagonalFMembershipMvPolynomial j) z -
                ∑ j, w j * evalInProof_14 i Ω M (diagonalFMembership j) z) / D z := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by field_simp
          rw [this, key, zero_div])
      intro j l
      simpa [e'] using hallImpl (e' (l, j))
    obtain ⟨z₁, hz₁⟩ := hNeInProof
    have hSpanIdentity_3 : ∑ j, w j * evalInProof_14 i Ω M (diagonalFMembershipMvPolynomial j) z₁ ≠ 0 := by
      have : eval (fun c => expInProof_2 M Ω z₁ c) Q =
          ∑ j, w j * evalInProof_14 i Ω M (diagonalFMembershipMvPolynomial j) z₁ := hDiagonalFMembership _
      rw [← this]
      exact (hPQ z₁ hz₁).1
    obtain ⟨j₀, -, hMulLeAdd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSpanIdentity_3
    have hEvalNeRightNeZeroOfMul : evalInProof_14 i Ω M (diagonalFMembershipMvPolynomial j₀) z₁ ≠ 0 := right_ne_zero_of_mul hMulLeAdd
    have hQrel : diagonalFMembershipMvPolynomial j₀ ∉ idealMvPolynomial_3 L i Ω M := fun hmem =>
      hEvalNeRightNeZeroOfMul ((mvPolynomialIff_5 i Ω _).1 hmem z₁)
    refine ⟨ρ (diagonalFMembership j₀) / ρ (diagonalFMembershipMvPolynomial j₀), ?_, ?_⟩
    · have hpowImpl : ρ (X zc) ^ e ≠ 0 := pow_ne_zero _ hClosedBallMembership
      rw [← div_div_div_cancel_right₀ hpowImpl, powEqAeval_6 ρ hClosedBallMembership (hPj j₀),
        powEqAeval_6 ρ hClosedBallMembership (hQj j₀)]
      exact div_mem (hMvPolynomialDim_2 _) (hMvPolynomialDim_2 _)
    · intro V₀ locInl hneInProof
      obtain ⟨uniformPointsIffValuationSubring, hHf_8, hW1Impl, hHf_12, hHf_9⟩ :=
        isOpenNeZero (A := A) hLogBound_36 mvPowerSeriesPderiv hQrel locInl hneInProof
      obtain ⟨IsOpenConvexCondition, hHf_15, hW2Impl, hHf_11, hHf_17⟩ :=
        isOpenNeZero (A := A) hLogBound_36 mvPowerSeriesPderiv hDimIdentity_13 hW1Impl hHf_12
      obtain ⟨Vright, hVright, hV2, hne2, hh, hhv, hContDiffOnIdentity⟩ := hrv IsOpenConvexCondition hW2Impl hHf_11
      obtain ⟨hf', MvPolynomialHasSumCondition, hHfVright, hV3, hCoeffNeOneNeZero, -, hfv⟩ := hValuationBound f Vright hV2 hne2
      refine ⟨MvPolynomialHasSumCondition, hHfVright.trans (hVright.trans (hHf_15.trans hHf_8)), hV3, hCoeffNeOneNeZero, hf', hfv, diagonalFMembership j₀,
        diagonalFMembershipMvPolynomial j₀, rfl, fun z hz => ⟨hHf_9 z (hHf_15 (hVright (hHfVright hz))), ?_⟩⟩
      have hValuePos_26 : ∀ z ∈ MvPolynomialHasSumCondition, evalInProof_14 i Ω M (X zc) z ≠ 0 := fun z hz => hHf_17 z (hVright (hHfVright hz))
      have hLevelMapIdentity : ∀ k, A.ToOverOpensCondition (A.levelMapImpl u N M) (rangeIdentity_3 k) (hh k) MvPolynomialHasSumCondition := fun k =>
        (hhv k).mono A _ hHfVright
      have hG : ∀ l, G hf' hh j₀ l z = 0 := by
        intro l
        have hvImpl := hgEImpl MvPolynomialHasSumCondition hf' hh hfv hLevelMapIdentity j₀ l
        rw [hzeroImpl j₀ l] at hvImpl
        have hLevelMapEqBy_2 : A.ToOverOpensCondition (A.levelMapImpl u N M) (0 : A.functionField) (fun _ => 0) MvPolynomialHasSumCondition := by
          simpa using A.algebraMapGt_5 (A.levelMapImpl u N M) (0 : K) MvPolynomialHasSumCondition
        exact hvImpl.isomorphicImpl A _ hLevelMapEqBy_2 z hz
      have hRangeEqSumNonneg := hHfDim hf' hh j₀ z
      simp only [hG, mul_zero, Finset.sum_const_zero] at hRangeEqSumNonneg
      have h1 := hContDiffOnIdentity (Fin.castAdd m j₀)
      have h2 := hContDiffOnIdentity (Fin.natAdd m j₀)
      rw [hyP] at h1
      rw [hyQ] at h2
      have e1 := (h1.mono hHfVright).valueCons (hMvPolynomialDim _ _ hValuePos_26) z hz
      have e2 := (h2.mono hHfVright).valueCons (hMvPolynomialDim _ _ hValuePos_26) z hz
      rw [e1, e2] at hRangeEqSumNonneg
      have hDz := hD z (hValuePos_26 z hz)
      have hQz := hHf_9 z (hHf_15 (hVright (hHfVright hz)))
      rw [eq_div_iff hQz]
      field_simp at hRangeEqSumNonneg
      linear_combination -hRangeEqSumNonneg
  choose φ₀ hSubmoduleIdentity_7 hφ using hex
  have hCompDerIdentity : ∀ f x, DimIsOpenCondition M A i Ω (A.levelMapImpl u N M) f x → φ₀ f = x :=
    fun f x hx => (hφ f).eq hLogBound_36 mvPowerSeriesPderiv hx
  have hLevelMap : ∀ k : K, DimIsOpenCondition M A i Ω (A.levelMapImpl u N M)
      (algebraMap K A.functionField k) (algebraMap L _ (algebraMap K L k)) :=
    algebraMapFunctionField algebraMapInProof_181
  let φ : A.functionField →+* intermediateFieldInProof_4 hM (mvPolynomialInProof_419 M L i Ω) :=
    { toFun := fun f => ⟨φ₀ f, hSubmoduleIdentity_7 f⟩
      map_one' := Subtype.ext (hCompDerIdentity 1 1 (by simpa using hLevelMap 1))
      map_mul' := fun f f' => Subtype.ext (hCompDerIdentity _ _ ((hφ f).mul (hφ f')))
      map_zero' := Subtype.ext (hCompDerIdentity 0 0 (by simpa using hLevelMap 0))
      map_add' := fun f f' => Subtype.ext (hCompDerIdentity _ _ ((hφ f).add (hφ f'))) }
  have incInProof : ∀ f, ((φ f : intermediateFieldInProof_4 hM (mvPolynomialInProof_419 M L i Ω)) :
      FractionRingMvPolynomialCarrier_4 M L i Ω) = φ₀ f := fun f => rfl
  refine ⟨FractionRingMvPolynomialCarrier_4 M L i Ω, inferInstance, inferInstance, mvPolynomialInProof_419 M L i Ω, φ,
    mvPolynomialInProof_678 M L i Ω, ?_, ?_, ?_⟩
  · exact RingHom.ext fun k => Subtype.ext (hCompDerIdentity _ _ (hLevelMap k))
  · intro n x hx
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    let bbImpl := Module.finBasis K L
    rw [Fintype.linearIndependent_iff] at hx
    apply linearIndependentInProof_10
    intro g hg
    obtain ⟨V, -, hV, hNeInProof, h, hh⟩ := DimIsOpenCondition.polynomialNeNum n x (fun k => φ₀ (x k))
      (fun k => hφ (x k)) Set.univ isOpen_univ Set.univ_nonempty
    have hzeroImpl : ∑ k, algebraMap L (FractionRingMvPolynomialCarrier_4 M L i Ω) (g k) * φ₀ (x k) = 0 := by
      have := congrArg Subtype.val hg
      rw [AddSubmonoidClass.coe_finset_sum] at this
      exact this
    have hAevalEqAlgebraMap_3 := algebraMapGtSum_2 hNeInProof g (fun k => φ₀ (x k)) h (fun k => (hh k).2)
    rw [hzeroImpl] at hAevalEqAlgebraMap_3
    have hz0Impl : MvPolynomialMvPolynomialCondition_10 M i Ω (0 : FractionRingMvPolynomialCarrier_4 M L i Ω) (fun _ => 0) V := by
      simpa using algebraMapGt_13 M i Ω (0 : L) V
    have hsum : ∀ z ∈ V, ∑ k, i (g k) * h k z = 0 := hAevalEqAlgebraMap_3.valueCons hz0Impl
    let cc : Fin n → Fin (Module.finrank K L) → K := fun k l => bbImpl.repr (g k) l
    have hig : ∀ k, i (g k) = ∑ l, σ (cc k l) * i (bbImpl l) := by
      intro k
      conv_lhs => rw [← bbImpl.sum_repr (g k)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← algebraMapInProof_181]
      rfl
    have hlinImpl : (letI := σ.toAlgebra; LinearIndependent K fun l => i (bbImpl l)) := by
      letI := σ.toAlgebra
      let e : L →ₗ[K] ℂ :=
        { toFun := i
          map_add' := map_add i
          map_smul' := fun k ℓ => by
            simp only [Algebra.smul_def, map_mul, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
              ← algebraMapInProof_181, RingHom.comp_apply] }
      exact bbImpl.linearIndependent.map' e (LinearMap.ker_eq_bot.2 i.injective)
    have hallImpl := hindep _ (fun l => i (bbImpl l))
      (fun l => ∑ k, algebraMap K A.functionField (cc k l) * x k)
      (fun l z => ∑ k, σ (cc k l) * h k z) V hV hNeInProof hlinImpl
      (fun l => A.algebraMapGtSum (A.levelMapImpl u N M) (fun k => cc k l) x h fun k => (hh k).1)
      (fun z hz => by
        rw [← hsum z hz]
        simp only [hig, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hcc : ∀ l k, cc k l = 0 := fun l =>
      hx (fun k => cc k l) (by simpa [Algebra.smul_def] using hallImpl l)
    intro k
    exact bbImpl.ext_elem fun l => by rw [map_zero, Finsupp.zero_apply]; exact hcc l k
  · let S := Subfield.closure
      (Set.range (algebraMap L (intermediateFieldInProof_4 hM (mvPolynomialInProof_419 M L i Ω))) ∪ Set.range φ)
    let S' : Subfield (FractionRingMvPolynomialCarrier_4 M L i Ω) :=
      S.map (intermediateFieldInProof_4 hM (mvPolynomialInProof_419 M L i Ω)).val.toRingHom
    have hLipschitzOnWithIdentity : ∀ a : L, algebraMap L (FractionRingMvPolynomialCarrier_4 M L i Ω) a ∈ S' := fun a =>
      Subfield.mem_map.2 ⟨algebraMap L (intermediateFieldInProof_4 hM (mvPolynomialInProof_419 M L i Ω)) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
    have hHf_5 : ∀ f, φ₀ f ∈ S' := fun f =>
      Subfield.mem_map.2 ⟨φ f, Subfield.subset_closure (Or.inr ⟨f, rfl⟩), incInProof f⟩
    have infinitePlaceInProof_41 : ∀ c, mvPolynomialInProof_419 M L i Ω (X c) /
        mvPolynomialInProof_419 M L i Ω (X (arithmeticAbelianHeights_5 hM)) ∈ S' := by
      intro c
      obtain ⟨submoduleInProof_24, -, hPolynomialGtAlgebraMap, hSubmodule_34, hSubmodule_30⟩ := isOpenNeZero (A := A) hLogBound_36 mvPowerSeriesPderiv hDimIdentity_13
        isOpen_univ Set.univ_nonempty
      obtain ⟨n, a, f, hfam⟩ := logHeightLeNum M hM h8Impl K A σ Ω U t u N mvPowerSeriesPderiv
        ⟨hexpImpl, hdetImpl, hkerImpl⟩ L j i y algebraMapInProof_181 hy isOfFinAddOrderInProof_6 c
      obtain ⟨h, V, hHf_14, hV, hNeInProof, hf, hrel⟩ := hfam submoduleInProof_24 hPolynomialGtAlgebraMap hSubmodule_34
      obtain ⟨V', hVBound, hV', hne', h', hh'⟩ := DimIsOpenCondition.polynomialNeNum n f
        (fun k => φ₀ (f k)) (fun k => hφ (f k)) V hV hNeInProof
      have hsum := algebraMapGtSum_2 hne' a (fun k => φ₀ (f k)) h' (fun k => (hh' k).2)
      have hRationalPointUnivCard : MvPolynomialMvPolynomialCondition_10 M i Ω
          (mvPolynomialInProof_419 M L i Ω (X c) / mvPolynomialInProof_419 M L i Ω (X (arithmeticAbelianHeights_5 hM)))
          (fun z => ∑ k, i (a k) * h' k z) V' := by
        refine ⟨X c, X (arithmeticAbelianHeights_5 hM), rfl, fun z hz => ⟨hSubmodule_30 z (hHf_14 (hVBound hz)), ?_⟩⟩
        have e1 : ∀ k, h' k z = h k z := fun k =>
          (hh' k).1.isomorphicImpl A _ ((hf k).mono A _ hVBound) z hz
        simp only [e1, evalIdentity_285]
        rw [← hrel z (hVBound hz)]
        rfl
      rw [← hsum.eq hLogBound_36 mvPowerSeriesPderiv hV' hne' hRationalPointUnivCard]
      exact sum_mem fun k _ => mul_mem (hLipschitzOnWithIdentity _) (hHf_5 _)
    let I' := S'.toIntermediateField hLipschitzOnWithIdentity
    have hle : intermediateFieldInProof_4 hM (mvPolynomialInProof_419 M L i Ω) ≤ I' := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨c, rfl⟩; exact infinitePlaceInProof_41 c)
    refine eq_top_iff.2 fun s _ => ?_
    have hs : (s : FractionRingMvPolynomialCarrier_4 M L i Ω) ∈ S' := hle s.2
    obtain ⟨s', hs', hss'⟩ := hs
    have : s' = s := Subtype.ext hss'
    exact this ▸ hs'


end Arithmetic.AbelianHeights
