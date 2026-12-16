module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalNeZero2
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AevalNeZero
public import P.EffectiveFaltingsCosets.EffectiveCosetList.UnionEqNumberField
public import P.EffectiveFaltingsCosets.EffectiveCosetList.FinrankLeProd
public import P.EffectiveFaltingsCosets.EffectiveCosetList.SubMemSubring
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalNeEval
public import P.EffectiveFaltingsCosets.EffectiveCosetList.Derivation
public import P.EffectiveFaltingsCosets.EffectiveCosetList.HeightLeFinrank
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GHG
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalToRingHom

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

namespace GPointConditionCondition_2

private theorem monoHp {S : UltrafilterTendstoTendstoCharZero} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.GenCardCondition g θ) :
    S.GenCardCondition g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60.mono h, hHbasis_15⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem quotOfSize {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : QuotOfSize e w t) : QuotOfSize e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem evalEqZero_69 {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : Specialises (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let supportEqAlgebraMap : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ supportEqAlgebraMap (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp supportEqAlgebraMap =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ supportEqAlgebraMap (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ supportEqAlgebraMap (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp supportEqAlgebraMap)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private theorem aevalEqZero_149 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) (q : MvPolynomial n E) (hq : aeval t q = 0) :
    aeval (fun i => φ ⟨t i, ht i⟩) q = 0 := by
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

set_option maxHeartbeats 1000000 in
theorem gBound_10 {G G' G'' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (hJ' : ClosedConditionDimCondition 1 G' G'') (hT : BallEtaleSizedIteratesData G)
    (logMax_19 : CharZeroCardCondition_2 G G') (hBallMembership_3 : PointCondition_2 G) (mDifferentiableAt : CharZeroIsAlgClosedCondition_31 G) (hFPImpl : CharZeroIsAlgClosedCondition_30 G)
    (hTSubsetIcc : PointSupportMatrixCondition G) (hSW : NumberFieldFinrankCondition_48 G) (hTsubH : CharZeroLamCondition G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous σ)
    (sizedInProof_31 : ∀ i, Sized g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (z : Fin (S.r + 1) → F) (P : S.G.Point S.E)
    (hP : P.SrcCompatAevalIffTgtData fun l => algebraMap F S.E (z l)) (subringInProof_502 : P.subringInProof_3 σ) :
    ∃ (H : AddSubgroup (S.G.Point S.E)) (Q : S.G.Point S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.PointAlgebraicIndependentCondition (G'' g) H ∧ Q.SrcCompatAevalIffTgtData (fun l => (y l : S.E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).subringInProof_3 σ) ∧ finrank F F' ≤ G'' g ∧
        logHeight y ≤ G'' g * S.ω.heightOneSpectrumValuation_2 z + atSum G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : ValuationCondition G := hJImpl.1
  obtain ⟨hlt, -, -, hiterImpl, hsum, -⟩ := iterateSuccPos G hG
  obtain ⟨o, hΛ, ho⟩ := hP.interiorInProof
  have hzo : z o ≠ 0 := fun h => ho (by simp [h])
  set x : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (z l / z o) with hxdef
  have hPx : P.SrcCompatAevalIffTgtData x := by
    convert hP.smul (inv_ne_zero ho) using 1
    funext l
    simp [x, div_eq_inv_mul]
  have hx : S.ω.AevalCondition o x := ⟨hΛ, by simp [x, hzo], fun i => hPx.aevalIffEval S.homogeneous i⟩
  have aevalInProof_84 : ∀ i, aeval x (σ i) = 0 := (hPx.subringIffEval hσ).1 subringInProof_502
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, hHiterIdentity, hξ, hHomogeneous, hbasis, hHbasisHspec, hspec, hAevalNeZero_3⟩ :=
    aevalNeZero_6 hG logMax_19 S hS sizedInProof_31 hx aevalInProof_84 le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨submoduleBinaryPolynomial, hPW⟩ : ∃ submoduleBinaryPolynomial : S.G.Point Ω, submoduleBinaryPolynomial.SrcCompatAevalIffTgtData ξ :=
    LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.AlgebraicIndependentAlgOfSize_2 m submoduleBinaryPolynomial o ξ T := ⟨hξ, hPW, hbasis.1, hHbasisHspec⟩
  have hValuationIdentity_2 : S.GenCardCondition m θ := monoHp hgm hS
  have hMonoHpIdentity : S.GenCardCondition (G m) θ := monoHp (hlt m).le hValuationIdentity_2
  obtain ⟨C, ⟨Γ⟩⟩ := mDifferentiableAt S m θ hValuationIdentity_2 Ω submoduleBinaryPolynomial o ξ T hSP hbasis
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨IntermediateFieldCondition_2, η, H, δ, o', b, T', hη, hqcImpl, hHstab_8, homogeneousInProof_3, hδ, supportMatrix_5, hstab, hHstab_7⟩ :=
    hFPImpl S (G m) θ hMonoHpIdentity Ω C submoduleBinaryPolynomial o ξ Γ
  obtain ⟨K₀, _, _, _, _, Z, finiteIndexInProof_14, isOfFinOrderInProof_8, T₀, hZImpl, hZu⟩ := hBallMembership_3 S m θ hValuationIdentity_2 K o₁ ζ hgen
  obtain ⟨N, n, finiteIndexInProof_20, y, hNle, hy, hint⟩ := hTSubsetIcc S (G m) θ hMonoHpIdentity K₀ Z finiteIndexInProof_14 isOfFinOrderInProof_8 T₀ hZImpl hZu Ω C submoduleBinaryPolynomial o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨hLe_96, hDerivation_15, hDerivation_14⟩ := derivationInProof_30 S C Γ hN n finiteIndexInProof_20 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := hiterImpl 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := hiterImpl 2 3 m m (by norm_num) le_rfl
  have hcard3 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (hiterImpl 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 hNle).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, coneInProof_47, hLogHeightIdentity, hFInProof_5⟩ := hTsubH S (G^[3] m) θ (monoHp (hgm.trans ((hlt m).le.trans h13)) hS) C Γ.a N Γ.p Γ.u n finiteIndexInProof_20
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN hcard3 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => exceptionalInProof h13 (Γ.hExceptionalGtLam i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => hLe_96 j D i⟩) hDerivation_15
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hdata, -⟩ := hS
    exact hdata.2.2.2.1.trans hgm
  have depCondition_6 : G m ≤ G^[4] m := hiterImpl 1 4 m m (by norm_num) le_rfl
  have zModCastHom_3 : G (G m) ≤ G^[4] m := hiterImpl 2 4 m m (by norm_num) le_rfl
  have hMeasurableConstIdentity : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (hiterImpl 1 2 m m (by norm_num) le_rfl)
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : FieldCharZeroCharZeroQuotData := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  let elimAlgebraMap_8 : Option (Fin N) × Fin (S.r + 1) → Ω := fun q => q.1.elim (ξ q.2) fun j => algebraMap C Ω (y j q.2)
  have hCardinalEqCard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have hCardEqBy_148 : Fintype.card (Option (Fin N) × Fin (S.r + 1)) ≤ G^[4] m := by
    have hN1 : N + 1 ≤ G^[3] m := (hsum 2 m N 1 hNle hMeasurableConstIdentity).1
    have hr3Impl : S.r + 1 ≤ G^[3] m := hr1.trans ((hlt m).le.trans h13)
    have := (hsum 3 m (N + 1) (S.r + 1) hN1 hr3Impl).2.1
    simpa [Fintype.card_prod, Fintype.card_option] using this
  have finInfLeD : EB.FamImpl (G^[4] m) elimAlgebraMap_8 := by
    refine ⟨hCardinalEqCard, hCardEqBy_148, fun q => ?_⟩
    rcases q with ⟨_ | j, l⟩
    · exact (Γ.size l).mono depCondition_6
    · exact (algOfSizeGtAlgebraMap _ ((hy j).2.2.2.1 l).1).mono zModCastHom_3
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨hpS, ValuationSubringOverCondition, hSumMemRange_2, hSneImpl, hR0Impl, factorialInProof_189, hPullIdentity⟩ := hSW EB (G^[4] m) S.r N S.ω.Λ elimAlgebraMap_8 finInfLeD fun O hO hO' => by
    obtain ⟨j, hj⟩ := hint O (fun c => algebraMapMemO_3 O hO c) hO'
    exact ⟨j, hj⟩
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with hWdef
  set algebraMapInl_3 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x with finitePlace_28
  set algebraMapIdentity_13 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) fun l => z l / z o with elimInProof_178
  have hxF : algebraMapInl_3 = fun i => algebraMap F S.E (algebraMapIdentity_13 i) := by
    funext i
    rcases i with _ | l
    · exact IsScalarTower.algebraMap_apply S.k F S.E θ
    · rfl
  have hWx : MvPolynomialAevalCondition_3 S.E W algebraMapInl_3 := by
    have h := elimGt_25 (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      rcases i with _ | l
      · exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      · rfl
    rw [e]
    exact h
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let mvPolynomialEqEval_3 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) ξ)
  have depInProof_131 : G m ≤ G^[5] m := hiterImpl 1 5 m m (by norm_num) le_rfl
  have hPowEqPowLePowRight_2 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have hFamEqBy : EB.FamImpl (G^[4] m) W := by
    refine ⟨hCardinalEqCard, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.algOfSizeAlgebraMap hValuationIdentity_2 v).mono (((hlt m).le.trans depCondition_6))
      · exact (Γ.size l).mono depCondition_6
  have hquot : ∀ q, QuotOfSize (G^[5] m) W (mvPolynomialEqEval_3 q) := by
    rintro ((_ | (⟨i, b⟩ | ⟨j, l⟩)) | (i | l))
    · refine ⟨X none, 1, ((boundedDegree_2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (hMeasurableConstIdentity.trans (hiterImpl 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (boundedDegree_2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : mvPolynomialEqEval_3 (Sum.inl (some (Sum.inl (i, b)))) = algebraMap S.E Ω (Γ.lam i b) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact quotOfSize depInProof_131 (Γ.hExceptionalGtLam i b).2
    · exact quotOfSize hPowEqPowLePowRight_2 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ hFamEqBy
        ((algOfSizeGtAlgebraMap _ ((hy j).2.2.2.1 l).1).mono zModCastHom_3) ((hy j).2.2.2.1 l).2)
    · exact quotOfSize depInProof_131 (Γ.quot i)
    · refine ⟨X (some l), 1, ((boundedDegree_2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 _).mono
        (hMeasurableConstIdentity.trans (hiterImpl 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (boundedDegree_2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        rfl
  choose matrixInProof_10 rNeEval hqa hqb hPolynomialDistinct_2 hQEqAeval using hquot
  choose leadingCoeffInProof_4 leadingCoeffInProof_2 leadingCoeffInProof_3 hSumEqDivLeIff using fun l => aevalNeEval_2 hu (hHstab_8 l)
  let supportEqAlgebraMap : MvPolynomial (Fin Γ.a) ℤ →+*
      MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ :=
    (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let hGt_39 := fun l => (leadingCoeffInProof_4 l).map supportEqAlgebraMap
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hdata, -⟩ := hS
    exact hdata.2.2.2.2.2.1.trans hgm
  have hCardIdentity_8 : Fintype.card (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ≤ G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have hCardEqBy_11 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp hCardEqBy_11).2.1
    have hr2Impl : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hiterImpl 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNle hr2Impl).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (hiterImpl 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (hiterImpl 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha).1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hPowEqLeTrans_6 : G^[5] m ≤ G^[6] m := hiterImpl 5 6 m m (by norm_num) le_rfl
    linarith
  have hPowEqHiter_2 : G^[5] m ≤ G^[50] m := hiterImpl 5 50 m m (by norm_num) le_rfl
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)))) ≤ G^[50] m := by
    intro g'' memComplSingletonIff_7
    have h6Impl := (hsum 6 m _ _ (hiterImpl 5 6 m m (by norm_num) le_rfl) memComplSingletonIff_7).1
    have h7 := (hsum 7 m _ _ h6Impl (hCardIdentity_8.trans (hiterImpl 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := hiterImpl 9 50 m m (by norm_num) le_rfl
  have hbx : ∀ q, aeval algebraMapInl_3 (rNeEval q) ≠ 0 := fun q => hAevalNeZero_3 _ ((hqb q).mono hPowEqHiter_2) (hPolynomialDistinct_2 q)
  have hR : ∀ l, (hGt_39 l).eval₂ (aeval mvPolynomialEqEval_3).toRingHom (algebraMap C Ω (η l)) = 0 := by
    intro l
    rw [Polynomial.eval₂_map]
    have e : (aeval mvPolynomialEqEval_3).toRingHom.comp supportEqAlgebraMap =
        (aeval fun i => algebraMap C Ω (Γ.u i)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show aeval mvPolynomialEqEval_3 (rename (Sum.inr ∘ Sum.inl) p) = aeval (fun i => algebraMap C Ω (Γ.u i)) p
      rw [aeval_rename]
      rfl
    rw [e]
    exact eval₂_map (algebraMap C Ω) Γ.u (leadingCoeffInProof_4 l) (η l) (hSumEqDivLeIff l)
  have hlead : ∀ l, aeval (fun q => aeval algebraMapInl_3 (matrixInProof_10 q) / aeval algebraMapInl_3 (rNeEval q)) (hGt_39 l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))]
    refine aevalNeZero_14 hG (hM _ (hiterImpl 2 6 m m (by norm_num) le_rfl)) W algebraMapInl_3 hAevalNeZero_3 matrixInProof_10 rNeEval (fun q => ⟨hqa q, hqb q⟩) mvPolynomialEqEval_3 hPolynomialDistinct_2 hQEqAeval _
      (((leadingCoeffInProof_2 l).2 _).rename _) ?_
    change aeval mvPolynomialEqEval_3 (rename (Sum.inr ∘ Sum.inl) (leadingCoeffInProof_4 l).leadingCoeff) ≠ 0
    rw [aeval_rename]
    have e : aeval (mvPolynomialEqEval_3 ∘ (Sum.inr ∘ Sum.inl)) (leadingCoeffInProof_4 l).leadingCoeff = algebraMap C Ω (aeval Γ.u (leadingCoeffInProof_4 l).leadingCoeff) := by
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e]
    exact fun h => leadingCoeffInProof_3 l ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h)
  obtain ⟨A, φ, hAMembership, hwA, algebraMapInProof_165, hEqInProof_52, hφw, hGInProof_13⟩ :=
    hwEqZero W algebraMapInl_3 hWx matrixInProof_10 rNeEval mvPolynomialEqEval_3 hbx hQEqAeval (fun l => algebraMap C Ω (η l)) hGt_39 hR hlead
  have iooCarrier : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval algebraMapInl_3 p = algebraMap F S.E (aeval algebraMapIdentity_13 p) := by
    intro p
    rw [hxF, ← aeval_algebraMap_apply]
    rfl
  let arithmeticSearchHeights : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → F := fun q => aeval algebraMapIdentity_13 (matrixInProof_10 q) / aeval algebraMapIdentity_13 (rNeEval q)
  have mvPolynomialInProof_1026 : ∀ q, φ ⟨mvPolynomialEqEval_3 q, hwA q⟩ = algebraMap F S.E (arithmeticSearchHeights q) := fun q => by rw [hφw q, iooCarrier, iooCarrier, map_div₀]
  have hSpecialisesEqHspec : Specialises mvPolynomialEqEval_3 arithmeticSearchHeights := specialisesInProof A φ mvPolynomialEqEval_3 hwA arithmeticSearchHeights mvPolynomialInProof_1026
  have hNeInProof : ∀ (f : MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ) (g'' : ℕ), g'' ≤ G^[6] m → Bounded g'' f → aeval mvPolynomialEqEval_3 f ≠ 0 →
      aeval arithmeticSearchHeights f ≠ 0 := by
    intro f g'' hg hf hfw h0
    refine aevalNeZero_14 hG (hM g'' hg) W algebraMapInl_3 hAevalNeZero_3 matrixInProof_10 rNeEval (fun q => ⟨hqa q, hqb q⟩) mvPolynomialEqEval_3 hPolynomialDistinct_2 hQEqAeval f hf hfw ?_
    have e : (fun q => aeval algebraMapInl_3 (matrixInProof_10 q) / aeval algebraMapInl_3 (rNeEval q)) = algebraMap F S.E ∘ arithmeticSearchHeights :=
      funext fun q => by rw [Function.comp_apply, iooCarrier, iooCarrier, map_div₀]
    rw [e, aeval_algebraMap_apply, h0, map_zero]
  have hInrIdentity_51 : ∀ l, arithmeticSearchHeights (Sum.inr (Sum.inr l)) = z l / z o := fun l =>
    (algebraMap F S.E).injective (by rw [← mvPolynomialInProof_1026]; exact hEqInProof_52 (some l))
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => arithmeticSearchHeights (Sum.inl i)
  have hSpecialisesEqBy : Specialises W' x' := by
    intro f hf
    have h := hSpecialisesEqHspec (rename Sum.inl f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have dualCondition_5 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hiterImpl 4 5 m m (by norm_num) le_rfl
  have hAevalDistinct_7 : aeval x' hh ≠ 0 := by
    have h := hNeInProof (rename Sum.inl hh) (G (G^[3] m)) (dualCondition_5.trans (hiterImpl 5 6 m m (by norm_num) le_rfl)) (coneInProof_47.rename _) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') hh ≠ 0
      rw [aeval_algebraMap_apply]
      exact fun h => hLogHeightIdentity ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  let eSImpl : Option (Fin N) × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) :=
    fun q => q.1.elim (Sum.inr (Sum.inr q.2)) fun j => Sum.inl (some (Sum.inr (j, q.2)))
  have hGInProof_6 : elimAlgebraMap_8 = mvPolynomialEqEval_3 ∘ eSImpl := by
    funext q
    rcases q with ⟨_ | j, l⟩ <;> rfl
  have hSpecialisesIdentity : Specialises elimAlgebraMap_8 (arithmeticSearchHeights ∘ eSImpl) := by
    intro f hf
    have h := hSpecialisesEqHspec (rename eSImpl f) (by rw [aeval_rename, ← hGInProof_6]; exact hf)
    rwa [aeval_rename] at h
  have hneS : aeval (arithmeticSearchHeights ∘ eSImpl) hpS ≠ 0 := by
    have h := hNeInProof (rename eSImpl hpS) (G (G^[4] m)) (hPowEqPowLePowRight_2.trans (hiterImpl 5 6 m m (by norm_num) le_rfl)) (hSumMemRange_2.rename _) (by rw [aeval_rename, ← hGInProof_6]; exact hSneImpl)
    rwa [aeval_rename] at h
  obtain ⟨TotalDegreeValuationSubringCondition, hPowEqPolynomial, hFactorialIdentity_2⟩ := unionEqNumberField S.ω z hΛ hzo ValuationSubringOverCondition hR0Impl
  have hInrEqBy_3 : ∀ v ∉ TotalDegreeValuationSubringCondition, ∃ j, GCondition_3 S.ω.Λ v fun l => x' (some (.inr (j, l))) := by
    intro v hvImpl
    obtain ⟨aevalPderiv_4, hSupportEqBy_2⟩ := hPowEqPolynomial v hvImpl
    have e : (fun l => (arithmeticSearchHeights ∘ eSImpl) (none, l)) = fun l => z l / z o := funext fun l => hInrIdentity_51 l
    obtain ⟨j, hj⟩ := hPullIdentity F (arithmeticSearchHeights ∘ eSImpl) hSpecialisesIdentity hneS v aevalPderiv_4 (by rw [e]; exact hSupportEqBy_2)
    exact ⟨j, hj⟩
  have hbound := hFInProof_5 F x' hSpecialisesEqBy hAevalDistinct_7 TotalDegreeValuationSubringCondition hInrEqBy_3
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))), Specialises (mvPolynomialEqEval_3 ∘ e) (arithmeticSearchHeights ∘ e) := by
    intro ι₀ e f hf
    have h := hSpecialisesEqHspec (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  let mvPolynomialInProof_12 : Fin N × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) := fun q => Sum.inl (some (Sum.inr q))
  have hCardEqBy_54 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
    have hr2Impl : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hiterImpl 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNle hr2Impl).2.1
    have hca := Γ.card
    have ha : Γ.a + 1 ≤ G^[3] m :=
      ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
        (hiterImpl 2 3 m m (by norm_num) le_rfl)
    have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  choose carrierInProof_21 hDens hDens_2 aevalInProof_82 using fun i => aevalEqZero_40 hT.1 hG (E := S.E) Γ.u hu
    (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) hCardEqBy_54
    (fun q => ((hy q.1).2.2.2.1 q.2).1.mono zModCastHom_3) (fun D hD => hDerivation_14 D fun j l => hD (j, l)) i
  have hExpIdentity_16 : G (G (G^[4] m)) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
  have root := hT.2.2.2.2.2.2.1
  have hAbcStatementBound : ∀ i, AbcStatement.ht (arithmeticSearchHeights (Sum.inr (Sum.inl i))) ≤
      G (G (G (G^[4] m))) * (1 + ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q))) := by
    intro i
    refine root _ F _ (fun q => arithmeticSearchHeights (mvPolynomialInProof_12 q)) _ (carrierInProof_21 i) (hDens i) ?_ ?_
    · obtain ⟨k, hk⟩ := hDens_2 i
      refine ⟨k, ?_⟩
      have h := hNeInProof (rename mvPolynomialInProof_12 ((carrierInProof_21 i).coeff k)) _ hExpIdentity_16 (((hDens i).2 k).rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
      rwa [aeval_rename] at h
    · have mvPowerSeriesPderiv := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) (carrierInProof_21 i) (Γ.u i) (aevalInProof_82 i)
      have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) mvPolynomialInProof_12)
      rw [show mvPolynomialEqEval_3 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) mvPolynomialInProof_12) =
          fun o => o.elim (mvPolynomialEqEval_3 (Sum.inr (Sum.inl i))) (mvPolynomialEqEval_3 ∘ mvPolynomialInProof_12) from funext fun o => by cases o <;> rfl,
        show arithmeticSearchHeights ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) mvPolynomialInProof_12) =
          fun o => o.elim (arithmeticSearchHeights (Sum.inr (Sum.inl i))) (arithmeticSearchHeights ∘ mvPolynomialInProof_12) from funext fun o => by cases o <;> rfl] at hs
      exact evalEqZero_69 hs (carrierInProof_21 i) mvPowerSeriesPderiv
  let e : Fin (S.r + 1) → S.E := fun l => φ ⟨algebraMap C Ω (η l), algebraMapInProof_165 l⟩
  have hAlgebraMapIdentity_237 : (fun q => φ ⟨mvPolynomialEqEval_3 q, hwA q⟩) = algebraMap F S.E ∘ arithmeticSearchHeights := funext mvPolynomialInProof_1026
  have hAevalEqAlgebraMap_12 : (fun q => aeval algebraMapInl_3 (matrixInProof_10 q) / aeval algebraMapInl_3 (rNeEval q)) = algebraMap F S.E ∘ arithmeticSearchHeights :=
    funext fun q => by rw [Function.comp_apply, iooCarrier, iooCarrier, map_div₀]
  have hOutDistinct : ∀ l, aeval arithmeticSearchHeights (hGt_39 l).leadingCoeff ≠ 0 := by
    intro l h0
    apply hlead l
    rw [hAevalEqAlgebraMap_12, aeval_algebraMap_apply, h0, map_zero]
  have hIsLocalRingIdentity_3 : ∀ l, Polynomial.aeval (e l) ((hGt_39 l).map (aeval arithmeticSearchHeights).toRingHom) = 0 := by
    intro l
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F S.E).comp (aeval (R := ℤ) arithmeticSearchHeights).toRingHom =
        (aeval (R := ℤ) fun q => φ ⟨mvPolynomialEqEval_3 q, hwA q⟩).toRingHom := by
      rw [hAlgebraMapIdentity_237]
      refine RingHom.ext fun p => ?_
      show algebraMap F S.E (aeval arithmeticSearchHeights p) = aeval (algebraMap F S.E ∘ arithmeticSearchHeights) p
      rw [aeval_algebraMap_apply]
    rw [e1]
    exact hGInProof_13 l
  obtain ⟨F', hF', hHFInProof_10, hdegImpl⟩ := finrankLeProd_2 e (fun _ => G (G m)) fun l =>
    ⟨_, fun h0 => hOutDistinct l (by
        have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (R := ℤ) arithmeticSearchHeights).toRingHom (hOutDistinct l)
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact h.symm),
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (leadingCoeffInProof_2 l).1), hIsLocalRingIdentity_3 l⟩
  let yQ : Fin (S.r + 1) → F' := fun l => ⟨e l, hHFInProof_10 l⟩
  have hAevalIdentity_86 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval η q = 0 → aeval e q = 0 := by
    intro q hq
    have hAevalIdentity_12 : aeval (fun l => algebraMap C Ω (η l)) (map (algebraMap S.k S.E) q) = 0 := by
      rw [aeval_map_algebraMap, show (fun l => algebraMap C Ω (η l)) = algebraMap C Ω ∘ η from rfl,
        aeval_algebraMap_apply, hq, map_zero]
    have h := aevalEqZero_149 A φ (fun l => algebraMap C Ω (η l)) algebraMapInProof_165 _ hAevalIdentity_12
    rwa [aeval_map_algebraMap] at h
  have hMulEqZero_10 : e o = 1 := by
    have h := hAevalIdentity_86 (X o - 1) (by simp [hη.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.Point S.E, Q.SrcCompatAevalIffTgtData e :=
    LogForms.Point.existsPoint (ω := S.ω) S.homogeneous (fun i => hAevalIdentity_86 _ (hη.2.2 i))
      ⟨o, hη.1, by rw [hMulEqZero_10]; exact one_ne_zero⟩
  have hAevalIdentity_13 : P.SrcCompatAevalIffTgtData fun l => φ ⟨ξ l, hAMembership (some l)⟩ := by
    have e2 : (fun l => φ ⟨ξ l, hAMembership (some l)⟩) = x := funext fun l => hEqInProof_52 (some l)
    rw [e2]
    exact hPx
  obtain ⟨hPQ, hMap_298⟩ := subMemSubring_2 S hPW hqcImpl homogeneousInProof_3 (by rw [← hδ]; exact supportMatrix_5) hstab hσ
    ((hPW.subringIffEval hσ).2 hHomogeneous) A φ (fun l => hAMembership (some l)) algebraMapInProof_165 hAevalIdentity_13 hQ
  obtain ⟨hlt', -, -, hHltHJ, -⟩ := iterateSuccPos G' hJ'.1
  have hGEqHG : ∀ b, G' b ≤ G'' b := fun b =>
    (hHltHJ 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (hHltHJ 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' g := fun i hi =>
    ((hiterImpl i 50 m m hi le_rfl).trans hHiterIdentity).trans (hGEqHG g)
  have h10Impl : ∀ i, i ≤ 10 → G^[i] m ≤ G^[10] m := fun i hi => hiterImpl i 10 m m hi le_rfl
  haveI := hF'
  let inlInr_6 : Fin Γ.a → F := fun i => arithmeticSearchHeights (Sum.inr (Sum.inl i))
  have hAbcStatementEqBy_5 : ∀ l, AbcStatement.ht (yQ l) ≤ G (G (G m)) * (1 + ∑ i, AbcStatement.ht (inlInr_6 i)) := by
    intro l
    have h := root (G (G m)) F' (Fin Γ.a) (fun i => algebraMap F F' (inlInr_6 i)) (yQ l) (leadingCoeffInProof_4 l) (leadingCoeffInProof_2 l) ?_ ?_
    · simpa only [algebraMapIdentity_10] using h
    · refine ⟨(leadingCoeffInProof_4 l).natDegree, ?_⟩
      change aeval (algebraMap F F' ∘ inlInr_6) (leadingCoeffInProof_4 l).leadingCoeff ≠ 0
      rw [aeval_algebraMap_apply]
      refine (map_ne_zero _).2 ?_
      have h1 := hOutDistinct l
      rw [Polynomial.leadingCoeff_map_of_injective
        (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))] at h1
      change aeval arithmeticSearchHeights (rename (Sum.inr ∘ Sum.inl) (leadingCoeffInProof_4 l).leadingCoeff) ≠ 0 at h1
      rwa [aeval_rename] at h1
    · apply (algebraMap F' S.E).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have e3Impl : (algebraMap F' S.E).comp (aeval (R := ℤ) fun i => algebraMap F F' (inlInr_6 i)).toRingHom =
          (aeval (R := ℤ) fun q => φ ⟨mvPolynomialEqEval_3 q, hwA q⟩).toRingHom.comp supportEqAlgebraMap := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' S.E (aeval (algebraMap F F' ∘ inlInr_6) p) =
          aeval (fun q => φ ⟨mvPolynomialEqEval_3 q, hwA q⟩) (rename (Sum.inr ∘ Sum.inl) p)
        rw [aeval_rename, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F F' S.E, hAlgebraMapIdentity_237,
          ← aeval_algebraMap_apply]
        rfl
      rw [e3Impl, ← Polynomial.eval₂_map]
      exact hGInProof_13 l
  have hFinrankIdentity_7 : finrank F F' ≤ G^[3] m := by
    have hr2Impl : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hiterImpl 1 2 m m (by norm_num) le_rfl))
    have hpowImpl : (G (G m)) ^ (S.r + 1) ≤ G^[3] m := (hsum 2 m (G^[2] m) (S.r + 1) le_rfl hr2Impl).2.2.1
    calc finrank F F' ≤ ∏ _l : Fin (S.r + 1), G (G m) := hdegImpl
      _ = (G (G m)) ^ (S.r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ G^[3] m := hpowImpl
  refine ⟨H, Q, F', hF', yQ, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, δ, o', b, T',
    hHstab_7.2.1, hHstab_7.1.2.1, hHstab_7.2.2.1, fun l => (hHstab_7.2.2.2 l).mono (hto 2 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← supportMatrix_5]; rfl⟩, hQ, hPQ, hMap_298, ?_, ?_⟩
  · exact hFinrankIdentity_7.trans (hto 3 (by norm_num))
  set d := finrank ℚ F with vecMulVecInProof_2
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc : 0 ≤ S.ω.heightOneSpectrumValuation_2 z := by
    unfold LogForms.heightOneSpectrumValuation_2
    refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have hFinrankIdentity : ∀ {L : Type} [Field L] [NumberField L] (t : L), 0 ≤ AbcStatement.ht t := fun t =>
    div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have hY0Impl : 0 ≤ ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q)) := Finset.sum_nonneg fun _ _ => hFinrankIdentity _
  have hU0Impl : 0 ≤ ∑ i, AbcStatement.ht (inlInr_6 i) := Finset.sum_nonneg fun _ _ => hFinrankIdentity _
  have hY : (d : ℝ) * ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q)) ≤ (G^[10] m : ℝ) * (S.ω.heightOneSpectrumValuation_2 z + d * Real.log ValuationSubringOverCondition) +
      (G (G^[10] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have e4 : (d : ℝ) * ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q)) = ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (d : ℝ) * (Height.logHeight₁ (arithmeticSearchHeights (mvPolynomialInProof_12 q)) / d) = _
      field_simp
      rfl
    have hHeightEqBy_5 : ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ i, Height.logHeight₁ (x' i) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 := Height.zero_le_logHeight₁ (x' none)
      have h2 : 0 ≤ ∑ a, Height.logHeight₁ (x' (some (Sum.inl a))) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      linarith
    have hR1 : 0 ≤ Real.log ValuationSubringOverCondition := Real.log_nonneg (by exact_mod_cast hR0Impl)
    have hG3 : (G (G^[3] m) : ℝ) ≤ G^[10] m := by
      exact_mod_cast (show G (G^[3] m) ≤ G^[10] m from
        (Function.iterate_succ_apply' G 3 m).symm.le.trans (h10Impl 4 (by norm_num)))
    have hPowEqBy_713 : (G (G^[3] m + d) : ℝ) ≤ G (G^[10] m + d) := by
      exact_mod_cast hG.1 (Nat.add_le_add_right (h10Impl 3 (by norm_num)) d)
    have hcs : 0 ≤ S.ω.heightOneSpectrumValuation_2 z + d * Real.log ValuationSubringOverCondition := by positivity
    have hT0Impl := mul_le_mul_of_nonneg_left hFactorialIdentity_2 (Nat.cast_nonneg (G (G^[3] m)) : (0 : ℝ) ≤ G (G^[3] m))
    have coefficientNormInProof := mul_le_mul_of_nonneg_right hG3 hcs
    have hT2Impl := mul_le_mul_of_nonneg_right hPowEqBy_713 (show (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith)
    rw [e4]
    linarith [hHeightEqBy_5, hbound]
  have hU : ∑ i, AbcStatement.ht (inlInr_6 i) ≤ (Γ.a : ℝ) * (G^[10] m : ℝ) * (1 + ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q))) := by
    have h7 : (G (G (G (G^[4] m))) : ℝ) ≤ G^[10] m := by exact_mod_cast (h10Impl 7 (by norm_num))
    calc ∑ i, AbcStatement.ht (inlInr_6 i) ≤ ∑ _i : Fin Γ.a, (G^[10] m : ℝ) * (1 + ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q))) :=
          Finset.sum_le_sum fun i _ => (hAbcStatementBound i).trans (mul_le_mul_of_nonneg_right h7 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : ∑ l, AbcStatement.ht (yQ l) ≤ ((S.r + 1 : ℕ) : ℝ) * (G^[10] m : ℝ) * (1 + ∑ i, AbcStatement.ht (inlInr_6 i)) := by
    have h3 : (G (G (G m)) : ℝ) ≤ G^[10] m := by exact_mod_cast (h10Impl 3 (by norm_num))
    calc ∑ l, AbcStatement.ht (yQ l) ≤ ∑ _l : Fin (S.r + 1), (G^[10] m : ℝ) * (1 + ∑ i, AbcStatement.ht (inlInr_6 i)) :=
          Finset.sum_le_sum fun l _ => (hAbcStatementEqBy_5 l).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL : logHeight yQ ≤ (finrank F F' : ℝ) * d * ∑ l, AbcStatement.ht (yQ l) := by
    calc logHeight yQ ≤ (finrank ℚ F' : ℝ) * ∑ l, AbcStatement.ht (yQ l) := heightLeFinrank_8 yQ
      _ = _ := by rw [← Module.finrank_mul_finrank ℚ F F']; push_cast; ring
  have ha : Γ.a ≤ G^[10] m := (by have := Γ.card; omega : Γ.a ≤ G m).trans (h10Impl 1 (by norm_num))
  have hn : S.r + 1 ≤ G^[10] m := hr1.trans ((hlt m).le.trans (h10Impl 1 (by norm_num)))
  have hR' : ValuationSubringOverCondition ≤ G^[10] m := factorialInProof_189.trans (hPowEqPowLePowRight_2.trans (h10Impl 5 (by norm_num)))
  exact lLeG hJImpl hJ' hHiterIdentity hc hD (hFinrankIdentity_7.trans (h10Impl 3 (by norm_num))) ha hn hR0Impl hR' hY hU hV hL

end GPointConditionCondition_2

open GPointConditionCondition_2 in
theorem gHJ_2 : GPointConditionCondition_2 := by
  intro G G' G'' hJImpl hJ' hT logMax_19 hBallMembership_3 mDifferentiableAt hFPImpl hTSubsetIcc hSW hTsubH g k _ _ θ r ι ι' _ ρ hρ ω G₀ hspImpl hclImpl hsize hPowEqMatrix K _ _ o ζ
    hgen σ hσ sizedInProof_31 F E _ _ _ _ _ _ _ _ z P hP subringInProof_502
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact gBound_10 hJImpl hJ' hT logMax_19 hBallMembership_3 mDifferentiableAt hFPImpl hTSubsetIcc hSW hTsubH ⟨k, r, ι, ρ, hρ, ω, G₀, hspImpl, hclImpl, E⟩
    ⟨inferInstance, hsize, hPowEqMatrix⟩ K o ζ hgen hσ sizedInProof_31 F z P hP subringInProof_502

end Corollaries.LogCotangent
