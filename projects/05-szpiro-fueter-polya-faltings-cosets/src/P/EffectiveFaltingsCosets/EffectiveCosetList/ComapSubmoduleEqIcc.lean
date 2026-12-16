module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
public import P.EffectiveFaltingsCosets.EffectiveCosetList.NumberFieldMvPolynomialCondition
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveVojtaInequality.SizeCalculusRules.SupportCoeff
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalNeZero2
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalToRingHom
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalNeEval
public import P.EffectiveFaltingsCosets.EffectiveCosetList.Derivation
public import P.EffectiveFaltingsCosets.EffectiveCosetList.FinrankLeProd
public import P.EffectiveFaltingsCosets.EffectiveCosetList.HeightLeFinrank
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AppEqRel
public import P.EffectiveFaltingsCosets.EffectiveCosetList.IsTranscendenceBasisGtAlgOfSize
public import P.EffectiveFaltingsCosets.EffectiveCosetList.HsGeneratesLe
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.Specialise2
public import P.EffectiveFaltingsCosets.EffectiveCosetList.LamIffSum
public import P.EffectiveFaltingsCosets.EffectiveCosetList.ExistsSubtypeValInjective
public import P.EffectiveFaltingsCosets.EffectiveCosetList.ExistsMaxImageUniv
public import P.EffectiveFaltingsCosets.EffectiveCosetList.ValueEqZero
public import P.EffectiveFaltingsCosets.EffectiveCosetList.SubMemSubring2
public import P.EffectiveFaltingsCosets.EffectiveCosetList.ExistsSubalgebra
public import P.EffectiveFaltingsCosets.EffectiveCosetList.FinrankBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm GPointConditionCondition_2
theorem mvPolynomialIdentity_7 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (w : ι → A)
    (q : MvPolynomial ι ℤ) : f (aeval w q) = aeval (f ∘ w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem algOfSizeAeval {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, AlgOfSize g E.y (w l)) (q : MvPolynomial ι ℤ) (hq : Bounded g q) : AlgOfSize (G g) E.y (aeval w q) :=
  (hG E g ι).1 w _ hw ⟨q, 1, hq, SizeCalculus.SumAlgEquivComapDomainInlSumElimTheory.boundedDegreeMvPolynomial_2.mono (Nat.zero_le g), by simp, by simp⟩

theorem aevalDFunLikeGt {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) : MvPolynomialAevalCondition_3 E t fun i => φ ⟨t i, ht i⟩ := by
  intro q hq
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

theorem algOfSizeEmptyElim {K τ : Type} [CommRing K] {g : ℕ} (y : τ → K) {c : K}
    (h : Exceptional g fun _ : Unit => c) : AlgOfSize g y c := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨rename (fun _ => none) H, fun h1 => h0 (rename_injective _ (fun _ _ _ => rfl) (by rw [h1, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem yLeAdd_2 {y f r1 c1 s S₁ f₁ c2 D₁ c3Impl L ofNatCond : ℝ} (hy : y ≤ f * (r1 * (c1 * (1 + s)))) (rEqZero : 0 ≤ f)
    (hf : f ≤ ofNatCond) (hr1 : 0 ≤ r1) (hc1 : 0 ≤ c1) (hs0 : 0 ≤ s) (hs : s * f₁ ≤ S₁) (hf₁ : 1 ≤ f₁)
    (hS₁ : S₁ ≤ c2 * (1 + D₁)) (hc2Impl : 0 ≤ c2) (hPowBound_73 : D₁ ≤ c3Impl * L) (hL : 1 ≤ L) :
    y ≤ ofNatCond * (r1 * (c1 * (1 + c2 * (1 + c3Impl)))) * L := by
  have h1 : s ≤ c2 * (1 + c3Impl) * L := by
    have hsfImpl : s ≤ s * f₁ := le_mul_of_one_le_right hs0 hf₁
    have h2 : c2 * (1 + D₁) ≤ c2 * (1 + c3Impl * L) := mul_le_mul_of_nonneg_left (by linarith) hc2Impl
    have h3 : c2 * (1 + c3Impl * L) ≤ c2 * (1 + c3Impl) * L := by nlinarith
    linarith
  have h4 : 1 + s ≤ (1 + c2 * (1 + c3Impl)) * L := by nlinarith
  have h5 : f * (r1 * (c1 * (1 + s))) ≤ ofNatCond * (r1 * (c1 * ((1 + c2 * (1 + c3Impl)) * L))) := by
    have h6Impl : 0 ≤ r1 * (c1 * (1 + s)) := by positivity
    calc f * (r1 * (c1 * (1 + s))) ≤ ofNatCond * (r1 * (c1 * (1 + s))) := mul_le_mul_of_nonneg_right hf h6Impl
      _ ≤ ofNatCond * (r1 * (c1 * ((1 + c2 * (1 + c3Impl)) * L))) := by
        have hc4Impl : 0 ≤ ofNatCond := rEqZero.trans hf
        gcongr
  calc y ≤ _ := hy.trans h5
    _ = ofNatCond * (r1 * (c1 * (1 + c2 * (1 + c3Impl)))) * L := by ring

set_option maxHeartbeats 1000000 in
theorem comapSubmoduleEqIcc {G G' G'' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (hJ' : ClosedConditionDimCondition 1 G' G'') (hT : BallEtaleSizedIteratesData G)
    (logMax_19 : CharZeroCardCondition_2 G G') (hBallMembership_3 : PointCondition_2 G) (submoduleFrame_2 : PointCardCondition G) (hFE : CharZeroIsAlgClosedCondition_62 G)
    (primeCondition_23 : CharZeroIsAlgClosedCondition_90 G) (mDifferentiableAt : CharZeroIsAlgClosedCondition_31 G) (hTSubsetIcc : PointSupportMatrixCondition G) (hTsubH : CharZeroLamCondition G)
    (hASImpl : NumberFieldIntermediateField_6 G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) (hΛ : ∀ b, S.ω.Λ b = ∅)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous σ)
    (sizedInProof_31 : ∀ i, Sized g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (P : S.G.Point S.E) (n : ℕ) (z : Fin (S.r + 1) → F)
    (subringInProof_502 : P.subringInProof_3 σ) (hn : n ≠ 0) (hz : (n • P).SrcCompatAevalIffTgtData fun l => algebraMap F S.E (z l)) :
    ∃ (H : AddSubgroup (S.G.Point S.E)) (Q : S.G.Point S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.PointAlgebraicIndependentCondition (G'' (g + finrank ℚ F)) H ∧ Q.SrcCompatAevalIffTgtData (fun l => (y l : S.E)) ∧
        P - Q ∈ H ∧ (∀ b ∈ H, (Q + b).subringInProof_3 σ) ∧ finrank F F' ≤ G'' (g + finrank ℚ F) ∧
        logHeight y ≤ G'' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : ValuationCondition G := hJImpl.1
  obtain ⟨hlt, -, -, hiterImpl, hsum, -⟩ := iterateSuccPos G hG
  set d := finrank ℚ F with vecMulVecInProof_2
  obtain ⟨o, x, hx, hPx⟩ := LogForms.Point.existsPointSmul S.homogeneous P
  have aevalInProof_84 : ∀ i, aeval x (σ i) = 0 := (hPx.subringIffEval hσ).1 subringInProof_502
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, hHiterIdentity, hξ, hHomogeneous, hbasis, hHbasisHspec, hspec, hAevalNeZero_3⟩ :=
    aevalNeZero_6 hG logMax_19 S hS sizedInProof_31 hx aevalInProof_84 (Nat.le_add_right g d)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨submoduleBinaryPolynomial, hPW⟩ : ∃ submoduleBinaryPolynomial : S.G.Point Ω, submoduleBinaryPolynomial.SrcCompatAevalIffTgtData ξ :=
    LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.AlgebraicIndependentAlgOfSize_2 m submoduleBinaryPolynomial o ξ T := ⟨hξ, hPW, hbasis.1, hHbasisHspec⟩
  have hValuationIdentity_2 : S.GenCardCondition m θ := hS.mono ((Nat.le_add_right g d).trans hgm)
  have hitImpl : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j hij => hiterImpl i j m m hij le_rfl
  have hG1Impl : m ≤ G m := (hlt m).le
  obtain ⟨K₀, i1Impl, i2Impl, i3Impl, i4Impl, Z, finiteIndexInProof_14, isOfFinOrderInProof_8, T₀, hZImpl, hZu⟩ := hBallMembership_3 S m θ hValuationIdentity_2 K o₁ ζ hgen
  have hAb : S.PointSupportMatrixCondition_2 (G m) θ := ⟨hValuationIdentity_2.mono hG1Impl, hΛ, K₀, i1Impl, i2Impl, i3Impl, i4Impl, Z, finiteIndexInProof_14, isOfFinOrderInProof_8, T₀, hZImpl, hZu⟩
  obtain ⟨Ψ⟩ := hFE S m θ hValuationIdentity_2 Ω submoduleBinaryPolynomial o ξ T hSP hbasis
  let F₀ : IntermediateField S.k S.E := (IsScalarTower.toAlgHom S.k F S.E).fieldRange
  have : Module.Finite S.k F := Module.Finite.of_restrictScalars_finite ℚ S.k F
  have hFinrankIdentity_63 : finrank S.k F₀ = finrank S.k F := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom S.k F S.E)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional S.k F₀ := Module.finite_of_finrank_pos (by rw [hFinrankIdentity_63]; exact Module.finrank_pos)
  have hF₀ : finrank S.k F₀ ≤ G m := by
    rw [hFinrankIdentity_63]
    have h1 : finrank S.k F ≤ d := by
      rw [vecMulVecInProof_2, ← Module.finrank_mul_finrank ℚ S.k F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact h1.trans ((Nat.le_add_left d g).trans (hgm.trans hG1Impl))
  obtain ⟨V, R, hV, hAdjoinRoot_13, hR0Impl, factorialInProof_189, hHsucc_12⟩ := primeCondition_23 S (G m) θ hAb Ω submoduleBinaryPolynomial o ξ T Ψ F₀ inferInstance hF₀
  have hHspecIdentity_3 : ∀ e, e ≤ G^[50] m → CharZeroIntermediateFieldCondition e ξ T x := fun e he => renameSubtype hspec hbasis.1 fun H hH hW => by
    have h := hAevalNeZero_3 (rename some H) ((hH.rename _).mono he) (by rw [aeval_rename]; exact hW)
    rwa [aeval_rename] at h
  have hfix : ∀ τ ∈ F₀.fixingSubgroup, S.arithmeticActionImpl τ (n • P) = n • P := by
    intro τ hτ
    have h := arithmeticActionGt_4 S τ hz
    have e : (fun l => τ (algebraMap F S.E (z l))) = fun l => algebraMap F S.E (z l) :=
      funext fun l => (mem_fixingSubgroup_iff _).1 hτ _ ⟨z l, rfl⟩
    rw [e] at h
    exact h.ext hz
  have hRP : ∀ τ ∈ F₀.fixingSubgroup, (∀ t ∈ V, τ t = t) → R • (S.arithmeticActionImpl τ P - P) ∈ Ψ.H :=
    hHsucc_12 P x n hPx (hHspecIdentity_3 _ (hitImpl 2 50 (by norm_num))) hn hfix
  have hm2Impl : m ≤ G^[2] m := hitImpl 0 2 (by norm_num)
  obtain ⟨o', finiteIndexInProof, T', hFiniteIndexSubmoduleFrame, hIsTranscendenceBasisEqBy, hAlgOfSizeEqBy_16⟩ := isTranscendenceBasisGtAlgOfSize hT submoduleFrame_2 hG S
    (hS.mono (((Nat.le_add_right g d).trans hgm).trans hm2Impl)) (hSP.mono hm2Impl) hbasis hR0Impl factorialInProof_189
  have hgk : ∀ k, g ≤ G^[k] m := fun k => ((Nat.le_add_right g d).trans hgm).trans (hitImpl 0 k (Nat.zero_le k))
  obtain ⟨C, ⟨Γ⟩⟩ := mDifferentiableAt S (G^[4] m) θ (hS.mono (hgk 4)) Ω (R • submoduleBinaryPolynomial) o' finiteIndexInProof T' hFiniteIndexSubmoduleFrame hIsTranscendenceBasisEqBy
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨N, nn, finiteIndexInProof_20, y, hNle, hy, hint⟩ := hTSubsetIcc S (G^[5] m) θ (hS.mono (hgk 5)) K₀ Z finiteIndexInProof_14 isOfFinOrderInProof_8 T₀
    (hZImpl.mono (hitImpl 1 5 (by norm_num))) hZu Ω C (R • submoduleBinaryPolynomial) o' finiteIndexInProof Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o', hFiniteIndexSubmoduleFrame.1.1, by rw [hFiniteIndexSubmoduleFrame.1.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨hLe_96, hDerivation_15, hDerivation_14⟩ := derivationInProof_30 S C Γ hN nn finiteIndexInProof_20 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  obtain ⟨A, φ, hAMembership_2, logInProof_170, hunit, hloc⟩ := powerSeriesEqMvPolynomial ξ x hspec
  have hAlgOfSize_12 : ∀ (a : A) (e : ℕ), e ≤ G^[50] m → AlgOfSize e (fun t : T => ξ t) (a : Ω) → (a : Ω) ≠ 0 →
      φ a ≠ 0 := fun a e he hs h0 => valueNeZero_335 (hHspecIdentity_3 e he) hbasis.1 φ hloc a hs h0
  let EB : FieldCharZeroCharZeroQuotData := ⟨Ω, T, fun t : T => ξ t, (S.algebraicIndependentIff _).1 hbasis.1⟩
  have phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G := hT.1.1
  have hAevalIdentity_13 : P.SrcCompatAevalIffTgtData fun l => φ ⟨ξ l, hAMembership_2 l⟩ := by
    convert hPx using 1
    exact funext logInProof_170
  obtain ⟨finiteIndexInProof_80, hHunit_6⟩ := existsSubtypeValInjective S φ hunit hAMembership_2 hPW hAevalIdentity_13 R hFiniteIndexSubmoduleFrame.2.1 hFiniteIndexSubmoduleFrame.1.2.1 fun a l halImpl => by
    have hNeInProof : finiteIndexInProof l ≠ 0 := right_ne_zero_of_mul_eq_one halImpl
    have ha : (a : Ω) = (finiteIndexInProof l)⁻¹ := eq_inv_of_mul_eq_one_left halImpl
    refine hAlgOfSize_12 a (G^[4] m) (hitImpl 4 50 (by norm_num)) ?_ (by rw [ha]; exact inv_ne_zero hNeInProof)
    rw [ha]
    exact ((phiInProof_4 EB _ _ _ (hAlgOfSizeEqBy_16 l) (hAlgOfSizeEqBy_16 l)).2.2.2.1 : AlgOfSize (G (G^[3] m)) EB.y _)
  have hsucc : ∀ k, G (G^[k] m) = G^[k + 1] m := fun k => (Function.iterate_succ_apply' G k m).symm
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hdata, -⟩ := hS
    exact hdata.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  let v' : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => finiteIndexInProof t
  let EB' : FieldCharZeroCharZeroQuotData := ⟨Ω, Fin Γ.a ⊕ Γ.T, v', Γ.basis.1⟩
  let W' : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) finiteIndexInProof
  have hPowEqLeTrans_6 : G (G^[4] m) ≤ G^[6] m := (hsucc 4).le.trans (hitImpl 5 6 (by norm_num))
  have hEBEqBy : EB'.FamImpl (G^[6] m) W' := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hT' : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
      have := Γ.card
      change Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ _
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      have := hitImpl 1 6 (by norm_num)
      change S.r + 1 + 1 ≤ G^[6] m
      have : G^[1] m = G m := rfl
      omega
    · rcases i with _ | l
      · exact S.algOfSizeAlgebraMap (hS.mono (hgk 6)) _
      · exact (Γ.size l).mono hPowEqLeTrans_6
  have hquot : ∀ j l, QuotOfSize (G^[7] m) W' (algebraMap C Ω (y j l)) := fun j l =>
    (hT.1.2.2.2.2.1 EB' (G^[6] m) _ W' _ hEBEqBy ((algOfSizeGtAlgebraMap _ ((hy j).2.2.2.1 l).1).mono (hsucc 5).le)
      ((hy j).2.2.2.1 l).2) |>.mono (hsucc 6).le
  choose matrixInProof_10 rNeEval hqa hqb hPolynomialDistinct_2 hQEqAeval using hquot
  let x' : Fin (S.r + 1) → S.E := fun l => φ ⟨finiteIndexInProof l, finiteIndexInProof_80 l⟩
  let elimInProof_16 : Option (Fin (S.r + 1)) → A := fun i => i.elim (algebraMap S.E A (algebraMap S.k S.E θ)) fun l => ⟨finiteIndexInProof l, finiteIndexInProof_80 l⟩
  let elimAlgebraMap_10 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x'
  have hAMembership : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, ((aeval elimInProof_16 q : A) : Ω) = aeval W' q := fun q => by
    have h := mvPolynomialIdentity_7 A.val.toRingHom elimInProof_16 q
    have e : A.val.toRingHom ∘ elimInProof_16 = W' := funext fun i => by
      rcases i with _ | l
      · exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
      · rfl
    rw [e] at h
    exact h
  have hAevalIdentity_138 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, φ (aeval elimInProof_16 q) = aeval elimAlgebraMap_10 q := fun q => by
    have h := mvPolynomialIdentity_7 φ.toRingHom elimInProof_16 q
    have e : φ.toRingHom ∘ elimInProof_16 = elimAlgebraMap_10 := funext fun i => by
      rcases i with _ | l
      · exact φ.commutes _
      · rfl
    rw [e] at h
    exact h
  have hAlgOfSizeIdentity_39 : ∀ l, AlgOfSize (G^[7] m) EB.y (W' l) := fun l => by
    rcases l with _ | l
    · exact S.algOfSizeAlgebraMap (hS.mono (hgk 7)) _
    · exact (hAlgOfSizeEqBy_16 l).mono (hitImpl 3 7 (by norm_num))
  have hContinuousAtDistinct_2 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded (G^[7] m) q → aeval W' q ≠ 0 →
      φ (aeval elimInProof_16 q) ≠ 0 := fun q hq h0 =>
    hAlgOfSize_12 _ (G^[8] m) (hitImpl 8 50 (by norm_num))
      (by rw [hAMembership, ← hsucc 7]; exact algOfSizeAeval hT.1.2.1 EB W' hAlgOfSizeIdentity_39 q hq) (by rw [hAMembership]; exact h0)
  have hyA : ∀ j l, algebraMap C Ω (y j l) ∈ A := fun j l => by
    obtain ⟨u, hu⟩ := hunit _ (hContinuousAtDistinct_2 _ (hqb j l) (hPolynomialDistinct_2 j l))
    have hu' : ((u : A) : Ω) = aeval W' (rNeEval j l) := by rw [hu, hAMembership]
    have e : algebraMap C Ω (y j l) = ((aeval elimInProof_16 (matrixInProof_10 j l) * ↑u⁻¹ : A) : Ω) := by
      rw [Subalgebra.coe_mul, hAMembership, ← hQEqAeval j l, ← hu', mul_comm, ← mul_assoc]
      rw [show (((u⁻¹ : Aˣ) : A) : Ω) * ((u : A) : Ω) = 1 by rw [← Subalgebra.coe_mul, Units.inv_mul]; rfl, one_mul]
    rw [e]
    exact SetLike.coe_mem _
  let t : Fin N → Fin (S.r + 1) → S.E := fun j l => φ ⟨_, hyA j l⟩
  have ht : ∀ j l, t j l = aeval elimAlgebraMap_10 (matrixInProof_10 j l) / aeval elimAlgebraMap_10 (rNeEval j l) := fun j l => by
    have hb := hContinuousAtDistinct_2 _ (hqb j l) (hPolynomialDistinct_2 j l)
    rw [hAevalIdentity_138] at hb
    rw [eq_div_iff hb, ← hAevalIdentity_138, ← hAevalIdentity_138, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hAMembership, hAMembership, mul_comm]
    exact hQEqAeval j l
  let univImage_44 : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  let V₁ : Finset S.E := V ∪ univImage_44
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hdata, -⟩ := hS
    exact hdata.2.2.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  have hV₁ : CardExceptionalCondition (G^[7] m) V₁ := by
    have hlam : CardExceptionalCondition (G^[6] m) univImage_44 := by
      refine ⟨?_, fun c hc => ?_⟩
      · have hp : Γ.p ≤ G^[5] m := by have := Γ.card; rw [← hsucc 4]; omega
        have stdAddCharInProof_11 : S.ω.g ≤ G^[5] m := hg1.trans (hitImpl 0 5 (by norm_num))
        calc univImage_44.card ≤ Fintype.card (Fin Γ.p × Fin S.ω.g) := Finset.card_image_le.trans (by simp)
          _ = Γ.p * S.ω.g := by simp
          _ ≤ G^[6] m := (hsum 5 m _ _ hp stdAddCharInProof_11).2.1
      · obtain ⟨ib, -, rfl⟩ := Finset.mem_image.1 hc
        exact (Γ.hExceptionalGtLam ib.1 ib.2).1.mono hPowEqLeTrans_6
    have hPowEqMono_8 : CardExceptionalCondition (G^[6] m) V := hV.mono (hitImpl 2 6 (by norm_num))
    exact (hPowEqMono_8.mvPolynomialNeAeval_2 hlam).mono (hsum 6 m _ _ le_rfl le_rfl).1
  obtain ⟨hHconst_4, hNatDegreeIdentity_5, hHsucc_9⟩ := hASImpl (G^[7] m) F S.E V₁ hV₁
  set F₁ : IntermediateField F S.E := IntermediateField.adjoin F (V₁ : Set S.E) with intermediateFieldAdjoin_61
  have hH : Ψ.H ≤ S.addSubgroupPoint (R • submoduleBinaryPolynomial) := hsGeneratesLe S Ψ.le Ψ.divisibleImpl hR0Impl
  have hHsucc : x' o' = 1 := by
    change φ ⟨finiteIndexInProof o', finiteIndexInProof_80 o'⟩ = 1
    rw [show (⟨finiteIndexInProof o', finiteIndexInProof_80 o'⟩ : A) = 1 from Subtype.ext hFiniteIndexSubmoduleFrame.1.2.1, map_one]
  have hFiniteIndexIdentity_7 : MvPolynomialAevalCondition_3 S.E finiteIndexInProof x' := aevalDFunLikeGt A φ finiteIndexInProof finiteIndexInProof_80
  have hHsucc_7 : ∀ j l, t j l ∈ F₁ := fun j l => by
    refine aMemL F₁ fun τ hτ => ?_
    let hMap_312 : S.E ≃ₐ[S.k] S.E := τ.restrictScalars S.k
    have hFixingSubgroupEqMemFixingSubgroup : hMap_312 ∈ F₀.fixingSubgroup := (mem_fixingSubgroup_iff _).2 fun c hc => by
      obtain ⟨f, rfl⟩ := hc
      exact τ.commutes f
    have hs := hRP hMap_312 hFixingSubgroupEqMemFixingSubgroup fun c hc => hτ c (IntermediateField.subset_adjoin F _ (Finset.mem_union_left _ hc))
    have hact : S.arithmeticActionImpl hMap_312 (R • P) = R • P + R • (S.arithmeticActionImpl hMap_312 P - P) := by
      rw [map_nsmul, smul_sub]
      abel
    have hBaseChangeEqAdd : (R • P + R • (S.arithmeticActionImpl hMap_312 P - P)).SrcCompatAevalIffTgtData fun l => τ (x' l) := by
      rw [← hact]
      exact arithmeticActionGt_4 S hMap_312 hHunit_6
    have hAlgebraMapIdentity_114 : τ (algebraMap S.k S.E θ) = algebraMap S.k S.E θ := hMap_312.commutes θ
    have hCardEqBy_12 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) q =
          τ (aeval elimAlgebraMap_10 q) := fun q => by
      have h := mvPolynomialIdentity_7 (τ : S.E →+* S.E) elimAlgebraMap_10 q
      have e : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) =
          (τ : S.E →+* S.E) ∘ elimAlgebraMap_10 := funext fun i => by
        rcases i with _ | l
        · exact hAlgebraMapIdentity_114.symm
        · rfl
      rw [show τ (aeval elimAlgebraMap_10 q) = (τ : S.E →+* S.E) (aeval elimAlgebraMap_10 q) from rfl, h, e]
    have hbx : aeval elimAlgebraMap_10 (rNeEval j l) ≠ 0 := by rw [← hAevalIdentity_138]; exact hContinuousAtDistinct_2 _ (hqb j l) (hPolynomialDistinct_2 j l)
    have key := aevalIdentity_214 S C Γ hH Ψ.divisibleImpl (y j l).2 (by rw [mul_comm]; exact hQEqAeval j l) hHunit_6 hFiniteIndexIdentity_7
      hs hBaseChangeEqAdd (by rw [hHsucc, map_one]) hbx (by rw [hCardEqBy_12]; exact (map_ne_zero _).2 hbx)
    rw [hCardEqBy_12, hCardEqBy_12] at key
    rw [ht, map_div₀, ← key]
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  have hPowEqBy_701 : Γ.a + N + Γ.p ≤ G^[7] m := by
    have h1 : Γ.a + Γ.p ≤ G^[6] m := by have := Γ.card; have := hPowEqLeTrans_6; omega
    have h2 : N ≤ G^[6] m := hNle.trans (hsucc 5).le
    have : Γ.a + Γ.p + N ≤ G^[7] m := (hsum 6 m _ _ h1 h2).1
    omega
  have hLe_77 : G (G^[5] m) ≤ G^[7] m := (hsucc 5).le.trans (hitImpl 6 7 (by norm_num))
  obtain ⟨hh, coneInProof_47, hLogHeightIdentity, hFInProof_5⟩ := hTsubH S (G^[7] m) θ (hS.mono (hgk 7)) C Γ.a N Γ.p Γ.u nn finiteIndexInProof_20
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN hPowEqBy_701 hu (fun i => ((hy i.1).2.2.2.1 i.2).1.mono hLe_77)
    (fun i => (Γ.hExceptionalGtLam i.1 i.2).1.mono (hPowEqLeTrans_6.trans (hitImpl 6 7 (by norm_num))))
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans hLe_77, (hy j).2.2.1, fun D i => hLe_96 j D i⟩) hDerivation_15
  have hAlgOfSizeIdentity_72 : ∀ j l, AlgOfSize (G^[8] m) EB.y (algebraMap C Ω (y j l)) := fun j l => by
    rw [← hsucc 7]
    exact (hT.1.2.1 EB (G^[7] m) _).1 W' _ hAlgOfSizeIdentity_39 ⟨matrixInProof_10 j l, rNeEval j l, hqa j l, hqb j l, hPolynomialDistinct_2 j l, hQEqAeval j l⟩
  have hAlgebraMapEqBy_67 : algebraMap S.k S.E θ ∈ F₁ := by
    rw [IsScalarTower.algebraMap_apply S.k F S.E]
    exact F₁.algebraMap_mem _
  have hLamIdentity_46 : ∀ i b, Γ.lam i b ∈ F₁ := fun i b =>
    IntermediateField.subset_adjoin F _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, rfl⟩))
  let x₁ : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F₁ := fun i =>
    i.elim ⟨_, hAlgebraMapEqBy_67⟩ (Sum.elim (fun ib => ⟨_, hLamIdentity_46 ib.1 ib.2⟩) fun symInProof => ⟨_, hHsucc_7 symInProof.1 symInProof.2⟩)
  let StdElimCondition : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C := fun i =>
    i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  have hAlgebraMapIdentity_266 : ∀ i, algebraMap C Ω (StdElimCondition i) ∈ A := fun i => by
    rcases i with _ | (ib | symInProof)
    · change algebraMap C Ω (algebraMap S.k C θ) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact A.algebraMap_mem _
    · change algebraMap C Ω (algebraMap S.E C _) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact A.algebraMap_mem _
    · exact hyA symInProof.1 symInProof.2
  have hAlgebraMapIdentity_170 : ∀ i, φ ⟨_, hAlgebraMapIdentity_266 i⟩ = algebraMap F₁ S.E (x₁ i) := fun i => by
    rcases i with _ | (ib | symInProof)
    · have e : (⟨_, hAlgebraMapIdentity_266 none⟩ : A) = algebraMap S.E A (algebraMap S.k S.E θ) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.k C θ) = _
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
        rfl)
      rw [e, φ.commutes]
      rfl
    · have e : (⟨_, hAlgebraMapIdentity_266 (some (.inl ib))⟩ : A) = algebraMap S.E A (Γ.lam ib.1 ib.2) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.E C _) = _
        rw [← IsScalarTower.algebraMap_apply]
        rfl)
      rw [e, φ.commutes]
      rfl
    · rfl
  have hSpecialisesEqBy_3 : Specialises StdElimCondition x₁ := by
    intro f hf
    refine specialisesInProof A φ (fun i => algebraMap C Ω (StdElimCondition i)) hAlgebraMapIdentity_266 x₁ hAlgebraMapIdentity_170 f ?_
    have h := mvPolynomialIdentity_7 (algebraMap C Ω) StdElimCondition f
    rw [hf, map_zero] at h
    exact h.symm
  have hAlgOfSizeIdentity_38 : ∀ i, AlgOfSize (G^[8] m) EB.y (algebraMap C Ω (StdElimCondition i)) := fun i => by
    rcases i with _ | (ib | symInProof)
    · change AlgOfSize _ _ (algebraMap C Ω (algebraMap S.k C θ))
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algOfSizeAlgebraMap (hS.mono (hgk 8)) _
    · change AlgOfSize _ _ (algebraMap C Ω (algebraMap S.E C _))
      rw [← IsScalarTower.algebraMap_apply]
      obtain ⟨H, h0, hb, hz⟩ := (Γ.hExceptionalGtLam ib.1 ib.2).1
      refine algOfSizeEmptyElim _ ⟨H, h0, hb.mono (hPowEqLeTrans_6.trans (hitImpl 6 8 (by norm_num))), ?_⟩
      have h := mvPolynomialIdentity_7 (algebraMap S.E Ω) (fun _ : Unit => Γ.lam ib.1 ib.2) H
      rw [hz, map_zero] at h
      exact h.symm
    · exact hAlgOfSizeIdentity_72 symInProof.1 symInProof.2
  have hAevalDistinct_31 : aeval x₁ hh ≠ 0 := by
    have mvPowerSeriesPderiv : aeval (fun i => algebraMap C Ω (StdElimCondition i)) hh ≠ 0 := by
      have h := mvPolynomialIdentity_7 (algebraMap C Ω) StdElimCondition hh
      change aeval (algebraMap C Ω ∘ StdElimCondition) hh ≠ 0
      rw [← h]
      exact (map_ne_zero _).2 hLogHeightIdentity
    have hmem : aeval (fun i => algebraMap C Ω (StdElimCondition i)) hh ∈ A := by
      have h : aeval (fun i => algebraMap C Ω (StdElimCondition i)) hh = ((aeval (fun i => (⟨_, hAlgebraMapIdentity_266 i⟩ : A)) hh : A) : Ω) :=
        (mvPolynomialIdentity_7 A.val.toRingHom (fun i => (⟨_, hAlgebraMapIdentity_266 i⟩ : A)) hh).symm
      rw [h]
      exact SetLike.coe_mem _
    have h1 := hAlgOfSize_12 ⟨_, hmem⟩ (G^[9] m) (hitImpl 9 50 (by norm_num))
      (by rw [← hsucc 8]; exact algOfSizeAeval hT.1.2.1 EB _ hAlgOfSizeIdentity_38 hh (coneInProof_47.mono (hsucc 7 ▸ le_rfl))) mvPowerSeriesPderiv
    have e : (⟨_, hmem⟩ : A) = aeval (fun i => (⟨_, hAlgebraMapIdentity_266 i⟩ : A)) hh :=
      Subtype.ext (mvPolynomialIdentity_7 A.val.toRingHom (fun i => (⟨_, hAlgebraMapIdentity_266 i⟩ : A)) hh).symm
    rw [e] at h1
    have h2 := mvPolynomialIdentity_7 φ.toRingHom (fun i => (⟨_, hAlgebraMapIdentity_266 i⟩ : A)) hh
    change φ.toRingHom _ ≠ 0 at h1
    have e2 : (φ.toRingHom ∘ fun i => (⟨_, hAlgebraMapIdentity_266 i⟩ : A)) = ⇑(algebraMap F₁ S.E) ∘ x₁ := funext hAlgebraMapIdentity_170
    rw [h2, e2, ← mvPolynomialIdentity_7] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  have hbound := hFInProof_5 F₁ x₁ hSpecialisesEqBy_3 hAevalDistinct_31 ∅ fun v _ => ⟨⟨0, hN⟩,
    existsMaxImageUniv_6 hΛ v (o := finiteIndexInProof_20 ⟨0, hN⟩) (Subtype.ext (by
      change φ ⟨_, hyA _ _⟩ = 1
      rw [show (⟨_, hyA ⟨0, hN⟩ (finiteIndexInProof_20 ⟨0, hN⟩)⟩ : A) = 1 from Subtype.ext (by
        change algebraMap C Ω _ = 1
        rw [(hy ⟨0, hN⟩).2.2.1.2.1, map_one]), map_one]))⟩
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  have hUnivEqHcard : T.card + N * (S.r + 1) + 1 ≤ G^[9] m := by
    have coefficientNormInProof : T.card ≤ G^[7] m := (by simpa using T.card_le_univ : T.card ≤ S.r + 1).trans
      (hr1.trans (hitImpl 0 7 (by norm_num)))
    have hPowEqLeTrans_9 : N ≤ G^[6] m := hNle.trans (hsucc 5).le
    have hPowIdentity_121 : S.r + 1 ≤ G^[6] m := hr1.trans (hitImpl 0 6 (by norm_num))
    have h7 : N * (S.r + 1) ≤ G^[7] m := (hsum 6 m _ _ hPowEqLeTrans_9 hPowIdentity_121).2.1
    have h8Impl : T.card + N * (S.r + 1) ≤ G^[8] m := (hsum 7 m _ _ coefficientNormInProof h7).1
    have h1 : 1 ≤ G^[8] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (hitImpl 1 8 (by norm_num))
    exact (hsum 8 m _ _ h8Impl h1).1
  choose subalgebraInProof_9 subalgebraIndep subalgebraIndep_2 lastInProof_6 using fun l => subalgebraEqZero_4 hT hG S Ψ hR0Impl C Γ y hDerivation_14 EB.indep hUnivEqHcard
    (fun j l => (hAlgOfSizeIdentity_72 j l).mono (hitImpl 8 9 (by norm_num))) (fun l => (Ψ.hasImpl.2.2 l).mono (hitImpl 1 9 (by norm_num))) l
  obtain ⟨A', hABound_3, φ', hFIdentityExistsSubalgebra, fIdentity⟩ := existsSubalgebra_4 (hHspecIdentity_3 (G m) (hitImpl 1 50 (by norm_num))) A φ hunit hAMembership_2
    logInProof_170 EB.indep Ψ.η Ψ.hasImpl.2.2
  let e : Fin (S.r + 1) → S.E := fun l => φ' ⟨Ψ.η l, hFIdentityExistsSubalgebra l⟩
  have hHsucc_6 : ∀ l, ξ l ∈ A' := fun l => hABound_3 (hAMembership_2 l)
  have hFIdentityIdentity_2 : ∀ l, φ' ⟨ξ l, hHsucc_6 l⟩ = x l := fun l => (fIdentity ⟨ξ l, hAMembership_2 l⟩).trans (logInProof_170 l)
  have hAevalIdentity_86 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval Ψ.η q = 0 → aeval e q = 0 := fun q hq => by
    have h := aevalDFunLikeGt A' φ' Ψ.η hFIdentityExistsSubalgebra (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rwa [aeval_map_algebraMap] at h
  have hMulEqZero_10 : e o = 1 := by
    have h := hAevalIdentity_86 (X o - 1) (by simp [Ψ.hasImpl.1.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.Point S.E, Q.SrcCompatAevalIffTgtData e :=
    LogForms.Point.existsPoint (ω := S.ω) S.homogeneous (fun i => hAevalIdentity_86 _ (Ψ.hasImpl.1.2.2 i))
      ⟨o, Ψ.hasImpl.1.1, by rw [hMulEqZero_10]; exact one_ne_zero⟩
  have hByIdentity_532 : P.SrcCompatAevalIffTgtData fun l => φ' ⟨ξ l, hHsucc_6 l⟩ := by
    convert hPx using 1
    exact funext hFIdentityIdentity_2
  obtain ⟨hPQ, hMap_298⟩ := subMemSubring S φ' hPW Ψ.hasImpl.2.1 hHsucc_6 hFIdentityExistsSubalgebra Ψ.hSupportMatrixEqH Ψ.le hσ ((hPW.subringIffEval hσ).2 hHomogeneous) hByIdentity_532 hQ
  let tFImpl : Fin N × Fin (S.r + 1) → F₁ := fun q => ⟨t q.1 q.2, hHsucc_7 q.1 q.2⟩
  let submoduleSubfield_4 : Fin N × Fin (S.r + 1) → A := fun q => ⟨_, hyA q.1 q.2⟩
  have hToRingHomIdentity_2 : A.val.toRingHom.comp (aeval submoduleSubfield_4).toRingHom =
      (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [submoduleSubfield_4])
  have hToRingHomEqAeval : φ.toRingHom.comp (aeval submoduleSubfield_4).toRingHom = (aeval fun q => (tFImpl q : S.E)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [submoduleSubfield_4, tFImpl, t])
  have hEvalGt : ∀ l, (subalgebraInProof_9 l).eval₂ (aeval fun q => (tFImpl q : S.E)).toRingHom (e l) = 0 := fun l => by
    let finiteIndexInProof_58 : Fin N × Fin (S.r + 1) → A' := fun q => ⟨_, hABound_3 (hyA q.1 q.2)⟩
    have h1 : A'.val.toRingHom.comp (aeval finiteIndexInProof_58).toRingHom =
        (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [finiteIndexInProof_58])
    have h2 : φ'.toRingHom.comp (aeval finiteIndexInProof_58).toRingHom = (aeval fun q => (tFImpl q : S.E)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact fIdentity ⟨_, hyA q.1 q.2⟩)
    have h0 : (subalgebraInProof_9 l).eval₂ (aeval finiteIndexInProof_58).toRingHom ⟨Ψ.η l, hFIdentityExistsSubalgebra l⟩ = 0 := Subtype.ext (by
      have h := Polynomial.hom_eval₂ (subalgebraInProof_9 l) (aeval finiteIndexInProof_58).toRingHom A'.val.toRingHom ⟨Ψ.η l, hFIdentityExistsSubalgebra l⟩
      rw [h1] at h
      exact h.trans (lastInProof_6 l))
    have h3 := Polynomial.hom_eval₂ (subalgebraInProof_9 l) (aeval finiteIndexInProof_58).toRingHom φ'.toRingHom ⟨Ψ.η l, hFIdentityExistsSubalgebra l⟩
    rw [h0, map_zero, h2] at h3
    exact h3.symm
  have hPowEqHsucc : G (G (G^[9] m)) ≤ G^[11] m := by rw [hsucc 9, hsucc 10]
  have aevalCoeff_5 : ∀ l, ∃ k, aeval tFImpl ((subalgebraInProof_9 l).coeff k) ≠ 0 := fun l => by
    obtain ⟨k, hk⟩ := subalgebraIndep_2 l
    refine ⟨k, fun h0 => ?_⟩
    have hc : ((aeval submoduleSubfield_4 ((subalgebraInProof_9 l).coeff k) : A) : Ω) =
        aeval (fun q => algebraMap C Ω (y q.1 q.2)) ((subalgebraInProof_9 l).coeff k) := RingHom.congr_fun hToRingHomIdentity_2 _
    have hw : ∀ q : Fin N × Fin (S.r + 1), AlgOfSize (G^[11] m) EB.y (algebraMap C Ω (y q.1 q.2)) :=
      fun q => (hAlgOfSizeIdentity_72 q.1 q.2).mono (hitImpl 8 11 (by norm_num))
    have hb : Bounded (G^[11] m) ((subalgebraInProof_9 l).coeff k) := ((subalgebraIndep l).2 k).mono hPowEqHsucc
    have hsz' := algOfSizeAeval hT.1.2.1 EB (fun q : Fin N × Fin (S.r + 1) => algebraMap C Ω (y q.1 q.2)) hw _ hb
    have heightLeFinrank : AlgOfSize (G^[12] m) EB.y ((aeval submoduleSubfield_4 ((subalgebraInProof_9 l).coeff k) : A) : Ω) := by
      rw [hc, ← hsucc 11]
      exact hsz'
    have hNeInProof := hAlgOfSize_12 _ (G^[12] m) (hitImpl 12 50 (by norm_num)) heightLeFinrank (by rw [hc]; exact hk)
    have hvImpl : φ (aeval submoduleSubfield_4 ((subalgebraInProof_9 l).coeff k)) = algebraMap F₁ S.E (aeval tFImpl ((subalgebraInProof_9 l).coeff k)) := by
      have h := RingHom.congr_fun hToRingHomEqAeval ((subalgebraInProof_9 l).coeff k)
      rw [mvPolynomialIdentity_7 (algebraMap F₁ S.E) tFImpl]
      exact h
    rw [hvImpl, h0, map_zero] at hNeInProof
    exact hNeInProof rfl
  obtain ⟨F', hIdealInclusionIdentity_3, eisensteinSeriesUpperHalfPlane, hyv, hFinrankBoundSubalgebra, hFinrankBoundSubalgebra_2⟩ := finrankBound_67 hT.2.2.2.2.2.2.1 F₁ tFImpl e subalgebraInProof_9 subalgebraIndep aevalCoeff_5 hEvalGt
  have comapAlgebraMap_11 : Q.SrcCompatAevalIffTgtData fun l => (eisensteinSeriesUpperHalfPlane l : S.E) := by
    have h : (fun l => (eisensteinSeriesUpperHalfPlane l : S.E)) = e := funext hyv
    rw [h]
    exact hQ
  obtain ⟨hlt', -, -, hHltHJ, -⟩ := iterateSuccPos G' hJ'.1
  have hGEqHG : ∀ b, G' b ≤ G'' b := fun b =>
    (hHltHJ 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (hHltHJ 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' (g + d) := fun i hi => ((hitImpl i 50 hi).trans hHiterIdentity).trans (hGEqHG _)
  have hdm : d ≤ m := (Nat.le_add_left d g).trans hgm
  have hFinrankEqHsucc : finrank F F₁ ≤ G^[8] m := hNatDegreeIdentity_5.trans (hsucc 7).le
  have hPowIdentity_458 : S.r + 1 ≤ G^[11] m := hr1.trans (hitImpl 0 11 (by norm_num))
  have hMulBound_24 : G (G (G^[9] m)) ^ (S.r + 1) ≤ G^[12] m :=
    (Nat.pow_le_pow_left hPowEqHsucc _).trans (hsum 11 m _ _ le_rfl hPowIdentity_458).2.2.1
  have hFinrankIdentity_7 : finrank F F' ≤ G^[13] m :=
    hFinrankBoundSubalgebra.trans ((Nat.mul_le_mul_right _ (hFinrankEqHsucc.trans (hitImpl 8 12 (by norm_num)))).trans
      (hsum 12 m _ _ le_rfl hMulBound_24).2.1)
  have hPowEqPowLtPowLeft : m ≤ G^[7] m := hitImpl 0 7 (by norm_num)
  have hPowEqBy_217 : G (G^[7] m + d) ≤ G^[9] m := by
    rw [← hsucc 8]
    exact hG.1 ((hsum 7 m _ _ le_rfl (hdm.trans hPowEqPowLtPowLeft)).1)
  have hFinrankIdentity_52 : finrank ℚ F₁ = d * finrank F F₁ := (Module.finrank_mul_finrank ℚ F F₁).symm
  have hFinrankIdentity_73 : finrank ℚ F' = d * finrank F F' := (Module.finrank_mul_finrank ℚ F F').symm
  have hFinrankEqBy_35 : G (G^[7] m + finrank ℚ F₁) ≤ G^[11] m := by
    rw [← hsucc 10]
    refine hG.1 ?_
    have h9Impl : finrank ℚ F₁ ≤ G^[9] m := by
      rw [hFinrankIdentity_52]
      exact (hsum 8 m _ _ (hdm.trans (hitImpl 0 8 (by norm_num))) hFinrankEqHsucc).2.1
    exact (hsum 9 m _ _ (hitImpl 7 9 (by norm_num)) h9Impl).1
  have hMeasurableConstIdentity : 1 ≤ G^[9] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (hitImpl 1 9 (by norm_num))
  have hPowEqHsucc_2 : G (G (G (G^[9] m))) ≤ G^[12] m := by rw [hsucc 9, hsucc 10, hsucc 11]
  have hK : d * G^[13] m * ((S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
      (1 + G (G^[7] m + finrank ℚ F))))) ≤ G'' (g + d) := by
    have frameInProof_36 : 1 + G (G^[7] m + finrank ℚ F) ≤ G^[10] m := (hsum 9 m _ _ hMeasurableConstIdentity hPowEqBy_217).1
    have k12 : G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[12] m :=
      (hsum 11 m _ _ hFinrankEqBy_35 (frameInProof_36.trans (hitImpl 10 11 (by norm_num)))).2.1
    have hFinrankIdentity_10 : 1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[13] m :=
      (hsum 12 m _ _ (hMeasurableConstIdentity.trans (hitImpl 9 12 (by norm_num))) k12).1
    have hFinrankBound_4 : G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F))) ≤
        G^[14] m := (hsum 13 m _ _ (hPowEqHsucc_2.trans (hitImpl 12 13 (by norm_num))) hFinrankIdentity_10).2.1
    have hFinrank_3 : (S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
        (1 + G (G^[7] m + finrank ℚ F)))) ≤ G^[15] m :=
      (hsum 14 m _ _ (hr1.trans (hitImpl 0 14 (by norm_num))) hFinrankBound_4).2.1
    have hPowEqLeRfl_14 : d * G^[13] m ≤ G^[14] m := (hsum 13 m _ _ (hdm.trans (hitImpl 0 13 (by norm_num))) le_rfl).2.1
    have hHsucc_2 := (hsum 15 m _ _ (hPowEqLeRfl_14.trans (hitImpl 14 15 (by norm_num))) hFinrank_3).2.1
    exact hHsucc_2.trans (hto 16 (by norm_num))
  have hFinrankIdentity : ∀ {L : Type} [Field L] [NumberField L] (u : L), 0 ≤ AbcStatement.ht u := fun u =>
    div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)
  have hs : (∑ q, AbcStatement.ht (tFImpl q)) * (finrank ℚ F₁ : ℝ) ≤ ∑ i, logHeight₁ (x₁ i) := by
    have hFinrankNeFinrankPos : (finrank ℚ F₁ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁)).ne'
    have e1 : (∑ q, AbcStatement.ht (tFImpl q)) * (finrank ℚ F₁ : ℝ) = ∑ q, logHeight₁ (x₁ (some (.inr q))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      show logHeight₁ (tFImpl q) / (finrank ℚ F₁ : ℝ) * (finrank ℚ F₁ : ℝ) = _
      rw [div_mul_cancel₀ _ hFinrankNeFinrankPos]
      rfl
    rw [e1, Fintype.sum_option, Fintype.sum_sum_type]
    have h1 := Height.zero_le_logHeight₁ (x₁ none)
    have h2 : 0 ≤ ∑ a, logHeight₁ (x₁ (some (Sum.inl a))) := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    linarith
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hchain := yLeAdd_2 hFinrankBoundSubalgebra_2 (Nat.cast_nonneg _)
    (show (finrank ℚ F' : ℝ) ≤ (d * G^[13] m : ℕ) by rw [hFinrankIdentity_73]; exact_mod_cast Nat.mul_le_mul_left d hFinrankIdentity_7)
    (by positivity) (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ => hFinrankIdentity _) hs
    (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁))) hbound (Nat.cast_nonneg _) hHsucc_9 hL
  obtain ⟨o₂, b₂, T₂, hδ⟩ := Ψ.sizeIdentity_3
  refine ⟨Ψ.H, Q, F', hIdealInclusionIdentity_3, eisensteinSeriesUpperHalfPlane, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, submoduleBinaryPolynomial - Ψ.Q, o₂, b₂,
    T₂, hδ.2.1, hδ.1.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono (hto 1 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← Ψ.hSupportMatrixEqH]; rfl⟩, comapAlgebraMap_11, hPQ, hMap_298, hFinrankIdentity_7.trans (hto 13 (by norm_num)), ?_⟩
  refine hchain.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast hK

end Corollaries.LogCotangent.GCondition_2
