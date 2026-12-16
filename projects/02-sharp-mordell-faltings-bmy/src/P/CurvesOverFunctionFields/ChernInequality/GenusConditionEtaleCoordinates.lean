import P.CurvesOverFunctionFields.ChernInequality.IntegralFlatCondition
import P.CurvesOverFunctionFields.LieDerivativeTraces.Done

namespace Arithmetic.FunctionFieldCurves.VariantsImpl

open Module LieDerivativeTraces
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem filterEventually : EtaleCoordinatesSourceCondition := hTLow hEFiniteDimensional (hTHe hEFiniteDimensional) finsuppLhomExt

theorem surjectiveEqCoeff : WittVectorSubfieldCarrier := wittVector_47 finsuppLhomExt filterEventually

theorem inlEqRange : EndCondition := indicatorIdentity_7 finsuppLhomExt filterEventually surjectiveEqCoeff (regAlgebraMap hEFiniteDimensional finsuppLhomExt posToNat)

def PlaceFlatCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ d (D₀ : Finset (PlaceImpl Ω F))
  (ρ : S.endInProof → L), IntegrableLogCondition_2 b d → Flat L b d → (∀ β ∈ S.rangeBound, ∃ c, ParTopCondition_2 M β c ∧ CondSuccCondition b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (PlaceImpl Ω F)) (N : ℕ) (σ : L), RedAlgebraMapMapAlgebraMapOnFunData d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      ValuationConditionCondition a D (cenImpl M) N ∧ ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        UnivSupCondition b (sSupInProof X n b) q → ∃ τ, AddSubmonoidCondition_4 X n a D (cenImpl M) N q τ ∧
          CondSuccCondition b (4 * τ) ((ofSupportFiniteCoe n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.rangeBound, ρ β)

def GenusConditionEtaleCoordinates_5 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (1 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), LinearIndependentSubmoduleCondition Ω e (C.X.R n 0) → LinearIndependentSubmoduleCondition Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L)
    (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M → S.GenusRangeBoundCondition → ∃ ρ : ℚ, AlgebraMapCondition_18 b τ ρ ∧
      (ρ : ℝ) = 13 * logLeNatAbs (integralIdentity Ω (C.ν n b) e) - ofSupportFiniteCoe n * logLeNatAbs (integralIdentity Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - ofSupportFiniteCoe n) * M.disjointUnionImpl

theorem pderivGtMatrixIdentity (cl : CardInjectiveSupportMonomialPrimes) (ad : NormValuationMeanVData) (matrixIdentity_5 : SkelGaussSumVertexParData) (arrGt : SubgroupCoreConditionCondition) (rr : RangeBoundGenusCondition) (natDegreeEqQ : RangeBoundPushCondition) :
    PlaceFlatCondition := by
  have co := coeffCoeffIdentity cl
  have la := valuationIdentityAlgebraMap cl
  have lo := unfoldVAddPlace cl co la
  have pderivGt := matrixIdentityArrGt cl ad matrixIdentity_5 arrGt
  have rc := matrixIdentityArrGt_6 cl matrixIdentity_5 arrGt co pderivGt
  have fractionRingAlgebraMap := matrixIdentityArrGt_2 cl matrixIdentity_5 arrGt la pderivGt
  have ratFuncEqTop := matrixIdentityPderivGt cl matrixIdentity_5 co lo pderivGt rc fractionRingAlgebraMap
  have ilImpl := pderivGtValuationIdentity cl co la lo pderivGt rc ratFuncEqTop (submoduleSpanInProof_16 ad) (matrixIdentityArrGt_4 cl matrixIdentity_5 arrGt rr co la lo pderivGt rc)
  have rtImpl := redCondition cl arrGt co lo pderivGt rc fractionRingAlgebraMap ratFuncEqTop
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := pderivGt L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := ilImpl L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := ratFuncEqTop L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := mulEqRangeBound hEFiniteDimensional finsuppLhomExt filterEventually surjectiveEqCoeff cl matrixIdentity_5 co la inlEqRange
    (fMembershipLinearMap (placeFin cl co la lo)) (matrixIdentitySec cl matrixIdentity_5) S hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.rangeMemNonunits, fun n hn2 r q hq hon => ?_⟩
  have ex : ∃ (e : PlaceImpl Ω F → ℕ → F) (τ : Ω), (∀ x ∈ D, addSubmonoidInProof X n x (cenImpl M x) (e x) ∧ ∀ j i, M.mvPolynomialEqEval_2 X n i (e x j) ≤ 1) ∧
      ProdGtLieSubCondition X n a D (cenImpl M) N e q τ ∧ (∀ y ∈ S.mvPowerSeries_2 n 0, ∃ q ∈ X.R n 0, sSupInProof X n b.1 q ≤ 1 ∧ M.ratFuncEqTop X n q = y) ∧
      ((∀ x ∈ D, SingleFinsuppCondition S n (M.sp x) (redPar M) fun j => M.ratFuncEqTop X n (e x j)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        prodGt_12 S 1 (redPar M) β (valuationSubringInProof_2 i) (M.ratFuncEqTop X n (e x (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0) := by
    rcases hn2.eq_or_lt with rfl | h2
    · have io := integrableGtMeasure_3 cl matrixIdentity_5 arrGt co rc natDegreeEqQ L Ω F t ht hg X b S M hM
      choose! e he using fun x hx => (io x (hD.2.1 x hx)).2
      obtain ⟨τ, hτ⟩ := existsLieSubRange X cl co la lo ha.lift ha.rangeMemNonunits (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩, hτ, (io x (hD.2.1 x hx)).1,
        Or.inr ⟨rfl, fun x hx => (he x hx).2.2⟩⟩
    · choose! e he using fun x hx => matrixIdentityArrGt_3 cl matrixIdentity_5 arrGt rr co pderivGt rc L Ω F t ht hg X b S M hM hB n h2 x (hD.2.1 x hx)
      obtain ⟨τ, hτ⟩ := (lieSubRange cl co lo Ω F X n).2 d a D _ N e r q ha.lift ha.rangeMemNonunits (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨fun j => ⟨((he x hx).1 j).1, Or.inr ((he x hx).1 j).2⟩, (he x hx).2.1⟩, hτ,
        matrixIdentity_5.gEqInl L Ω F t ht hg X b S M hM hB n h2, Or.inl fun x hx => (he x hx).2.2⟩
  obtain ⟨e, τ, he, hτ, on, sp⟩ := ex
  obtain ⟨l, hl, hs⟩ := rtImpl L Ω F t ht hg X b S M hM d a D N ha hf n hn2 e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon he hτ
  have h2 := hσ n hn2 _ r _ l (sSupGt_2 arrGt pderivGt L Ω F t ht hg X b S M hM n hn2 on r q hq hon) sp hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.rangeBound, ρ β = 2 * ∑ β ∈ S.rangeBound, hkjInProof S (redInProof_2 M a) (redPar M) β := by
    have : ∑ β ∈ S.rangeBound, hkjInProof S (redInProof_2 M a) (redPar M) (S.topInProof β) = ∑ β ∈ S.rangeBound, hkjInProof S (redInProof_2 M a) (redPar M) β := by
      have mem : ∀ β ∈ S.rangeBound, S.topInProof β ∈ S.rangeBound := fun β hβ => by
        simp only [FintFieldAlgRedData.rangeBound, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.hTopIdentity] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.topInProof S.topInProof mem mem (fun β _ => S.hTopIdentity β) (fun β _ => S.hTopIdentity β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

theorem filterEventually_3 (cl : CardInjectiveSupportMonomialPrimes) (ad : NormValuationMeanVData) (matrixIdentity_5 : SkelGaussSumVertexParData) (bu : GenusConditionSubmoduleCondition) (b1Impl : GenusConditionCondition_8)
    (lt : PlaceFlatCondition) : GenusConditionEtaleCoordinates_5 := by
  have co := coeffCoeffIdentity cl
  have la := valuationIdentityAlgebraMap cl
  have lo := unfoldVAddPlace cl co la
  have mapMulMulNeZeroEq := lieSubRange cl co lo
  have cp := haHpMap cl co la (hliftFMembershipMap cl co lo)
    (endCondition hEFiniteDimensional finsuppLhomExt filterEventually surjectiveEqCoeff cl co la inlEqRange (placeFin cl co la lo))
  have normLeC := isUnitDetMap cl co eraseInductionOn
  have al := mapInvInvLtOneOfOneLt cl (meanHaveI cl ad)
  intro L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he heImpl
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, algebraMapInProof_150, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F), LinearIndependentSubmoduleCondition Ω e (C.X.R n 0) →
      ∃ τ, AddSubmonoidCondition_4 C.X n a₀ D₀ (fun P => P.aevalIff_4) N₀ e τ := fun n hn r e he => by
    rcases hn.eq_or_lt with rfl | hn
    · choose p hp using fun P : PlaceImpl Ω F => existsAddSubmonoid_3 C.X cl co (P.evalIdentity_6 cl.ratFunc_3)
      exact (existsLieSubRange C.X cl co la lo ha₀ hp₀ (fun P _ => hp P) he.2).imp fun τ hτ => ⟨p, fun P _ => hp P, hτ⟩
    choose p hp using fun P : PlaceImpl Ω F => (mapMulMulNeZeroEq Ω F C.X n).1 hg hn P _ (P.evalIdentity_6 cl.ratFunc_3)
    obtain ⟨τ, hτ⟩ := (mapMulMulNeZeroEq Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ j => ⟨(hp P j).1, Or.inr (hp P j).2⟩, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 one_le_two r' e' heImpl
  refine ⟨13 * τ - ofSupportFiniteCoe n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, differentiableOnEqExp, logHeightLeNum, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.rangeBound → M.lengthInProof β = ρ ∧ ∃ c, ParTopCondition_2 M β c ∧ CondSuccCondition b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.rangeBound
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := logHeightLeNum c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [CondSuccCondition] using h2⟩⟩
      have h3 := (matrixIdentity_5.coord L Ω F t ht C.X b S M hM.pre (S.topInProof β)).2.2.1
      rw [← h1, ← hM.ext (S.topInProof β).1, ← hc, map_mul, h3, mul_one, EtaleCoordinates.lengthInProof]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, hNeInProof, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) differentiableOnEqExp
    (fun c => by simp [algebraMapInProof_150]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis hNeInProof
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.algebraMapLeOne_2 (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, LinearIndependentSubmoduleCondition Ω e (C.X.R n 0) →
      AddSubmonoidCondition_4 C.X n a₀ D₀ (fun P => P.aevalIff_4) N₀ e τ → ∃ κ : ℚ, logLeNatAbs (integralIdentity Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + ofSupportFiniteCoe n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.rangeBound, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := hEqOrLtElim.change (hn.eq_or_lt.elim (fun h => h ▸ (b1Impl L Ω F t ht hg C).1 b)
      fun h => (bu L Ω F t ht hg C n h).1.1 b : PeriodPairMatrixPrimData b.1 (C.ν n b) (C.X.R n 0)) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (normLeC Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := logHeightLeNum _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).integralIdentityEqProd _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, k1Impl, k2Impl⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', matrixIdentity_41⟩ := key 2 one_le_two r' e' τ' heImpl hτ'
  refine ⟨13 * κ - ofSupportFiniteCoe n * κ' + (13 * (n * (n - 1) / 2) - ofSupportFiniteCoe n) * ((∑ β ∈ S.rangeBound, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ k2Impl) (small (ofSupportFiniteCoe n / 4) _ matrixIdentity_41) using 2
    have : ofSupportFiniteCoe 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [k1Impl, k1', EtaleCoordinates.disjointUnionImpl, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

theorem meanDegree_4 (cl : CardInjectiveSupportMonomialPrimes) (ad : NormValuationMeanVData) (matrixIdentity_5 : SkelGaussSumVertexParData) (arrGt : SubgroupCoreConditionCondition) (rr : RangeBoundGenusCondition) (bu : GenusConditionSubmoduleCondition)
    (smImpl : GenusConditionEtaleCoordinates) (mu : GenusConditionDeltaCondition) (natDegreeEqQ : RangeBoundPushCondition) (b1Impl : GenusConditionCondition_8) : GenusConditionCondition := by
  intro L Ω F _ _ _ _ _ _ t ht hg C
  have m := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨sd, del, memSupportIffCoeffSum⟩ := mu L Ω F t ht hg C
  obtain ⟨a2, -, ⟨r', e', s2, i2Impl, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) i2Impl
  have a1 := b1Impl L Ω F t ht hg C
  have : Module.Finite Ω (Submodule.span Ω (C.X.R 1 0 : Set F)) := by
    rw [Submodule.span_eq]
    exact cl.ratFunc_5 _ _ _
  obtain ⟨e, -, s1, i1Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (C.X.R 1 0 : Set F)
  replace s1 := s1.trans (Submodule.span_eq _)
  obtain ⟨v1, d1, -⟩ := dl.basis (C.ν 1) _ e (s1.symm ▸ a1) i1Impl
  obtain ⟨τ, hτ⟩ := filterEventually_3 cl ad matrixIdentity_5 bu b1Impl (pderivGtMatrixIdentity cl ad matrixIdentity_5 arrGt rr natDegreeEqQ) L Ω F t ht hg C 1 le_rfl _ r' e e'
    ⟨i1Impl, s1⟩ ⟨i2Impl, s2⟩
  choose S M hM hB _ using smImpl L Ω F t ht hg C
  choose φ h1 h2 using fun b => hτ b (S b) (M b) (hM b) (hB b)
  obtain ⟨-, siImpl, toSubmoduleInProof_2⟩ := meanHaveI_2 cl ad L Ω t ht τ φ h1
  have e1 : (13 : ℝ) • (fun b => logLeNatAbs (integralIdentity Ω (C.ν 1 b) e)) =
      (fun b => (φ b : ℝ)) + ((fun b => logLeNatAbs (integralIdentity Ω (C.ν 2 b) e')) + fun b : FieldPointAbsoluteValueStrictData L t => delta L C.X b.1) := by
    funext b
    simp [h2, del b _ _ (hM b) (hB b), ofSupportFiniteCoe]
    ring
  have e2 := m.vInProof.smul 13 _ v1
  rw [e1, m.vInProof.add _ (_ + _) siImpl (m.map₂ (· + ·) _ _ (by simp) v2 sd), m.vInProof.add _ _ v2 sd, toSubmoduleInProof_2, ← d1, ← d2, s1,
    s2] at e2
  have e3Impl : integralIdentity_2 (C.ν 1) (C.X.R 1 0) = C.la := by
    rw [MvPolynomialDenCondition.la, MvPolynomialDenCondition.existsFderivContDiff]
    linarith
  refine ⟨a1, e3Impl, fun n hn => ?_⟩
  rcases hn.eq_or_lt with rfl | hn
  · simp
  · rw [memSupportIffCoeffSum n hn, e3Impl, MvPolynomialDenCondition.isNonarchimedeanFactorial]
    ring

end Arithmetic.FunctionFieldCurves.VariantsImpl
