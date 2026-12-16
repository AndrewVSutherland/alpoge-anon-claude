import P.PadicFrobeniusMethod.EtaleChartHenselLifting.DotProductNegDvdZero
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.SubsemiringDepAevalIffCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.HomExtOfCompEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.IsOpenConvexCondition
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open PureShimura.FrobeniusLifts (PadEtaleLamValuationBoundLeData valuationBound_17 elimMono_2 flatInProof_2 spanInProof_3 atomBound spanInProof_2 flatStarIdentity Et cEqZero)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : FlipCondition n A}
  {Z Z' : MatrixMvPolynomialCondition n A}
open MvPowerSeries

variable (p m A) in
abbrev idealInProof_10 : Ideal (SubmoduleSystemMatrixCondition m A) := span (insert (p : SubmoduleSystemMatrixCondition m A) (Set.range X))
theorem idealMembership_11 : (p : SubmoduleSystemMatrixCondition m A) ∈ idealInProof_10 m p A := Ideal.subset_span (.inl rfl)
theorem idealMembership_15 (i) : X i ∈ idealInProof_10 m p A := Ideal.subset_span (.inr ⟨i, rfl⟩)
theorem iMembership_2 (f : SubmoduleSystemMatrixCondition m A →+* B) {I : Ideal B} (h : (p : B) ∈ I) (h' : ∀ i, f (X i) ∈ I) {u} (e : u ∈ idealInProof_10 m p A) : f u ∈ I :=
  (Ideal.span_le.2 (Set.insert_subset (show f p ∈ I by rwa [map_natCast]) (Set.range_subset_iff.2 h')) : _ ≤ I.comap f) e
theorem powerSeriesExpand (ok : a.SubringLamCondition p H μ Λ) (P : IsRegularIsAdicCompleteCondition p A) (c : IsAdicComplete (idealInProof_10 m p A) (SubmoduleSystemMatrixCondition m A)) (x : R →+* A) : ∃ θ : R →+* SubmoduleSystemMatrixCondition m A,
    distLeAdd (idealInProof_10 m p A) (C.comp x) θ ∧ constantCoeff.comp θ = x ∧ ∀ i, θ (a.t i) = C (x (a.t i)) + X i := by
  have := P.2
  obtain ⟨θ, ⟨h, t⟩, -⟩ := ok.etaleLam _ _ c idealMembership_11 (C.comp x) (fun i => C (x (a.t i)) + X i) fun i => by simpa using idealMembership_15 i
  exact ⟨θ, h, Et.ext ok.etaleLam (mem_span_singleton_self (p : A)) (fun f => by
    simpa using iMembership_2 constantCoeff (mem_span_singleton_self (p : A)) (by simp) (h f)) fun i => by simp [t], t⟩

theorem expMemC_2 (elimBound : SubringCountableCondition) (psImpl : PrimeLiftCondition) (sumLeIsNonarchimedean : DerivationConditionMvPowerSeries) (normEqExp_4 : MatrixConditionSubringCondition_2) : SubsemiringDepAevalIffCondition_3 := fun s => by
  obtain ⟨c1, c0, K⟩ := subfieldInProof_5 s.hH.1
  obtain ⟨c2, -, sumLeIsNonarchimedean⟩ := sumLeIsNonarchimedean _ _ s.H s.hH.1
  obtain ⟨c3Impl, -, normEqExp_4⟩ := normEqExp_4 s
  refine ⟨c1 + c2 + c3Impl, by omega, ?_⟩
  rintro p e rfl cp r m R R' _ _ a a' U V N I I' π x hx y g G' f F - ok smImpl ⟨hm, -, -, p1, p2, p3Impl⟩ g1 g2 fl fb mvPolynomialNeAeval fj hRingHomIdentity_16 polyInProof_5 iterateInProof hPInProof_7
  have hp := e.v.hp.1
  have w : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by
    have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have K := K p _ hp (by omega) w
  have sumLeIsNonarchimedean := sumLeIsNonarchimedean ⊤ p _ hp (by omega) w _ _ _ ok
  obtain ⟨-, submoduleBinaryPolynomial, -, hCardIdentity_7, ⟨-, sσ⟩, -⟩ := elimBound.2 p e
  obtain ⟨isoInProof_2, valuesInProof_5, valuationBound, sat⟩ := r.ringHomDFunLike
  obtain ⟨-, l1, submoduleInProof_10, -⟩ := psImpl p 1 _ _ hp submoduleBinaryPolynomial hCardIdentity_7
  obtain ⟨⟨Φ, hMatrixEqBy_12, -⟩, hFderiv_3, PB, -, un, -, cBImpl, -⟩ := psImpl p m _ _ hp submoduleInProof_10 (l1 _ r.finrankEqSubmodule.1)
  obtain ⟨⟨Ψ, hConstantCoeffMap, -⟩, hConstantCoeffMap_2, PQ, -, -, -, countableAlgebraicNumbers, -⟩ := psImpl p m _ _ hp isoInProof_2 valuesInProof_5
  obtain ⟨θ, hEMembership_2, hStarIdentity, valuationSubringInProof_117⟩ := powerSeriesExpand I.ok.1 submoduleInProof_10 cBImpl f
  obtain ⟨F', hcoordEach, NumberFieldLamCondition, hscalarImpl⟩ := powerSeriesExpand I'.ok.1 isoInProof_2 countableAlgebraicNumbers F
  obtain ⟨β, hβ⟩ : ∃ β : SubmoduleSystemMatrixCondition m _ →+* SubmoduleSystemMatrixCondition m r.O, β = map r.ι := ⟨_, rfl⟩
  have eβ : Ψ.comp β = β.comp Φ := (un _ _ countableAlgebraicNumbers (C.comp (r.φ.comp r.ι)) (X · ^ p) fun i => Ideal.pow_mem_of_mem _ (idealMembership_15 i) _ hp.pos).unique
    ⟨RingHom.ext fun c => by simp [hβ, hConstantCoeffMap.2.2.2], fun i => by simp [hβ, hConstantCoeffMap.2.2.1]⟩
    ⟨RingHom.ext fun c => by simp [hβ, hMatrixEqBy_12.2.2.2, r.finrankEqSubmodule.2.1], fun i => by simp [hβ, hMatrixEqBy_12.2.2.1]⟩
  have cβ : ∀ u, constantCoeff (β u) = r.ι (constantCoeff u) := fun u => hβ ▸ constantCoeff_map _ _
  have mm : ∀ M : FlipCondition e.s.N _, (M.map β).map constantCoeff = (M.map constantCoeff).map r.ι := fun M => Matrix.ext fun _ _ => cβ _
  have matrixInProof_30 : ∀ i, π (I.c.t i) = I'.c.t i := fun i => by rw [(I.matrixInProof_30 i).2, (I'.matrixInProof_30 i).2, hm.2]
  have hRingHomIdentity_16 : ∀ u, F (π u) = r.ι (f u) := RingHom.congr_fun hRingHomIdentity_16
  have hMapRingHomIdentity_2 : F'.comp π = β.comp θ := Et.ext I.ok.1.etaleLam idealMembership_11 (fun u => by
    simpa [hβ, hRingHomIdentity_16] using sub_mem (hcoordEach (π u)) (iMembership_2 β idealMembership_11 (fun i => by simpa [hβ] using idealMembership_15 i) (hEMembership_2 u))) fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, valuationSubringInProof_117, matrixInProof_30, hscalarImpl, ← matrixInProof_30, hRingHomIdentity_16, hβ, map_add, map_C, map_X]
  have hXIdentityIdentity_2 : θ.comp U.j = C.comp C := (xIdentity_32 idealMembership_11 (fun c => (sσ c).imp fun b q => q ▸ mem_span_singleton.1 (hCardIdentity_7 b))
    (x := (C.comp f).comp U.j) fun c => hEMembership_2 _).trans (by rw [RingHom.comp_assoc, fj])
  obtain ⟨G, pairIdentity, -⟩ := K.existsPadOneMul I.ok.1 PB (hFderiv_3 _ hMatrixEqBy_12) θ
  obtain ⟨up, T, t1, t2⟩ := K.mvPolynomialSubmodule_4 I.ok.1 PB I.ok.2.2 pairIdentity (Nat.lt_succ_self _) submoduleBinaryPolynomial (j := θ.comp U.j) (by
    rw [hXIdentityIdentity_2]; exact RingHom.ext fun c => (hMatrixEqBy_12.2.2.2 _).trans (congrArg C (r.finrankEqSubmodule.1.2.2.2 c))) hx
  obtain ⟨G₁, f1, -⟩ := K.existsPadOneMul I'.ok.1 PQ (hConstantCoeffMap_2 _ hConstantCoeffMap) F'
  obtain ⟨G₂, f2, -⟩ := K.existsPadOneMul ok PQ (hConstantCoeffMap_2 _ hConstantCoeffMap) (F'.comp y)
  obtain rfl : G.map β = G₁ := by
    simpa [CommuteIsHomogeneousCondition] using K.isRegularInProof_2 I'.ok.1 PQ I.ok.1 (Γ := 1) (fun i => by
      rw [MvPowerSeriesLiftCondition, mulOneValuationLe, zero_add, one_mul, mul_one]; simp only [matrixInProof_30, p3Impl]; rfl) (K.oneMulInProof_2 I.ok.1 V.pad p1) (by simp [CommuteIsHomogeneousCondition, p2]) f1
      (hMapRingHomIdentity_2 ▸ matrixMapMul_3 pairIdentity β eβ)
  have c3Impl : CommuteIsHomogeneousCondition Ψ (T.map β) G₂ (g.map F') := by
    have c := K.isRegularInProof_2 I'.ok.1 PQ ok (fun i => fl _) fb mvPolynomialNeAeval f1 f2
    obtain ⟨_, q⟩ := (mvPolynomialInProof_73 up β).2.1
    rw [Matrix.map_mul, show (x.map V.j).map F' = (x.map (θ.comp U.j)).map β from Matrix.ext fun i j =>
      hm.1 ▸ RingHom.congr_fun hMapRingHomIdentity_2 _, CommuteIsHomogeneousCondition, Matrix.map_mul, mul_assoc, ← show _ = _ from mvPolynomialInProof_41 t2 β eβ, ← mul_assoc, ← mul_assoc] at c
    exact gIdentity_4 (PQ.1.pow _) q c
  subst NumberFieldLamCondition
  have equivFinInProof := aevalIdentity_7 (coeffGt g1) F'
  obtain ⟨f', k, ⟨k1Impl, -, G₃, f3Impl, ofNatCond_2⟩, t⟩ := normEqExp_4 p e rfl (by omega) r m R' a' _ _ (T.map constantCoeff) _ ok smImpl polyInProof_5 iterateInProof hPInProof_7
    (aevalIdentity_7 equivFinInProof constantCoeff).1 (comapIdentity_4 t1 _) (matrixMapMul_3 f2 _ (mvPowerSeriesIdentity_2 psImpl hp hConstantCoeffMap).symm) (mm T ▸ mvPolynomialInProof_41 c3Impl _ (mvPowerSeriesIdentity_2 psImpl hp hConstantCoeffMap).symm)
  obtain ⟨⟨z, κ⟩, ⟨b1Impl, b2Impl, ⟨computableInProof_173, f4, dvdRflAlg⟩, Y, t', mvPolynomialInProof_12⟩, -⟩ := sumLeIsNonarchimedean _ m _ Φ f' G₃ T k hMatrixEqBy_12 ((Ideal.isRadical_iff_quotient_reduced _).1
    fun b ⟨j, h⟩ => mem_span_singleton.2 (sat b (mem_span_singleton.1 (valuationBound.isPrime.mem_of_pow_mem j
      (map_pow r.ι b j ▸ atomBound r.ι h))))) f3Impl t1 k1Impl ofNatCond_2
  have q : (F'.comp y, (g.map F')⁻¹) = (β.comp z, κ.map β) := (sumLeIsNonarchimedean _ m _ Ψ _ _ _ _ hConstantCoeffMap inferInstance (matrixMapMul_3 f3Impl r.ι r.finrankEqSubmodule.2.1) (comapIdentity_4 t1 β)
    (aevalIdentity_7 k1Impl r.ι) ((mm T).symm ▸ mvPolynomialInProof_41 ofNatCond_2 r.ι r.finrankEqSubmodule.2.1)).unique ⟨isAlgebraicValuation equivFinInProof, insertDistinct (kerRange g2 _) (analyticAtGtDet equivFinInProof), ⟨_, f2, continuousAtGtOfReal c3Impl (analyticAtGtDet equivFinInProof)⟩, _, t, by
      rw [evalIff_3 (analyticAtGtDet equivFinInProof)]; exact nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 equivFinInProof _))⟩ ⟨aevalIdentity_7 b1Impl β, kerRange b2Impl β,
      ⟨_, matrixMapMul_3 f4 β eβ, mvPolynomialInProof_41 dvdRflAlg β eβ⟩, _, (RingHom.ext fun u => (cβ _).symm : r.ι.comp (constantCoeff.comp z) =
        constantCoeff.comp (β.comp z)) ▸ elimMono_2 r.ι (atomBound _) t', by rw [mm, ← Matrix.map_mul, mvPolynomialInProof_12]⟩
  obtain ⟨q1Impl, q2Impl⟩ := Prod.ext_iff.1 q
  refine ⟨_, _, _, _, θ, map constantCoeff, β, F', ⟨by rw [RingHom.comp_assoc, hXIdentityIdentity_2]; exact RingHom.ext fun c => by simp,
    hStarIdentity ▸ RingHom.ext fun u => constantCoeff_map constantCoeff (θ u), fun i => by
      rw [← (I.matrixInProof_30 i).2, RingHom.comp_apply, valuationSubringInProof_117, map_add, map_C, map_X]; rfl⟩, fun b h => ?_, PQ.1, hMapRingHomIdentity_2, ?_⟩
  · rw [← map_natCast C p, MvPowerSeriesSliceCondition.coeffIff_10] at h ⊢
    exact fun d => sat _ (by simpa [hβ] using h d)
  rintro _ (⟨u, rfl⟩ | ⟨i, j, rfl⟩)
  · exact ⟨_, (RingHom.congr_fun q1Impl u).symm⟩
  · exact ⟨_, congrFun (congrFun ((evalIff_3 (analyticAtGtDet b1Impl) β).trans ((congrArg _ q2Impl.symm).trans (nonsing_inv_nonsing_inv _ (analyticAtGtDet equivFinInProof)))) i) j⟩

end PureShimura.PadicEtaleCharts.IsOpenConvexCondition
