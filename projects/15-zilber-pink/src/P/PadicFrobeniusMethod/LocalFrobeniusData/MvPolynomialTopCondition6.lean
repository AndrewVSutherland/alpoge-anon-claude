import P.PadicFrobeniusMethod.LocalFrobeniusData.ToEFa
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocPowerSeries
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition2
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt MvPolynomial
open Lie (IsUnitCondition)
open Ideal (mem_span_singleton)
def MvPolynomialTopCondition_190 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 28)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ N, ∃ s : Finset (submoduleSystemCoprime e), ↑s ⊆ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N ∧ MatrixLiftCondition_4 e (4 * N + 1) fun {L _ U _} I =>
  ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' Γ, SubmonoidExistsSingleCondition N a' κ (z.comp I.x) x' Γ → ∃ n ∈ s, ∃ g, IsUnit g ∧ Γ = g * n * I.e.map z
theorem matrixInProof_785 (w : SubringCountableCondition) (idealMvPolynomial : MvPolynomialTopCondition_147) (matrixInProof_23 : MvPolynomialTopCondition_12) (fb : MvPolynomialTopCondition_2) (cn : MvPolynomialTopCondition_16) (existsCastSubmatrix : MvPolynomialTopCondition_103) (lt : MvPolynomialTopCondition_115) (rtImpl : MvPolynomialTopCondition_22) : MvPolynomialTopCondition_190 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt (mvPolynomialToLoc idealMvPolynomial) <| mvPolynomialDepGt matrixInProof_23 <|
    mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax fb)) <| mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax cn)) <| mvPolynomialDepGt (mvPolynomialToLoc existsCastSubmatrix) <| mvPolynomialDepGt (mvPolynomialToLoc lt) <| mvPolynomialDepGt rtImpl <|
    mvPolynomialTop fun D C p _ e _ h3 _ ⟨E₀, rtImpl⟩ _ lt _ existsCastSubmatrix _ cn _ fb _ matrixInProof_23 _ idealMvPolynomial N => by
  obtain ⟨s, compElim, s2⟩ := (existsCastSubmatrix N).2
  refine ⟨s, compElim, fun M c a m U φ I l _ a' m' κ z x' Γ ⟨α, y, o, t⟩ => ?_⟩
  obtain ⟨-, finrankEqSubmodule, -, hCardIdentity_7, -⟩ := w.2 p e.toLoc
  have ok := ((matrixInProof_23 _ a m).2 _ l).1
  obtain ⟨⟨u, -⟩, -, -, G, integrableGt_7, g2⟩ := I.fr
  obtain ⟨v, v1, v2, v3⟩ := I.ok.2.2
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, -, hν, e3Impl, ⟨a1, a2, a3⟩, b1Impl, -⟩ := submonoidClosure rtImpl c m m' o t
  obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => injectiveInProof_9 _ (DFunLike.congr_fun e1 f)
  obtain rfl : Γ = ε'⁻¹ * (r * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * ε) := Matrix.map_injective (injectiveInProof_9 e.toLoc) e3Impl
  obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.toRingHomSubtype (z.comp I.x) finrankEqSubmodule hCardIdentity_7
  have k := (((cn _ _ _ ok e.W rfl e.toRingHomSubtype U (valuationSubringInProof_3 w _) hCardIdentity_7).2 _ I).2 _ _ z Z finrankEqSubmodule hCardIdentity_7 q).1 (nonsingInvMulCancelRightKerRange a1.1 a2 (diagonalInProof _) (a3 _ ⟨_, l, q⟩))
  have ae := aevalIdentity_7 (coeffGt u) z
  have ar := coeffGt (idealMvPolynomial.1 r (Submonoid.mem_sup_left hr.1))
  have wn : submoduleInProof_38 p e.H e.μ ⊤ (derivationSubmodule p e.H e.μ e.W) := ⟨1, isUnitOneDiagonal, (mul_one _).symm⟩
  have hσ := hr.2
  obtain ⟨r, rfl⟩ := gEqDiagonal hr.1
  have cm : CommuteIsHomogeneousCondition e.toRingHomSubtype (derivationSubmodule p e.H e.μ e.W * ex e.H 0 * v.map z) (derivationSubmodule p e.H e.μ e.W)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) := by
    have := gInProof (mulNonsingInvCancelRightMulAssoc ae.1.1 (matrixMapMul g2 k)) (a3 _ ⟨_, l, ringHomCompAssoc integrableGt_7 k⟩)
    rw [v3, Matrix.map_mul, derivationSubmoduleIdentity] at this
    rw [TwoFamGenSymData.oneIdentity, mul_one]
    refine gInProof this ?_
    rw [CommuteIsHomogeneousCondition, Matrix.map_mul, hσ, diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [map_pow, map_natCast]
    exact commute_diagonal _ _
  obtain ⟨x, x1, g, x2Impl, powBoundInProof_2⟩ : ∃ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃ g, IsUnitCondition e.H.L g ∧ constInProof e.toRingHomSubtype (derivationSubmodule p e.H e.μ e.W * ex e.H 0 * v.map z)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) N = g * x := lt e.W (.id _) e.toRingHomSubtype N 0 (v.map z) _ _ ⟨finrankEqSubmodule, (valuationSubringInProof_3 w _).2.2.1, hCardIdentity_7, rfl, ringHomInProof⟩ (fun _ h => absurd rfl h) (aevalIdentity_7 v1 z)
    (fun i j => mem_span_singleton.2 (by
      rw [← Matrix.map_one z (map_zero z) (map_one z), ← Matrix.map_sub _ (map_sub z)]; exact powerSeriesIff z (mem_span_singleton.1 (v2 i j))))
    (isUnitInProof_4 (singleEqAdd e.tosubmoduleInProof_7) finrankEqSubmodule.1 wn (diagonalInProof _)) ⟨⟨⟨_, coeffGt (aevalIdentity_7 v1 z).1, by rw [TwoFamGenSymData.oneIdentity, mul_one]⟩, wn⟩,
      mvPolynomialInProof_115 ar (mvPolynomialGtToNat hν) (addMemIsUnitNonsingInvIff (coeffGt a1) (isAlgebraicValuation ae)), cm⟩
  have it : ∀ N, submonoidCharZero e.toRingHomSubtype (derivationSubmodule p e.H e.μ e.W) N = derivationSubmodule p e.H e.μ e.W ^ N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [addEqPow_3, derivationSubmoduleIdentity, ih, pow_succ']
  have ddImpl : derivationSubmodule p e.H e.μ e.W ^ N * (diagonal r * diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) =
      diagonal r * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W := by
    rw [derivationSubmodule, sumSubDistribSubEqAddNegGt, diagonal_pow, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.pow_apply, mul_left_comm, ← pow_mul, ← pow_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    have h1 := abs_le.1 (hν i)
    have h2 := abs_le.1 (singleEqAdd e.tosubmoduleInProof_7 i)
    obtain h | h | h : e.H.wt i ⬝ᵥ e.μ = -1 ∨ e.H.wt i ⬝ᵥ e.μ = 0 ∨ e.H.wt i ⬝ᵥ e.μ = 1 := by omega
    all_goals rw [h]; norm_num; omega
  rw [constInProof, ← mulEqPow_6 cm, it, ← mul_assoc, ddImpl] at powBoundInProof_2
  obtain ⟨n, ⟨n1, g', n2Impl, rfl⟩, -⟩ := s2 x x1
  refine ⟨n, n1, ε'⁻¹ * (g * g'), (isAlgebraicValuation (coeffGt b1Impl)).1.1.mul (x2Impl.1.mul n2Impl), ?_⟩
  rw [← nonsing_inv_mul_cancel_right _ ε (analyticAtGtDet ae), ← mul_assoc _ _ (I.e.map z), powBoundInProof_2]
  simp only [mul_assoc])
theorem faInProof (w : SubringCountableCondition) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (toAffinePoint : PrimeMatrixCondition) (mvPolynomialSubring : IsHausdorffCondition) (un : IsIntegralComapCondition) (nb : MvPolynomialTopCondition_19) (rtImpl : MvPolynomialTopCondition_22) (psImpl : MvPolynomialTopCondition_15) (isHomogeneousIdentity : MvPolynomialTopCondition_17) (sp : MvPolynomialTopCondition_72) (coeffIffRange : MvPolynomialTopCondition_24)
    (pr : MvPolynomialTopCondition_105) (q1Impl : MvPolynomialTopCondition_176) (q2Impl : MvPolynomialTopCondition_190) : MvPolynomialTopCondition_153 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt nb <| mvPolynomialDepGt rtImpl <| mvPolynomialDepGt psImpl <| mvPolynomialDepGt isHomogeneousIdentity <| mvPolynomialDepGt sp <| mvPolynomialDepGt coeffIffRange <| mvPolynomialDepGt pr <| mvPolynomialDepGt q1Impl <| mvPolynomialDepGt q2Impl <|
    mvPolynomialTop fun D _ p _ e _ h3 _ q2Impl _ q1Impl _ pr _ coeffIffRange _ sp _ isHomogeneousIdentity _ psImpl _ ⟨E₀, rtImpl⟩ _ nb N M c a m U φ I l instIsUltrametricDistMatrix a' m' κ hAlgebraMapIdentity_17 O _ χ z x' Γ o h => by
  have valuationSubringInProof_3 := valuationSubringInProof_3 w e.toLoc
  obtain ⟨s, s1, s2⟩ := q2Impl N
  haveI := o.2.1.isPrime
  choose b κ' V π y g sh Q using fun n : s => (coeffIffRange N M c a m U φ I l instIsUltrametricDistMatrix n (s1 n.2) ((idealValuationSubring p O).comap z) (Ideal.comap_isPrime _ _))
    (PureShimura.FrobeniusLifts.atomBound z (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, algebraMapInProof_10, hvImpl⟩ := existsInductionOnEmpty_2 valuationSubringInProof_3 mvPolynomialSubring un o z V π (fun n => ⟨(sh n).2.2.1, Q n⟩) .univ
  choose v hvImpl using fun n => hvImpl n (Finset.mem_univ n)
  by_contra ne
  have hT := ((psImpl _ N a m a' m' κ O _ _ x' Γ).2 h).1 T i
  have P0 : ∀ n b κ' V π y g, submoduleInProof_7 N b κ' I n V π y g → ∀ t ∈ V.mvPowerSeries_2, ∀ ξ u, IsUnit u → SubmonoidExistsSingleCondition N a' κ (t.comp (π.comp I.x)) ξ
      (u * n * I.e.map (t.comp π)) → ∃ r, (g * n.map V.j * I.e.map π).map t = r * (u * n * I.e.map (t.comp π)) ∧
        matrixPowerSeries e 0 a' b (κ' * κ⁻¹) (.id _) ξ (t.comp y) r := fun n b κ' V π y g k t t0 ξ u u0 q => by
    have : (g * n.map V.j * I.e.map π).map t = g.map t * u⁻¹ * (u * n * I.e.map (t.comp π)) := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map V.j).map t = n from Matrix.ext fun _ _ => DFunLike.congr_fun t0 _, mul_assoc u,
        mul_assoc _ u⁻¹, nonsing_inv_mul_cancel_left _ _ (isUnitDet u0), mul_assoc]
      rfl
    exact ⟨_, this, q1Impl M c a m a' m' b k.1 N κ hAlgebraMapIdentity_17 κ' k.2.1 V _ y _ k.2.2.2.2 t t0 ξ _ _
      ((k.2.2.2.1.1.map t.mapMatrix).mul (isUnit_nonsing_inv_iff.2 u0)) this q⟩
  obtain ⟨g₀, hg⟩ := famEqConstantCoeff e.ι (injectiveInProof_9 _) e.ι.range.subtype fun r => r.2
  have colIdentityMemValuationSubring : ∀ (b : MvPolynomialTotalDegreeCondition e (3 * M)) (j : e.W →+* T) ξ, PrImpl e b j ξ ↔ matrixInProof_3.SubringEtaleCoordinatesCondition b (j.comp g₀) ξ := fun b j ξ => exists₃_congr fun x y E =>
    and_congr_right fun _ => forall₂_congr fun r _ => ⟨fun ⟨u, k, k'⟩ => ⟨⟨_, u, rfl⟩, k, k'.trans
      (congrArg j (injectiveInProof_9 _ (DFunLike.congr_fun hg ⟨_, u, rfl⟩)).symm)⟩, fun ⟨u, k, k'⟩ => ⟨g₀ u, (DFunLike.congr_fun hg u).trans k, k'⟩⟩
  have W : ∀ n : s, ∃ (V : supportSup e) (π : _) (v : V.S →+* T) (d : ℕ) (F : ℕ → MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V.S), MvPolynomialIsHomogeneousCondition U V π ∧
      v.comp π = i.comp z ∧ ∀ k, (F k).eval₂ v (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ∣ (p : T) ^ d ∧ ∀ t ∈ V.mvPowerSeries_2, ∀ ξ u, IsUnit u →
        SubmonoidExistsSingleCondition N a' κ (t.comp (π.comp I.x)) ξ (u * n.1 * I.e.map (t.comp π)) →
          (p : e.W) ^ k ∣ (F k).eval₂ t (Sum.elim ξ fun r => (u * n.1 * I.e.map (t.comp π)) r.1 r.2) := fun n => by
    obtain ⟨submoduleInProof_8, mk', hm, elimMono, fa⟩ := id (sh n)
    obtain ⟨i₁, f₁, c₁, -⟩ := e.matrixInProof_50.fn _ a' m'
    obtain ⟨i₂, f₂, c₂, -⟩ := e.matrixInProof_50.fn _ _ submoduleInProof_8
    by_cases auxTerm : ∀ r r', (v n).comp (y n) (f₂ r) * i.comp x' (f₁ r') = (v n).comp (y n) (f₂ r') * i.comp x' (f₁ r)
    swap
    · obtain ⟨r, auxTerm⟩ := not_forall.1 auxTerm
      obtain ⟨r', auxTerm⟩ := not_forall.1 auxTerm
      obtain ⟨d, hd⟩ := idealBound_8 algebraMapInProof_10.1 algebraMapInProof_10.2.1 (sub_ne_zero.2 auxTerm)
      refine ⟨V n, π n, v n, d, fun _ => C (y n (f₂ r)) * X (.inl (f₁ r')) - C (y n (f₂ r')) * X (.inl (f₁ r)), hm, hvImpl n, fun k =>
        ⟨by simpa using hd, fun t t0 ξ u u0 q => ?_⟩⟩
      obtain ⟨_, -, q⟩ := P0 _ _ _ _ _ _ _ (sh n) t t0 ξ u u0 q
      have := (sp M c a' m' _ _ valuationSubringInProof_3.2.1 _ (mulMemExistsSingle mk' (existsSingleMembership h3 hAlgebraMapIdentity_17))).1 _ submoduleInProof_8 _ _ _ _ _ _ _ q c₁ c₂ r' r
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inl, mul_comm (t _)]
      exact sub_eq_zero.2 this ▸ dvd_zero _
    have fkImpl := isHomogeneousIdentity M c a m _ submoduleInProof_8 N _ _ _ _ _ fa
    have jjImpl : i.comp (z.comp U.j) = (v n).comp (V n).j := by rw [← hm.jjImpl, hvImpl n]; rfl
    haveI := algebraMapInProof_10.2.1
    obtain ⟨γ, hγ, c', matrixInProof_8, η, η', G, G', ζ, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18⟩ := e.matrixInProof_50.idealEqP M c _ submoduleInProof_8 a' m' i₂ f₂ i₁ f₁ c₂ c₁ T _ _ _ _ algebraMapInProof_10.1.2 inferInstance
      (fun c' matrixInProof_8 x _ _ r _ k => ((nb M c c' matrixInProof_8).1 r k).1 x) ((colIdentityMemValuationSubring _ _ _).1 (pr M c a m _ submoduleInProof_8 N _ T _ _ _ _ algebraMapInProof_10.1 algebraMapInProof_10.2.1
        (((psImpl _ N a m _ submoduleInProof_8 _ _ _ _ _ _).2 fkImpl.1).1 T (v n)))) ((colIdentityMemValuationSubring _ _ _).1 (jjImpl ▸ pr M c a m a' m' N κ T _ _ _ _ algebraMapInProof_10.1 algebraMapInProof_10.2.1 hT)) auxTerm
    obtain ⟨V', π', ζ', v', r1, r2, rfl, -, fa'⟩ := fkImpl.2.2.2.2.2.2 a' m' c' matrixInProof_8 γ hγ η G η' G' oneMemPow powBoundInProof T (v n) ζ algebraMapInProof_10.1.2 oneBound
    have prodEqMul := mulMemExistsSingle (kMemExistsSingle h3 (matrixMembership_2 hγ)) mk'
    have hSubmoduleEqSubmoduleMatrix : submoduleInProof_7 N a' _ I n V' (π'.comp (π n)) (ζ'.comp η') ((G' * G⁻¹).1.map ζ' * (g n).map π') := ⟨m', prodEqMul, hm.comp r1, (addMemIsUnitNonsingInvIff (aevalIdentity_7 (by
      rw [Units.val_mul, coe_units_inv]; exact addMemIsUnitNonsingInvIff (coeffGt (isUnitOneSmul_2 powBoundInProof).1) (isAlgebraicValuation (coeffGt (isUnitOneSmul_2 oneMemPow).1))) _) (aevalIdentity_7 (coeffGt elimMono) _)).1, by
      rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc] at fa'
      rw [← r1.1]; exact fa'⟩
    replace r2 : v'.comp (π'.comp (π n)) = i.comp z := by rw [← hvImpl n, ← r2]; rfl
    generalize (G' * G⁻¹).1.map ζ' * (g n).map π' = g' at hSubmoduleEqSubmoduleMatrix
    obtain ⟨k, u, u', e1, e2⟩ := (sp M c a' m' _ (.id _) valuationSubringInProof_3.2.1 _ (mulMemExistsSingle prodEqMul (existsSingleMembership h3 hAlgebraMapIdentity_17))).2
    obtain ⟨Z, z1Impl, z2Impl⟩ : ∃ Z : MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V'.S,
        Z.eval₂ v' (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ≠ 0 ∧ (SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p (algebraMapIffMul γ) * κ' n * κ⁻¹) 1 → ∀ (t : V'.S →+* e.W) ξ,
          Z.eval₂ t (Sum.elim ξ fun r => (g' * n.1.map V'.j * I.e.map (π'.comp (π n))).map t r.1 r.2) = 0) := by
      by_cases cg : SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p (algebraMapIffMul γ) * κ' n * κ⁻¹) 1
      · replace cg := expSym_7 (fun _ => existsSingleNormNonneg hAlgebraMapIdentity_17) cg
        rw [mul_assoc, mulEqOne_5 h3 hAlgebraMapIdentity_17.1, mul_one, one_mul] at cg
        obtain ⟨r, q⟩ := not_forall.1 fun q => ne ⟨T, _, ψ, i, n, s1 n.2, V', v', _, _, g', algebraMapInProof_10,
          ⟨m', hAlgebraMapIdentity_17, hSubmoduleEqSubmoduleMatrix.2.2.1, hSubmoduleEqSubmoduleMatrix.2.2.2.1, hSubmoduleEqSubmoduleMatrix.2.2.2.2.continuousAtGt cg⟩, r2, mulBoundInProof_4, Matrix.ext q⟩
        obtain ⟨r', q⟩ := not_forall.1 q
        exact ⟨C ((g' * n.1.map V'.j * I.e.map (π'.comp (π n))) r r') - X (.inr (r, r')), by simpa [sub_eq_zero] using q,
          fun _ _ _ => by simp⟩
      · exact ⟨1, fun q => algebraMapInProof_10.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [eval₂_one] at q; rw [q]; exact zero_mem _)),
          fun q => absurd q cg⟩
    obtain ⟨d, hd⟩ := idealBound_8 algebraMapInProof_10.1 algebraMapInProof_10.2.1 z1Impl
    refine ⟨V', _, v', d, fun j => (∑ r, X (.inl (u r)) * C (ζ' (η' (u' r)))) ^ j * Z, hSubmoduleEqSubmoduleMatrix.2.2.1, r2, fun j => ⟨?_, fun t t0 ξ u u0 q => ?_⟩⟩ <;>
      simp only [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X, Sum.elim_inl]
    · exact ((isUnitInProof_2 algebraMapInProof_10.1.2 isUnit_one (by rw [← mulBoundInProof_4]; simpa using mapDvdIsSaturatedDvd ((v'.comp ζ').comp η') e1)).pow j).mul_left_dvd.2 hd
    · obtain ⟨r, q1Impl, q2Impl⟩ := P0 _ _ _ _ _ _ _ hSubmoduleEqSubmoduleMatrix t t0 ξ u u0 q
      refine by_contra fun nd => ?_
      obtain ⟨-, rfl, cg⟩ := e2 _ _ _ q2Impl (isUnitInProof_3 valuationSubringInProof_3.2.1 valuationSubringInProof_3.2.2.1 fun k => nd ((pow_dvd_pow_of_dvd k j).mul_right _)) inferInstance
      rw [← one_mul (u * _ * _), ← q1Impl, z2Impl cg, mul_zero] at nd
      exact nd (dvd_zero _)
  choose V π v d F w1Impl w2Impl submoduleExpSym using W
  obtain ⟨V', τ, ρ, t1, t2, t3Impl⟩ := linearIndependentGtPow_2 valuationSubringInProof_3 toAffinePoint mvPolynomialSubring V π w1Impl .univ
  obtain ⟨t, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := t3Impl T _ v algebraMapInProof_10.1.2 w2Impl
  have := existsZModIsOfFinAddOrder valuationSubringInProof_3 epImpl cl a.etaleLam (xIdentity_51 w m) (x := τ.comp I.x) (instIsUltrametricDistMatrix.pull t1).1 t algebraMapInProof_10.1 algebraMapInProof_10.2.1 (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2)
    (fun ξ o => ∃ finiteIndexInProof Γ', SubmonoidExistsSingleCondition N a' κ ξ finiteIndexInProof Γ' ∧ o = Sum.elim finiteIndexInProof fun r => Γ' r.1 r.2) (∑ n, d n + 1) (fun f k => by
      rw [← t1.jjImpl, ← RingHom.comp_assoc, univPiFinset]
      exact powDivisibility_4 rtImpl c m m' hT _ f fun ξ finiteIndexInProof Γ' q => k _ _ ⟨finiteIndexInProof, Γ', q, rfl⟩)
    (∏ n, MvPolynomial.map (ρ n (Finset.mem_univ n)) (F n (∑ n, d n + 1))) (by
      rintro r tendstoGtAtTop _ ⟨ξ, Γ', q, rfl⟩
      obtain ⟨n, n1, u, u0, rfl⟩ := s2 M c a m U φ I l instIsUltrametricDistMatrix a' m' κ (r.comp τ) ξ Γ' q
      rw [eval₂_prod]
      refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨n, n1⟩))
      rw [← t2 ⟨n, n1⟩ (Finset.mem_univ _)] at q t1 ⊢
      rw [eval₂_map]
      exact (submoduleExpSym ⟨n, n1⟩ _).2 _ (((w1Impl _).jjImpl _).symm.trans ((t1.jjImpl r).trans tendstoGtAtTop)) ξ u u0 q)
  simp only [eval₂_prod, eval₂_map, ltOfLeOfNeSubAddCancel] at this
  obtain ⟨r, hr⟩ := this.trans ((Finset.prod_dvd_prod_of_dvd _ _ fun n _ => (submoduleExpSym n _).1).trans (Finset.prod_pow_eq_pow_sum _ _ _).dvd)
  exact algebraMapInProof_10.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ⟨r, (algebraMapInProof_10.1.1.pow _).1
    ((mul_one _).trans (hr.trans (by rw [pow_succ, mul_assoc])))⟩)))
theorem matrixRel (w : SubringCountableCondition) (rel : ChevalleyGroups.MvPolynomialTopCondition_23) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (mvPolynomialSubring : IsHausdorffCondition) (un : IsIntegralComapCondition) (fb : MvPolynomialTopCondition_2) (matrixInProof_23 : MvPolynomialTopCondition_12) (psImpl : MvPolynomialTopCondition_15)
    (cn : MvPolynomialTopCondition_16) (existsCastSubmatrix : MvPolynomialTopCondition_103) (lt : MvPolynomialTopCondition_115) (nb : MvPolynomialTopCondition_19) (rtImpl : MvPolynomialTopCondition_22) (isHomogeneousIdentity : MvPolynomialTopCondition_17) (on : MvPolynomialTopCondition_77) (sp : MvPolynomialTopCondition_72) (coeffIffRange : MvPolynomialTopCondition_24) : MvPolynomialTopCondition_153 :=
  faInProof w epImpl cl toAffinePoint mvPolynomialSubring un nb rtImpl psImpl isHomogeneousIdentity sp coeffIffRange (valuationSubringToLoc w epImpl cl toAffinePoint e1 nb rtImpl) (compElim isHomogeneousIdentity on) (matrixInProof_785 w (relInstMax w rel) matrixInProof_23 fb cn existsCastSubmatrix lt rtImpl)
end PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
