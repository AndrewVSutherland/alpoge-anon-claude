import P.SiegelThetaBounds.ThetaCharacteristics.Subring
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.R (algebraicIndependentIffLinear tendstoGtAtTop_29 tendstoGtAtTop_20 tendstoGtAtTop_3 uMembership_4)

theorem existsContinuousMatrix (l : submoduleFrame) {K : Set (Pt (g + r))} (h : K ⊆ detEqUniv g r) (hK : IsCompact K) : ∃ B, ∀ T ∈ K, Bd B (grImpl T) := by
  have c1 : ∀ a j, Continuous fun T : Pt (g + r) => matrixInProof_37 T a j := by
    rintro (a | a) j
    exacts [continuous_apply_apply a j, continuous_const]
  have c2 : Continuous (vEqZero (g := g) (r := r)) := continuous_matrix (by
    rintro a (j | j)
    · exact c1 a j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [vEqZero, fromCols_apply_inr, of_apply, Fin.addCases_left]; exact (c1 _ _).star
      · simp only [vEqZero, fromCols_apply_inr, of_apply, Fin.addCases_right]; exact continuous_const)
  have c3Impl : ContinuousOn (grImpl (g := g) (r := r)) K := fun T hT => ((c2.continuousAt.mul continuousAt_const).mul
    (ContinuousAt.comp (f := vEqZero) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (l.extInProof_9 g r T (h hT)).1)) c2.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := idealMvPowerSeries_2 (g + r) → idealMvPowerSeries_2 (g + r) → ℂ) (f := fun T => grImpl T) c3Impl
  exact ⟨B, fun T hT i j => ((norm_le_pi_norm (grImpl T i) j).trans
    (norm_le_pi_norm (G := fun _ => idealMvPowerSeries_2 (g + r) → ℂ) (grImpl T) i)).trans (hB T hT)⟩
theorem properClosedBall (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) (hq : ∀ U, U ∈ 𝒯 ↔ CardSubalgebraCondition U)
    {U : Finset (elimAddCases g r M)} (hU : ExpConditionInlCondition U) {c₀ : toLexInProof g M} {β : ℂ → Pt (g + r)} {B : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, β (t * I) ∈ detEqUniv g r ∧ (∀ c, ‖F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) (β (t * I)) c‖ ≤ B) ∧
      ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ U, F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) (β (t * I)) c = 1) : AtTopBaseVarCondition β := by
  obtain ⟨K, k1Impl, k2Impl, k3⟩ := submoduleInProof_8.proper (closedBall 0 B ∩ {x | 1 ≤ B * ‖∏ c ∈ U, x c‖})
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun x hx => by
      have : ∀ c ∈ U, x c ≠ 0 := Finset.prod_ne_zero_iff.1 fun e => by
        have := hx.2
        rw [Set.mem_setOf_eq, e, norm_zero, mul_zero] at this
        linarith
      obtain ⟨⟨U₀, u1, primrecGtUnpair⟩, wittVector⟩ := hU
      exact ⟨⟨U₀, (hq _).2 u1, Finset.prod_ne_zero_iff.2 fun c hc => this _ (primrecGtUnpair c hc)⟩,
        fun o => (wittVector o).imp fun c hc => this _ hc⟩
  obtain ⟨B', hB⟩ := existsContinuousMatrix l k1Impl k2Impl
  refine ⟨B', (h.mono fun t ⟨h1, h2, x, h3, h4⟩ => ?_).frequently⟩
  have e : (OptimalSubvarieties.co M (β (t * I)) (none, c₀))⁻¹ • OptimalSubvarieties.co M (β (t * I)) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) (β (t * I)) :=
    funext fun c => (div_eq_inv_mul _ _).symm
  obtain ⟨γ, g1, T', g2, continuousLinearMapInProof⟩ := k3 _ h1 (OptimalSubvarieties.co M (β (t * I)) (none, c₀))⁻¹ (by
    rw [e]
    exact ⟨mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h3)).2 h2), by
      rw [Set.mem_setOf_eq, ← norm_one (α := ℂ), ← h4, norm_mul]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)⟩)
  refine ⟨γ⁻¹, baseVarInProof_3 l (baseVarInProof_2 l g1), ?_⟩
  rw [continuousLinearMapInProof, arithmeticActionIdentity_2 SubringSubtypeCondition l (baseVarInProof_2 l g1) (k1Impl g2)]
  exact hB _ g2
theorem tendstoGtAtTop_85 (b1Impl : B1Impl) {β : ℂ → Pt (g + r)} {b : Pt (g + r)} (h : TendstoAtTopCondition β b) (y : idealMvPowerSeries_2 (g + r) → ℚ) :
    Tendsto (fun t : ℝ => linearIndependentEqInl (β (t * I)) y) atTop (𝓝 (linearIndependentEqInl b y)) :=
  (((b1Impl g r).1 _ h.1).2.2.1 y).continuousAt.tendsto.comp h.2
theorem mulDistinct_3 (b1Impl : B1Impl) {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {c₀ : toLexInProof g M} {β : ℂ → Pt (g + r)}
    {b : Pt (g + r)} (hb : TendstoAtTopCondition β b) {x : ℝ → elimAddCases g r M → ℂ} {a : elimAddCases g r M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c))) (h : ∀ᶠ t : ℝ in atTop, OptimalSubvarieties.co M (β (t * I)) (none, c₀) ≠ 0 ∧
      ∀ c, x t c = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) (β (t * I)) c) :
    OptimalSubvarieties.co M b (none, c₀) ≠ 0 ∧ ∀ c, OptimalSubvarieties.co M b c = OptimalSubvarieties.co M b (none, c₀) * a c := by
  have h1 : ∀ c, OptimalSubvarieties.co M b c = OptimalSubvarieties.co M b (none, c₀) * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendstoGtAtTop_85 b1Impl hb _) ((tendstoGtAtTop_85 b1Impl hb _).mul (hx c)) (h.mono fun t ht => by
      change OptimalSubvarieties.co M _ c = OptimalSubvarieties.co M _ (none, c₀) * x t c
      rw [ht.2, F.totalDegreeEqAeval, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨c, hc⟩ := (submoduleInProof_8.off _ hb.1).2 none
  exact hc (by rw [h1, h0, zero_mul])
theorem mvPolynomialEqArithmeticAction (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (hMDivisibility : 64 ∣ M) {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {T T' : Pt (g + r)}
    (h : T ∈ detEqUniv g r) (h' : T' ∈ detEqUniv g r) (e : IdealIndRenameBindData (OptimalSubvarieties.co M T) (OptimalSubvarieties.co M T')) : ∃ κ, mvPolynomialInProof_2 M κ ∧ T' = arithmeticActionImpl κ.1 T := by
  obtain ⟨γ, hγ, e⟩ := submoduleInProof_8.sep _ h _ h' e
  have d : 32 ∣ 2 * M := Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num) hMDivisibility) 2
  rcases (submoduleInProof_8.idealIdentity_2 γ hγ).1 with c | ⟨rfl, c⟩
  · exact ⟨γ, ⟨hγ, ThetaGaloisAction.expSym.actionInProof c d⟩, e⟩
  let ε : submoduleAddSubmonoid (g + 0) := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : derivationInProof ε.1 = -1 := by ext i j; simp [ε, derivationInProof, one_apply]
  have a : ∀ x, arithmeticActionImpl ε.1 x = x := fun x => by rw [(SubringSubtypeCondition.f.coeffX _).1, q]; exact ((SubringSubtypeCondition.f.coeffX _).2.2.1 x).2
  have i : baseVarInProof ε := fun j => j.elim0
  refine ⟨γ * ε, ⟨mul_mem hγ ((submoduleInProof_8.mem ε).2 ⟨i, fun x _ => ⟨1, one_ne_zero, by rw [a, one_smul]⟩⟩), ?_⟩,
    by rw [arithmeticActionIdentity SubringSubtypeCondition l i (baseVarInProof_2 l hγ) h, a, e]⟩
  have : coeffMembership (γ * ε).1 = -coeffMembership γ.1 := by rw [Submonoid.coe_mul, show ε.1 = -1 from rfl, mul_neg, mul_one]; rfl
  rw [this]
  exact ThetaGaloisAction.subalgebraIffIdeal.2 (by rw [map_neg, ThetaGaloisAction.subalgebraIffIdeal.1 (ThetaGaloisAction.expSym.actionInProof c d), map_neg, neg_neg])

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : submoduleSubmoduleZMod g r M m} {c₀ : toLexInProof g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {MatrixCenDecData : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))}
  {ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)} {C' X Z N : ℕ} {t : ExpCondition_3 g r M} {S : Fin m → ℂ} {ev : subringInProof_12 T →+* ℂ} {s : ℝ} {y : Fin n → ℂ}
  {β : ℂ → ZModTailDistSigData (subgroupEquiv g r) (Fin m)}
theorem analyticAtPiIffAnalyticAtSndGt (D : Dt I C' t S X Z T ξ ev N) (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (B : AnalyticOnNhdSubfieldCondition 𝒮 s y β) (i : Fin m) :
    AnalyticOnNhdPolynomialCondition s y fun u => (β u).2 i :=
  algebraicIndependentIffLinear.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => (subringEqMvPolynomial D C (B.2 u hu)).2.1 i⟩
theorem tendstoNeCond (b1Impl : B1Impl) (pu : SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation) {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) (D : Dt I C' t S X Z T ξ ev N)
    (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (B : AnalyticOnNhdSubfieldCondition 𝒮 s y β) : ∃ a : Fin m → ℂ,
    (∀ i, Tendsto (fun x : ℝ => (β (x * Complex.I)).2 i) atTop (𝓝 (a i))) ∧ ∀ j b, TendstoAtTopCondition (fun u => tj j (β u).1) b →
      OptimalSubvarieties.co M b (none, c₀) ≠ 0 ∧ ∀ k, OptimalSubvarieties.co M b k = OptimalSubvarieties.co M b (none, c₀) * a (cond j (I.u' k) (I.u k)) := by
  choose a ha using fun j => tendstoGtAtTop_29 pu (analyticAtPiIffAnalyticAtSndGt D C B j)
  exact ⟨a, ha, fun j b hb => mulDistinct_3 b1Impl submoduleInProof_8 hb (fun k => ha _)
    ((tendstoGtAtTop_3.eventually uMembership_4).mono fun x hx => (condDistinct C j (B.2 _ hx)).2)⟩
end

theorem colIdentityInl (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b1Impl : B1Impl) (hM : MBImpl) (pu : SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation) : CharZeroIsAlgClosedCondition_48 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y MatrixCenDecData 𝒮 Γ ρ s y k β mapsToIdentity R D C P i
  refine ⟨analyticAtPiIffAnalyticAtSndGt D C (P.colIdentity i), fun ⟨q, hq, hz⟩ => ?_⟩
  obtain ⟨c', 𝒯, valuationLtOne, hT⟩ := lw.2.1 g (.inl rfl)
  have submoduleInProof_8 := hM g r M c' 𝒯 valuationLtOne
  obtain ⟨a, ha, lc⟩ := tendstoNeCond b1Impl pu submoduleInProof_8 D C (P.colIdentity i)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendstoGtAtTop_20 hz hq)
  have pt : ∀ᶠ x : ℝ in atTop, (mvPolynomialEqLam s y (x * Complex.I), β i (x * Complex.I)) ∈ 𝒮 :=
    (tendstoGtAtTop_3.eventually uMembership_4).mono fun x hx => (P.colIdentity i).2 _ hx
  have ty : ∀ᶠ x : ℝ in atTop, Is I C' X (β i (x * Complex.I)).2 t := pt.mono fun x hx => (subringEqMvPolynomial D C hx).1
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · have valuationLePow : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have ex : ∀ j, ∃ b, TendstoAtTopCondition (fun u => tj j (β i u).1) b := fun j => (P.lim i j).1 (properClosedBall SubringSubtypeCondition l submoduleInProof_8 hT D.ty.1 (c₀ := c₀)
      (((pt.and ty).and valuationLePow).mono fun x ⟨⟨p, q⟩, w⟩ => by
        obtain ⟨p1, -, p3Impl⟩ := condDistinct C j p
        refine ⟨p1, fun c => (congrArg norm (p3Impl c)).symm.trans_le (w _), _, w (cond j I.χ' I.χ),
          (congrArg _ (Finset.prod_congr rfl fun c _ => (p3Impl c).symm)).trans ?_⟩
        cases j
        exacts [q.2.1, q.2.2.1]))
    obtain ⟨b, hb⟩ := ex false
    obtain ⟨b', hb'⟩ := ex true
    obtain ⟨e1, e2⟩ := lc _ b hb
    obtain ⟨f1, f2⟩ := lc _ b' hb'
    have e3Impl : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (ty.mono fun x hx => hx.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, k1Impl, k2Impl⟩ := mvPolynomialEqArithmeticAction SubringSubtypeCondition l lw.1 submoduleInProof_8 hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, cond_false, cond_true, e3Impl, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    exact ⟨κ, k1Impl, b, hb, k2Impl ▸ hb'⟩
  · refine ⟨1, fun h1 => ?_⟩
    obtain ⟨b, hb, tb⟩ := (P.lim i true).2 h1
    obtain ⟨-, oneMemPow, -, -, -, -, -, -, ⟨b₀, hb₀⟩, -⟩ := D.ty
    obtain ⟨U, u1, primrecGtUnpair⟩ := valuationLtOne.base.aevalIdentity_3 b hb
    obtain ⟨c, wittVector, u4⟩ := ((hT U).1 u1).2 b₀
    have e0 : a (I.u (none, c)) = 0 := by
      by_cases hZImpl : (none, c) ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds (ty.mono fun x hx => hx.2.2.2.2.2.1 _ hZImpl)
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u (none, c))).pow (o (none, c₁)))
        (((ha I.z).pow (o (none, c))).mul (ha (I.ρ (none, c)))) (ty.mono fun x hx => (hx.2.2.2.2.2.2.1 _ hZImpl).1)
      rwa [z0, zero_pow ((hb₀ c u4).resolve_left hZImpl).ne', zero_mul, pow_eq_zero_iff oneMemPow.ne'] at this
    have nlImpl : ∀ c, Tendsto (fun x : ℝ => spanBound M (rankLeMinpoly (tj true (β i (x * Complex.I)).1)) c) atTop (𝓝 (spanBound M b c)) := fun c =>
      ((valuationLtOne.base.differentiableAtGtTop c).continuousOn b hb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tb, pt.mono fun x hx => (condDistinct C true hx).1.2⟩)
    have := tendsto_nhds_unique_of_eventuallyEq (nlImpl c) ((nlImpl c₀).mul (ha (I.u (none, c)))) ((pt.and ty).mono fun x hx => by
      obtain ⟨p1, p2, p3Impl⟩ := condDistinct C true hx.1
      have e := fun c => (((b1Impl g r).1 _ p1).2.2.2 M (none, c)).2
      change spanBound M _ c = spanBound M _ c₀ * _
      rw [← hx.2.2.2.2.2.1, show (β i (x * Complex.I)).2 (I.u' (none, c)) = _ from p3Impl _, ← e c, ← e c₀, F.totalDegreeEqAeval,
        mul_div_cancel₀ _ p2])
    rw [e0, mul_zero] at this
    exact Finset.prod_ne_zero_iff.1 primrecGtUnpair c wittVector this
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
