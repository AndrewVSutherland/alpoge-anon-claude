import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ExistsSinglePowerSeriesCondition
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ValuationEqMinpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices
open Lie (IsUnitCondition)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
open PowerSeries (C X constantCoeff)
variable {p n l N : ℕ} {R S A B O T k : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing O] [CommRing T] [Field k]
  {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {φ : A →+* A} {G G' Γ g : FlipCondition n A}

theorem xIdentity_103 {i : A →+* B} (h : Function.Injective i) (x : R →+* B) (u : ∀ r, x r ∈ i.range) : ∃ x' : R →+* A, i.comp x' = x :=
  let ε := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ q => h (congrArg Subtype.val q), i.rangeRestrict_surjective⟩
  ⟨ε.symm.toRingHom.comp (x.codRestrict _ u), RingHom.ext fun r => congrArg Subtype.val (ε.apply_symm_apply ⟨x r, u r⟩)⟩
theorem powIdentity_426 {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) (N : ℕ) : z.comp (φ ^ N) = (ψ ^ N : B →+* B).comp z := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, ← RingHom.comp_assoc, ih, RingHom.comp_assoc, e]; rfl
theorem succMatrixEq {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) : (constInProof φ G Γ N).map z = constInProof ψ (G.map z) (Γ.map z) N := by
  rw [constInProof, Matrix.map_mul]
  refine congrArg₂ _ (congrArg (fun f : A →+* B => Γ.map f) (powIdentity_426 e N)) (N.rec (Matrix.map_one _ (map_zero z) (map_one z)) fun N ih => ?_)
  rw [submonoidCharZero, submonoidCharZero, Matrix.map_mul, ← ih]
  exact congrArg (fun f : A →+* B => (submonoidCharZero φ G N).map f * G.map z) e
theorem mulIdentity_716 (h : CommuteIsHomogeneousCondition φ G G' g) : constInProof φ G (Γ * g) N = constInProof φ G' Γ N * g := by
  rw [constInProof, constInProof, Matrix.map_mul, mul_assoc, mul_assoc]
  refine congrArg _ (N.rec ((mul_one _).trans (one_mul g).symm) fun N ih => ?_)
  rw [submonoidCharZero, submonoidCharZero, mul_assoc, h, ← mul_assoc _ (g.map φ), ← Matrix.map_mul, ← ih, Matrix.map_mul, mul_assoc,
    show φ ^ N.succ = φ.comp (φ ^ N) from pow_succ' φ N]
  rfl
theorem polynomialConditionArithmetic (d : FrobeniusMatrices.TwoFamGenSymData H μ A) {f : A →+* B} (i : Function.Injective f) {g : FlipCondition n B} (a : IsUnitCondition H.L g) (e : Γ.map f = (p : B) ^ N • g) :
    mvPolynomialInProof_6 p H ⊤ N Γ := by
  refine ⟨fun x => Matrix.map_injective i ?_, ⟨(isKillingDistinct H.L A)⁻¹ * (Γᵀ * isKillingDistinct H.L A), Matrix.map_injective i ?_⟩, fun _ _ _ => trivial⟩
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, ← algebraMapIdentity_2, ← ringHomMapMulVecEq, e, smul_mulVec, L.matrixMapSmulEq, smul_mul_assoc,
      mul_smul_comm, a.2, map_pow, map_natCast]
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, evalIff_3 d.k, transpose_map, e, mapMatrixIdentity_6, transpose_smul, smul_mul_assoc,
      mul_smul_comm, mulIdentity_338 (coeffGt a), nonsing_inv_mul_cancel_left _ _ (d.map f).k, mul_nonsing_inv _ (isUnitDet a.1), smul_smul,
      Matrix.map_one _ (map_zero f) (map_one f), map_pow, map_natCast, two_mul, pow_add, map_mul f]
theorem submoduleInProof_493 (h : submoduleInProof_38 p H μ ⊤ G) (f : A →+* B) : submoduleInProof_38 p H μ ⊤ (G.map f) :=
  let ⟨g, a, e⟩ := h
  ⟨g.map f, aevalIdentity_7 a f, by rw [e, Matrix.map_mul, derivationSubmoduleIdentity]⟩
theorem injectiveInProof_76 : Function.Injective (psImpl k) := IsFractionRing.injective _ _
theorem matrixMvPolynomial_9 {f : R →+* LaurentSeries k} (h : ∀ r, f r ∈ (psImpl k).range) {v} (u : f.IsIntegralElem v) : v ∈ (psImpl k).range := by
  obtain ⟨g, rfl⟩ := xIdentity_103 injectiveInProof_76 f h
  exact IsIntegrallyClosed.isIntegral_iff.1 u.of_comp
theorem cenImpl {f : PowerSeries k →+* PowerSeries k} (h : ∀ c, f (C c) = C c) (s) : constantCoeff (f s) = constantCoeff s := by
  have : constantCoeff (f X) = 0 := by_contra fun u => ((PowerSeries.isUnit_iff_constantCoeff.2
    (show IsUnit (constantCoeff (X - C (constantCoeff (f X)))) by simpa using u)).map (constantCoeff.comp f)).ne_zero (by simp [h])
  rw [s.eq_X_mul_shift_add_const]
  simp [h, this]
theorem surjectiveIffIsIntegralElem (la : IsAlgClosedLaurentSeriesCondition) [IsAlgClosed k] {φ ψ} {i : O →+* S} (u : PrimeAlgebraicNumbersCondition p φ ψ i) {ρ : O →+* LaurentSeries k} (s : Function.Surjective ρ)
    (z : RingHom.ker ρ = idealValuationSubring p O) : ∃ (ρ' : S →+* LaurentSeries k) (f : LaurentSeries k →+* LaurentSeries k), Function.Surjective ρ' ∧
      RingHom.ker ρ' = idealValuationSubring p S ∧ ρ'.comp i = f.comp ρ ∧ (∀ c, f (psImpl k (C c)) = psImpl k (C c)) ∧
        ∀ v, v ∈ (psImpl k).range ↔ (f.comp (psImpl k)).IsIntegralElem v := by
  obtain ⟨-, m, -, -, f, f1, f2⟩ := u
  let ε := (Ideal.quotEquivOfEq z.symm).trans (ρ.quotientKerEquivOfSurjective s)
  let := Ideal.Quotient.field (idealValuationSubring p S)
  let := (f.comp ε.symm.toRingHom).toAlgebra
  have : Algebra.Etale (LaurentSeries k) (S ⧸ idealValuationSubring p S) := RingHom.Etale.stableUnderComposition _ f (.of_bijective ε.symm.bijective) f1
  have := Algebra.FormallyUnramified.finite_of_free (LaurentSeries k) (S ⧸ idealValuationSubring p S)
  have := Algebra.FormallyUnramified.isSeparable (LaurentSeries k) (S ⧸ idealValuationSubring p S)
  obtain ⟨r, r1, r2⟩ := la k (S ⧸ idealValuationSubring p S)
  refine ⟨r.toRingHom.comp (mk _), r.toRingHom.comp (algebraMap _ _), r.surjective.comp mk_surjective,
    (RingHom.ker_comp_of_injective _ r.injective).trans Ideal.mk_ker, RingHom.ext fun a => congrArg r
      ((DFunLike.congr_fun f2 a).symm.trans (congrArg f (ε.symm_apply_apply (mk _ a)).symm)), r1, fun v => ?_⟩
  obtain ⟨v, rfl⟩ := r.surjective v
  exact (r2 v).trans (RingHom.IsIntegralElem.map_iff (g := r.toRingHom) r.injective).symm
theorem isMaximalIffAlgebraMap (la : IsAlgClosedLaurentSeriesCondition) [IsAlgClosed k] {ψ χ} {i : O →+* S} {γ γ' : S →+* T} (u : PrimeAlgebraicNumbersCondition p ψ χ γ) (e : γ.comp i = γ'.comp i)
    {ρ : O →+* LaurentSeries k} {ρ' : S →+* LaurentSeries k} {f : LaurentSeries k →+* LaurentSeries k} (s : Function.Surjective ρ)
    (s' : Function.Surjective ρ') (z : RingHom.ker ρ' = idealValuationSubring p S) (c : ρ'.comp i = f.comp ρ) (c1 : ∀ c, f (psImpl k (C c)) = psImpl k (C c))
    (c2 : ∀ v, v ∈ (psImpl k).range ↔ (f.comp (psImpl k)).IsIntegralElem v) {x : R →+* S} (h : baseVarInProof ρ' x) {a b : Fin n → R}
    (q : (p : R) ∣ ∑ l, a l * b l - 1) : IsUnit (∑ l, γ (x (a l)) * γ' (x (b l))) := by
  obtain ⟨τ, g, -, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := surjectiveIffIsIntegralElem la u s' z
  obtain ⟨g', powBoundInProof_10⟩ := PureShimura.PadicFrobenius.EqLiftRingHomFactorPowTheory.cardEqAlgebraMap ρ' s' (τ.comp γ') fun r v => t2.ge (PureShimura.FrobeniusLifts.atomBound γ' (z.le v))
  have submoduleIffSubalgebra : g'.comp f = g.comp f := (RingHom.cancel_right s).1 (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← c, ← RingHom.comp_assoc _ _ g, ← t3Impl, RingHom.comp_assoc, e]
    exact RingHom.ext fun r => powBoundInProof_10 _)
  obtain ⟨y, hy⟩ := xIdentity_103 injectiveInProof_76 (ρ'.comp x) h
  obtain ⟨m, hm⟩ := xIdentity_103 injectiveInProof_76 (g.comp (psImpl k)) fun r => (ltOfLeOfNeSubAddCancel _).2 (RingHom.isIntegralElem_map _)
  obtain ⟨m', hm'⟩ := xIdentity_103 injectiveInProof_76 (g'.comp (psImpl k)) fun r => matrixMvPolynomial_9 (f := g'.comp (f.comp (psImpl k))) (fun r => by
    obtain ⟨v, w⟩ := (c2 _).2 (RingHom.isIntegralElem_map (x := r) _)
    exact ⟨m v, (DFunLike.congr_fun hm v).trans ((congrArg g w).trans (DFunLike.congr_fun submoduleIffSubalgebra _).symm)⟩) (((c2 _).1 ⟨r, rfl⟩).map g')
  have a1 := cenImpl fun c => injectiveInProof_76 ((DFunLike.congr_fun hm (C c)).trans (univPiFinset c))
  have a2 := cenImpl fun c => injectiveInProof_76 ((DFunLike.congr_fun hm' (C c)).trans ((congrArg g' (c1 c).symm).trans
    ((DFunLike.congr_fun submoduleIffSubalgebra _).trans ((congrArg g (c1 c)).trans (univPiFinset c)))))
  have b1Impl : ∀ r, τ (γ (x r)) = psImpl k (m (y r)) := fun r => (DFunLike.congr_fun t3Impl _).trans
    ((congrArg g (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm _).symm)
  have b2Impl : ∀ r, τ (γ' (x r)) = psImpl k (m' (y r)) := fun r => (powBoundInProof_10 _).symm.trans
    ((congrArg g' (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm' _).symm)
  have b3Impl := congrArg constantCoeff (injectiveInProof_76 ((DFunLike.congr_fun hy _).trans ((z.ge (mem_span_singleton.2 (mapDvdIsSaturatedDvd x q))).trans (map_zero _).symm)))
  refine isUnitInProof_3 u.1 u.2.1 fun d => ?_
  have := RingHom.mem_ker.1 (t2.ge (mem_span_singleton.2 d))
  simp only [map_sum τ, map_mul τ, b1Impl, b2Impl, ← map_mul, ← map_sum, map_eq_zero_iff _ injectiveInProof_76] at this
  replace this := congrArg constantCoeff this
  simp only [map_sum, map_mul, map_sub, map_one, map_zero, a1, a2] at this b3Impl
  rw [this, zero_sub, neg_eq_zero] at b3Impl
  exact one_ne_zero b3Impl

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
theorem charZeroFractionRing (w : SubringCountableCondition) (h : IsRegularIsAdicCompleteCondition p O) (m : (idealValuationSubring p O).IsMaximal) (j : e.W →+* O) [IsDomain O] : CharZero (FractionRing O) :=
  charZero_of_injective_ringHom (f := (algebraMap O _).comp j) ((IsFractionRing.injective O _).comp
    (injectiveInProof_19 (isSaturated_4 (valuationSubringInProof_3 w e.toLoc).2.2.1 m.ne_top j) (valuationSubringInProof_3 w e.toLoc).2.1 h.1))
def MatrixSubmoduleCondition_9 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => SubmonoidEndCondition e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k)
  N x G G' Γ₀, Function.Surjective ρ → ρ p = 0 → PrImpl e a j x → baseVarInProof ρ x → MatrixLiftCondition e a φ x G → IsUnit (coeffEqSum e.H e.μ G) →
    submoduleInProof_38 p e.H e.μ ⊤ G' → IsUnit (coeffEqSum e.H e.μ G') → submonoidInProof_4 e N Γ₀ → CommuteIsHomogeneousCondition φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ existsSingle D p 3, ∃ x' g G₂, baseVarInProof ρ x' ∧
      IsUnitCondition e.H.L g ∧ matrixPowerSeries e N a a' κ j x x' (g * constInProof φ G Γ₀ N) ∧ MatrixLiftCondition e a' φ x' G₂ ∧ CommuteIsHomogeneousCondition φ (G'.map (φ ^ N : O →+* O)) G₂ g
theorem intermediateFieldEqTrdeg (w : SubringCountableCondition) (mvPolynomialSubring : IsHausdorffCondition) (un : IsIntegralComapCondition) (la : IsAlgClosedLaurentSeriesCondition) (fb : MvPolynomialSubringCondition_2) (cm : RingHomLiftCondition) (lw : SubringLiftCondition) (lt : SubmoduleCondition_11) (mulIdentity_5 : PairCondition_5) (matrixInProof_23 : MatrixLiftCondition_2) (unitsEqMul : coneInProof_6) (psImpl : InjectiveCondition)
    (tj : RingHomIsUnitCondition) (coeffIffRange : IsOfFinAddOrderLinearIndependent) (ch : DetCondition_2) (isHomogeneousIdentity : SubgroupEquivMatrixCondition) (lamGt : MatrixAnalyticOnNhdCondition) (sp : PolynomialNatDegreeCondition) : MatrixSubmoduleCondition_9 :=
  submoduleAbsLeGt (toE (toP fb)) <| submoduleAbsLeGt (toE (toP cm)) <| submoduleAbsLeGt (toE (toP lw)) <| submoduleAbsLeGt (toE lt) <| submoduleAbsLeGt (toE (toP mulIdentity_5)) <| submoduleAbsLeGt algebIdentityImpGt <| submoduleAbsLeGt matrixInProof_23 <| submoduleAbsLeGt unitsEqMul <|
    submoduleAbsLeGt psImpl <| submoduleAbsLeGt tj <| submoduleAbsLeGt coeffIffRange <| submoduleAbsLeGt ch <| submoduleAbsLeGt isHomogeneousIdentity <| submoduleAbsLeGt lamGt <| submoduleAbsLeGt sp <| langSilvermanConjectureCanonical fun D 𝒞 p _ e _ h3 _ sp _ lamGt _ isHomogeneousIdentity _ ch _ coeffIffRange _ tj _ psImpl _ unitsEqMul _ matrixInProof_23
      _ valuationLtOne _ mulIdentity_5 _ lt _ lw _ cm _ fb M countableMvPolynomial a m O _ j φ o k _ _ ρ N x G G' Γ s z P matrixInProof ⟨isLocalizationAway_4, la', F⟩ h wn h' withLpEqStar c => by
  have o' := ringHomInProof_2 o
  have up : ∀ (T : Type) [CommRing T] ψ (i : O →+* T) (g : FlipCondition _ T), PrimeAlgebraicNumbersCondition p φ ψ i → IsUnitCondition e.H.L g → mvPolynomialInProof_6 p e.H ⊤ N (Γ.map i * g) := fun T _ ψ i g u q => by
    have := mvPolynomialEqAdjoin u.1 u.2.1
    have := charZeroFractionRing w u.1 u.2.1 (i.comp j)
    obtain ⟨r, r1, r2⟩ := withLpEqStar (FractionRing T) ((algebraMap T _).comp i)
    exact polynomialConditionArithmetic (valuationLtOne T u.1) (IsFractionRing.injective T _) (addMemIsUnitNonsingInvIff (coeffGt (unitsEqMul _ (fun n c => map_natCast (algebraMap T (FractionRing T)) n ▸
      (isUnitInProof_18 u.1.2 c).map _) _ r r1)) (aevalIdentity_7 (coeffGt q) _)).1 (by rw [Matrix.map_mul, ← smul_mul_assoc, ← r2]; rfl)
  obtain ⟨J, φ₀, I, T₀, _, matrixInProof_953, i₀, z₀, l₀, nb, u₀, e1, e2⟩ := tj M countableMvPolynomial a m O j φ x G (4 * N + 1) o' P ⟨isLocalizationAway_4, la', F⟩ h
  replace F := ((matrixInProof_23 _ a m).2 _ la').2 _ l₀ O φ x G o.1 o.2.1 F
  have ok := ((matrixInProof_23 _ a m).2 _ l₀).1
  obtain ⟨⟨valuationIdentity_15, -⟩, -, i3Impl, G₀, g1, g2⟩ := I.fr
  obtain ⟨⟨G₁, continuousLinearMapInProof, -⟩, subgroupInProof_2⟩ := fb _ _ _ I.ok.1 T₀ matrixInProof_953 z₀ u₀.1 u₀.2.2.1
  have c1 := cm _ _ _ I.ok.1 T₀ _ _ _ _ _ _ _ ok (fun i => nonsingInvMulMulNonsingInv valuationIdentity_15.1 (i3Impl _)) g1 (mulNonsingInvCancelRightMulAssoc valuationIdentity_15.1 g2) matrixInProof_953 z₀ _ _ u₀.1 u₀.2.2.1 continuousLinearMapInProof
    (e1 ▸ ringHomCompAssoc F u₀.2.2.2.1.symm)
  obtain ⟨⟨Z, u, q1Impl, q2Impl, q3Impl, rfl⟩, -⟩ := lw _ _ _ ok e.W rfl e.toRingHomSubtype J (valuationSubringInProof_3 w _) (w.2 p e.toLoc).2.2.2.1 _ I T₀ matrixInProof_953 z₀ G₁ u₀.1 u₀.2.2.1 continuousLinearMapInProof
  obtain ⟨n, ln, g₀, a₀, q⟩ := lt T₀ (z₀.comp J.j) matrixInProof_953 N Z u _ _ u₀.self q1Impl q2Impl q3Impl ((mapDetIsRegularEq i₀).symm ▸ h'.map i₀)
    ⟨⟨(subgroupInProof_2 _ continuousLinearMapInProof).1, submoduleInProof_493 wn i₀⟩, up T₀ matrixInProof_953 i₀ _ u₀ (aevalIdentity_7 (isAlgebraicValuation (coeffGt valuationIdentity_15)) z₀).1, gInProof c1 (matrixMapMul c u₀.2.2.2.1.symm)⟩
  rw [mulIdentity_716 c1, ← succMatrixEq u₀.2.2.2.1.symm, evalIff_3 (isUnitDet valuationIdentity_15.1)] at q
  have := u₀.2.1.isPrime
  obtain ⟨a₁, κ, V₁, π₁, y₁, g₁, S₁, Q, r1, r2⟩ := coeffIffRange N M countableMvPolynomial a m J φ₀ I l₀ nb n ln ((idealValuationSubring p T₀).comap z₀) inferInstance
    (PureShimura.FrobeniusLifts.atomBound z₀ (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, z₁, u₁, addBound, -⟩ := un.1 p _ _ T₀ π₁ mvPolynomialIsHomogeneous V₁.pad ((mvPolynomialSubring p _ _ J (valuationSubringInProof_3 w _)).1 _ _ S₁.2.2.1) matrixInProof_953 z₀ Q u₀.self r1 r2
  have u' := u₀.comp u₁
  obtain ⟨ρ', f, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := surjectiveIffIsIntegralElem la u' s (o.2.2.2.eq_of_le (RingHom.ker_ne_top ρ) ((Ideal.span_singleton_le_iff_mem _).2 z)).symm
  have e3Impl : z₁.comp (π₁.comp I.x) = (i.comp i₀).comp x := by rw [← RingHom.comp_assoc, addBound, RingHom.comp_assoc, ← e1]; rfl
  obtain ⟨V, v, b, π, y, g, -, ⟨submoduleInProof_8, hExistsSingleMembership_2, hm, elimMono, S⟩, rfl, isIntegralZMod⟩ := ch N _ M countableMvPolynomial a m J φ₀ I l₀ nb n a₁ κ V₁ π₁ y₁ g₁ S₁ T k ρ' z₁ u₁.1 t1 t2 fun r => by
    obtain ⟨d, hd⟩ := matrixInProof r
    rw [e3Impl, show ρ' ((i.comp i₀).comp x r) = f _ from (DFunLike.congr_fun t3Impl (x r)).trans (congrArg f hd.symm)]
    exact (ltOfLeOfNeSubAddCancel _).2 (RingHom.isIntegralElem_map (f.comp (PadicEtaleCharts.psImpl k)))
  obtain ⟨f1, -, f3Impl, -⟩ := isHomogeneousIdentity M countableMvPolynomial a m b submoduleInProof_8 N κ V _ _ _ S
  have e4 : v.comp V.j = (i.comp i₀).comp j := by rw [← hm.jjImpl, ← RingHom.comp_assoc π₁, addBound, RingHom.comp_assoc, ← e2]; rfl
  have a2 := addMemIsUnitNonsingInvIff (aevalIdentity_7 (coeffGt elimMono) v) (isAlgebraicValuation (aevalIdentity_7 (coeffGt a₀) i))
  have e5 : (g * n.map V.j * I.e.map (π.comp π₁)).map v = g.map v * (g₀.map i)⁻¹ * (constInProof φ G Γ N).map (i.comp i₀) := by
    rw [mulIdentity_301, ← hm.jjImpl, ← RingHom.comp_assoc π₁, addBound, show Matrix.map _ (i.comp i₀) = ((constInProof φ G Γ N).map i₀).map i from rfl,
      ← nonsing_inv_mul_cancel_right _ (Matrix.map _ i₀) (analyticAtGtDet (aevalIdentity_7 (coeffGt valuationIdentity_15) z₀)), q, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet (aevalIdentity_7 (coeffGt a₀) i))]
    rfl
  have P₁ := ((psImpl _ N a m b submoduleInProof_8 κ _ _ _ _ _).2 f1).1 T v
  replace f3Impl := f3Impl T ψ v
  rw [e5, show v.comp ((π.comp π₁).comp I.x) = _ from e3Impl] at P₁ f3Impl
  rw [e4] at P₁
  generalize g.map v * (g₀.map i)⁻¹ = g' at a2 P₁ f3Impl
  generalize v.comp y = y' at P₁ f3Impl isIntegralZMod
  generalize i.comp i₀ = ι at u' t3Impl P₁ f3Impl
  have ijImpl := injectiveInProof_19 (o'.inrBound u') o.1 u'.1.1
  have key : ∀ (T' : Type) [CommRing T'] χ (γ γ' : T →+* T'), PrimeAlgebraicNumbersCondition p ψ χ γ → γ.comp ι = γ'.comp ι →
      γ.comp y' = γ'.comp y' ∧ g'.map γ = g'.map γ' := fun T' _ χ γ γ' d d' => by
    have d₁ := u'.comp d
    have A := ((psImpl _ N a m b submoduleInProof_8 κ _ _ _ _ _).2 P₁).1 T' γ'
    have A₀ := ((psImpl _ N a m b submoduleInProof_8 κ _ _ _ _ _).2 P₁).1 T' γ
    rw [Matrix.map_mul] at A₀
    have inlInrSubmodule := analyticAtGtDet (aevalIdentity_7 a2 γ)
    rw [← RingHom.comp_assoc j, ← RingHom.comp_assoc x, Matrix.map_mul, show (Matrix.map _ ι).map γ' = (constInProof φ G Γ N).map (γ'.comp ι) from rfl,
      ← d', ← nonsing_inv_mul_cancel_right _ (g'.map γ') inlInrSubmodule, mul_assoc] at A
    obtain ⟨_, r, r', d2, d3⟩ := (sp M countableMvPolynomial b submoduleInProof_8 T' ((γ.comp ι).comp j) d.1 _ (mulMemExistsSingle hExistsSingleMembership_2 (existsSingleMembership h3 hExistsSingleMembership_2))).2
    obtain ⟨mulLePow, valuationIdentity_8, -⟩ := d3 _ _ _ (lamGt M countableMvPolynomial a m T' _ χ ⟨d.1, d.2.2.1, by
      rw [← RingHom.comp_assoc, d₁.2.2.2.1, RingHom.comp_assoc, o.2.2.1]; rfl, d.2.1⟩ N _ _ b submoduleInProof_8 b submoduleInProof_8 κ hExistsSingleMembership_2 κ hExistsSingleMembership_2 _ _ _ _
      ⟨_, l₀, ringHomCompAssoc F d₁.2.2.2.1.symm⟩ ((h.map (γ.comp ι)).imp fun _ u => u.trans (mapDetIsRegularEq _).symm) (addMemIsUnitNonsingInvIff (aevalIdentity_7 a2 γ') (isAlgebraicValuation (aevalIdentity_7 a2 γ))).1.1
      A₀ A) (isMaximalIffAlgebraMap la d d' s t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel isIntegralZMod d2) (mvPolynomialEqAdjoin d.1 d.2.1).toNontrivial
    exact ⟨mulLePow, by rw [← nonsing_inv_mul_cancel_right _ (g'.map γ') inlInrSubmodule, valuationIdentity_8, one_mul]⟩
  obtain ⟨x', rfl⟩ := xIdentity_103 ijImpl y' fun r => un.2 p O T φ ψ ι _ mvPolynomialIsHomogeneous o' u' fun T' _ χ γ γ' d _ d' => DFunLike.congr_fun (key T' χ γ γ' d d').1 r
  choose g₂ hg using fun r t => un.2 p O T φ ψ ι (g' r t) mvPolynomialIsHomogeneous o' u' fun T' _ χ γ γ' d _ d' => congrFun₂ (key T' χ γ γ' d d').2 r t
  obtain rfl : (of g₂).map ι = g' := Matrix.ext hg
  rw [← Matrix.map_mul] at P₁ f3Impl
  obtain ⟨⟨abcAndLogarithmicRadicalBound_7, lb⟩, cardFactorial⟩ := matrixInProof_23 _ b submoduleInProof_8
  obtain ⟨⟨G₂, decayLog, -⟩, -⟩ := fb _ _ _ (cardFactorial _ lb).1 O φ x' o.1 o.2.1
  refine ⟨b, submoduleInProof_8, κ, hExistsSingleMembership_2, x', of g₂, G₂, fun r => matrixMvPolynomial_9 (fun r => ⟨r, rfl⟩) (RingHom.IsIntegralElem.of_map f.injective
    ((ltOfLeOfNeSubAddCancel _).1 ((DFunLike.congr_fun t3Impl (x' r)) ▸ isIntegralZMod r))), ⟨isUnitInProof_34 o.1 o.2.2.2 u'.2.1.ne_top ι a2.1.1, fun r => Matrix.map_injective ijImpl (by
      simp only [Matrix.map_mul, ← algebraMapIdentity_2, ← ringHomMapMulVecEq, a2.1.2])⟩, ((psImpl _ N a m b submoduleInProof_8 κ O j x x' _).1 T ι).2.2 (o'.inrBound u') u'.1.1 P₁, ⟨_, lb, decayLog⟩, ?_⟩
  obtain ⟨-, ⟨-, ⟨Γ', d1⟩, -⟩, d2⟩ := (mulIdentity_5 O φ N G G' Γ o.1 ⟨⟨((fb _ _ _ ok O φ x o.1 o.2.1).2 G F).1, wn⟩,
    mul_one Γ ▸ up O φ (.id O) 1 o' (isUnitOneDiagonal (Λ := ⊤)).1, c⟩).1
  have d3 : CommuteIsHomogeneousCondition φ G G₂ (of g₂ * constInProof φ G Γ N) := Matrix.map_injective ijImpl (Matrix.map_mul.trans ((f3Impl _ _ u'.1 u'.2.2.1
    ⟨_, l₀, ringHomCompAssoc F u'.2.2.2.1.symm⟩ ⟨_, lb, ringHomCompAssoc decayLog u'.2.2.2.1.symm⟩).trans ((congrArg (fun f : O →+* T => Matrix.map _ f * G.map ι)
      u'.2.2.2.1).trans (Matrix.map_mul (f := ι) (L := (of g₂ * constInProof φ G Γ N).map φ)).symm)))
  refine gIdentity_2 (o.1.1.pow (2 * (2 * N))) ?_
  rw [← mul_one (G₂ * _), ← mul_one (Matrix.map _ φ * _), ← mul_smul_comm, ← mul_smul_comm, ← d1, ← mul_assoc, mul_assoc G₂, d3,
    Matrix.map_mul, mul_assoc _ _ G, ← d2]
  simp only [mul_assoc]

theorem arrGt_2 : MatrixRangeCondition_3 := langSilvermanConjectureCanonical fun _ _ _ _ e _ _ => e.matrixInProof_50.xInProof_2
theorem adjoinEqIntermediateField : MatrixRangeCondition := langSilvermanConjectureCanonical fun _ _ _ _ e _ _ => e.matrixInProof_50.xInProof_4
theorem maxLeRange (w : SubringCountableCondition) (psImpl : InjectiveCondition) (hc : FiniteIndexCondition) (ex : MatrixSubmoduleCondition_9) (lamGt : MatrixAnalyticOnNhdCondition) (arrGt : ExistsSinglePowerSeriesCondition) : RangeAlgebraMapCondition :=
  submoduleAbsLeGt psImpl <| submoduleAbsLeGt hc <| submoduleAbsLeGt ex <| submoduleAbsLeGt lamGt <| submoduleAbsLeGt arrGt <| langSilvermanConjectureCanonical fun D 𝒞 p _ e _ _ _ arrGt _ lamGt _ ex _ hc _ psImpl => ⟨ex, lamGt, arrGt,
    fun M countableMvPolynomial a m O _ j φ o N a' m' κ x x' Γ h => by
      have := mvPolynomialEqAdjoin o.1 o.2.2.2
      have := charZeroFractionRing w o.1 o.2.2.2 j
      obtain ⟨h1, h2, -⟩ := (hc M countableMvPolynomial a m a' m' N κ).2 (FractionRing O) _ _ _ _ (((psImpl _ N a m a' m' κ O j x x' Γ).1 _ (algebraMap O _)).1 h)
      have k : ∀ u, IsAlgebraic ((algebraMap O (FractionRing O)).comp x).range (algebraMap O (FractionRing O) u) →
          IsAlgebraic ↥(x.range ⊔ j.range) u := fun u q =>
        (q.of_ringHom_of_comp_eq ((algebraMap O _).restrict x.range _ (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)) (algebraMap O _)
          (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, r, rfl⟩, rfl⟩) (IsFractionRing.injective O _) rfl).ringHom_of_comp_eq
          (Subring.inclusion le_sup_left) (RingHom.id O) (Subring.inclusion_injective _) rfl
      exact ⟨fun i => k _ (h1 i), fun i i' => k _ (h2 i i')⟩,
    fun M countableMvPolynomial a m a' m' N κ ξ finiteIndexInProof Γ => ((hc M countableMvPolynomial a m a' m' N κ).1 ξ finiteIndexInProof Γ).1⟩

end PureShimura.PadicEtaleCharts
