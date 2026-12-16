import P.PadicFrobeniusMethod.FrobeniusDeformations.MatrixInjectivePolynomialSubringK
import P.PadicFrobeniusMethod.EffectiveSizeLevels.CoprimeExistsSingleCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A R : Type} [CommRing A] [CommRing R]
  {φ : A →+* A} {G G' G₁ hScIdentity Γ c c' s : FlipCondition n A}
theorem TwoFamGenSymData.low (E : TwoFamGenSymData H μ A) (P : IsRegularIsAdicCompleteCondition p A) (L' : Lift p φ) (r : IsSaturatedSubalgebraCondition p A) (w₁ : submoduleInProof_38 p H μ Λ G₁) (w : submoduleInProof_38 p H μ Λ G) (h : CommuteIsHomogeneousCondition φ G₁ G c)
    (i j : Fin n) (q : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : (p : A) ∣ c i j := polynomialIdentity L' r (by
  obtain ⟨g, -, rfl⟩ := w
  obtain ⟨g₀, g1, rfl⟩ := w₁
  have e : derivationSubmodule p H μ A * (g * c * g₀⁻¹) = c.map φ * derivationSubmodule p H μ A := by
    rw [← mul_assoc, ← mul_assoc, h, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet g1)]
  have e := congrFun₂ e i j
  have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
  obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
    ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
  rw [derivationSubmodule, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (c.map φ i j), pow_succ', mul_assoc] at e
  exact ⟨_, ((P.1.pow _).left e).symm⟩)
theorem TwoFamGenSymData.hasImpl (E : TwoFamGenSymData H μ A) (P : IsRegularIsAdicCompleteCondition p A) (L' : Lift p φ) (r : IsSaturatedSubalgebraCondition p A) (w₁ : submoduleInProof_38 p H μ Λ G₁) (w : submoduleInProof_38 p H μ Λ G) (h : CommuteIsHomogeneousCondition φ G₁ G c)
    (a : IsUnit c.det) (u : IsUnit (coeffEqSum H μ G)) : IsUnit (coeffEqSum H μ G₁) := by
  have z : ∀ v, (p : A) ∣ v → Ideal.Quotient.mk (Ideal.span {(p : A)}) v = 0 := fun v d =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 d)
  have m := fun M => mulIdentity_639 (H := H) (μ := μ) (X' := M) (Y := c.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) fun j b s t =>
    z _ (E.low P L' r w₁ w h j b (by have := abs_le.1 (E.w j); omega))
  have e := congrArg (fun M => coeffEqSum H μ (M.map (Ideal.Quotient.mk (Ideal.span {(p : A)})))) h
  have o := m (c⁻¹.map (Ideal.Quotient.mk _))
  rw [← Matrix.map_mul, nonsing_inv_mul _ a, pointGtHIdentityGt, coeffEqSum, submatrix_one _ Subtype.val_injective, det_one, map_one] at o
  obtain ⟨g, -, rfl⟩ := w₁
  simp only [Matrix.map_mul (L := G), Matrix.map_mul (L := c.map φ), m] at e
  rw [mulIdentity_639 (Y := (derivationSubmodule p H μ A * g).map (Ideal.Quotient.mk _)) fun j b s t => z _ (by
    have := abs_le.1 (E.w j)
    rw [derivationSubmodule, diagonal_mul]; exact (dvd_pow_self _ (by omega)).mul_right _), pointGtHIdentityGt (G := _ * g)] at e
  exact isUnitIdentity ((Ideal.span_singleton_le_iff_mem _).2 (arithmeticEqMvPolynomial P)) (isUnit_of_mul_isUnit_right
    (e ▸ (hmapImpl u _).mul (isUnit_of_mul_isUnit_right (o ▸ isUnit_one))))
theorem conj {ψ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A} (e : ψ.comp C = C.comp φ) (a : DerivationSubmoduleDiagonalCondition H Λ c) (a' : DerivationSubmoduleDiagonalCondition H Λ c') (b : DerivationSubmoduleDiagonalCondition H Λ s)
    (d : c * derivationSubmodule p H μ A = derivationSubmodule p H μ A * s) (h : CommuteIsHomogeneousCondition φ G₁ G c) (h' : CommuteIsHomogeneousCondition φ hScIdentity G' c') {U U' V : FlipCondition n (SubmoduleSystemMatrixCondition m A)}
    (q : MetricBallCondition p H μ Λ ψ G G' Γ U U' V) : ∃ S S', MetricBallCondition p H μ Λ ψ G₁ hScIdentity (c'⁻¹ * Γ * c) S S' ((c'.map C)⁻¹ * V * c.map C) ∧
      CommuteIsHomogeneousCondition ψ S U (c.map C) ∧ CommuteIsHomogeneousCondition ψ S' U' (c'.map C) := by
  obtain ⟨g, α, α', β, β', rfl, k, e1, e2, rfl, e3Impl, rfl⟩ := q
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at k
  have as : ∀ {a b c d : FlipCondition n (SubmoduleSystemMatrixCondition m A)}, a * b = c * d → ∀ X, a * (b * X) = c * (d * X) := fun e X => by rw [← mul_assoc, e, mul_assoc]
  have t : ∀ (u : FlipCondition n (SubmoduleSystemMatrixCondition m A)) (c : FlipCondition n A), DerivationSubmoduleDiagonalCondition H Λ c → DerivationSubmoduleDiagonalCondition H Λ u ∧ u.map constantCoeff = 1 →
      DerivationSubmoduleDiagonalCondition H Λ ((c.map C)⁻¹ * u * c.map C) ∧ ((c.map C)⁻¹ * u * c.map C).map constantCoeff = 1 := fun u c a b =>
    ⟨addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (isAlgebraicValuation (aevalIdentity_7 a _)) b.1) (aevalIdentity_7 a _), by
      rw [Matrix.map_mul, Matrix.map_mul, b.2, mul_one, ← evalIff_3 (analyticAtGtDet a)]; exact nonsing_inv_mul _ (analyticAtGtDet a)⟩
  have d0 := congrArg (·.map φ) d
  have d1 := congrArg (·.map (C : A →+* SubmoduleSystemMatrixCondition m A)) d
  have d2 := congrArg (·.map ψ) d1
  have d3 : (s.map φ).map C = (s.map C).map ψ := (congrArg (fun f : A →+* SubmoduleSystemMatrixCondition m A => s.map f) e).symm
  have mulLePow := (nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 (aevalIdentity_7 a' C) ψ))).symm.trans (congrArg (_ * ·) (mvPolynomialInProof_41 h' C e).symm)
  simp only [Matrix.map_mul, derivationSubmoduleIdentity] at d0 d1 d2
  have e2' := as e2
  simp only [mul_assoc] at e2'
  refine ⟨_, ((c'.map C).map ψ)⁻¹ * U' * c'.map C, ⟨(s.map φ)⁻¹ * g * c, _, _, _, _, (aevalIdentity_7 a φ).1.1.mul_left_cancel (by
    rw [← h, ← mul_assoc, d0, mul_assoc _ (s.map φ), mul_assoc _ g, mul_assoc _ g, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 b φ))]),
    Set.forall_mem_insert.2 ⟨t _ c a k.1, Set.forall_mem_insert.2 ⟨t _ c' a' k.2.1, Set.forall_mem_insert.2 ⟨t _ s b k.2.2.1,
      Set.forall_mem_singleton.2 (t _ c' a' k.2.2.2)⟩⟩⟩, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [CommuteIsHomogeneousCondition, Matrix.map_mul, evalIff_3 (analyticAtGtDet a'), evalIff_3 (analyticAtGtDet (aevalIdentity_7 b φ)), evalIff_3 (analyticAtGtDet (aevalIdentity_7 b C)), d3, mulLePow, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ (analyticAtGtDet (aevalIdentity_7 (aevalIdentity_7 b C) ψ)), mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 a C)),
    mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 a' C)), mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 b C)),
    mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 (aevalIdentity_7 b C) ψ)), mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 (aevalIdentity_7 a' C) ψ)),
    as e1, e2', as e3Impl, d1, as d1, as d2]
theorem idealMemSpanSingleton_2 (h : (Ideal.span {(p : A)}).IsMaximal) : IsSaturatedSubalgebraCondition p A := fun _ d =>
  Ideal.mem_span_singleton.1 (h.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 d))
theorem mapDvd {τ : A →+* R} (s : IsSaturatedImpl p τ) (h : IsSaturatedSubalgebraCondition p R) : IsSaturatedSubalgebraCondition p A := fun v d => s v (h _ (by simpa using map_dvd τ d))
end

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N : ℕ} {κ : FlipCondition D.n (expAevalIdentity p)} {A : Type} [CommRing A]
theorem subtypeIdentity_7 (b h : FlipCondition e.s.N e.K) (c : FlipCondition e.s.N e.W) (N : ℕ) :
    e.matrixMvPolynomial_3 b N (h * c.map e.W.subtype) = e.matrixMvPolynomial_3 b N h * (c.map (e.toRingHomSubtype ^ N : _ →+* _)).map e.W.subtype := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.matrixMvPolynomial_3, Loc.matrixMvPolynomial_3, ih, Matrix.map_mul, ← mul_assoc, ← unfoldSystemEq]; rfl
namespace MatrixInjectivePolynomialSubringK1
variable (J : MatrixInjectivePolynomialSubringK1 e) {a a' : matrixInProof_3.EtaleCoordinates e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {j : e.W →+* A}
include J ha'
theorem matrixHa (P : IsRegularIsAdicCompleteCondition p A) {x x' x₂ Γ Y} (h : FrameCastCondition a a' N κ j x x' Γ) (t : SubringSubtypeCondition_2 a' (Ideal.span {(p : A)}) x' x₂ Y) :
    FrameCastCondition a a' N κ j x x₂ (Y * Γ) := by
  obtain ⟨z, Z, u, s⟩ := h
  have m := matrixInProof_85 (negSubNegMem (t (.id _)).1) (u (.id _)).1
  obtain ⟨Y', t'⟩ := J.existsValuationBoundX ha' (J.pderivEqTotalDegree P) m
  exact ⟨z, Y', t', by rw [← mul_assoc, J.yIdentity_12 ha' (J.pderivEqTotalDegree P) (u (.id _)).1 (J.xInProof_5 ha' (J.pderivEqTotalDegree P) (t (.id _)).1 t m t') u]; exact s⟩
include ha
theorem submodulePhiReplace_3 (ok : InjectiveInlCondition e) (c : L.Coprime p) (m : κ ∈ existsSingle D p 3) {φ : A →+* A} (t : ExpExpSymCondition e j φ) {G G' Γ x x₂ Y x' k'}
    (pr : Pair p e.H e.μ ⊤ φ N G G' Γ) (u : IsUnit (coeffEqSum e.H e.μ G)) (u' : IsUnit (coeffEqSum e.H e.μ G')) (b : MatrixLiftCondition e a φ x G)
    (F' : MatrixLiftCondition_3 a' φ (G'.map (φ ^ N : A →+* A)) x' k') (y : SubringSubtypeCondition_2 a (Ideal.span {(p : A)}) x x₂ Y)
    (h : FrameCastCondition a a' N κ j x x' (k'⁻¹ * constInProof φ G Γ N)) : FrameCastCondition a a' N κ j x₂ x' (k'⁻¹ * constInProof φ G Γ N * Y⁻¹) := by
  obtain ⟨φ₀, l₀, b⟩ := b
  have o := submoduleInProof_18.phiReplace e ha l₀
  obtain ⟨y1Impl, y2⟩ := J.subalgebraIdeal ha (J.pderivEqTotalDegree t.1) (y φ₀).1 y
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (J.valuationLtOne t.1).existsIdealQuotient t.1.1 (arithmeticEqMvPolynomial t.1) y1Impl fun s v q => by
    simpa [one_apply_ne (ne_of_apply_ne (e.H.wt · ⬝ᵥ e.μ) q.ne), Ideal.mem_span_singleton] using y2 s v
  obtain ⟨isoInProof_2, φ', l', f1, f2⟩ := (J.finrankIdentityNeZero p 0 _ _ J.W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2
  have st : IsSaturatedImpl p (Polynomial.coeToPowerSeries.ringHom (R := A)) := fun q ⟨g, d⟩ => map_natCast (Polynomial.C : A →+* _) p ▸
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ⟨PowerSeries.coeff k g, (Polynomial.coeff_coe q k).symm.trans
      ((congrArg _ d).trans (by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]))⟩
  have e0 : φ'.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.X ^ p)) := Polynomial.ringHom_ext (by simp [f2]) (by simp [f1])
  obtain ⟨B, _, i, ψ, β, β₁, PB, linearIndependentInProof_56, hCommuteIsRegularIff, -, s₁, b0Impl, f3Impl, b1Impl⟩ := liftEqIsUnit J.tendstoGtCompletion J.W.hp.1 ((Commute.isRegular_iff (Commute.all _)).2
    fun q q' d => Polynomial.coe_injective A (isoInProof_2.1.left (by
      have := congrArg Polynomial.coeToPowerSeries.ringHom (show (p : Polynomial A) * q = p * q' from d)
      rwa [map_mul, map_mul, map_natCast] at this)))
    (fun q => Ideal.mem_span_singleton.2 (st _ (by
      rw [map_sub, map_pow]; exact DFunLike.congr_fun e0 q ▸ Ideal.mem_span_singleton.1 (l' _)))) 1 isoInProof_2 st e0 (by simp) t.1
    (Polynomial.evalRingHom 1) (by simp)
  obtain ⟨ι, s, hPowerSeries_13, c0, s0, c1, s1⟩ : ∃ (ι : A →+* B) (s : B), ψ.comp ι = ι.comp φ ∧ β.comp ι = PowerSeries.C ∧
      PowerSeries.constantCoeff.comp β s = 0 ∧ β₁.comp ι = .id A ∧ β₁ s = 1 := ⟨i.comp Polynomial.C, i Polynomial.X,
    RingHom.ext fun v => (DFunLike.congr_fun hCommuteIsRegularIff _).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun b0Impl _).trans (by simp),
    (congrArg PowerSeries.constantCoeff (DFunLike.congr_fun b0Impl Polynomial.X)).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun b1Impl _).trans (by simp),
    (DFunLike.congr_fun b1Impl _).trans (by simp)⟩
  have E := J.valuationLtOne PB
  have arithmeticConstantTuple := mapDvd s₁ (powerSeries_18 t.2.2.2 J.W.hp.1.ne_zero)
  have onePoint_3 := (submoduleInProof_32.map (S := {s | s ⬝ᵥ e.μ = -1 ∧ s ∈ (⊤ : ChevalleyGroups.LtImpl _)}) z ι).smul s
  obtain ⟨K, hSubmoduleBound, addSubmonoidInProof_2, arithmeticSchemeSetting⟩ : ∃ K : FlipCondition _ B, DerivationSubmoduleDiagonalCondition e.H ⊤ K ∧ (∃ V, DerivationSubmoduleDiagonalCondition e.H ⊤ V ∧ derivationSubmodule p e.H e.μ B * V = K * derivationSubmodule p e.H e.μ B) ∧
      ∀ τ : B →+* A, τ.comp ι = .id A → K.map τ = ex e.H ((p : A) • τ s • Z) := ⟨_, E.submoduleIsUnitIffIsUnitDet (onePoint_3.smul p), ⟨_, E.submoduleIsUnitIffIsUnitDet onePoint_3, E.derivationSubmoduleIdentity_2 onePoint_3⟩,
    fun τ q => (E.expIdentity_6 τ _).trans (congrArg _ (funext fun v => by simpa using congrArg (fun y => (p : A) * (τ s * y)) (DFunLike.congr_fun q (Z v))))⟩
  have pB := spanMembership_2 pr hPowerSeries_13
  have cm : CommuteIsHomogeneousCondition ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (G.map ι) K := (mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 hSubmoduleBound ψ))).symm
  have wn : submoduleInProof_38 p e.H e.μ ⊤ ((K.map ψ)⁻¹ * (G.map ι * K)) := by
    obtain ⟨V, v, d⟩ := addSubmonoidInProof_2
    obtain ⟨g, g1, q⟩ := pB.wn.1
    have d := congrArg (·.map ψ) d
    simp only [Matrix.map_mul, derivationSubmoduleIdentity] at d
    exact ⟨_, addMemIsUnitNonsingInvIff (isAlgebraicValuation (aevalIdentity_7 v ψ)) (addMemIsUnitNonsingInvIff g1 hSubmoduleBound), (aevalIdentity_7 hSubmoduleBound ψ).1.1.mul_left_cancel (by
      rw [← cm, ← mul_assoc, ← d, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 v ψ)), q, mul_assoc])⟩
  obtain ⟨⟨w, k⟩, ⟨F, T, aevalIff_5, q⟩, -⟩ := J.W.move o PB linearIndependentInProof_56 arithmeticConstantTuple (ringHomCompAssoc b ι hPowerSeries_13) wn (isAlgebraicValuation hSubmoduleBound) (continuousAtGtOfReal cm (analyticAtGtDet hSubmoduleBound))
  have q1Impl : K * k * T = 1 := by rw [mul_assoc, q, mul_nonsing_inv _ (analyticAtGtDet hSubmoduleBound)]
  have q2Impl : k⁻¹ = T * K := inv_eq_left_inv (by rw [mul_assoc]; exact mul_eq_one_comm.1 q1Impl)
  have key : ∀ τ : B →+* A, τ.comp ι = .id A → ∀ x₃ Y₃, SubringSubtypeCondition_2 a (Ideal.span {(p : A)}) x x₃ Y₃ → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (Y₃ * K.map τ) →
      τ.comp w = x₃ ∧ τ.comp (ι.comp x') = x' ∧ ((k'.map ι)⁻¹ * constInProof ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (Γ.map ι * K) N * k).map τ =
        k'⁻¹ * constInProof φ G Γ N * Y₃⁻¹ := fun τ d x₃ Y₃ y₃ f₃ => by
    have t' := idealSpan_5 aevalIff_5 τ (idealBound τ)
    rw [← RingHom.comp_assoc, d] at t'
    obtain ⟨r1, rfl⟩ := J.W.extIffOneApplyNeEq o (J.pderivEqTotalDegree t.1) (analyticAtGtDet (aevalIdentity_7 hSubmoduleBound τ)).isRegular t'.1 t' (by
      rw [← Matrix.map_mul, ← q2Impl]; exact kerRange (insertDistinct F.2.1 (analyticAtGtDet F.1)) τ) (y₃ φ₀).1 (y₃ φ₀) f₃
    refine ⟨r1, by rw [← RingHom.comp_assoc, d]; rfl, ?_⟩
    rw [mulIdentity_249 cm, ← succMatrixEq hPowerSeries_13, ← evalIff_3 (analyticAtGtDet (topIff.1 F').1), ← mul_assoc, ← Matrix.map_mul, mul_assoc, ← inv_eq_left_inv q1Impl,
      Matrix.map_mul, evalIff_3 (isUnit_det_of_left_inverse q1Impl)]
    exact congrArg (fun f : A →+* A => Matrix.map _ f * _) d
  obtain ⟨Y₀, y₀⟩ := J.existsValuationBoundX ha (J.pderivEqTotalDegree t.1) (subSelfZeroMem (x := x))
  obtain rfl : Y₀ = 1 := (J.subalgebraIdeal ha (J.pderivEqTotalDegree t.1) subSelfZeroMem y₀).1.1.1.mul_eq_left.1
    (J.yIdentity_12 ha (J.pderivEqTotalDegree t.1) subSelfZeroMem (J.xInProof_5 ha (J.pderivEqTotalDegree t.1) subSelfZeroMem y₀ subSelfZeroMem y₀) y₀)
  have c2 : (PowerSeries.constantCoeff.comp β).comp ι = .id A := by rw [RingHom.comp_assoc, c0]; rfl
  obtain ⟨r1, r2, addBound⟩ := key _ c2 x 1 y₀ (by
    rw [arithmeticSchemeSetting _ c2, s0, zero_smul, smul_zero, TwoFamGenSymData.oneIdentity, mul_one]; exact blockTriangularIff.2 (diagonalInProof_2 (aIdentity e.μ).zero_mem _))
  obtain ⟨zMod_4, hboundaryEq, hideal⟩ := key _ c1 x₂ Y y (by rwa [arithmeticSchemeSetting _ c1, s1, one_smul])
  have := idealSpanIdealBound (J.depInProof_6 (N := N) ok c ha ha' m t (i := ι.comp j) PB linearIndependentInProof_56 s₁ (by rw [← RingHom.comp_assoc, c0]) f1 f2 f3Impl
    ⟨⟨wn, pB.wn.2⟩, valuationIdentity_14 pB.up (mvPolynomialInProof_100 hSubmoduleBound), coeffMemW cm pB.mvPolynomialNeAeval⟩ (E.hasImpl PB linearIndependentInProof_56 arithmeticConstantTuple wn pB.wn.1 cm (analyticAtGtDet hSubmoduleBound) (hmapImpl u ι)) (hmapImpl u' ι) ⟨φ₀, l₀, F⟩
    (powIdentity_62 hPowerSeries_13 N G' ▸ famLoc F' ι hPowerSeries_13) (by rwa [r1, r2, addBound, inv_one, mul_one])) β₁
  rwa [zMod_4, hboundaryEq, hideal, ← RingHom.comp_assoc, c1] at this
omit ha' in
theorem idealEqK (r : subringPadicAlgCl e.toLoc) {G U f k c} (F : MatrixLiftCondition_3 a r.φ₁ G f k) (w : submoduleInProof_38 p e.H e.μ ⊤ U) (u : DerivationSubmoduleDiagonalCondition e.H ⊤ c) (h : CommuteIsHomogeneousCondition r.φ₁ U G c) :
    ∃ f' k' Y, MatrixLiftCondition_3 a r.φ₁ U f' k' ∧ SubringSubtypeCondition_2 a (Ideal.span {(p : SubmoduleSystemMatrixCondition 1 e.W)}) f f' Y ∧ c * (k' * Y) = k := by
  obtain ⟨φ₀, l₀, k1Impl, -, G₁, b, q⟩ := F
  obtain ⟨s, ⟨F, Y, t, d⟩, -⟩ := J.W.move (submoduleInProof_18.phiReplace e ha l₀) J.pS (J.liftInProof_8 r) (mapDvd r.ringHomDFunLike.2.2.2 (idealMemSpanSingleton_2 r.ringHomDFunLike.2.2.1)) b w (addMemIsUnitNonsingInvIff (isAlgebraicValuation u) k1Impl)
    (coeffMemW q (continuousAtGtOfReal h (analyticAtGtDet u)))
  exact ⟨_, _, Y, ⟨φ₀, l₀, F⟩, submoduleNilCons t, by rw [d, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet u)]⟩
end MatrixInjectivePolynomialSubringK1

set_option maxHeartbeats 1000000 in
theorem matrixEqExp (J : subringInProof_10 MatrixInjectivePolynomialSubringK1) (natIdealIdentity : SubringFinrankIdentityCondition) (selNat : CoprimeExistsSingleCondition) : PtsCardCarrierCondition := (J.depGt (subringInProof_10.depGt natIdealIdentity selNat)).mono fun {_ _ p _} e ⟨J, natIdealIdentity, selNat⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, elimSubmodule⟩ P Q P' Q' h₂ _ factInProof_3 ⟨⟨k₁, m₁, -, mk⟩, -, s⟩ valuationIdentity_7 instValuationSubringMax fpImpl v' ⟨c', mc', e'⟩ algebraMapIdentity_5
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id elimSubmodule
  obtain ⟨U₀, v⟩ := J.existsMkAckBound fpImpl
  obtain ⟨c, rfl, ac⟩ : ∃ c : FlipCondition _ e.W, h₂ = h * c.map e.W.subtype ∧ DerivationSubmoduleDiagonalCondition e.H ⊤ c := by
    obtain ⟨k₂, m₂, -, mk'⟩ := fpImpl
    obtain ⟨k₃, m₃, q⟩ := (((natIdealIdentity.2 P _ b mk).2.2.2.2.1 P' _ b mk').1 valuationIdentity_7).2
    obtain ⟨c, q', ac⟩ := (J.subalgebraEqTop (mul_mem (mul_mem m₁ m₃) (J.subalgebraEqTop m₂).1)).2
    exact ⟨c, by rw [q', ← mul_assoc, ← mul_assoc, ← q, mul_assoc, (J.dotProductInProof (dualNumberModel m₂)).1, mul_one], ac⟩
  obtain ⟨c', rfl, ac'⟩ := (J.subalgebraEqTop mc').2
  subst e'
  have c1 := J.isUnitOfMulEqOne w.1 w.2.2 v.2.2
  have c2 := J.isUnitOfMulEqOne w'.1 w'.2.2 v'.2.2
  have E := J.valuationLtOne J.pW
  obtain ⟨d, ad, hd⟩ := E.existsUnivIdentityConvLhs J.pW.1 (arithmeticEqMvPolynomial J.pW) ac (E.low J.pW J.liftInProof (idealMemSpanSingleton_2 (J.maximalIdealEqIdeal ▸ IsLocalRing.maximalIdeal.isMaximal _)) v.2.1 w.2.1 c1)
  obtain ⟨S, S', a₂, q, q'⟩ := conj (RingHom.ext r.finrankEqSubmodule.1.2.2.2) ac ac' ad hd c1 c2 ar
  have p₀ : Pair p e.H e.μ ⊤ e.toRingHomSubtype N U₀ factInProof_3 (c'⁻¹ * γ * c) := ⟨⟨v.2.1, v'.2.1⟩, mvPolynomialInProof_115 (isAlgebraicValuation ac') pr.up ac,
    coeffMemW c1 (coeffMemW pr.mvPolynomialNeAeval (continuousAtGtOfReal c2 (analyticAtGtDet ac')))⟩
  have p₁ := J.constantCoeffEqAlgebraMap _ N _ _ _ pr 1 _ _ _ _ r.finrankEqSubmodule.1 ar
  have p₂ := J.constantCoeffEqAlgebraMap _ N _ _ _ p₀ 1 _ _ _ _ r.finrankEqSubmodule.1 a₂
  have valuationSubringInProof_7 : ∀ G, ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ G → IsUnit (coeffEqSum e.H e.μ (G.map r.ι)) := fun G n => by rw [pointGtHIdentityGt]; exact subInProof_41 n
  have nz : ∀ S G c, submoduleInProof_38 p e.H e.μ ⊤ S → submoduleInProof_38 p e.H e.μ ⊤ G → CommuteIsHomogeneousCondition r.φ₁ S G c → DerivationSubmoduleDiagonalCondition e.H ⊤ c → ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ G →
      ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ S := fun S G c a b q u n d => R2Impl.isUnitIffEval r ((J.valuationLtOne r.ringHomDFunLike.1).hasImpl r.ringHomDFunLike.1 r.ringHomDFunLike.2.1 (idealMemSpanSingleton_2 r.ringHomDFunLike.2.2.1)
    (comapIdentity_4 a _) (comapIdentity_4 b _) (mvPolynomialInProof_41 q r.ι r.finrankEqSubmodule.2.1) (analyticAtGtDet (aevalIdentity_7 u _)) (valuationSubringInProof_7 G n)) (by rw [pointGtHIdentityGt]; simpa using map_dvd r.ι d)
  refine ⟨⟨b, _, _, S, S', _, U₀, factInProof_3, _, v, v', by
    rw [mul_assoc, ← Matrix.map_mul, mul_assoc c'⁻¹, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet ac'), Matrix.map_mul, ← mul_assoc, t,
      smul_mul_assoc], p₀, a₂, nz _ _ _ p₂.wn.1 p₁.wn.1 q (aevalIdentity_7 ac _) n, nz _ _ _ p₂.wn.2 p₁.wn.2 q' (aevalIdentity_7 ac' _) n'⟩,
    rfl, rfl, rfl, fpImpl, algebraMapIdentity_5, fun M countableMvPolynomial => ?_⟩
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, prodEqZero⟩ := s M countableMvPolynomial
  dsimp only at F O F' O' prodEqZero
  have ne : ∀ P P' P₁ : Pt e, subringInProof_13 P P' → Eq P P₁ → subringInProof_13 P₁ P' := fun P P' P₁ n q => (natIdealIdentity.1 _ _ ((natIdealIdentity.1 _ _ (natIdealIdentity.1 _ _ n).1).2.1 _ (.inr q))).1
  have matrixInProof_63 := aevalIdentity_7 (aevalIdentity_7 ac' C) (r.φ₁ ^ N)
  obtain ⟨f₂, k₂, Y, F₂, y, rfl⟩ := J.idealEqK ha r F p₂.wn.1 (aevalIdentity_7 ac C) q
  obtain ⟨f₂', k₂', Y', F₂', y', rfl⟩ := J.idealEqK ha' r F' (comapIdentity_4 p₂.wn.2 (r.φ₁ ^ N)) matrixInProof_63
    (mvPolynomialInProof_41 q' _ ((pow_succ' r.φ₁ N).symm.trans (pow_succ r.φ₁ N)))
  obtain ⟨P₂, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := selNat M countableMvPolynomial a ha P₁ P' b _ h _ _ _ _ _ m O (ne _ _ _ valuationIdentity_7 e1) fpImpl (idealSpan_14 y constantCoeff (idealBound _))
    (aevalIdentity_7 (topIff.1 F₂).1 _) (kerRange (topIff.1 F₂).2.1 _) (by simp only [Matrix.map_mul, mul_assoc]; rfl)
  obtain ⟨Q₂, subalgebraCoreCondition, hMulLeMulOfNonnegRightIdentity_2, hSelNatHa, hSelNatHa_2⟩ := selNat M countableMvPolynomial a' ha' Q₁ Q' b _ _ _ _ _ _ _ m' O' (ne _ _ _ instValuationSubringMax e2) algebraMapIdentity_5 (idealSpan_14 y' constantCoeff (idealBound _))
    (aevalIdentity_7 (topIff.1 F₂').1 _) (kerRange (topIff.1 F₂').2.1 _) (by
      simp only [Matrix.map_mul, mul_assoc, subtypeIdentity_7, powIdentity_62 (constantCoeffIdentity r)]; rfl)
  refine ⟨P₂, Q₂, a, a', _, _, g1, subalgebraCoreCondition, ha, ha', g2, hMulLeMulOfNonnegRightIdentity_2, f₂, k₂, f₂', k₂', rfl, rfl, ⟨F₂, subgroupInProof_2⟩, ⟨F₂', hSelNatHa_2⟩, ?_⟩
  show ToLocCondition a a' r N (Q₂.a * P₂.a⁻¹) f₂ f₂' (k₂'⁻¹ * constInProof r.φ₁ S ((c'.map C)⁻¹ * Γ * c.map C) N * k₂)
  clear * - J ok F F' y y' prodEqZero ha ha' p₁ q valuationSubringInProof_7 nz n n' m m' g2 continuousLinearMapInProof hSelNatHa ac' countableMvPolynomial
  obtain ⟨k1Impl, k2Impl, G₁, ⟨φ₀, l₀, b₁⟩, q₁⟩ := topIff.1 F
  have w₁ := J.submoduleInProof_116 ha J.pS (J.liftInProof_8 r) ⟨φ₀, l₀, b₁⟩
  have rangeInclusionDep := (J.subalgebraIdeal ha (J.pderivEqTotalDegree J.pS) (y φ₀).1 y).1
  have hHaIdentity_4 := (J.subalgebraIdeal ha' (J.pderivEqTotalDegree J.pS) (y' (.id _)).1 y').1
  have pp : Pair p e.H e.μ ⊤ r.φ₁ N G₁ G' (Γ * _) := ⟨⟨w₁, p₁.wn.2⟩, valuationIdentity_14 p₁.up (mvPolynomialInProof_100 k1Impl), coeffMemW q₁ p₁.mvPolynomialNeAeval⟩
  have F₃ := famLoc F' r.ι r.finrankEqSubmodule.2.1
  rw [powIdentity_62 r.finrankEqSubmodule.2.1] at F₃
  obtain ⟨z, Z, tendstoGtAtTop_2, s⟩ := J.matrixHa ha' r.ringHomDFunLike.1 (J.submodulePhiReplace_3 ha ha' ok (countableMvPolynomial.pow_left 2) (K.mulMemExistsSingle m' (K.existsSingleMembership J.submoduleSubgroup m)) (ringHomDFunLike r)
    (spanMembership_2 pp r.finrankEqSubmodule.2.1) (valuationSubringInProof_7 _ (nz _ _ _ w₁ p₁.wn.1 q₁ k1Impl n)) (valuationSubringInProof_7 _ n')
    ⟨φ₀, l₀, ringHomCompAssoc b₁ r.ι r.finrankEqSubmodule.2.1⟩ F₃ (idealSpan_14 y r.ι (idealBound _)) (by
      rw [← succMatrixEq r.finrankEqSubmodule.2.1, mulIdentity_249 q₁, ← evalIff_3 (analyticAtGtDet (topIff.1 F').1), ← Matrix.map_mul, ← mul_assoc]; exact prodEqZero)) (idealSpan_14 y' r.ι (idealBound _))
  refine ⟨z, Z, tendstoGtAtTop_2, matrixInProof_333 (κ := Q₁.a * P₁.a⁻¹) (normIff_2.2 fun q => (normIff_2.1 hSelNatHa q).coeffMemW ?_ (norm_nonneg _) (K.existsSingleNormNonneg m') (K.existsSingleNormNonneg (K.existsSingleMembership J.submoduleSubgroup g2))) ?_⟩
  · have := ((K.existsSingleNormNonneg (K.existsSingleMembership J.submoduleSubgroup m)).mul (normIff_2.1 continuousLinearMapInProof q).symm zero_le_one (norm_nonneg _)).mul (K.existsSingleNormNonneg (K.existsSingleMembership J.submoduleSubgroup g2))
      (by positivity) zero_le_one
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_assoc, K.mulEqOne_4 J.submoduleSubgroup g2.1, K.mulEqOne_5 J.submoduleSubgroup m.1, mul_one, one_mul] at this
  rw [← succMatrixEq r.finrankEqSubmodule.2.1, mulIdentity_249 q₁, ← evalIff_3 (analyticAtGtDet (topIff.1 F').1), ← evalIff_3 (analyticAtGtDet rangeInclusionDep), ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at s
  convert s using 3
  rw [mulIdentity_249 q]
  simp only [constInProof, Matrix.map_mul, evalIff_3 (analyticAtGtDet (aevalIdentity_7 ac' C)), Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv _ (analyticAtGtDet rangeInclusionDep), mul_one,
    mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet hHaIdentity_4)]

end PureShimura.PadicFrobenius.FrobeniusMatrices
