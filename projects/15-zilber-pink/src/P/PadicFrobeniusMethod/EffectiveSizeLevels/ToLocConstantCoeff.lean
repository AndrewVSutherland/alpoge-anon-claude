import P.PadicFrobeniusMethod.WeightSupportedMatrices.Subgroup
import P.PadicFrobeniusMethod.WeightSupportedMatrices.Trans

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix K A MvPowerSeries IsLocalRing
open FrobeniusMatrices (aevalIdentity_7 isAlgebraicValuation analyticAtGtDet addMemIsUnitNonsingInvIff isUnitOneDiagonal kerRange mulEqSubmodule insertDistinct evalIff_3 derivationSubmoduleIdentity)
open submoduleInProof_18 hiding adjoinEqTop_5
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
abbrev SubalgebraLocCondition {Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop} (_ : SubgroupTopCondition_2 Q) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}
  [Fact p.Prime] (e : padicAlgCl D C p) : Prop := Q e 0
abbrev CharZeroGeneralTypeCondition {Q : ∀ (_ : ℕ) {n l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop} (_ : CharZeroLieRingCondition Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p N N' m : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {P Q : Pt e} {Λ : ChevalleyGroups.LtImpl e.l} {h h' h₃ b : FlipCondition e.s.N e.K}
  {r : subringPadicAlgCl e.toLoc} {G G' Γ k k' : FlipCondition e.s.N (SubmoduleSystemMatrixCondition m e.W)} {G₀ γ : FlipCondition e.s.N e.W} {ε : SubmoduleSystemMatrixCondition m e.W →+* e.w.V} {φ : SubmoduleSystemMatrixCondition m e.W →+* SubmoduleSystemMatrixCondition m e.W}
theorem injectiveInProof_11 : Function.Injective (padicIntDistinct e) := Matrix.map_injective Subtype.val_injective
theorem isUnitDet_2 (u : h ∈ ChevalleyGroups.G e.H Λ ⊤) : IsUnit h.det := (isUnit_iff_isUnit_det _).1 (intermediateFieldEqTop_3 e.hH.1 u).2.1
theorem mulNonsingInvCancelRightMulMem (x : e.SubalgebraToSubringCondition h h') : e.SubalgebraToSubringCondition h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (intermediateFieldEqTop_3 e.hH.1 a).1, by rw [b, mul_nonsing_inv_cancel_right _ _ (isUnitDet_2 (adjoinEqTop_4 a))]⟩
theorem mulMemMatrix (x : e.SubalgebraToSubringCondition h h') (y : e.SubalgebraToSubringCondition h' h₃) : e.SubalgebraToSubringCondition h h₃ :=
  let ⟨k, a, b⟩ := x; let ⟨k', a', b'⟩ := y; ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem succInr (x : e.SubalgebraToSubringCondition h h') : e.SubalgebraToSubringCondition (e.matrixMvPolynomial_3 b N h) (e.matrixMvPolynomial_3 b N h') := by
  induction N with
  | zero => exact x
  | succ N ih => exact let ⟨k, a, q⟩ := ih; ⟨_, subalgebraMembership_2 (.inr rfl) a, by rw [Loc.matrixMvPolynomial_3, Loc.matrixMvPolynomial_3, q, Matrix.map_mul, Matrix.mul_assoc]⟩
theorem bMemSubalgebra_4 (x : e.Xb Λ e.μ b h) : b ∈ ChevalleyGroups.G e.H Λ ⊤ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have t : ∀ {k}, k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring → k ∈ ChevalleyGroups.G e.H Λ ⊤ := fun c =>
    kerRange_2 two_ne_zero.isUnit (.id _) (fun _ _ => trivial) le_rfl c
  have s := subalgebraMembership_2 (.inl rfl) a
  have := mul_mem (mul_mem a (d ▸ mul_mem (mul_mem (t c) (ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem e.μ (u := e.ϖ) trivial trivial))) (t c'))) (intermediateFieldEqTop_3 e.hH.1 s).1
  rwa [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ (isUnitDet_2 s), mul_nonsing_inv_cancel_left _ _ (isUnitDet_2 a)] at this
theorem succMulMemMap (u : b ∈ ChevalleyGroups.G e.H Λ ⊤) (w : e.Wf Λ b h G₀) : e.Wf Λ b (e.matrixMvPolynomial_3 b N h) (G₀.map (e.toRingHomSubtype ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N ih =>
    have := inlComapIdentity ih
    rw [pow_succ']
    exact ⟨mul_mem u this.1, this.2.1, by
      rw [Loc.matrixMvPolynomial_3, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_smul]; exact congrArg (b * ·) this.2.2⟩
theorem submoduleToLoc (w : e.Wf Λ b h G₀) : e.Wf ⊤ b h G₀ := ⟨adjoinEqTop_4 w.1, submoduleInProof_169 w.2.1, w.2.2⟩
theorem toLocInProof {G G' Γ} (o : SubtypePairCondition e.toLoc r Λ N b h h' G G' Γ) : SubtypePairCondition e.toLoc r ⊤ N b h h' G G' Γ :=
  let ⟨G₀, G₀', γ, w, w', q, s, ⟨g₀, α, α', β, β', a1, a2, a3⟩, n⟩ := o
  ⟨G₀, G₀', γ, submoduleToLoc w, submoduleToLoc w', q, ⟨⟨submoduleInProof_169 s.wn.1, submoduleInProof_169 s.wn.2⟩, mvPolynomialInProof_224 s.up, s.mvPolynomialNeAeval⟩,
    ⟨g₀, α, α', β, β', a1, fun k m => ⟨adjoinEqTop_5 (a2 k m).1, (a2 k m).2⟩, a3⟩, n⟩
variable (ε) in
def MaximalIdealSubtypeCondition : Prop := (∀ i, ε (X i) ∈ maximalIdeal e.w.V) ∧ ∃ s : e.K →+* ℂ, s.comp e.W.subtype = e.w.V.subtype.comp (ε.comp C)
variable (Λ N G) in
def polynomialInProof_3 : Prop := ∀ ε, MaximalIdealSubtypeCondition ε → ∃ g ∈ ChevalleyGroups.G e.H Λ (⊤ : Subring ℂ), comapIffValuation e (G.map ε) = (p : ℂ) ^ N • g
theorem polynomialInProof_3.mul (a : polynomialInProof_3 N Λ G) (b : polynomialInProof_3 N' Λ G') : polynomialInProof_3 (N + N') Λ (G * G') := fun ε c =>
  let ⟨_, u, v⟩ := a ε c; let ⟨_, u', v'⟩ := b ε c
  ⟨_, mul_mem u u', by rw [Matrix.map_mul, map_mul, v, v', smul_mul_smul_comm, pow_add]⟩
theorem polynomialInProof_3.finrankIdentity (w : LiftDerivationConditionCondition p e.toRingHomSubtype φ) (a : polynomialInProof_3 N Λ G) : polynomialInProof_3 N Λ (G.map φ) := fun ε ⟨c, s, t⟩ => a (ε.comp φ)
  ⟨fun i => by rw [RingHom.comp_apply, w.2.2.1, map_pow]; exact Ideal.pow_mem_of_mem _ (c i) _ (mvPolynomialIsHomogeneous (p := p)).pos,
    s.comp e.σ.toRingHom, RingHom.ext fun x => (RingHom.congr_fun t (e.toRingHomSubtype x)).trans (congrArg (fun z => (ε z : ℂ)) (w.2.2.2 x).symm)⟩
theorem polynomialInProof_35 (u : h ∈ ChevalleyGroups.G e.H Λ ⊤) (q : padicIntDistinct e γ = (p : e.K) ^ N • h) : polynomialInProof_3 N Λ (γ.map (C : _ →+* SubmoduleSystemMatrixCondition m e.W)) := fun ε ⟨_, s, t⟩ =>
  ⟨_, kerRange_2 two_ne_zero.isUnit s (fun _ _ => trivial) le_rfl u, by
    rw [← map_natCast s, ← map_pow, ← matrixMapMulEq, ← q]; exact Matrix.ext fun i j => (RingHom.congr_fun t _).symm⟩
theorem polynomialInProof_3.constInProof (w : LiftDerivationConditionCondition p e.toRingHomSubtype φ) (a : polynomialInProof_3 1 Λ G) (b : polynomialInProof_3 N Λ Γ) : polynomialInProof_3 (2 * N) Λ (constInProof φ G Γ N) := by
  have u : ∀ n : ℕ, polynomialInProof_3 N Λ (Γ.map (φ ^ n : _ →+* _)) ∧ polynomialInProof_3 n Λ (submonoidCharZero φ G n) := fun n => by
    induction n with
    | zero => exact ⟨b, fun ε _ => ⟨1, one_mem _, by rw [submonoidCharZero, matrixEqOne_4, map_one, pow_zero, one_smul]⟩⟩
    | succ n ih => exact ⟨by rw [pow_succ']; exact (ih.1.finrankIdentity w :), (ih.2.finrankIdentity w).mul a⟩
  exact two_mul N ▸ (u N).1.mul (u N).2
variable (E : ackIterateSuccApply e) (psImpl : PrimeLiftCondition)
include E
theorem liftInProof : Lift p e.toRingHomSubtype := (E.elimBound.2 p e.toLoc).2.2.2.1
theorem subalgebraMembership_9 {Y : FlipCondition e.s.N e.w.V} (a : DerivationSubmoduleDiagonalCondition e.H Λ Y) (c : ChevalleyGroups.ForAllDataStdCondition (maximalIdeal _) Y 1) : comapIffValuation e Y ∈ ChevalleyGroups.G e.H Λ ⊤ :=
  let ⟨_, matrixValuationSubring, isUnitMemMaximalIdeal⟩ := E.G; (E.subgroupEquiv_2 e.ι (matrixValuationSubring.isOpenMemTarget (map_natCast e.ι _ ▸ isUnitMemMaximalIdeal.map e.ι) a c)).2.2 _
theorem logHeightLeFinrank_2 {G G' Γ h₁ h₂} (o : SubtypePairCondition e.toLoc r Λ N b h h' G G' Γ) (x : e.SubalgebraToSubringCondition h₁ h) (y : e.SubalgebraToSubringCondition h' h₂) : e.TotalDegreeCondition N (h₁⁻¹ * h₂) := by
  obtain ⟨_, _, γ, w, -, q, s, -⟩ := o
  obtain ⟨γ', t⟩ := s.up.2.1
  obtain ⟨_, x, rfl⟩ := x
  obtain ⟨_, y, rfl⟩ := y
  obtain ⟨j, -, rfl⟩ := E.subInProof_6.1 x
  obtain ⟨j', -, rfl⟩ := E.subInProof_6.1 y
  have u : (p : e.K) ^ N • h' = h₁ * padicIntDistinct e j * padicIntDistinct e γ' := FrobeniusMatrices.gIdentity_2 (isRegularInProof.pow N) (by
    rw [← Matrix.smul_mul, ← q, Matrix.mul_assoc, smul_smul, ← pow_add, ← two_mul]
    exact (by rw [t, matrixMapMulEq, matrixEqOne_4, map_pow, map_natCast, Matrix.mul_smul, Matrix.mul_one] : _ = h' * (γ * γ').map e.W.subtype).trans
      (congrArg (h' * ·) Matrix.map_mul))
  have v : (p : e.K) ^ N • (h₁⁻¹ * (h' * padicIntDistinct e j')) = padicIntDistinct e (j * γ' * j') := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, u, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      (isUnit_of_mul_isUnit_left (det_mul h₁ _ ▸ isUnitDet_2 w.1)), map_mul, map_mul, Matrix.mul_assoc]
  exact fun a b => (congrArg (· a b ∈ e.W) v).mpr ((j * γ' * j') a b).2
theorem valuationLift (Δ : ValuationAlgebraMapNatTraceDualData Λ P) : LiftDerivationConditionCondition p e.toRingHomSubtype Δ.a.φ := ⟨E.valuationInProof_2, liftInProof E, fun i => (Δ.ok.2.1 i).2, Δ.ok.2.2⟩
theorem isoPhiReplace {matrixMulVec : DerivationConditionMCondition} (nb : CharZeroGeneralTypeCondition matrixMulVec e.toLoc) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (φ i) : MvPowerSeriesLiftCondition e.H Δ.a (e.subMemSubmodule Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, f3Impl, f4⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.constantCoeffMemSubalgebra
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.toRingHomSubtype Δ.a.φ (.id _) Δ.F Δ.a.G G _ (phiReplace e u.1 f) (valuationLift E Δ)
    ⟨1, (E.K Λ).ackMembership o (factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup o.pad.1) Δ.a.φ, (one_mul _).symm⟩ f3Impl (mulNonsingInvCancelRightMulAssoc f4 ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (rangeIdentity_7 (liftInProof E) (E.elimBound.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
theorem ringHomCongrFunLe {t : e.w.V} (l : e.v.ν t < 1) (d : t ∣ p) (c : distLeAdd (Ideal.span {t}) (e.ι.comp constantCoeff) ε) :
    (∀ x, ε (C x) = e.ι x) ∧ ∀ i, e.v.ν (ε (X i)).1 ≤ e.v.ν t :=
  ⟨RingHom.congr_fun (supportIdentity_10 (x := e.ι) (x' := ε.comp C) mvPolynomialIsHomogeneous (liftInProof E) (E.elimBound.2 p e.toLoc).2.2.2.2.1.2 (fun z h => isHausdorff (tendstoGtCompletion E.v l d) fun k =>
    Ideal.span_singleton_pow t k ▸ Ideal.mem_span_singleton.2 (h k)) d fun f => c (C f)),
    fun i => rootsIffNatDegree.1 (by simpa using Ideal.mem_span_singleton.1 (c (X i)))⟩
include psImpl
theorem addGt_17 (a : DerivationSubmoduleDiagonalCondition e.H Λ k) (u : padicIntDistinct e (k.map constantCoeff) ∈ ChevalleyGroups.G e.H Λ ⊤) : polynomialInProof_3 0 Λ k := fun ε c => by
  obtain ⟨g, g1, g2⟩ := polynomialInProof_35 (m := m) (N := 0) u (by rw [pow_zero, one_smul]) ε c
  have a' := aevalIdentity_7 (aevalIdentity_7 (aevalIdentity_7 a constantCoeff) C) ε
  have n := isOpenMemTarget psImpl mvPolynomialIsHomogeneous E.valuationInProof_2 (liftInProof E) (u := (ε.comp C).comp constantCoeff) (v := ε) rfl (fun i => by simp) c.1
  refine ⟨_, mul_mem (subalgebraMembership_9 E (addMemIsUnitNonsingInvIff (aevalIdentity_7 a ε) (isAlgebraicValuation a')) fun i j => ?_) g1, ?_⟩
  · rw [← finiteDimensionalNeIsIntegral a', ← Matrix.sub_mul, mul_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (n (k i l))
  · rw [← Matrix.mul_smul, ← g2, ← map_mul, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet a')]
theorem polynomialInProof_18 (u : b ∈ ChevalleyGroups.G e.H Λ ⊤) (a : submoduleInProof_38 p e.H e.μ Λ G) (w : e.Wf Λ b h (G.map constantCoeff)) : polynomialInProof_3 1 Λ G := by
  have s := mul_mem u (subalgebraMembership_2 (.inl rfl) w.1)
  have := polynomialInProof_35 (m := m) (N := 1) (mul_mem (intermediateFieldEqTop_3 e.hH.1 s).1 w.1) (by
    rw [pow_one, ← Matrix.mul_smul, ← w.2.2, nonsing_inv_mul_cancel_left _ _ (isUnitDet_2 s)]; rfl : padicIntDistinct e (G.map constantCoeff) = _)
  obtain ⟨g, a, rfl⟩ := a
  have a' := aevalIdentity_7 (aevalIdentity_7 a constantCoeff) (C : _ →+* SubmoduleSystemMatrixCondition m e.W)
  have := this.mul (addGt_17 E psImpl (addMemIsUnitNonsingInvIff (isAlgebraicValuation a') a) (by
    rw [Matrix.map_mul, evalIff_3 (analyticAtGtDet a')]
    exact (congrArg (padicIntDistinct e) (coeffGt (aevalIdentity_7 a constantCoeff))).symm ▸ (map_one (padicIntDistinct e)).symm ▸ one_mem _))
  rwa [Matrix.map_mul, Matrix.map_mul, derivationSubmoduleIdentity, derivationSubmoduleIdentity, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet a')] at this
theorem constantCoeffMemSubalgebra (subIsSymm : ∀ P Q : Pt e, subringInProof_13 P Q → subringInProof_13 Q P) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (m : intermediateFieldMatrix P h b) : Δ.k.map constantCoeff ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧
    e.SubalgebraToSubringCondition h Δ.h ∧ e.Wf Λ b Δ.h (Δ.a.G.map constantCoeff) := by
  obtain ⟨f1, -, φ, G, f, f3Impl, f4⟩ := Δ.iso
  obtain ⟨i, P₀, n, u⟩ := Δ.constantCoeffMemSubalgebra
  have q := comapIdentity psImpl mvPolynomialIsHomogeneous (valuationLift E Δ)
  have a := aevalIdentity_7 (⟨f1, fun _ _ _ => trivial⟩ : DerivationSubmoduleDiagonalCondition e.H ⊤ Δ.k) constantCoeff
  obtain ⟨c, G₁, x, m⟩ := E.toSubmoduleInProof_3 m
  obtain ⟨_, _, v, casesZero⟩ := existsXH E.submoduleSubgroup u (subIsSymm _ _ n).1 m.2.1
  obtain ⟨x', j, G', rfl, j1Impl, m'⟩ := E.uEqSubalgebra m oneMembership_2 ((congrArg (RelativeInequalityAt · Δ.c _ _) (hk1Impl P)).mpr v)
  rw [hk1Impl] at m'
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (subalgebraSubring u.1) _ _ _ _ _ E.pderivEqTotalDegree (E.isIntegralIdeal casesZero)).1
  have z : Δ.h * padicIntDistinct e (Δ.k.map constantCoeff) = h * padicIntDistinct e j * padicIntDistinct e Y :=
    injectiveMatrix_2 ((map_mul _ _ _).trans ((E.uniformPoints_7 (subIsSymm _ _ n) u m'.2.1 (E.t y)).trans (map_mul (matrixInProof_23 e) _ _).symm))
  have y1Impl := E.isOpenMemTarget u.1 y
  have k1Impl := E.algebraMapIdentity_4 a ((E.subgroupEquiv_2 e.W.subtype (by
    rw [← nonsing_inv_mul_cancel_left _ (padicIntDistinct e _) (isUnitDet_2 i), z]
    exact mul_mem (adjoinEqTop_4 (intermediateFieldEqTop_3 e.hH.1 i).1) (mul_mem m'.1 ((E.subgroupEquiv_2 (.id _) y1Impl).2.2 _)))).2.2 _)
  have z' : h * padicIntDistinct e j * padicIntDistinct e Y * padicIntDistinct e (Δ.k.map constantCoeff)⁻¹ = Δ.h := by
    rw [← z, Matrix.mul_assoc, ← map_mul, finiteDimensionalNeIsIntegral a, map_one, Matrix.mul_one]
  refine ⟨k1Impl, ⟨_, E.subInProof_6.2 ⟨_, mul_mem (mul_mem j1Impl y1Impl) (E.subgroupEquiv_2 (.id _) k1Impl).2.1, rfl⟩, by
    rw [← z', map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]⟩, i, comapIdentity_4 Δ.ok.1.wn _, ?_⟩
  have := differentiableAtEqToP (differentiableAtEqToP m'.2.2.2 (((E.fb 3 _ u.1 _).2 _ ((E.adjoinEqTop u.1 f).1 (ringHomCompAssoc_2 f3Impl _ q))).2 _ _ _ m'.2.2.1 y)) (mulNonsingInvCancelRightMulAssoc (mvPolynomialInProof_41 f4 _ q) (analyticAtGtDet a))
  rwa [z'] at this
theorem isReducedIdeal : IsReduced (e.W ⧸ Ideal.span {(p : e.W)}) :=
  have : (Ideal.span {(p : e.W)}).IsPrime := E.valuationBound ▸ (maximalIdeal.isMaximal e.W).isPrime
  inferInstance
theorem famEqConstantCoeff_3 {bothIdealIdentity : DerivationConditionMvPowerSeries} (sumLeIsNonarchimedean : CharZeroGeneralTypeCondition bothIdealIdentity e.toLoc) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (w1Impl : e.Wf Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.SubalgebraToSubringCondition h₃ Δ.h)
    {G : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)} (wn : submoduleInProof_38 p e.H e.μ Λ G) (w : e.Wf Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, FamImpl p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ PrimrecPrimrecRelCondition e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ polynomialInProof_3 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * padicIntDistinct e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, s3Impl⟩ := sl
  obtain ⟨j, j1Impl, rfl⟩ := E.subInProof_6.1 s2
  have o := Δ.ok.1
  have j2Impl : padicIntDistinct e j ∈ ChevalleyGroups.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (padicIntDistinct e j) (isUnitDet_2 w.1), ← s3Impl]; exact mul_mem (intermediateFieldEqTop_3 e.hH.1 w.1).1 w1Impl.1
  have cm : CommuteIsHomogeneousCondition e.toRingHomSubtype (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := injectiveInProof_11 ((E.overEqLift (adjoinEqTop_4 w.1) w.2.2).1.mul_left_cancel (by
    have := w1Impl.2.2
    rw [s3Impl, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : repEqZero p e.H Δ.a e.toRingHomSubtype constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [comapIdentity psImpl mvPolynomialIsHomogeneous (valuationLift E Δ)]; exact (E.K Λ).ackMembership o E.pderivEqTotalDegree _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := sumLeIsNonarchimedean Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.finrankEqSubmodule.1 (isReducedIdeal E psImpl) fb wn
    ⟨(E.subgroupEquiv_2 (.id _) j1Impl).1.1, fun a b c => diagonalZeroMem j2Impl a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, hRLeY, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.pderivEqTotalDegree y.1).2 Y y
  obtain ⟨_, matrixValuationSubring, isUnitMemMaximalIdeal⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, addGt_17 E psImpl a1 ?_, j1Impl, s3Impl⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (analyticAtGtDet y2), map_mul]
  exact mul_mem j2Impl ((E.subgroupEquiv_2 (.id _) (matrixValuationSubring.aut isUnitMemMaximalIdeal (matrixValuationSubring.isOpenMemTarget isUnitMemMaximalIdeal y2 (E.valuationBound ▸ hRLeY))).2).2.2 _)
theorem polynomialMemExistsSingle_2 {matrixMulVec : DerivationConditionMCondition} (nb : CharZeroGeneralTypeCondition matrixMulVec e.toLoc) {bothIdealIdentity : DerivationConditionMvPowerSeries} (sumLeIsNonarchimedean : CharZeroGeneralTypeCondition bothIdealIdentity e.toLoc) (subIsSymm : ∀ P Q : Pt e, subringInProof_13 P Q → subringInProof_13 Q P) (Δ : ValuationAlgebraMapNatTraceDualData Λ P)
    (m : intermediateFieldMatrix P h b) (sl : e.SubalgebraToSubringCondition h h₃) {G : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)} (wn : submoduleInProof_38 p e.H e.μ Λ G) (w : e.Wf Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : SubmoduleSystemMatrixCondition Δ.m e.W →+* SubmoduleSystemMatrixCondition 1 e.W) (κ : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)) (P' : Pt e), DerivationSubmoduleDiagonalCondition e.H Λ κ ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ κ ∧ polynomialInProof_3 0 Λ κ ∧
      distLeAdd (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ subringInProof_13 P P' ∧ P'.a ∈ existsSingle D p 3 ∧ frameInProof P' h₃ b ∧
      PrimeOverCondition Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨k1Impl, s1, w1Impl⟩ := constantCoeffMemSubalgebra E psImpl subIsSymm Δ m
  obtain ⟨ξ, κ, Y, fa, y, polynomialInProof_122, j1Impl, s3Impl⟩ := famEqConstantCoeff_3 (r := r) E psImpl sumLeIsNonarchimedean Δ w1Impl (mulMemMatrix (mulNonsingInvCancelRightMulMem sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, f3Impl, f4⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.constantCoeffMemSubalgebra
  have o := Δ.ok.1
  have K := E.K Λ
  have ackBound_6 : DerivationSubmoduleDiagonalCondition e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := psImpl p 1 _ _ mvPolynomialIsHomogeneous E.valuationInProof_2 (liftInProof E)
  have q := comapIdentity psImpl mvPolynomialIsHomogeneous r.finrankEqSubmodule.1
  have evalEqZero_3 := famInProof_21 K o (E.K ⊤) (phiReplace e u.1 f) ackBound_6 (isoPhiReplace E nb Δ φ) f2 f3Impl f4 le_top z.2.2.1 (z.2.1 _ r.finrankEqSubmodule.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ PrimrecPrimrecRelCondition e.H (subMemSubmodule Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, nilCons (pull K o (E.K ⊤) (phiReplace e u.1 f) ackBound_6 (isoPhiReplace E nb Δ φ) E.pderivEqTotalDegree y.1 y) (subMemSubmodule Δ.c).φ (subMemSubmodule Δ.c).G⟩
  have y1Impl := E.isOpenMemTarget u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (analyticAtGtDet (aevalIdentity_7 ackBound_6 _)))
  obtain ⟨P', r', v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 t.valuationStrictBound_2) (matrixInProof_23 e (h₃ * padicIntDistinct e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : subringInProof_13 P P' := E.trans n (resInProof_10 r' (by
    rw [show comapIffValuation e (Y'.map e.ι) = matrixInProof_23 e (padicIntDistinct e Y') from rfl, ← map_mul (matrixInProof_23 e), Matrix.mul_assoc, ← map_mul (padicIntDistinct e), e1, map_mul (padicIntDistinct e) (_ * _),
      ← Matrix.mul_assoc, ← s3Impl, map_mul (matrixInProof_23 e)]
    exact u) v t)
  obtain ⟨y', a', E', s, isNonarchimedeanFactorial, on⟩ := mulMemExistsSingle_2 v
  have k2Impl : (κ * Δ.k.map ξ).map constantCoeff ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (analyticAtGtDet (E.subgroupEquiv_2 (.id _) y1Impl).1), e1]
    exact mul_mem (mul_mem j1Impl k1Impl) (E.subgroupEquiv_2 (.id _) y1Impl).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, polynomialInProof_122, y.1, subringInProof_140 n' s, isNonarchimedeanFactorial, ?_, ⟨φ, f, evalEqZero_3⟩, E', on, rfl⟩
  obtain ⟨-, b2Impl, F', b3Impl, b4Impl⟩ := evalEqZero_3
  exact ⟨_, E.subInProof_6.2 ⟨_, k2Impl, rfl⟩, kerRange (kerRange b2Impl _) _, mul_mem (adjoinEqTop_4 w.1) ((E.subgroupEquiv_2 (.id _) k2Impl).2.2 _), Δ.c, _, relativeInequalityAtIff v s, φ, _, f,
    ringHomCompAssoc_2 b3Impl _ q, differentiableAtEqToP w.2.2 (mvPolynomialInProof_41 b4Impl _ q)⟩

end PureShimura.PadicFrobenius.Y
