import P.MixedShimuraVarieties.LieAlgebraLifts.SubMembershipValuationPrimes
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative
import P.MixedShimuraVarieties.LieAlgebraLifts.ArithmeticAction
import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.D
open Matrix Module PureShimura PureShimura.L MixedShimura.L
open PureShimura.AdelicGaloisAction.arithmeticActionSubring (rangeInclusion rangeInclusionIdentity AlgebraicNumbersMatrixIntermediate LtImpl subgroupInProof toREqRangeInclusion derivationEqRangeInclusion cardIdentity_2 expSymIffCardIdentity)
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData MatrixMatrixCondition pNeEval ofRealIdentity derivationInProof toR CoreCondition numberFieldHeight submoduleInProof_3)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ambientImpl_2 (y : SubgroupZModSpanIdentityDerivation) : IsAlgClosedSubmoduleCondition := fun g D =>
  let ⟨DsImpl, ρ, π, s⟩ := y.spanIdentity_13 g
  let ⟨E, e, p⟩ := y.pd DsImpl D
  ⟨⟨D, DsImpl, E, ρ, π, e, s, p⟩, rfl⟩

theorem sumMemMap (a : SubmoduleFrameSubalgebraEmbGraphData) : SubMembershipIsFormCondition := by
  rintro g D _ π s
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  have i : Function.Injective (rangeInclusion ℝ b) := h.injectiveRangeInclusion
  have ex : ∀ U, D.Sub U → ∃ 𝔥 : SiegelModularVarieties.Lie g, MatrixMatrixCondition 𝔥 ∧ U = 𝔥.toSubmodule.comap (rangeInclusion ℚ b) := fun U u =>
    ⟨⟨U.map (rangeInclusion ℚ b), by rintro _ _ ⟨x, p, rfl⟩ ⟨x', p', rfl⟩; exact ⟨_, u x p x' p', h.colIdentity x x'⟩⟩,
      by rintro _ ⟨x, -, rfl⟩; exact h.castMatrix x, (Submodule.comap_map_eq_of_injective h.injectiveRangeInclusion U).symm⟩
  have sub : ∀ 𝔥 : SiegelModularVarieties.Lie g, D.Sub (𝔥.toSubmodule.comap (rangeInclusion ℚ b)) := fun 𝔥 x p x' p' => by
    show rangeInclusion ℚ b _ ∈ 𝔥
    rw [h.colIdentity]; exact 𝔥.lie_mem p p'
  have mp : ∀ 𝔥 : SiegelModularVarieties.Lie g, MatrixMatrixCondition 𝔥 → (submoduleInProof_2 (𝔥.toSubmodule.comap (rangeInclusion ℚ b))).map (rangeInclusion ℝ b) = SiegelModularVarieties.submoduleInProof_2 𝔥 := fun 𝔥 q => by
    rw [submoduleInProof_2, Submodule.map_span, Set.image_image]
    refine congrArg _ (Set.ext fun Y => ⟨?_, ?_⟩)
    · rintro ⟨x, p, rfl⟩; exact ⟨_, p, toREqRangeInclusion x⟩
    · rintro ⟨A, p, rfl⟩
      obtain ⟨x, rfl⟩ := h.rangeInclusionEqA (q A p)
      exact ⟨x, p, (toREqRangeInclusion x).symm⟩
  have m : ∀ 𝔥 : SiegelModularVarieties.Lie g, MatrixMatrixCondition 𝔥 → ∀ y, (2 : ℝ) • rangeInclusion ℝ b y ∈ SiegelModularVarieties.submoduleInProof_2 𝔥 ↔ y ∈ submoduleInProof_2 (𝔥.toSubmodule.comap (rangeInclusion ℚ b)) := fun 𝔥 q y => by
    rw [Submodule.smul_mem_iff _ two_ne_zero, ← mp 𝔥 q]
    exact ⟨fun ⟨z, p, e⟩ => i e ▸ p, fun p => ⟨y, p, rfl⟩⟩
  refine ⟨ex, fun τ t => ⟨?_, fun 𝔥 q => ⟨?_, Set.ext fun y => ⟨?_, fun u => ?_⟩, ?_⟩⟩⟩
  · obtain ⟨l, l'⟩ := (a.G.f.conjInProof_18 g).2.2.2.2 τ t
    refine le_antisymm (sInf_le ⟨sub _, (m _ l.2.1 _).1 (h.ofRealIdentity τ t ▸ l.2.2)⟩) ?_
    obtain ⟨-, u, v⟩ := subDep_2 (h.bij.1 t)
    obtain ⟨𝔥, q, e⟩ := ex _ u
    rw [e] at v ⊢
    exact Submodule.comap_mono (l' 𝔥 (h.ofRealIdentity τ t ▸ (m _ q _).2 v))
  · have e : ∀ x, ofRealIdentity τ * toR (rangeInclusion ℚ b x) - toR (rangeInclusion ℚ b x) * ofRealIdentity τ = (2 : ℝ) • rangeInclusion ℝ b (ad D.L ℝ (π τ) *ᵥ isAdicCompleteIdeal x) := fun x => by
      rw [h.colIdentity, toREqRangeInclusion, h.ofRealIdentity τ t, smul_sub, smul_mul_assoc, mul_smul_comm]
    refine ⟨fun n => ⟨h.bij.1 t, sub _, fun x p => (m _ q _).1 (e x ▸ n.2.2 _ p)⟩, fun n => ⟨t, q, fun A p => ?_⟩⟩
    obtain ⟨x, rfl⟩ := h.rangeInclusionEqA (q A p)
    exact e x ▸ (m _ q _).2 (n.2.2 x p)
  · rintro ⟨τ', u, rfl⟩
    exact ⟨h.bij.1 u.1, (m _ q _).1 (by rw [map_sub, smul_sub, ← h.ofRealIdentity τ t, ← h.ofRealIdentity τ' u.1]; exact u.2)⟩
  · obtain ⟨τ', t', rfl⟩ := h.bij.2.2 u.1
    exact ⟨τ', ⟨t', by rw [h.ofRealIdentity τ t, h.ofRealIdentity τ' t', ← smul_sub, ← map_sub]; exact (m _ q _).2 u.2⟩, rfl⟩
  · have j := (((a.G.f.coefficientNormInProof_4 g).1 τ t).1)
    have analyticAtGtPolynomial : ∀ w, rangeInclusion ℝ b w ∈ SiegelModularVarieties.normLeSingle τ ↔ w ∈ D.pp (π τ) := fun w => by
      show ofRealIdentity τ * rangeInclusion ℝ b w + rangeInclusion ℝ b w * ofRealIdentity τ = 0 ↔ _
      rw [h.ofRealIdentity τ t] at j ⊢
      refine ⟨fun k => ⟨-(ad D.L ℝ (π τ) *ᵥ w), i ?_⟩, ?_⟩
      · have k1Impl := congrArg (rangeInclusion ℝ b (π τ) * ·) k
        have k2Impl := congrArg (· * rangeInclusion ℝ b (π τ)) k
        have k3 := congrArg (· * rangeInclusion ℝ b w) j
        simp only [mulVecLin_apply, h.colIdentity, map_neg, mul_add, add_mul, mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, mul_zero, zero_mul, one_mul] at k1Impl k2Impl k3 ⊢
        linear_combination (norm := module) (3 / 2 : ℝ) • k1Impl - (1 / 2 : ℝ) • k2Impl - k3
      · rintro ⟨z, rfl⟩
        have k1Impl := congrArg (rangeInclusion ℝ b z * ·) j
        have k2Impl := congrArg (· * rangeInclusion ℝ b z) j
        simp only [mulVecLin_apply, h.colIdentity, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, one_mul, mul_one] at k1Impl k2Impl ⊢
        linear_combination (norm := module) (1 / 2 : ℝ) • k2Impl - (1 / 2 : ℝ) • k1Impl
    rw [SiegelModularVarieties.minpolyIdentity, Dt.minpolyIdentity, (Submodule.equivMapOfInjective _ i _).finrank_eq, ← mp 𝔥 q,
      show D.pp (π τ) = (SiegelModularVarieties.normLeSingle τ).comap (rangeInclusion ℝ b) from Submodule.ext fun w => (analyticAtGtPolynomial w).symm, Submodule.map_inf_eq_map_inf_comap]

section
variable {g r : ℕ} (a : SubmoduleFrameSubalgebraEmbGraphData)
theorem ofRealIdentity_8 {G : ℕ} (γ : submoduleAddSubmonoid G) {𝔩 𝔨 lieComap : SiegelModularVarieties.Lie G} (c : numberFieldHeight (derivationInProof γ.1) 𝔩 𝔨) (c' : numberFieldHeight (derivationInProof γ.1) 𝔩 lieComap) : 𝔨 = lieComap :=
  LieSubalgebra.ext _ _ fun A => (OptimalSubvarieties.derivationInProof_5 γ c A).trans (OptimalSubvarieties.derivationInProof_5 γ c' A).symm
theorem injectiveArithmeticAction {n : ℕ} (η : memPts n) : Function.Injective (arithmeticAction η) := fun u v e => by
  have := congrArg (idealIdentity ℝ η⁻¹ *ᵥ ·) (show idealIdentity ℝ η *ᵥ u = idealIdentity ℝ η *ᵥ v from e)
  simpa only [mulVec_mulVec, (idealIdentityIdentity η).2, one_mulVec] using this
theorem matrixEqArithmeticAction {n : ℕ} (η : memPts n) : (matrixInProof_4 (algebraMapIffMul η)).mulVec = arithmeticAction η := funext fun y =>
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
include a
theorem coeffMembershipEqDerivation {γ : submoduleAddSubmonoid (g + r)} (h : OptimalSubvarieties.baseVarInProof γ) {β : submoduleAddSubmonoid g} {v c} (e : derivationInProof γ.1 = OptimalSubvarieties.mulMembership (derivationInProof β.1) v c) :
    (∀ T ∈ OptimalSubvarieties.detEqUniv g r, OptimalSubvarieties.rankLeMinpoly (SiegelModularVarieties.arithmeticActionImpl γ.1 T) = SiegelModularVarieties.arithmeticActionImpl β.1 (OptimalSubvarieties.rankLeMinpoly T)) ∧
      ∀ A, OptimalSubvarieties.LowLieCondition A → OptimalSubvarieties.coeffMembership (derivationInProof γ.1 * A * (derivationInProof γ.1)⁻¹) = derivationInProof β.1 * OptimalSubvarieties.coeffMembership A * (derivationInProof β.1)⁻¹ := by
  obtain ⟨g1, -, g2⟩ := (a.l.extInProof_10 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.extInProof_8 g r
  have q := ((a.l.extInProof_10 g r).2.2.1 γ h).1
  obtain ⟨β', s, v', c', subIsSymm, e'⟩ := (g1 _).1 q
  obtain rfl : β' = derivationInProof β.1 := by rw [← (g2 _ s v' c').1, ← e', e, (g2 _ ((a.G.f.coeffX g).2.1 β).1 v c).1]
  refine ⟨fun T u => ?_, fun A u => ?_⟩
  · have k := (c2 (OptimalSubvarieties.rankLeMinpoly T) u.2 (OptimalSubvarieties.morGt T) _ (c1 T u).2.1).2.2.2.2 _ s v' c' subIsSymm
    rw [(c1 T u).1, ← e', ← (a.G.f.coeffX _).1, ← (a.G.f.coeffX _).1] at k
    rw [k]
    ext i j
    simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.mvPolynomialEqAeval]
  · obtain ⟨t, b, w, S, u', -, rfl⟩ := (aevalIff_7 a).1 u
    have d := SymplecticGroup.symplectic_det q.1
    rw [e'] at d ⊢
    rw [(g2 _ s v' c').2.2 t b w S u', mul_nonsing_inv_cancel_right _ _ d, coeffMembershipEqB a, coeffMembershipEqB a]
end
open SubmoduleFinAttributeCandData

theorem traceMemSpan (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (d : SubMembershipIsFormCondition) : BaseVarSubMembershipCondition := by
  rintro g r ⟨D, DsImpl, E, _, π, e, s, p⟩
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  obtain ⟨l1, l2Impl, -⟩ := y.lp DsImpl D E e p
  have hOutIdentity := a.G.f.coeffX
  have fa : ∀ (γ : submoduleAddSubmonoid (g + r)) (β : submoduleAddSubmonoid g) v c (u : memPts DsImpl.n) δ (η : memPts E.n), OptimalSubvarieties.baseVarInProof γ → derivationInProof γ.1 = OptimalSubvarieties.mulMembership (derivationInProof β.1) v c → subgroupInProof b β.1 u.1 →
      η.1 = AdelicGaloisAction.fromBlocksIdentity e u.1 δ.1 → ∀ T ∈ OptimalSubvarieties.detEqUniv g r, ∀ z, AdelicGaloisAction.degreeOfEqMinpoly e (π (OptimalSubvarieties.rankLeMinpoly (SiegelModularVarieties.arithmeticActionImpl γ.1 T))) (arithmeticAction δ z) = arithmeticAction η (AdelicGaloisAction.degreeOfEqMinpoly e (π (OptimalSubvarieties.rankLeMinpoly T)) z) :=
    fun γ β v c u δ η i q t k T m z => by rw [(coeffMembershipEqDerivation a i q).1 T m, h.arithmeticActionImpl hOutIdentity t (τ := OptimalSubvarieties.rankLeMinpoly T) m.2, AdelicGaloisAction.ShimuraDatumOperations.arithmeticActionIdentity_36 k]
  refine ⟨fun γ i δ o => ?_, fun η o => ?_⟩
  swap
  · obtain ⟨u, oneMemPow, δ, powBoundInProof, k⟩ := (l1 3 η dvd_rfl).1 o
    obtain ⟨β, t⟩ := h.xIdentity_6 hOutIdentity a.G.f.coefficientNormInProof_4 (((x.lv DsImpl 3).1 u).1 oneMemPow).1
    obtain ⟨γ, i, c, q, -⟩ := (a.l.extInProof_10 g r).2.2.2 β 0 0 isSymm_zero
    exact ⟨γ, i, δ, powBoundInProof, fun z m => fa γ β _ _ u δ η i q t k _ m.1 _⟩
  obtain ⟨-, β, v, c, q', q⟩ := (a.l.extInProof_10 g r).2.2.1 γ i
  obtain ⟨u, auImpl, t⟩ := h.existsIsAlgebraic hOutIdentity β
  obtain ⟨η, k⟩ := l2Impl u δ
  have hJTranspose_2 := (((x.lv D 3).1 δ).1 o).1
  have hJTranspose : PureShimura.ArithmeticActionCondition_2 E.L E.y₀ η := ⟨fun z => by
    obtain ⟨z, z', rfl⟩ := uIdentity_2 e z
    rw [k, surjectiveMulVecEq, p.1, p.1, AdelicGaloisAction.ShimuraDatumOperations.eIdentity_5, AdelicGaloisAction.ShimuraDatumOperations.eIdentity_5, auImpl.1, hJTranspose_2.1], Set.ext fun z => by
    constructor
    · rintro ⟨w, m, rfl⟩
      obtain ⟨w, w', rfl⟩ := uIdentity_2 e w
      rw [AdelicGaloisAction.ShimuraDatumOperations.arithmeticActionIdentity_36 k]
      exact (p.2.1 _ _).2 ⟨auImpl.2.le ⟨w, ((p.2.1 _ _).1 m).1, rfl⟩, hJTranspose_2.2.le ⟨w', ((p.2.1 _ _).1 m).2, rfl⟩⟩
    · intro m
      obtain ⟨z, z', rfl⟩ := uIdentity_2 e z
      obtain ⟨w, m1, rfl⟩ := auImpl.2.ge ((p.2.1 _ _).1 m).1
      obtain ⟨w', prodEqMul, rfl⟩ := hJTranspose_2.2.ge ((p.2.1 _ _).1 m).2
      exact ⟨_, (p.2.1 _ _).2 ⟨m1, prodEqMul⟩, AdelicGaloisAction.ShimuraDatumOperations.arithmeticActionIdentity_36 k⟩⟩
  have f := fa γ β _ _ u δ η i q t k
  refine ⟨η, hJTranspose, fun cg => (l1 3 η dvd_rfl).2 ⟨u, ((x.lv DsImpl 3).1 u).2 ⟨auImpl, expSymIffCardIdentity.2 ?_⟩, δ, o, k⟩,
    fun z m => ⟨⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l i m.1, hJTranspose_2.2.le ⟨_, m.2, rfl⟩⟩, f _ m.1 _⟩, fun l => ?_⟩
  · have t' := t.polynomialIdentity 3
    rw [q'] at t'
    rw [map_one]
    refine subgroupInProof.toPIdentity (h.injectiveRangeInclusion_2 three_pos) (mul_one 1) (fun z => ?_) .ackMembership
    rcases cg with cg | cg <;> simpa [SiegelModularVarieties.colIdentityMemValuationSubring.matrixIff.1 cg] using t' z
  obtain ⟨𝔩, cjImpl⟩ := OptimalSubvarieties.existsDerivation a.G γ l.1
  obtain ⟨t1, -, t2⟩ := OptimalSubvarieties.traceDivisibility a.G a.l i cjImpl
  refine ⟨(𝔩, l.2.map (algebraMapIffMul η).mulVecLin), cjImpl, rfl, fun N ⟨z1Impl, N', z2Impl, powMemAddSubmonoid⟩ => ⟨t1 N z1Impl, N', z2Impl, TorCondition.mulVecLinInProof hJTranspose powMemAddSubmonoid⟩, fun z n => ?_⟩
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := t2 z.1 n.1.1
  have L := fun U => x.mulVecLinArithmeticAction E E _ U (AdelicGaloisAction.degreeOfEqMinpoly e (π (OptimalSubvarieties.rankLeMinpoly z.1)) z.2) ((x.lv E 3).2 η hJTranspose)
  simp only [matrixEqArithmeticAction, ← f _ n.1.1] at L
  obtain ⟨m1, prodEqMul, -, maxLeMaxRightMap, -⟩ := L _ n.2
  refine ⟨⟨n1 n.1, m1⟩, fun w => ⟨n2Impl w.1, m1.1, m1.2.1, (submoduleIdentity_3 _).ge ⟨_, w.2.2.2, (congrFun (matrixEqArithmeticAction η) _).trans (f _ n.1.1 _).symm⟩⟩,
    Set.ext fun w => ⟨?_, fun m => ?_⟩, ?_, ?_⟩
  · rintro ⟨w, m, rfl⟩
    exact ⟨toNNRealSubmodule.le ⟨_, m.1, rfl⟩, prodEqMul.le ⟨_, m.2, (f _ m.1.1 _).symm⟩⟩
  · obtain ⟨T, w⟩ := w
    obtain ⟨T, oneMemPow, rfl⟩ := toNNRealSubmodule.ge m.1
    obtain ⟨w, -, rfl⟩ := hJTranspose_2.2.ge ((p.2.1 _ _).1 m.2.1).2
    obtain ⟨w', powBoundInProof, oneBound⟩ := prodEqMul.ge m.2
    obtain rfl := injectiveArithmeticAction η (oneBound.trans (f _ oneMemPow.1 _))
    exact ⟨(T, w), ⟨oneMemPow, powBoundInProof⟩, rfl⟩
  · have n' := n1 n.1
    have sβ := ((hOutIdentity g).2.1 β).1
    have hSymplecticGroupIdentity := SymplecticGroup.symplectic_det sβ
    have cp : numberFieldHeight (derivationInProof β.1) (natDegreeNeEval_2 l.1) (natDegreeNeEval_2 𝔩) := fun A => by
      rw [mulIff_16 a n.1.2.1, mulIff_16 a n'.2.1]
      refine ⟨?_, fun ⟨A', oneMemPow, powBoundInProof⟩ => ?_⟩
      · rintro ⟨A, oneMemPow, rfl⟩
        exact ⟨_, (cjImpl A).1 oneMemPow, (coeffMembershipEqDerivation a i q).2 A (n.1.2.1 A oneMemPow)⟩
      · have oneBound := (OptimalSubvarieties.derivationInProof_5 γ cjImpl A').1 oneMemPow
        have derivationMk_3 := SymplecticGroup.symplectic_det ((hOutIdentity _).2.1 γ).1
        have := (coeffMembershipEqDerivation a i q).2 _ (n.1.2.1 _ oneBound)
        rw [OptimalSubvarieties.mulEqOne_9, nonsing_inv_nonsing_inv _ derivationMk_3] at oneBound this
        rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ derivationMk_3, mul_nonsing_inv_cancel_right _ _ derivationMk_3, powBoundInProof] at this
        refine ⟨_, oneBound, ?_⟩
        have := congrArg (fun X => (derivationInProof β.1)⁻¹ * (X * derivationInProof β.1)) this
        simpa only [nonsing_inv_mul_cancel_right _ _ hSymplecticGroupIdentity, nonsing_inv_mul_cancel_left _ _ hSymplecticGroupIdentity] using this.symm
    have e1 := (((a.G.f.coeffX_6 g _ sβ).2.2 _ _ cp).2.2 (OptimalSubvarieties.rankLeMinpoly z.1) n.1.1.2).2.2.2.2
    rw [← (hOutIdentity g).1, ← (coeffMembershipEqDerivation a i q).1 _ n.1.1] at e1
    have e2 := (normalizerBound_2 a n.1).2.1
    have e3Impl := (normalizerBound_2 a n').2.1
    have e4 := (L _ (filterEqY a d n).1).2.2.1
    rw [minpolyIdentityIdentity a n.1.2.1, minpolyIdentityIdentity a (by exact n'.2.1)]
    refine congrArg₂ _ (show OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ nonnegativeInProof g r) (SiegelModularVarieties.arithmeticActionImpl γ.1 z.1) = _ by omega) (Eq.trans (congrArg (E.minpolyIdentity · _) ?_) e4)
    rw [natDegreeEqQ, natDegreeEqQ, Submodule.map_inf_eq_map_inf_comap]
    refine congrArg (fun V => Submodule.map _ (_ ⊓ V)) (Submodule.ext fun w => ?_)
    obtain ⟨w, w', rfl⟩ := uIdentity_2 e w
    show rangeInclusion ℚ b ((algebraMapIffMul η *ᵥ AdelicGaloisAction.degreeOfEqMinpoly e w w') ∘ (e ∘ .inl)) ∈ natDegreeNeEval_2 𝔩 ↔ rangeInclusion ℚ b (AdelicGaloisAction.degreeOfEqMinpoly e w w' ∘ (e ∘ .inl)) ∈ natDegreeNeEval_2 l.1
    rw [algebraMapIffMul, k, AdelicGaloisAction.ShimuraDatumOperations.castIdentity_5 _ Int.cast_zero, surjectiveMulVecEq, inlEqA, inlEqA, cp,
      show derivationInProof β.1 * _ = _ * derivationInProof β.1 from t.map (Int.castRingHom ℚ) w, mul_nonsing_inv_cancel_right _ _ hSymplecticGroupIdentity]
    rfl
  · rintro 𝔲 rfl
    exact Prod.ext (ofRealIdentity_8 γ cjImpl (OptimalSubvarieties.derivationLie a.G a.l i 𝔲 n.1.1)) maxLeMaxRightMap.symm

theorem existsMatrixSurjective (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → submoduleInProof_3 c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → submoduleInProof_3 c' R χ := by
  have k1Impl : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  refine ⟨c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1)), by positivity, fun f Q R χ s ⟨w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ e => ?_⟩
  have p : ∀ i, 0 < χ i := s.forall.2 w2Impl
  refine ⟨mvPolynomialIdentity_4 fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, w1Impl, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ submoduleExpSym a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (submoduleInProof_20 (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le k1Impl) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem singleIdentity_8 {n : ℕ} (P Q : FlipCondition n ℝ) (u v : MatrixMvPolynomialCondition n ℝ) : u ⬝ᵥ (Pᵀ * Q * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ Q *ᵥ P *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem traceIdentity_2 (D : Dt) (y u v : MatrixMvPolynomialCondition D.n ℝ) : u ⬝ᵥ D.summableGtExp y *ᵥ v =
    -(ad D.L ℝ u * ad D.L ℝ v).trace - 2 * (ad D.L ℝ u * ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)).trace := by
  rw [← traceIdentity, ← traceIdentity, Dt.summableGtExp, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_add']
theorem existsMemPtsSubgroupZMod (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : AdelicGaloisAction.SubgroupZModCondition_2 e) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧
    ∀ P P' (η : memPts E.n) y y', η.1 = AdelicGaloisAction.fromBlocksIdentity e P.1 P'.1 → D.KillingFormToSubmoduleCondition P c y → D'.KillingFormToSubmoduleCondition P' c y' → E.KillingFormToSubmoduleCondition η c' (AdelicGaloisAction.degreeOfEqMinpoly e y y') := by
  obtain ⟨c', p, k⟩ := existsMatrixSurjective (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine ⟨c', p, fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, AdelicGaloisAction.degreeOfEqMinpoly e χ χ', k e _ _ _ e.surjective
    ((funext elimIdentity_16 : AdelicGaloisAction.degreeOfEqMinpoly e χ χ' ∘ e = _).symm ▸ ((s3Impl _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩⟩
  obtain ⟨u, u', rfl⟩ := uIdentity_2 e u
  obtain ⟨v, v', rfl⟩ := uIdentity_2 e v
  have t : ∀ (A : FlipCondition D.n ℝ) B, (AdelicGaloisAction.fromBlocksIdentity e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, fromBlocksIdentity_6]
  rw [(funext elimIdentity_16 : AdelicGaloisAction.degreeOfEqMinpoly e u u' ∘ e = _), (funext elimIdentity_16 : AdelicGaloisAction.degreeOfEqMinpoly e v v' ∘ e = _), fromBlocks_mulVec, singleIdentity_8, q,
    AdelicGaloisAction.ShimuraDatumOperations.castIdentity_5 _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, singleIdentity_8, traceIdentity_2, h.1, surjectiveMulVecEq,
    AdelicGaloisAction.ShimuraDatumOperations.eIdentity_5, t]
  ring
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem trdegIdentity (F : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) : LinearMap.trace ℝ _ F = ∑ p, ∑ q, F (single p q 1) p q := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis ℝ κ κ), trace, Fintype.sum_prod_type]
  simp only [diag, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis]
theorem mvPolynomialPolynomial_3 (A B : Matrix κ κ ℝ) (i j p q) : (A * (single i j (1 : ℝ) * B)) p q = A p i * B j q := by
  simp [mul_apply, single, ite_and]
omit [DecidableEq κ] in
theorem kroneckerMapEqTrace (S S' Q : Matrix κ κ ℝ) :
    (fun p : κ × κ => S p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = (Sᵀ * (Q * S' * Qᵀ)).trace := by
  rw [show kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = fun p => (Q * S' * Qᵀ) p.1 p.2 from funext fun p => by
    simp only [mulVec, dotProduct, mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, kroneckerMap_apply, transpose_apply,
      mul_right_comm], dotProduct, Fintype.sum_prod_type_right]
  rfl
end
section
variable {g n : ℕ} {L : LieLattice n} {b : Fin n → matrixSymplecticGroup g ℤ}
theorem mulIdentity_794 {R : Type} [CommRing R] {A : matrixSymplecticGroup g R} (h : SubringIsHomogeneousOneData A) : Aᵀ = J (Fin g) R * A * J (Fin g) R := by
  have j := J_squared (Fin g) R
  unfold SubringIsHomogeneousOneData at h
  have := congrArg (· * J (Fin g) R) h
  simp only [add_mul, mul_assoc, j, mul_neg, mul_one, zero_mul] at this
  rw [mul_assoc, neg_add_eq_zero.1 this]
theorem traceEqRangeInclusion (h : LtImpl L b) (u v : MatrixMvPolynomialCondition n ℝ) : (ad L ℝ u * ad L ℝ v).trace = (2 * g + 2) * (rangeInclusion ℝ b u * rangeInclusion ℝ b v).trace := by
  obtain ⟨l, hl⟩ := (rangeInclusion ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.injectiveRangeInclusion)
  have j := J_squared (Fin g) ℝ
  have j' : ∀ X : matrixSymplecticGroup g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, j, neg_one_mul]
  let pj : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := (2 : ℝ)⁻¹ • (LinearMap.id + LinearMap.mulLeft ℝ (J (Fin g) ℝ) ∘ₗ
    LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  have p : ∀ X, pj X = (2 : ℝ)⁻¹ • (X + J (Fin g) ℝ * (Xᵀ * J (Fin g) ℝ)) := fun _ => rfl
  have p1 : ∀ x, l (pj (rangeInclusion ℝ b x)) = x := fun x => by
    rw [p, mulIdentity_794 (h.castMatrix x), mul_assoc, mul_assoc, j', j, mul_neg, neg_neg, mul_one, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
    exact LinearMap.congr_fun hl x
  have p2 : ∀ X, rangeInclusion ℝ b (l (pj X)) = pj X := fun X => by
    obtain ⟨x, e⟩ := h.rangeInclusionEqA (A := pj X) (by
      simp only [SubringIsHomogeneousOneData, p, transpose_smul, transpose_add, transpose_mul, J_transpose, transpose_transpose, smul_mul_assoc, mul_smul_comm,
        add_mul, mul_add, mul_assoc, j', j, neg_mul, mul_neg, mul_one, neg_neg]
      module)
    rw [← e]; exact congrArg _ (LinearMap.congr_fun hl x)
  have e : toLin' (ad L ℝ u * ad L ℝ v) = (toLin' (ad L ℝ u * ad L ℝ v) ∘ₗ l ∘ₗ pj) ∘ₗ rangeInclusion ℝ b := LinearMap.ext fun x => congrArg _ (p1 x).symm
  have tA := mulIdentity_794 (h.castMatrix u)
  have tB := mulIdentity_794 (h.castMatrix v)
  have z : (rangeInclusion ℝ b u).trace = 0 := by
    have := trace_transpose (rangeInclusion ℝ b u)
    rw [tA, trace_mul_comm, j', trace_neg] at this
    linarith
  rw [← trace_toLin'_eq, e, LinearMap.trace_comp_comm', trdegIdentity]
  simp only [LinearMap.comp_apply, toLin'_apply, ← mulVec_mulVec, h.colIdentity, p2]
  generalize rangeInclusion ℝ b u = A at *
  generalize rangeInclusion ℝ b v = B at *
  have t1 : ∀ A B : matrixSymplecticGroup g ℝ, ∑ p : idealMvPowerSeries_2 g, ∑ q : idealMvPowerSeries_2 g, (A * (single p q (1 : ℝ) * B)) p q = A.trace * B.trace := fun A B => by
    simp only [mvPolynomialPolynomial_3, trace, diag, Finset.sum_mul_sum]
  have t2 : ∀ A B : matrixSymplecticGroup g ℝ, ∑ p : idealMvPowerSeries_2 g, ∑ q : idealMvPowerSeries_2 g, (A * (single q p (1 : ℝ) * B)) p q = (A * Bᵀ).trace := fun A B => by
    simp only [mvPolynomialPolynomial_3]; rfl
  have k : ∀ X, A * (B * pj X - pj X * B) - (B * pj X - pj X * B) * A = (2 : ℝ)⁻¹ • (A * B * (X * 1) - A * (X * B) - B * (X * A) +
      1 * (X * (B * A)) + (A * B * J _ ℝ * (Xᵀ * J _ ℝ) - A * J _ ℝ * (Xᵀ * (J _ ℝ * B)) - B * J _ ℝ * (Xᵀ * (J _ ℝ * A)) +
        J _ ℝ * (Xᵀ * (J _ ℝ * B * A)))) := fun X => by
    simp only [p, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
    module
  simp only [k]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, transpose_single, t1, t2, z]
  simp only [transpose_mul, J_transpose, tA, tB, mul_assoc, j', j, neg_mul, mul_neg, neg_neg, mul_one, trace_neg, trace_mul_comm B A,
    trace_one, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring
theorem rangeInclusionIdentity_3 (h : LtImpl L b) : ∃ (f : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → Fin n) (P : memPts n), f.Surjective ∧ (∀ χ : idealMvPowerSeries_2 g → ℝ, ∃ χ' : Fin n → ℝ,
    χ' ∘ f = fun p => χ p.1 * χ p.2) ∧ ∀ m, rangeInclusion ℝ b (P.1.map Int.cast *ᵥ m) * J (Fin g) ℝ = of fun p q => m (f (p, q)) := by
  have j := J_squared (Fin g) ℤ
  have subIsSymm : ∀ i, (b i * J (Fin g) ℤ)ᵀ = b i * J (Fin g) ℤ := fun i => by
    rw [transpose_mul, J_transpose, mulIdentity_794 (h.sp i), ← mul_assoc, ← mul_assoc, neg_mul, j, neg_neg, one_mul]
  let B : Matrix (Sym2 (idealMvPowerSeries_2 g)) (Fin n) ℤ := of fun k i => Sym2.lift ⟨b i * J (Fin g) ℤ, fun p q => congrFun₂ (subIsSymm i) q p⟩ k
  have hB : ∀ (R : Type) [CommRing R] x p q, (B.map Int.cast *ᵥ x) s(p, q) = (rangeInclusion R b x * J (Fin g) R) p q := fun R _ x p q => by
    have e : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by ext (i | i) (j | j) <;> simp [J, one_apply]
    rw [AdelicGaloisAction.arithmeticActionSubring.rangeInclusionCast, Finset.sum_mul, Matrix.sum_apply, ← e, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_comm]
    exact congrArg (x i * ·) (congrFun₂ (Matrix.map_mul (L := b i) (M := J (Fin g) ℤ) (f := Int.castRingHom R)) p q)
  have ex : ∀ k : Sym2 (idealMvPowerSeries_2 g), ∃ c, B *ᵥ c = Pi.single k 1 := fun k => by
    obtain ⟨S, s, e⟩ : ∃ S : matrixSymplecticGroup g ℤ, Sᵀ = S ∧ ∀ p q, S p q = (Pi.single k 1 : _ → ℤ) s(p, q) :=
      ⟨of fun p q => (Pi.single k 1 : _ → ℤ) s(p, q), Matrix.ext fun p q => congrArg (Pi.single k 1 : _ → ℤ) Sym2.eq_swap, fun _ _ => rfl⟩
    obtain ⟨c, hc⟩ := h.surjectiveMulVec (-(S * J (Fin g) ℤ)) (by simp [SubringIsHomogeneousOneData, s, J_transpose, mul_assoc])
    refine ⟨c, funext (Sym2.ind fun p q => (hB ℤ c p q).trans ?_)⟩
    rw [hc, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one, e]
  choose c hc using ex
  have toAffinePoint : B * (of fun i k => c k i) = 1 := Matrix.ext fun k k' => (congrFun (hc k') k).trans (by rw [Pi.single_apply, one_apply])
  have cbImpl : (of fun i k => c k i) * B = 1 := AdelicGaloisAction.arithmeticActionSubring.normIdentity_5 fun x => h.inj (AdelicGaloisAction.arithmeticActionSubring.overEqLift (w' := -J (Fin g) ℤ) (by rw [mul_neg, j, neg_neg])
    (Matrix.ext fun p q => by
      rw [← hB, ← hB]
      show (B *ᵥ _) _ = (B *ᵥ _) _
      rw [mulVec_mulVec, ← Matrix.mul_assoc, toAffinePoint, Matrix.one_mul, one_mulVec]))
  generalize (of fun i k => c k i) = C at toAffinePoint cbImpl
  let e := indexEquivOfInv cbImpl toAffinePoint
  refine ⟨fun p => e.symm s(p.1, p.2), ⟨C.submatrix id e, B.submatrix e id, by rw [submatrix_mul_equiv, cbImpl, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, toAffinePoint, submatrix_one_equiv]⟩,
    e.symm.surjective.forall.2 (Sym2.ind fun p q => ⟨(p, q), rfl⟩),
    fun χ => ⟨fun i => Sym2.lift ⟨fun p q => χ p * χ q, fun _ _ => mul_comm _ _⟩ (e i), funext fun p => by simp⟩,
    fun m => Matrix.ext fun p q => ?_⟩
  have : B.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) = 1 :=
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [toAffinePoint]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
  rw [← hB, Units.val_mk, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_id, mulVec_mulVec, this, one_mulVec]
  rfl
end
theorem existsMemPts (a : SubmoduleFrameSubalgebraEmbGraphData) {g : ℕ} {D : Dt} {b : Fin D.n → matrixSymplecticGroup g ℤ} {π} (h : AlgebraicNumbersMatrixIntermediate D b π) {c : ℝ} (hc : 0 < c) :
    ∃ (c' : ℝ) (P : memPts D.n), 0 < c' ∧ ∀ τ, SiegelModularVarieties.MatrixIsSymmHermiteHermiteData c τ → D.KillingFormToSubmoduleCondition P c' (π τ) := by
  obtain ⟨c₁, p₁, k₁⟩ := a.G.f.mvPolynomialInProof_589 g c hc
  obtain ⟨c₂, p₂, k₂⟩ := existsMatrixSurjective (Fin D.n) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := rangeInclusionIdentity_3 h.toLtImpl
  refine ⟨c₂, P, p₂, fun τ t => ⟨h.bij.1 t.1, ?_⟩⟩
  have w := (k₁ τ t).1
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.conjInProof_19 _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.coefficientNormInProof_4 g).1 τ t.1).1)
  have j' : ∀ X : matrixSymplecticGroup g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [singleIdentity_8, traceIdentity_2, traceEqRangeInclusion h.toLtImpl, traceEqRangeInclusion h.toLtImpl, h.colIdentity, h.colIdentity, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from kroneckerMapEqTrace (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, mulIdentity_794 (h.castMatrix _), J_transpose, SiegelModularVarieties.matrixInProof_17, h.ofRealIdentity τ t.1]
  rw [h.ofRealIdentity τ t.1] at j
  generalize rangeInclusion ℝ b (π τ) = Y at *
  generalize rangeInclusion ℝ b (_ *ᵥ u) = A
  generalize rangeInclusion ℝ b (_ *ᵥ v) = B
  have k1Impl := congrArg (fun X => (A * (X * B)).trace) j
  have k2Impl := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at k1Impl k2Impl ⊢
  linear_combination (-(g : ℝ) - 1) * (k1Impl + k2Impl)

theorem hcMulLeMulOfNonnegRight (a : SubmoduleFrameSubalgebraEmbGraphData) {D : Dt} {P c c' z} (u : 0 < c') (v : c' ≤ c) : D.KillingFormToSubmoduleCondition P c z → D.KillingFormToSubmoduleCondition P c' z := fun ⟨m, χ, w⟩ =>
  ⟨m, χ, (a.G.f.conjInProof_19 _ Unit _ _ χ (u.trans_le v) w).1 _ u v⟩
theorem submoduleCondition_62 (a : SubmoduleFrameSubalgebraEmbGraphData) {g r : ℕ} {c c' : ℝ} {T : Pt (g + r)} (u : 0 < c') (v : c' ≤ c) (h : OptimalSubvarieties.MorGtSubmoduleCondition c T) : OptimalSubvarieties.MorGtSubmoduleCondition c' T :=
  ⟨h.1, (a.G.f.submoduleCondition_5 g).2.1 _ _ _ u v h.2.1, h.2.2⟩

theorem conjInProof_23 (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) : SubgroupZModMemPtsCondition_2 := fun D D' E e h P P' _ hc =>
  let ⟨η, k⟩ := (y.lp D D' E e h).2.1 P P'
  let ⟨c', p, q⟩ := existsMemPtsSubgroupZMod a.G.f.conjInProof_19 h hc
  ⟨η, c', p, fun z z' => q P P' η z z' k⟩

theorem ltMinMin (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) : MemPtsSubgroupZModCondition := by
  rintro g r ⟨D, DsImpl, E, _, π, e, s, p⟩ P c hc
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  obtain ⟨c₁, P₁, p₁, k₁⟩ := existsMemPts a h hc
  obtain ⟨η, c₂, p₂, k₂⟩ := conjInProof_23 a y DsImpl D E e p P₁ P _ (lt_min p₁ hc)
  obtain ⟨𝒞, f, k₃⟩ := x.existsSubmoduleDual D P c hc
  refine ⟨min c c₂, Prod.mk η '' 𝒞, lt_min hc p₂, f.image _, fun z m q => ?_⟩
  obtain ⟨t, u, v⟩ := k₃ _ q
  exact ⟨(η, t), ⟨t, u, rfl⟩, submoduleCondition_62 a (lt_min hc p₂) (min_le_left _ _) m, v, hcMulLeMulOfNonnegRight a (lt_min hc p₂) (min_le_right _ _)
    (k₂ _ _ (hcMulLeMulOfNonnegRight a (lt_min p₁ hc) (min_le_left _ _) (k₁ _ m.2.1)) (hcMulLeMulOfNonnegRight a (lt_min p₁ hc) (min_le_right _ _) q))⟩

theorem expIdentity_23 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) : MemPtsBaseVarCondition := fun g r B => by
  obtain ⟨c₀, p₀, k₀⟩ := a.G.red g
  obtain ⟨c₂, PP, p₂, k₂⟩ := x.red B.D
  have p := lt_min p₀ p₂
  choose c F p' f k using fun P => ltMinMin a x y g r B P _ p
  obtain ⟨c', p₃, k₃⟩ : ∃ c' : ℝ, 0 < c' ∧ ∀ P ∈ PP, c' ≤ c P := PP.eq_empty_or_nonempty.elim
    (fun e => ⟨1, one_pos, by simp [e]⟩) fun e => let ⟨P, _, u⟩ := PP.exists_min_image c e; ⟨c P, p' P, u⟩
  refine ⟨c', ⋃ P ∈ PP, F P, p₃, PP.finite_toSet.biUnion fun P _ => f P, fun z m => ?_⟩
  obtain ⟨γ, i, m'⟩ := (a.l.extInProof_8 g r).2.2.2.2.2.2 c₀ k₀ _ m.1
  obtain ⟨δ, o, P, o', q⟩ := k₂ _ m.2
  obtain ⟨t, u, v1, v2, v3⟩ := k P (valuationStrictBound γ δ z) (submoduleCondition_62 a p (min_le_left _ _) m') (hcMulLeMulOfNonnegRight a p (min_le_right _ _) q)
  exact ⟨γ, i, δ, o, t, Set.mem_biUnion o' u, submoduleCondition_62 a p₃ (k₃ P o') v1, v2, hcMulLeMulOfNonnegRight a p₃ (k₃ P o') v3⟩
end MixedShimura.D
