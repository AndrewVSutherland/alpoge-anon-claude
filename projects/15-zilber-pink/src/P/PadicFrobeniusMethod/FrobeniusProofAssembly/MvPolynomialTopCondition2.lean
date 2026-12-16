import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Module
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialTopCondition4
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubalgebraBound2
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.TopConditionCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix Dt K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (MvPolynomialIsHomogeneousCondition)
open Lie (IsUnitCondition)
open SubgroupZModCondition (subringInProof isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2)
variable {D : Dt} {p d M N : ℕ} {α : FlipCondition D.n ℚ} {a b k τ τ' : FlipCondition D.n (expAevalIdentity p)} {q q' : primesSubringMonomial p} {r : ℝ}
def MvPolynomialTopCondition_124 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} _ _ => MatrixCoprimeCondition D p
theorem mulMemSubmonoid_3 (arithmeticActionIdentity_3 : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) {C : D.BaseBaseIsAlgebraicYData} (g : subgroupInProof_12 D C) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 D).depGt ((PureShimuraBounds.Y.subringInProof_5 C).depGt (PureShimuraBounds.Y.subringInProof_5 g))) (PureShimuraBounds.Y.mvPolynomialInProof_3 4) PureShimuraBounds.Y.subringInProof_5 fun N => 0 < N ∧ ∀ (p : ℕ) (q : primesSubringMonomial p),
    (∀ a, IsUnitCondition D.L a → a ^ N ∈ submonoidInProof_10 D q) ∧ ∃ cl : FlipCondition D.n (expAevalIdentity p) → Fin N, ∀ a b, IsUnitCondition D.L a → IsUnitCondition D.L b → cl a = cl b → a * b⁻¹ ∈ submonoidInProof_10 D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.derivationEqTop
  rw [← hP] at e
  obtain ⟨N, inlInr_2, h1, cl, h2⟩ := topEquivFin _ _ _ σ
  refine ⟨N, inlInr_2, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := aevalIdentity_3 (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : FlipCondition D.n (expAevalIdentity p) →+* FlipCondition D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(cjImpl P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, IsUnitCondition D.L a → IsUnitCondition g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (mapMatrixInProof χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ ChevalleyGroups.G g.H₀ ⊤ ⊤ → a ∈ submonoidInProof_10 D q := fun a h => let ⟨_, m, k⟩ := mulIdentity_110 P.mul_inv e (subalgebraBound_13 arithmeticActionIdentity_3 σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k
variable [Fact p.Prime]
theorem mulIdentity_412 (topEquivFin : SubalgebraStdCondition) {C : D.BaseBaseIsAlgebraicYData} (e : padicAlgCl D C p) (h : idealEqFinrank α ∈ U D.L ℂ) {c : matrixInProof_3.EtaleCoordinates e.w C e.s M} {x y E} (on : c.subringInProof_3 x y E) :
    ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), E * idealEqFinrank α = g * E := by
  have g2 : U e.s.L ℂ ≤ ChevalleyGroups.G e.H ⊤ ⊤ := e.hH.2.1 ▸ subalgebraBound_5 topEquivFin e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := bijectiveKer (L.detNeZero D.mem) (e.hH.2.1 ▸ e.hH.1.isKillingDistinct) f1 f2
  exact (mulIdentity_110 s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
variable (h3 : 3 < p)
include h3
omit h3 in
theorem threePosMatrixMembership : MvPolynomialTopCondition_98 := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, kMemExistsSingle h3 (matrixMembership_2 g), fun M m _ => matrixInProof_338 mvPolynomialIsHomogeneous (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := existsThreePosDvdRfl_2 e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, b1Impl, b2Impl⟩ := existsExistsSingleSubfield h3 e m
    refine ⟨a * b, mulMemExistsSingle a1 b1Impl, fun M m c => normIff_2.2 fun q => PosLinMonLinData.trans ?_ ((normIff_2.1 (a2 M m c) q).coeffMemW
      (normIff_2.1 (b2Impl M m c) q) (norm_nonneg _) (matrixInProof_126 _) (existsSingleNormNonneg b1Impl))⟩
    have := (normIff_2.1 (matrixInProof_338 mvPolynomialIsHomogeneous (L.expSym_8 (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, mulIdentity_7, matrixIdentity_17] at this⟩
variable (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : DetMatrixCondition_3)
include matrixMvPolynomial arithmeticActionIdentity_3
theorem aMemSubmonoid_2 (h : a ∈ subgroupZMod D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : PosLinMonLinData q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ submonoidInProof_10 D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine gMembership_21 matrixMvPolynomial arithmeticActionIdentity_3 (L.detNeZero D.mem) (mapMatrixInProof_2 (ψ q) (mapMatrixSubringMonomial h3 h)) (pow_nonneg (valuePos_20 q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (valuePos_20 q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (valuationIdentity_7 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem kMemSubmonoid_2 (h : k ∈ existsSingle D p 3) : k ∈ submonoidInProof_10 D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  aMemSubmonoid_2 h3 matrixMvPolynomial arithmeticActionIdentity_3 h.1 (j := 1) one_lt_two (by rw [pow_one]; exact normIff_2.1 h.2.1 _)
theorem kMemSubmonoid_3 (h : k ∈ submoduleResidueField D p) : k ∈ submonoidInProof_10 D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (isRelPrimeBind mvPolynomialIsHomogeneous q 2)
  have := mul_mem (submoduleIff_12.2 (submoduleIff_12.1 (kMemSubmonoid_2 h3 matrixMvPolynomial arithmeticActionIdentity_3 (kMemExistsSingle h3 (matrixMembership_2 g))))) (aMemSubmonoid_2 h3 matrixMvPolynomial arithmeticActionIdentity_3 (q := q) (j := 2)
    (mulMemSubgroupZMod (matrixMemSubgroupZMod (addIff (subMembershipAddIff g))) (kMemSubgroupZMod h)) (by have := q.1.2.two_le; omega) (by
      rw [← matrixEqOne_8 (subMembershipAddIff g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, invEqRightInvMemPtsEq, ← one_mul ‖_‖]
      exact (matrixInProof_127 _).mul (normIff_2.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, matrixEqOne_13 (subMembershipAddIff g), one_mul] at this
theorem kMemSubmonoid_4 (h : k ∈ existsSingle D p 3) : k ∈ submonoidInProof_10 D q := by
  have := kMemSubmonoid_2 h3 matrixMvPolynomial arithmeticActionIdentity_3 h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (submoduleIff_12.2 (submoduleIff_12.1 (aMemSubmonoid_3 (kMemSubmonoid_3 h3 matrixMvPolynomial arithmeticActionIdentity_3 h2) this))) (kMemSubmonoid_3 h3 matrixMvPolynomial arithmeticActionIdentity_3 h2)
theorem subgroupZModIff_5 (topEquivFin : SubalgebraStdCondition) (notBallCountable : E.SubfieldExplicitInequalities D) {C : D.BaseBaseIsAlgebraicYData} (e : padicAlgCl D C p) (q : primesSubringMonomial p) : a ∈ e.subfieldOneMem ↔ a ∈ subgroupZMod D p ∧ a ∈ submonoidInProof_10 D q := by
  have hk : (isKillingDistinct e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.isKillingDistinct
  have g1 : ChevalleyGroups.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ subalgebraBound_13 arithmeticActionIdentity_3 e.hH.1
  constructor
  · rintro ⟨d, α, k, k1Impl, a1, rfl, h⟩
    refine ⟨mulMemSubgroupZMod (matrixMemSubgroupZMod a1) k1Impl.1, mul_mem (submoduleIff_12.2 ?_) (kMemSubmonoid_4 h3 matrixMvPolynomial arithmeticActionIdentity_3 k1Impl)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.oneLtLog.idealIdentity_2.2
    obtain ⟨c, m, x, E, on⟩ := e.matrixInProof_50.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, f3Impl, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, s3Impl⟩ := bijectiveKer (L.detNeZero D.mem) hk f1 f2
    have s4Impl : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [s3Impl, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := mulIdentity_489 (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (s3Impl x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← powIdentity_65 (s4Impl x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, s4Impl x⟩) (g1 m')
    have c1 : S * E ∈ prodGt D.L ℂ := mvPolynomialIff_2.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact matrixMembership_14 notBallCountable (specCommRingCat_9 := 1 - S * E) (fun x => (f3Impl _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, mulIdentity_274 c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, k1Impl⟩, h⟩
    exact ⟨d, α, k, kMemExistsSingle h3 k1Impl, a1, rfl, fun _ _ _ _ _ => mulIdentity_412 topEquivFin e (submoduleIff_12.1 (aMemSubmonoid_3 (kMemSubmonoid_3 h3 matrixMvPolynomial arithmeticActionIdentity_3 k1Impl) h))⟩
omit h3
theorem mvPolynomialTop_23 (topEquivFin : SubalgebraStdCondition) : SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 7)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ d α, DenEqvCondition D D d α → matrixInProof_10 p α ∈ existsSingle D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.subringInProof_3 x y E →
    ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), E * idealEqFinrank α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => mulIdentity_412 topEquivFin e (submoduleIff_12.1 (kMemSubmonoid_2 h3 matrixMvPolynomial arithmeticActionIdentity_3 m))⟩
theorem submoduleIffSubmoduleSubgroup (topEquivFin : SubalgebraStdCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : MvPolynomialTopCondition_21 := fun D _ g s => by
  obtain ⟨N, inlInr_2, h⟩ := mulMemSubmonoid_3 arithmeticActionIdentity_3 topEquivFin g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => subgroupZModIff_5 (a := a) h3 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin (derivationEqTop D _ s g.factorialBound).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨mapMatrixSubringMonomial h3 m, (k (mvPolynomialEqMul p).some _).2 ⟨powMemSubgroupZMod m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (mapMatrixSubringMonomial h3 m)) 3⟩⟩⟩
theorem memFactorialBound_2 (topEquivFin : SubalgebraStdCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (derivationCondition_2 : E.DerivationCondition) (factorialBoundRel : MvPolynomialTopCondition_124) : MvPolynomialTopCondition_7 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := arithmeticActionIdentity_3 _ D.L (L.detNeZero D.mem)
  obtain ⟨c', -, factorialBoundRel⟩ := factorialBoundRel D C g s
  have notBallCountable := (derivationEqTop D _ s g.factorialBound).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => subgroupZModIff_5 (a := a) h3 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin notBallCountable e q
  obtain ⟨q⟩ := mvPolynomialEqMul p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => existsExistsSingleSubfield h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨kMemSubgroupZMod powZeroTransLeMem, fun a m => ⟨(mapMatrixSubringMonomial h3 m).1, (mulEqSubgroupZMod h3 m).2, fun _ => mulMemSubgroupZMod m⟩⟩
    · simp only [gi q]
      exact ⟨⟨kMemSubgroupZMod powZeroTransLeMem, one_mem _⟩, fun a m => ⟨(mapMatrixSubringMonomial h3 m.1).1, ⟨(mulEqSubgroupZMod h3 m.1).2, aMemSubmonoid_3 m.2 (by
        rw [mulEqOne_5 h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨mulMemSubgroupZMod m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨oneMemExistsSingle, fun a m => ⟨(mapMatrixSubringMonomial h3 m.1).1, existsSingleMembership h3 m, fun _ => mulMemExistsSingle m⟩⟩
  · have u := (mapMatrixSubringMonomial h3 m).1
    obtain ⟨d, α, k, a1, rfl, k1Impl⟩ := m
    refine ⟨d, a1.1, u, (detIff a1.1).2 fun q => ?_, (detIff a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (matrixInProof_229 a1).mul (tMembership_2 k1Impl) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, matrixIdentity_45 a1]
      simpa only [one_mul] using (iffSubZeroCastOne.1 (kMemExistsSingle h3 k1Impl).2.2 q).mul (matrixInProof_229 (addIff a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := existsNumberFieldFinrank h3 (factorialBoundRel p e eg (by omega)) m
    exact ⟨d, _, a1, addIff a2, by rwa [inv_eq_left_inv (matrixEqOne_13 a2)]⟩
  · obtain ⟨u, u1, primrecGtUnpair⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := existsSubgroupZModSubalgebra h3 derivationCondition_2 notBallCountable u1
    exact ⟨τ, (gi q τ).2 ⟨t1, mapMatrixMapOneMem (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [primrecGtUnpair x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩
end PureShimura.PadicFrobenius.B
