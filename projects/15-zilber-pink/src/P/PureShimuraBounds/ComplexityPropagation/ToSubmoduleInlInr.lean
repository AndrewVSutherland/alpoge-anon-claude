import P.IntegralShimuraModels.IntegralLieConnections.MapClosureConv

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.ImpHidingTheory
open MvPolynomial hiding funext
open Matrix hiding map
open PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P Fintype
open GradedRingModels (subgroupInProof AlgebraicNumbersImpl)
open M (submoduleAddSubmonoid modelInProof_2 ModelElimCondition)
open AckLeAckLtAckRightTheory (matrixInProof_46)
open scoped Classical
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R b N n : ℕ} {F : ℕ → ℕ} {x : T.X}

theorem valuationIdentity_6 (s : modelInProof_2 m b) (k : RingHom.ker (aeval m.z : MvPolynomial m.κ AlgebraicNumbersImpl →ₐ[AlgebraicNumbersImpl] T.R) = .span {P | matrixInProof_9 R P ∧ aeval m.z P = 0}) (l : R ≤ b)
    {u v : Fin n → T.R} (injectiveIdentity : ∀ j, submoduleAddSubmonoid m b (u j)) (mvPolynomialInProof_9 : ∀ j, v j ∈ T.aevalEqU m.Γ) {c} (h : c ∈ m.χ) {e : ℕ} (w : m.optionEquivLeftEqZero c ^ e = ∑ j, v j * u j) :
    ∃ (e : ℕ) (v : Fin n → T.R), (∀ j, submoduleAddSubmonoid m (A 15 b) (v j)) ∧ m.optionEquivLeftEqZero c ^ e = ∑ j, v j * u j := by
  choose U U1Impl U2Impl using injectiveIdentity
  choose V Vleft using fun j => (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl m.z).le ((m.full _).1 (mvPolynomialInProof_9 j)))
  obtain ⟨r, y, g, p⟩ := Submodule.mem_span_set'.1 (k.le (show monomial c 1 ^ e - ∑ j, V j * U j ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_pow, map_sum, map_mul, ← mvPolynomialIdentity_25, Vleft, ← U2Impl, w, sub_self]))
  obtain ⟨e, z, z1Impl, z2Impl⟩ := detIdentity (f := Sum.elim U fun i => (g i).1) (c := Sum.elim V y) (e := e) s.1 s.2.1 (by simp)
    (Sum.rec U1Impl fun i => matrixInProof_46 (g i).2.1 l) (matrixMonomial_2 s h) (by
      rw [Fintype.sum_sum_type]; exact (congrArg _ p).trans (add_sub_cancel _ _))
  refine ⟨e, fun j => aeval m.z (z (.inl j)), fun j => ⟨_, z1Impl _, rfl⟩, ?_⟩
  simpa only [Fintype.sum_sum_type, map_add, map_pow, map_sum, map_mul, ← mvPolynomialIdentity_25, Sum.elim_inl, Sum.elim_inr, ← U2Impl, fun i => (g i).2.2,
    mul_zero, Finset.sum_const_zero, add_zero] using congrArg (aeval m.z) z2Impl
theorem impMatrixSubmoduleMatrix {a : subalgebraInProof_5 m n} {f} (h : subringMvPolynomial_3 R m a (submoduleAddSubmonoid m R) f) (l : R ≤ b) : subringMvPolynomial_3 b m a (submoduleAddSubmonoid m b) f :=
  let ⟨e, p, Φ, q, r, t⟩ := h; ⟨e, p.trans l, Φ, q, impMatrix r l, t⟩
theorem matrixIdentity_1133 (s : ModelElimCondition m b) (submoduleMatrix : N ≤ b) (a : subalgebraInProof_5 m n) (h : a.subalgebraInProof x) {f : FlipCondition N T.F} (o : ∀ i j, subringMvPolynomial_3 b m a (submoduleAddSubmonoid m b) (f i j)) : ∃ u,
    T.matrixInProof_16 (b * N * (T.k * (T.n + 1) + 2)) u ∧ submoduleAddSubmonoid m (A 6 b) u ∧ T.φ f.det * T.ι (m.z (a.I 0) * m.J a.I) ^ (b * N) = T.ι u := by
  have r := algebraMapAlgebraicNumbersGt s.1
  have : ∀ i j, ∃ Φ, T.matrixInProof_16 (b * (T.k * (T.n + 1) + 2)) Φ ∧ submoduleAddSubmonoid m (A 3 b) Φ ∧ T.ι Φ = T.ι (m.z (a.I 0) * m.J a.I) ^ b * T.φ (f i j) := fun i j => by
    obtain ⟨e, p, Φ, -, q, d, t⟩ := o i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p
    refine ⟨Φ * (m.z (a.I 0) * m.J a.I) ^ k, ?_, r.mul (r.le (i := 0) q) (r.pow (r.mul (j := 0) (evalHomX (c := algebraMap AlgebraicNumbersImpl T.R) s.1.1 (a.I 0))
      (s.2 a.I)) (ValInvImpTheory.powIdentity_2 (Nat.le_add_left _ _))), by rw [map_mul, map_pow, ← t]; ring⟩
    convert matrixInProof_449 d (matrixInProof_602 (matrixInProof_449 (m.z1Impl _) (matrixInProof_670 a h)) k) using 1
    ring
  choose Φ d q t using this
  refine ⟨(of Φ).det, fun z y => ?_, r.det ((card_fin N).trans_le submoduleMatrix) q, ?_⟩
  · simp only [AlgHom.map_det]
    rw [show (T.ev (z • y)).mapMatrix (of Φ) = z.1 ^ (b * (T.k * (T.n + 1) + 2)) • (T.ev y).mapMatrix (of Φ) from
      Matrix.ext fun i j => d i j z y, det_smul, card_fin, ← pow_mul, mul_right_comm]
  · rw [T.ι.map_det, T.φ.map_det, show T.ι.mapMatrix (of Φ) = T.ι (m.z (a.I 0) * m.J a.I) ^ b • T.φ.mapMatrix f from Matrix.ext t,
      det_smul, card_fin, ← pow_mul, mul_comm]

theorem toSubmoduleInlInr (c2 : GaloisActionOnPoints.AnalyticAtIsLinearMapCondition) (el : AdelicGaloisAction.NumberFieldSubfieldCondition_2) (oneLtValuation : MvPolynomialTopCondition) (fs : ContainsSpecialLinearSubmodule) (va : FiniteDimensionalFinrankCondition_2) (pt : FamIsAlgClosedCondition) (toSubmoduleInProof_2 : SubmonoidConditionCondition) (ln : SubsemiringDepSubmoduleCondition) (fr : SubringAddSubgroupCondition) (ta : ContinuousUncurryCondition) (hk : SubalgebraSubringCondition_2)
    (gb : SubtypeRowCondition) (kl : TraceCondition) (g : submoduleCompletion F) (mvPolynomialMemP : M.CardAlgebraicIndependentCondition F) (existsNeZeroInjective : M.GeneralPositionMatrixCondition F) (mulIdentityCard_2 : AlgebraicIndependentAdjoinCondition_2 F) (j1Impl : SubmonoidAlgebraicNumbersCondition F) (j2Impl : AlgebraicNumbersSubringCondition F) : AlgebraicNumbersSubringCondition_2 (casesZero F) := by
  intro T D o C m is R s l H ν 𝒬 E₀ R' q smImpl sh coeffEqSign lR sq comapIffValuation
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := toSubmoduleInProof_2 D K
  obtain ⟨ψ, prodEqZero⟩ := ln T D o C m is K μ
  have B := smImpl.2.1.1.1
  have n0 := smImpl.2.1.1.2.1
  have inlInr_2 : s.N ≤ R := sh.sz.1.1
  have du := fun a x h => dualNumber_4 (n := s.m) (x := x) g mvPolynomialMemP mulIdentityCard_2 existsNeZeroInjective smImpl.2.1 a h
  have l1 : F R ≤ F^[8] R := J.ackBound_7 g (a := 1) (by decide) R
  have l2Impl : A 30 (F^[8] R) ≤ casesZero F R := SiegelSetBounds.powBoundInProof_22 (k := 99) g R
  have expLeNorm : A 4 R' ≤ casesZero F R' := SiegelSetBounds.powBoundInProof_22 (i := 0) (k := 99) g R'
  have logLeMul : 3 * R ≤ F R := (ValInvImpTheory.up (ValInvImpTheory.evalGtIdentity B (j := 0) (le_trans (by decide) B) le_rfl)).trans (g.le R)
  generalize F^[8] R = b at du l1 l2Impl
  have MatrixDetCondition : 3 ≤ R := le_trans (by decide) B
  have subLtR : ModelElimCondition m b := ⟨modelInProof_7 smImpl.2.1.1 (by omega), fun I => impMatrix (smImpl.2.1.2 I) (by omega)⟩
  have addBound_3 : b ≤ R' := ((ValInvImpTheory.powIdentity_2 le_rfl).trans l2Impl).trans lR
  suffices ∀ x, ∃ c 𝓔, ∃ a : submoduleInProof_22 o m H 𝒬 E₀, CardSubMembershipCondition o ψ a.tocontinuousOnFinsetSum a.P c 𝓔 ∧ (a.E = fun y => 𝓔.map (μ.val y)) ∧ T.ev x a.u ≠ 0 ∧
      submoduleAddSubmonoid m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, TotalDegreeCoeffCondition_3 (casesZero F R') ρ a.P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbersImpl T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)) by
    choose c 𝓔 a a2 a3 a1 a4Impl ackBound_2 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨subsetAdjoinAlgebraicNumbersMem _, a1 x⟩
    refine ⟨r, fun i => a (x i), prodEqZero.cm, fun i j g π p => by
      simpa only [a3] using hk0Impl oneLtValuation va pt hk prodEqZero (a2 (x i)) (a2 (x j)) g π p, fun c k => ?_, fun j => ackBound_2 _⟩
    obtain ⟨e, v, v1, v2⟩ := h c k
    obtain ⟨e, v, v1, v2⟩ := valuationIdentity_6 (modelInProof_7 subLtR.1 (ValInvImpTheory.powIdentity_2 le_rfl)) (mvPolynomialMemP T m R smImpl.2.1.1).1 (ValInvImpTheory.powIdentity_2 l1) (fun j => a4Impl (x j)) v1 k v2
    exact ⟨e, v, fun j => impMatrix (v1 j) ((ValInvImpTheory.up ValInvImpTheory.addIdentity_4.le).trans l2Impl), v2⟩
  intro x
  obtain ⟨a₀, axImpl⟩ := ((va T).2.2 m s.m).1 (coeffEqSign.1.trans o.can.2.symm) x
  obtain ⟨c, hc, coeffIffRange⟩ := prodEqZero.co _ a₀
  obtain ⟨L, realInProof_130, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, w, β, hSupportMapOfInjective, hs, hMulLeMulOfNonnegRightIdentity_15, -, hw⟩ := gb T D o m K μ ψ _ a₀ c x L prodEqZero hc coeffIffRange axImpl hL s E₀ coeffEqSign
  obtain ⟨τ, hAddEqMulLeMulOfNonnegRight⟩ := ta D s l H ν 𝒬 E₀ sh.tosubmoduleInProof_7 coeffEqSign T o m K μ ψ a₀ c x L P₀ _ prodEqZero coeffIffRange axImpl hL hSupportMapOfInjective hMulLeMulOfNonnegRightIdentity_15
  obtain ⟨k1Impl, k2Impl⟩ := kl D K μ _ c _ L P₀ _ _ hMulLeMulOfNonnegRightIdentity_15
  choose G submonoidInProof G2 using fun u a (h : u.length ≤ 3) j => j1Impl T D o C m is R s E₀ K μ ψ a₀ c smImpl coeffEqSign prodEqZero ⟨x, axImpl⟩ hc coeffIffRange u a (w j) (β j) h
    ((hw j).1.trans (by decide))
  have subgroupInProof_6 := j2Impl T D o C m is R s E₀ K μ ψ a₀ c smImpl coeffEqSign prodEqZero ⟨x, axImpl⟩ hc coeffIffRange l H ν 𝒬 sh w β fun i => (hw i).1
  replace submonoidInProof : ∀ u a h, ψ ∘ G u a h = c.row u a ᵥ* ((isKillingDistinct D.L μ.M)⁻¹ * (of fun i => c.row (w i) (β i))ᵀ) := fun u a h =>
    funext fun j => (submonoidInProof u a h j).trans (by rw [cardEqT, dotProduct_mulVec, ← vecMul_vecMul]; rfl)
  generalize (of fun i => c.row (w i) (β i)) = 𝓔 at hMulLeMulOfNonnegRightIdentity_15 hAddEqMulLeMulOfNonnegRight k1Impl submonoidInProof subgroupInProof_6
  obtain ⟨Z, z1Impl, z2Impl⟩ : ∃ Z : FlipCondition s.N T.F, Z.det ∈ L ∧ 𝓔 * ((isKillingDistinct D.L μ.M)⁻¹ * 𝓔ᵀ * Z.map ψ) = 1 :=
    ⟨_, (congrArg (· ∈ L) (L.subtype.map_det (of fun i j => (P₀.c i * P₀.c j).trace))).mp (Subtype.prop _),
      by simp only [← Matrix.mul_assoc]; exact k1Impl⟩
  have jt : ∀ u a h k, (P₀.supportMemIdeal u a k : T.F) = (G u a h ᵥ* Z) k := fun u a h k => ψ.injective (by
    rw [ψ.map_vecMul, submonoidInProof, ← rowIdentity_3 hMulLeMulOfNonnegRightIdentity_15, vecMul_vecMul, vecMul_vecMul, z2Impl, vecMul_one]; rfl)
  let f : FlipCondition s.N T.F := of fun i => G (w i) (β i) ((hw i).1.trans (by decide))
  have subringInProof_8 : f * Z = 1 := Matrix.ext fun i k => (jt _ _ _ k).symm.trans (by
    rw [(hw i).2.1, Pi.single_apply, one_apply, apply_ite Subtype.val]; exact if_congr eq_comm rfl rfl)
  have arrGt : ∀ i j, subringMvPolynomial_3 b m a₀ (submoduleAddSubmonoid m b) (f i j) := fun i j => impMatrixSubmoduleMatrix (G2 _ _ _ j) l1
  clear_value f
  have fd : Z.det * f.det = 1 := by rw [mul_comm, ← det_mul, subringInProof_8, det_one]
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := matrixIdentity_1133 subLtR (by omega) a₀ axImpl arrGt
  replace wittVector : T.φ Z.det * T.ι u = T.ι (m.z (a₀.I 0) * m.J a₀.I) ^ (b * s.N) := by rw [← wittVector, ← mul_assoc, ← map_mul, fd, map_one, one_mul]
  obtain ⟨k, hCardBoundPts, cardBound_4⟩ := ((m.pts _).1 ⟨x, rfl⟩).1
  obtain ⟨a, ρ, υ, rfl, mulEqOneCommIsNilpotent, injectiveIdentity, cs, primrecGtEncode, r1, r2, h⟩ := ring pt subLtR a₀ axImpl hCardBoundPts (by
      rw [subgroupInProof.AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i p => (map_pow _ _ _).trans_ne (pow_ne_zero _ (cardBound_4 i p)))
    (((hL _).1 z1Impl).elim fun _ v => right_ne_zero_of_mul ((algebraMapInProof_2 v (wittVector.trans (map_pow _ _ _).symm)).trans_ne
      ((map_pow _ _ _).trans_ne (pow_ne_zero _ axImpl)))) u1 (ValInvImpTheory.evalGtIdentity subLtR.1.1 (j := 0) le_rfl (inlInr_2.trans (by omega : R ≤ b))) primrecGtUnpair (l2Impl.trans lR)
    (by simp; omega) sq (fun z p => comapIffValuation z (AckLeAckLtAckRightTheory.subringMono p l2Impl)) (du a₀ x axImpl)
  obtain ⟨e1, e2, e3Impl, e4⟩ := h _ rfl
  have submoduleMatrix : card (Fin s.N) ≤ b := by simp; omega
  have S := mvPolynomialMatrix_4 (c := algebraicNumbers_6 T) (ρ := υ) subLtR.1.1 (by simp; omega)
  have sZ : ∀ i j, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 13 (Z i j) := fun i j => by
    rw [show Z = Z.det • f.adjugate by
      rw [← mul_one f.adjugate, ← subringInProof_8, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, fd, one_smul]]
    exact S.mul (S.le (e4 _ wittVector)) (S.countableLeIntermediateField submoduleMatrix (fun i j => e3Impl _ (arrGt i j)) i j)
  have hInrIdentity_4 : ∀ u a, u.length ≤ 3 → ∀ k, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 15 (P₀.supportMemIdeal u a k) := fun u a h k =>
    (jt u a h k).symm ▸ S.inlIdentity_2 submoduleMatrix (fun j => S.le (e3Impl _ (impMatrixSubmoduleMatrix (G2 u a h j) l1))) fun j => sZ j k
  obtain ⟨hEqInProof_71, sc⟩ := replaceSubmoduleMatrix (S.comapSubmodule L.subtype) (by omega) (a.hn.trans_le subLtR.1.2.2.2.1) hSupportMapOfInjective (fun i j y p t =>
    (congrArg (MvPolynomialCarrier_3 b _ υ _) ((hs i).2 y)).mpr ((e2 i).2.2 j _ (by omega) t)) hInrIdentity_4
    (fun b p q => Subtype.ext (ψ.injective (k2Impl b p q))) fun i => ⟨_, _, (hw i).1, (hw i).2.1⟩
  have sτ : ∀ Q ∈ 𝒬, (τ Q).totalDegree ≤ R ∧ ∀ e, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 24 ((τ Q).coeff e) := fun Q p => by
    obtain ⟨W, v⟩ := (mem_range_map_iff_coeffs_subset (f := ψ)).2 fun y t =>
      let ⟨e, _, t⟩ := mem_coeffs_iff.1 t; let ⟨y, _, z⟩ := subgroupInProof_6 Q p e; ⟨y, z.trans t.symm⟩
    have d : W.totalDegree ≤ R := ((Finset.sup_mono ((support_map_of_injective W ψ.injective).ge.trans_eq (congrArg _ v))).trans
      (evalLeTotalDegree_3 _ _ Q)).trans (sh.sz.2.2.2.2 Q p).1
    have t : map L.subtype (τ Q) = constantCoeffEqAdd (.id _) Z W := map_injective ψ ψ.injective (by
      rw [MvPolynomial.map_map, mvPolynomialIdentity_50, RingHom.comp_id, ← mvPolynomialIdentity_43 ψ, v, ← mulIdentity_71, Matrix.mul_assoc (E₀.map _), Matrix.mul_assoc (E₀.map _), mulIdentity_71,
        ← hAddEqMulLeMulOfNonnegRight Q p, ← mulIdentity_71, z2Impl, mvPolynomialIdentity_94])
    refine ⟨((Finset.sup_mono ((support_map_of_injective _ L.subtype_injective).ge.trans_eq (congrArg _ t))).trans (evalLeTotalDegree_3 _ _ W)).trans d,
      fun e => (congrArg (MvPolynomialCarrier_3 b _ υ _) ((coeff_map L.subtype _ e).symm.trans (congrArg (·.coeff e) t))).mpr (evalCoeffInProof_2 subLtR.1.1 (by simp; omega)
        (d.trans (by omega)) (fun e => ?_) sZ e)⟩
    obtain ⟨y, y1Impl, y2⟩ := subgroupInProof_6 Q p e
    rw [ψ.injective ((coeff_map ψ W e).symm.trans ((congrArg (·.coeff e) v).trans y2.symm))]
    exact S.le (e3Impl _ (impMatrixSubmoduleMatrix y1Impl l1))
  have st : ∀ i, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 30 (P₀.t i) := fun i => (hs i).1.symm ▸ S.le (e2 i).1
  have hSubmoduleEqSubmoduleMatrix : ∀ i, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 30 (P₀.h i) := fun i => (S.comapSubmodule L.subtype).valueNonpos ((hw i).2.2.imp_right .inr)
  obtain ⟨finiteTypeEqSpec, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x mulEqOneCommIsNilpotent).choose_spec.2 ⟨f, p⟩⟩
  have mem : ∀ {y : L}, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 30 y → y ∈ (Subring.inclusion le).range := fun p => ⟨⟨_, (e1 _ p).1⟩, rfl⟩
  obtain ⟨P, ok, up⟩ := existsMvPolynomial_13 (P := { P₀ with τ := τ }) ⟨hSupportMapOfInjective.1, hSupportMapOfInjective.2, hSupportMapOfInjective.3, hSupportMapOfInjective.4, hSupportMapOfInjective.5, hSupportMapOfInjective.6, hSupportMapOfInjective.7⟩ 𝒬 (Subring.inclusion_injective le)
    (fun i => ⟨mem (st i), fun j => ⟨mem (S.le (hInrIdentity_4 [] i (by simp) j)), fun k => mem (S.le (hEqInProof_71 i j k))⟩⟩)
    (fun i => ⟨mem (hSubmoduleEqSubmoduleMatrix i), fun j k => mem (S.le (sc i j k))⟩) (fun Q p e => mem (S.le ((sτ Q p).2 e)))
    (fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩) fun i => ⟨_, _, (hw i).2.1⟩
  have dt : CardSubMembershipCondition o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, coeffIffRange,
    (rLePow (φ := ψ.comp L.subtype) up ⟨hMulLeMulOfNonnegRightIdentity_15.1, hMulLeMulOfNonnegRightIdentity_15.2⟩ :)⟩
  have evalIff_6 : EvalIdentityCastNeZeroCondition P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← hAddEqMulLeMulOfNonnegRight Q q, show τ Q = _ from up.2.2.2.1 Q q, ← mvPolynomialIdentity_43 (ψ.comp L.subtype), MvPolynomial.map_map, mvPolynomialIdentity_43]; rfl
  have e5 : ∀ {y : a.A} {y' : T.F}, MvPolynomialCarrier_3 b (algebraicNumbers_6 T) υ 30 y' → y' = y → AnalyticOnNhdBallMapsToKroneckerData (casesZero F R') ρ y := fun p t =>
    (e1 _ (t ▸ p)).2.imp fun _ v => ⟨⟨v.1.1.trans expLeNorm, fun e => (v.1.2 e).trans (Nat.cast_le.2 expLeNorm)⟩, v.2⟩
  obtain ⟨p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := up
  exact ⟨c, 𝓔, submoduleInProof_317 el oneLtValuation fs va pt fr hk prodEqZero sh.tosubmoduleInProof_7 coeffEqSign dt evalIff_6 mulEqOneCommIsNilpotent (fun a P => T.ev x a.u ≠ 0 ∧ submoduleAddSubmonoid m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧
    ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, TotalDegreeCoeffCondition_3 (casesZero F R') ρ P 𝒬 ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbersImpl T.R (q i))) ∧
      ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ⟨mulEqOneCommIsNilpotent, injectiveIdentity, cs, ρ, ⟨⟨primrecGtEncode.1.trans expLeNorm, primrecGtEncode.2.1, fun w y w' y' t =>
      primrecGtEncode.2.2 w y w' y' fun P Q p r => t P Q (matrixInProof_46 p expLeNorm) (matrixInProof_46 r expLeNorm)⟩, fun i => ⟨e5 (st i) (congrArg Subtype.val (primrecGt i).1),
      fun t => e5 (S.le ((e2 i).2.1 t)) ((dt.hasImpl i).2 _).symm, fun j => ⟨e5 (S.le (hInrIdentity_4 [] i (by simp) j)) (congrArg (fun M => (M i j).1) p2),
      fun k => e5 (S.le (hEqInProof_71 i j k)) (congrArg (fun M => (M j k).1) (primrecGt i).2.1)⟩⟩, fun i => ⟨e5 (hSubmoduleEqSubmoduleMatrix i) (congrArg (fun M => (M i).1) p1),
      fun j k => e5 (S.le (sc i j k)) (congrArg (fun M => (M j k).1) (p3Impl i))⟩, fun Q p => ⟨((Finset.sup_mono ((support_map_of_injective _
        (Subring.inclusion_injective le)).ge.trans_eq (congrArg _ (primrecGtPair Q p).symm))).trans (sτ Q p).1).trans ((ValInvImpTheory.powIdentity_2 (by omega)).trans expLeNorm),
      fun e => e5 (S.le ((sτ Q p).2 e)) (congrArg Subtype.val ((congrArg (·.coeff e) (primrecGtPair Q p)).trans (coeff_map _ _ e)))⟩⟩, r1, r2⟩⟩

end PureShimuraBounds.C.ImpHidingTheory
