import P.PureShimuraVarieties.AdelicGaloisAction.GeneralPosition
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.hRBoundIdentity
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.HeckeFrobenius.Q (denIffCastRingHom zModIdentity primeFactorsCardMem subringCard_2 mapDivExpSymEq existsExpSym_2 adjoinIff)
open PureShimura.LT.A (B fderivIdentityEvalEq adjoinEqA matrixInProof_49 mulIdentity_14)
open PureShimura.matrixInProof_3.TopAdjoinIUnionTheory (integralBoundLeLinearMap)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff castInProof injectiveMatrix existsElimInl_2 HdImpl linExpSym expSym_4 isSymmInProof expSym_2 subDivisibility)
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl idealEqFinrank ActValidCondition MvPolynomialIsHomogeneousCondition_4 ValuationSubringIdealCondition)
open PureShimura.Top.MulVecNegTopTheory (aEqB_15 linearMapEqBot injectiveMatrix_8 matrixEqCast_2 uEqSubmodule)

variable {N M p : ℕ} {D D' : Dt} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {x : T.X}
theorem valuationInProof_62 {ζ : ℂ} (h : IsAlgebraic ℚ ζ) :
    expAevalIdentity fun _ v => ζ ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, v.V.valuation (σ ζ - ζ) < 1 → σ ζ = ζ := by
  obtain ⟨f, pairIdentity, e⟩ := id h
  refine maxGt_2 (isFractionRingIsAlgebraicIffMem_2 h) (impMulPos (ofFiniteProdPosGt fun a : f.rootSet ℂ => isFractionRingIsAlgebraicIffMem_2 ((IsAlgebraic.sub ⟨f, Polynomial.mem_rootSet.1 a.2⟩ h).inv))
    fun p v _ k σ l => ((distLeAdd.T.maximalIdealIff v.V).1 l).elim sub_eq_zero.1 fun n => (n (k ⟨σ ζ, Polynomial.mem_rootSet.2 ⟨pairIdentity, ?_⟩⟩)).elim)
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ f).trans (by rw [e, map_zero])
theorem towerImpl (detMatrix : MatrixMatrixCondition_3) (C : D.BaseBaseIsAlgebraicYData) : ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate), Is o 1 C 3 m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := detMatrix D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ =>
    ⟨Q.existsImp h h (one_mul _) (one_mul _), three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem isAlgebraicInProof_3 {k : dualNumber} (r : m.RationalPointInProof k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic (distLeAdd.T.isIntegralAdjoin_2 fun O h => m.xMemO (T.ev x : T.R →+* ℂ) O
    (m.powBoundInProof_5 (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      (distLeAdd.T.fMemO ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.isIntegralInProof_2 f))
theorem valuationEqOne_23 (h : m.Pt V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.hDegreeEqE.1.ne (by simpa using m.hDegreeEqE.2 _ k))
  have le := fun i => (V.valuation_le_one_iff _).2 (h.1 i)
  simp only [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow] at u
  rw [← Finset.mul_prod_erase _ _ r] at u
  exact ⟨i, (pow_eq_one_iff.1 (eq_one_of_one_le_mul_left (pow_le_one' (le i) _)
    (Finset.prod_le_one' fun j _ => pow_le_one' (le j) _) u.ge)).resolve_right (Finsupp.mem_support_iff.1 r)⟩
theorem secAdjoinIffEq (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
section
variable (is : Is o 1 C 3 m) (h : m.Pt V x)
include is h
theorem valuationEqOne_20 : ∃ x', m.Pt V x' ∧ o.pr x' = o.pr x ∧ ∀ S : Subfield ℂ,
    (∀ i j, C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S) → ∀ i, T.ev x' (m.z i) ∈ S := by
  obtain ⟨i, u⟩ := valuationEqOne_23 h
  have n : T.ev x (m.z i) ≠ 0 := fun z => by simp [z] at u
  have u' : V.valuation ((Units.mk0 _ n)⁻¹ : ℂˣ).1 = 1 := by simp [u]
  refine ⟨(Units.mk0 _ n)⁻¹ • x, ⟨fun l => (m.z1Impl l _ x).symm.subst (motive := (· ∈ V))
    (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u'.le) 1) (h.1 l)), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.matrixDegree c _ x)).trans
      (by rw [map_mul, map_pow, u', one_pow, one_mul, k.2])⟩⟩, secAdjoinIffEq _ _, fun S r l => ?_⟩
  obtain ⟨_, ε, aevalIdentity_18, -⟩ := is.aevalIdentity_18
  obtain ⟨s, aevalIdentity_18⟩ := aevalIdentity_18 x
  rw [show T.ev _ (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) from (m.z1Impl l _ x).trans (by simp [div_eq_inv_mul]), aevalIdentity_18, aevalIdentity_18,
    mul_div_mul_left _ _ fun z => by simp [aevalIdentity_18, z] at u, ← Finset.prod_div_distrib, adjoinIff]
  exact prod_mem fun _ _ => r _ _
theorem matrixEqMul_12 (S : Subfield ℂ) (r : ∀ i, T.ev x (m.z i) ∈ S) (i j) : C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S := by
  obtain ⟨l, u⟩ := valuationEqOne_23 h
  obtain ⟨_, ε, aevalIdentity_18, -⟩ := is.aevalIdentity_18
  obtain ⟨s, aevalIdentity_18⟩ := aevalIdentity_18 x
  by_cases z : C.θ 3 (o.pr x) j = 0
  · simp [z]
  have := div_mem (r (ε.symm (Fin.cons i fun _ => j))) (r (ε.symm fun _ => j))
  rw [aevalIdentity_18, aevalIdentity_18, mul_div_mul_left _ _ fun z => by simp [aevalIdentity_18, z] at u, adjoinIff] at this
  simpa [Fin.prod_univ_succ, pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ z)] using this
end

theorem triv (addBound_3 : F.LieSubmoduleCondition) (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) (pc : AdelicGaloisAction.submoduleInProof_14) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) {α z} (l : Top.KInProof D D' α z) : ∃ d, 0 < d ∧
    ∀ (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) σ y u u' M, C.SrcTgtCoreConditionToRData σ y y u → C'.SrcTgtCoreConditionToRData σ (matrixInProof_4 α *ᵥ y + z) (matrixInProof_4 α *ᵥ y + z) u' → 0 < M →
      expSym (M * d) (u' (M * d)) 1 → expSym M (u M) 1 := by
  obtain ⟨⟨U, isIntegrallyClosedMvPolynomial, ce, tiImpl⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := (α.mulVecLin ∘ₗ U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e =>
    Subtype.ext (Submodule.disjoint_def.1 isIntegrallyClosedMvPolynomial.disjoint _ x.2 ((ce _).2 (l.ker _ e))))
  obtain ⟨d, B, -, d0, hB, -⟩ := existsElimInl_2 (LinearMap.toMatrix' (U.subtype ∘ₗ g)) 0
  have q : ∀ a A, zeroLocusGt a ∈ U → zeroLocusGt A = α *ᵥ zeroLocusGt a → B *ᵥ A = (d : ℤ) • a := fun a A u e => injectiveMatrix (by
    rw [castInProof, hB, smul_mulVec, e, castMulInrBoundEq, LinearMap.toMatrix'_mulVec]
    exact congrArg _ (congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, u⟩)))
  choose x x1 w w1Impl e using fun i => Submodule.mem_sup.1 (isIntegrallyClosedMvPolynomial.sup_eq_top.ge (Submodule.mem_top (x := zeroLocusGt (Pi.single i 1))))
  choose n a A n0 a1 a2 using fun i => AdelicGaloisAction.existsElimInl (x i) (α *ᵥ x i)
  have n1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => n0 i
  refine ⟨d * ∏ i, n i, mul_pos d0 n1, fun C C' σ y u u' M m m' M0 c => ?_⟩
  have inlInr_2 := mul_pos M0 (mul_pos d0 n1)
  refine expSym_2 (zModIdentity m M _ inlInr_2 (Dvd.intro _ rfl)) fun i j => ?_
  have valueNeZero_26 : zeroLocusGt (a j) ∈ U := a1 j ▸ U.smul_mem _ (x1 j)
  have monotoneIterateOfIdLeAckLe : zeroLocusGt (A j) = α *ᵥ zeroLocusGt (a j) := by rw [a1, a2, mulVec_smul]
  obtain ⟨b, A', b1Impl, b2Impl, b3Impl, b4Impl⟩ := specIdentity_2 addBound_3 addBound_2 (pc D D' C C') (subalgebraInProof_32 l (tiImpl y (C.wf _ _ _ _ m).1).1) m m' inlInr_2 valueNeZero_26 monotoneIterateOfIdLeAckLe
  have k1Impl := (((C.wf _ _ _ _ m).2.2.2.2 _ inlInr_2 ((n j : ℤ) • Pi.single j 1 - a j)).2 ((ce _).1 (by
    rw [show zeroLocusGt (_ - a j) = zeroLocusGt _ - zeroLocusGt (a j) from funext fun _ => Int.cast_sub _ _, castMulInrBoundEq, a1, ← e, Int.cast_natCast, ← smul_sub,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (w1Impl j))) i)
  have k2Impl : ((M * (d * ∏ i, n i) : ℕ) : ℤ) ∣ (B *ᵥ (A j - A')) i := mulEqEval B (fun s => by
    simpa using dvd_sub (b4Impl s) (subDivisibility c (A j) s)) i
  rw [mulVec_sub, q _ _ valueNeZero_26 monotoneIterateOfIdLeAckLe, q _ _ b1Impl b2Impl] at k2Impl
  have k3 := (Int.natCast_dvd_natCast.2 (mul_dvd_mul_left M (mul_dvd_mul_left d (Finset.dvd_prod_of_mem n (Finset.mem_univ j))))).trans
    (dvd_sub ((dvd_add k1Impl (b3Impl i)).mul_left d) k2Impl)
  refine Int.dvd_of_mul_dvd_mul_right (a := (d * n j : ℕ)) (Nat.cast_ne_zero.2 (mul_pos d0 (n0 j)).ne') ?_
  convert k3 using 1
  · push_cast; ring
  · simp only [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, col_apply,
      one_apply, Pi.single_apply]
    push_cast; ring

theorem formallyUnramifiedFiniteType : MatrixCondition_32 := by
  classical
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ addBound_3 addBound_2 detMatrix submoduleFiniteDimensional oneLtLog finiteTypeEqSpec efImpl factorialBoundIdentity lm un S al D D' α z c 𝔱 l b
  obtain ⟨d, d0, fderivEqAdd⟩ := triv addBound_3 addBound_2 pc sp l
  obtain ⟨T, o, m, is⟩ := towerImpl detMatrix (S.C D')
  obtain ⟨T₁, o₁, m₁, hSec⟩ := towerImpl detMatrix (S.C D)
  obtain ⟨T', m', e, L, can, pl, -⟩ := lm D' _ 3 T o m three_pos dvd_rfl is D _ 3 T₁ o₁ m₁ three_pos dvd_rfl hSec α z l
  have z0 := ((S.C D).base 3 three_pos dvd_rfl).2
  have z1Impl := ((S.C D').base 3 three_pos dvd_rfl).2
  obtain ⟨N₀, inlInr_2, h⟩ := impMulPos (R' := fun p v => ∀ M ∈ ActValidCondition D'.n p, ValuationSubringIdealCondition v (S.C D) M 0) (maxGt_2 (maxGt_2 (maxGt_2 (valuationInProof_62 z0) (valuationInProof_62 z1Impl))
    (maxGt_2 (factorialBoundIdentity D' _ 3 T o m three_pos dvd_rfl is).2 (factorialBoundIdentity D _ 3 T₁ o₁ m₁ three_pos dvd_rfl hSec).2)) (maxGt_2 (maxGt_2
      (maxGt_2 (impPrimeGt (submoduleFiniteDimensional T' m' can)) (impPrimeGt (oneLtLog T T' m m' L).1)) (impPrimeGt (finiteTypeEqSpec T' m' (Finset.univ.image₂ (fun a i => L.lam a (m.z i)) .univ))))
        (maxGt_2 (un S al D' c 𝔱 b).1 (impPrimeGt (primeFactorsCardMem D'.n d0)))))
    fun p v hp ⟨⟨⟨pairIdentity, f1⟩, g, g₁⟩, ⟨⟨G', sl⟩, finiteTypeEqSpec⟩, un, ad⟩ M elimInProof_8 k σ y u rtImpl valuationLtOne_6 integrableGt mk => by
      refine ⟨?_, fun x r _ i => ⟨_, (valuationBound v.V).subringIdentityColIdentity (fun i j => ?_) r i, ((congrArg (· * _) (pow_zero _)).trans (one_mul _)).symm⟩⟩
      swap
      · rw [subIdentity_18, matrixIdentity_471, singleIdentity_4]; exact sub_mem (intCast_mem _ _) (oMembership_9 _ i j)
      obtain ⟨x, rfl⟩ := o₁.im.1.ge ((S.C D).wf _ _ _ _ mk).1
      obtain ⟨t, pt⟩ := (g₁.2.1 x).1 integrableGt
      obtain ⟨x', pt', q, r⟩ := valuationEqOne_20 hSec pt
      rw [secAdjoinIffEq] at q r
      obtain ⟨w, rfl⟩ := e.x.surjective x'
      have ev : ∀ i, T'.ev w (m'.z i) = T₁.ev (e.x w) (m₁.z (e.κ i)) := fun i => by rw [e.minpolyIdentity.1, (e.act w).2.2]
      have finrankEqSubmodule := ((efImpl T₁ T' m₁ m' e v.V p g₁.1 G').1 w).2 pt'
      have rk : m'.RationalPointInProof k w := fun i => ev i ▸ r k.toSubfield rtImpl _
      have fx := finiteTypeEqSpec w k σ finrankEqSubmodule rk valuationLtOne_6 fun i => ev i ▸ r (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) (mapDivExpSymEq three_pos dvd_rfl
        (pairIdentity.2 σ (valuationLtOne_6 _ pairIdentity.1 (z0.tower_top k))) mk ((S.C D).wf _ _ _ _ mk).2.2.1) _
      obtain ⟨a, s, s1, s2⟩ := sl.2 w finrankEqSubmodule
      have ez : ∀ i, T.ev (s • L.l w) (m.z i) = T'.ev w (L.lam a (m.z i)) := fun i =>
        (m.z1Impl i s _).trans (by rw [(L.ev.2 a 1 _ (m.z1Impl i)).2, s1])
      have pyImpl : o.pr (s • L.l w) = matrixInProof_4 α *ᵥ o₁.pr x + z := by rw [secAdjoinIffEq, pl, q]
      obtain ⟨u', mk', -⟩ := existsExpSym_2 three_pos dvd_rfl (f1.2 σ (valuationLtOne_6 _ f1.1 (z1Impl.tower_top k))) (o.im.1.le ⟨_, rfl⟩)
        (matrixEqMul_12 is s2 (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) fun i =>
          ez i ▸ fx _ (Finset.mem_image₂_of_mem (Finset.mem_univ a) (Finset.mem_univ i)))
      exact fderivEqAdd _ _ σ _ u u' M mk (pyImpl ▸ mk') elimInProof_8.1 (un _ (subringCard_2 elimInProof_8 ad) ((algebraicClosure k ℂ).restrictScalars ℚ) σ _ u'
        (matrixEqMul_12 is s2 (algebraicClosure k ℂ).toSubfield fun i => ez i ▸ mem_algebraicClosure_iff.2 (isAlgebraicInProof_3 rk _))
        (fun x r a => valuationLtOne_6 x r ((show IsAlgebraic (algebraicClosure k ℂ) x from a).restrictScalars k)) ((g.2.1 _).2 ⟨1, by rwa [one_smul]⟩) mk').1
  exact ⟨N₀, inlInr_2, fun p hp n v => h p hp n v.V v.lt v.lt⟩

end PureShimura.HeckeFrobenius.hRBoundIdentity
