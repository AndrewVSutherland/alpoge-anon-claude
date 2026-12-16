import P.IntegralShimuraModels.IntegralExpansions.Count
import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix
import P.IntegralShimuraModels.IntegralExpansions.UnderLiftComp

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences.addSubgroupLam
open Matrix PureShimura.GradedRingModels PureShimura.HeckeFrobenius PureShimura.L
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero DimFinrankCondition)
open AdelicGaloisAction (ExpSymMatrixCondition mvPolynomialIsHomogeneous_2 idealSpan_2 mulEqSurjective ofRealHomInProof mapMatrixEqMul submonoidDepCondition existsNumMatrix subalgebraIffIdeal idealSpanIff idealSpanIdentity idealSpanEqOne injectiveIdealSpan)

section
variable {n p M N d d' : ℕ} {α β X Y : FlipCondition n ℚ} {A B : FlipCondition n ℤ} {u u' w : ℕ → FlipCondition n ℤ}
theorem eqvInProof_9 (h : expSym N A B) : Eqv p N (isAlgebraicIff A) (isAlgebraicIff B) := by
  choose Z e using h
  refine ⟨0, of Z, Matrix.ext fun i j => ?_⟩
  simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)
theorem eqvInProof_25 (h : Eqv p (N * d * d') X Y) (b : isAlgebraicIff B = (d : ℚ) • β) (a : isAlgebraicIff A = (d' : ℚ) • α) : Eqv p N (β * X * α) (β * Y * α) :=
  let ⟨k, Z, e⟩ := h
  ⟨k, B * Z * A, by
    rw [← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, mulIdentity_7, mulIdentity_7, a, b]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_assoc, mul_comm (d' : ℚ)]⟩
theorem powIdentity_345 (h : Eqv p N X (isAlgebraicIff A)) : ∃ k B, isAlgebraicIff B = ((p ^ k : ℕ) : ℚ) • X :=
  let ⟨k, Z, e⟩ := h
  ⟨k, (p : ℤ) ^ k • A + (N : ℤ) • Z, by
    rw [show isAlgebraicIff (_ + _) = isAlgebraicIff _ + isAlgebraicIff _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, matrixMapInjectiveEq, matrixMapInjectiveEq]
    push_cast
    linear_combination (norm := module) -e⟩
theorem existsConstSubgroupZMod (c : ExpSymMatrixCondition u') (c' : ExpSymMatrixCondition w) (i : mvPolynomialIsHomogeneous_2 u * mvPolynomialIsHomogeneous_2 u' = 1) (e : mvPolynomialIsHomogeneous_2 w * idealSpan_2 α = idealSpan_2 β * mvPolynomialIsHomogeneous_2 u) (a : isAlgebraicIff A = (d : ℚ) • α) :
    ∃ B, isAlgebraicIff B = (d : ℚ) • β := (existsNumMatrix ((c'.mul (.const A)).mul c) (by
  rw [mulEqSurjective, mulEqSurjective, ofRealHomInProof, show AdelicGaloisAction.isAlgebraicIff A = _ from a, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc, mul_assoc, i, mul_one])).imp
    fun _ => Eq.symm
theorem expSym_19 (c : ExpSymMatrixCondition u) (c' : ExpSymMatrixCondition w) (e : mvPolynomialIsHomogeneous_2 w * idealSpan_2 α = idealSpan_2 β * mvPolynomialIsHomogeneous_2 u) (a : isAlgebraicIff A = (d : ℚ) • α) (b : isAlgebraicIff B = (d : ℚ) • β) (o : 0 < N) :
    expSym N (w N * A) (B * u N) := (subalgebraIffIdeal (c'.mul (.const A)) ((ExpSymMatrixCondition.const B).mul c)).2 (by
  rw [mulEqSurjective, mulEqSurjective, ofRealHomInProof, ofRealHomInProof, show AdelicGaloisAction.isAlgebraicIff A = _ from a, show AdelicGaloisAction.isAlgebraicIff B = _ from b, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc]) N o
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p M N d : ℕ} {α β δ : FlipCondition D.n ℚ} {u w : ℕ → FlipCondition D.n ℤ} {σ : ℂ ≃+* ℂ} {y y' z : MatrixMvPolynomialCondition D.n ℝ} {v : valuationSubringInProof p}
theorem zModIdentity (m : C.SrcTgtCoreConditionToRData σ y y' u) : ExpSymMatrixCondition u := (C.wf _ _ _ _ m).2.2.2.1
theorem invEqOfMulEqOneRightEq (m : C.SrcTgtCoreConditionToRData σ y y' u) : ∃ u', C.SrcTgtCoreConditionToRData σ.symm y' y u' ∧ mvPolynomialIsHomogeneous_2 u * mvPolynomialIsHomogeneous_2 u' = 1 :=
  let ⟨u', a, b⟩ := C.inv _ _ _ _ m
  ⟨u', a, mul_eq_one_comm.1 ((mulEqSurjective u' u).symm.trans ((mapMatrixEqMul b).trans submonoidDepCondition))⟩
theorem factorialBoundCut (fn : YUCondition) (h : DenEqvCondition D D d α) (m : C.SrcTgtCoreConditionToRData σ y y' u) (m' : C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) z w) :
    ∃ β, DenEqvCondition D D d β ∧ mvPolynomialIsHomogeneous_2 w * idealSpan_2 α = idealSpan_2 β * mvPolynomialIsHomogeneous_2 u ∧ z = algebraicIndependentEqZero β y' := by
  obtain ⟨β, b, l, e⟩ := fn D D C C σ α y y' z u w h.2.1 m m'
  obtain ⟨β', b', l', -⟩ := fn D D C C σ α⁻¹ _ z y' w u (addIff h).2.1 m' (show C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α⁻¹ (algebraicIndependentEqZero α y)) y' u by
    rwa [← mulIdentity_6, mulEqOne_2 h, adjoinIff])
  rw [idealSpanIff (zModIdentity m) (zModIdentity m')] at l
  rw [idealSpanIff (zModIdentity m') (zModIdentity m)] at l'
  obtain ⟨u', a, i⟩ := invEqOfMulEqOneRightEq m
  obtain ⟨w', a', i'⟩ := invEqOfMulEqOneRightEq m'
  have r : β * β' = 1 := injectiveIdealSpan (by
    rw [idealSpanIdentity, idealSpanEqOne, ← mul_one (idealSpan_2 β'), ← i', ← mul_assoc (idealSpan_2 β'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (mvPolynomialIsHomogeneous_2 w), ← idealSpanIdentity,
      mulEqOne_3 h, idealSpanEqOne, mul_one])
  obtain rfl := inv_eq_right_inv r
  obtain ⟨o, -, -, -, ⟨_, s⟩, _, t⟩ := addIff_2.1 h
  exact ⟨β, addIff_2.2 ⟨o, r, b, b', existsConstSubgroupZMod (zModIdentity a) (zModIdentity m') i l s, existsConstSubgroupZMod (zModIdentity a') (zModIdentity m) i' l' t⟩, l, e⟩
theorem eqvInProof_30 (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d β) (c : ExpSymMatrixCondition u) (c' : ExpSymMatrixCondition w) (e : mvPolynomialIsHomogeneous_2 w * idealSpan_2 α = idealSpan_2 β * mvPolynomialIsHomogeneous_2 u) (o : 0 < N) :
    Eqv p N (β * isAlgebraicIff (u (N * d * d)) * α⁻¹) (isAlgebraicIff (w N)) := by
  obtain ⟨d0, -, -, -, ⟨A, a⟩, A', a'⟩ := addIff_2.1 h
  obtain ⟨B, b⟩ := (addIff_2.1 h').2.2.2.2.1
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have q := mul_pos (mul_pos o d0) d0
  have := eqvInProof_25 (eqvInProof_9 (p := p) (expSym_19 c c' e a b q)) (β := (d : ℚ)⁻¹ • 1) (matrixEqOne_5.trans (smul_inv_smul₀ n _).symm) a'
  rw [mulIdentity_7, mulIdentity_7, a, b] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, inv_smul_smul₀ n, smul_inv_smul₀ n, mul_assoc _ α, mulEqOne_3 h, mul_one] at this
  exact eqvInProof (eqvE (eqvInProof_9 (c' _ _ q ⟨_, mul_assoc ..⟩)) this)
theorem coprimeOneLeftSucc (hp : p.Prime) (h : DenEqvCondition D D d α) {k : ℕ} {A} (a : isAlgebraicIff A = ((p ^ k : ℕ) : ℚ) • α) : ∃ j, DenEqvCondition D D (p ^ j) α := by
  obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 h
  have e := congrArg det (L.MvPolynomialIsHomogeneousCondition.isKillingDistinct h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (detNeZero D.mem)] at e
  obtain ⟨s, t⟩ : ∃ s : ℤ, s = α.det := (mul_self_eq_one_iff.1 e).elim (⟨1, by simp [·]⟩) (⟨-1, by simp [·]⟩)
  refine ⟨k + k * (D.n - 1), addIff_2.2 ⟨pow_pos hp.pos _, h1, h2, h3, ⟨(p : ℤ) ^ (k * (D.n - 1)) • A, ?_⟩, ((p : ℤ) ^ k * s) • A.adjugate, ?_⟩⟩
  · rw [matrixMapInjectiveEq, a, smul_smul]; congr 1; push_cast; ring
  · rw [matrixMapInjectiveEq, show isAlgebraicIff A.adjugate = (isAlgebraicIff A).adjugate from (Int.castRingHom ℚ).map_adjugate A, a, adjugate_smul,
      inv_eq_left_inv (B := α.det • α.adjugate) (by rw [smul_mul_assoc, adjugate_mul, smul_smul, e, one_smul]), smul_smul, smul_smul, ← t]
    congr 1; push_cast; rw [Fintype.card_fin]; ring
theorem addIffCast {S : Subring ℂ} (h : DenEqvCondition D D d α) : ColDetAbsoluteValueColData S ((d : ℂ) • idealEqFinrank α) := fun i j => by
  obtain ⟨A, e⟩ := (addIff_2.1 h).2.2.2.2.1
  have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this ⊢
  exact this ▸ intCast_mem S _
theorem powIdentityToSubring (hp : p.Prime) (v : valuationSubringInProof p) (c : d.Coprime p) (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d β) (k : DenEqvCondition D D p δ) {A}
    (e : Eqv p M (α * δ * β) (isAlgebraicIff A)) : DenEqvCondition D D p (α * δ * β) := by
  obtain ⟨_, _, a⟩ := powIdentity_345 e
  obtain ⟨j, b⟩ := coprimeOneLeftSucc hp (mulApplyOfRealAdd (mulApplyOfRealAdd h k) h') a
  have r : ∀ {α β δ}, DenEqvCondition D D d α → DenEqvCondition D D d β → DenEqvCondition D D p δ → ColDetAbsoluteValueColData v.V.toSubring ((p : ℂ) • idealEqFinrank (α * δ * β)) := fun h h' k => by
    rw [castEqMatrix, castEqMatrix, ← smul_mul_assoc, ← mul_smul_comm]
    exact (((subringInProof_76 hp c h).mul (addIffCast k)).mul (subringInProof_76 hp c h')).le subringLeToSubring_2
  obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 b
  exact addIff_2.2 ⟨hp.pos, h1, h2, h3, addIffPosOfMulPosLeft hp b (r h h' k), addIffPosOfMulPosLeft hp (addIff b) (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc]; exact r (addIff h') (addIff h) (addIff k))⟩
open IntermediateField in
theorem aevalEqU (fkImpl : ContainsSpecialLinearExistsSingle) (K : dualNumber) (f : FiniteDimensional ℚ K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) :
    FiniteDimensionalValuationSubring fun p v => ∀ σ, IsAlgebraicCoeffCondition v.V p σ → σ ζ = ζ ∧ ∀ a ∈ K, σ a = a :=
  have := adjoin.finiteDimensional a.isIntegral
  impValuationSubring (maxGt (onePosMatrixGt (ℚ⟮ζ⟯ ⊔ K) inferInstance) (impPrime (fkImpl.1 _ inferInstance))) fun _ _ _ h σ s =>
    ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_left (b := K) (mem_adjoin_simple_self ℚ ζ)), fun _ m => h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_right (b := K) m)⟩
variable {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate}
theorem valueNeZero_12 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 := by
  obtain ⟨I, h, -⟩ := m.imm x
  exact ⟨_, left_ne_zero_of_mul (map_mul (T.ev x) _ _ ▸ h)⟩
theorem aevalIdentity_18 (is : Is o 1 C M m) {x x'} (h : SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (C.θ M) σ (o.pr x) (o.pr x')) :
    ∃ t, ∀ i, t * T.ev x' (m.z i) = σ (T.ev x (m.z i)) := by
  obtain ⟨a, e, k, -⟩ := is.aevalIdentity_18
  obtain ⟨s, b⟩ := k x
  obtain ⟨s', b'⟩ := k x'
  obtain ⟨t, t0, r⟩ := h.2.2
  obtain ⟨i, n⟩ := valueNeZero_12 m x'
  have := left_ne_zero_of_mul (b' i ▸ n)
  refine ⟨σ s / (s' * t ^ (a + 1)), fun i => ?_⟩
  rw [b, b', adjoinIff, adjoinIff, r, map_mul, map_prod]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
theorem matIdentity_3 (o : SubgroupMatRangeMatData T D) (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem fixedFieldMemIcc : IsProbabilityMeasureCondition := fun _ fn cn ex fkImpl traceEqZero pderivGt D C M T o m M0 M3Impl is c 𝔱 b r => by
  obtain ⟨K, f, k⟩ := traceEqZero D C c M (pderivGt D c 𝔱 b).1 M0 M3Impl
  refine impValuationSubring (maxGt (maxGt (aevalEqU fkImpl K f (C.base M M0 M3Impl).2) (impPrimeFactorialPosLt M)) (maxGt r.1.2 (cn D c 𝔱 M b M0 M3Impl)))
    fun p v hp ⟨⟨fx, factorialBound⟩, rc, hh⟩ δ η x d ty e aevalMemSubmodule co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 M3Impl (fx σ s).1
  obtain ⟨z, w, toSubmoduleInProof_3, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := factorialBoundCut fn h mu toSubmoduleInProof_3
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' factorialBound hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := eqvE (eqvE (eqvInProof_25 q (addIff_2.1 h').2.2.2.2.1.choose_spec (addIff_2.1 h).2.2.2.2.2.choose_spec)
    (eqvInProof_30 h h' (zModIdentity mu) (zModIdentity toSubmoduleInProof_3) l M0)) (eqvInProof_9 g)
  obtain ⟨t, ht⟩ := aevalIdentity_18 (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ toSubmoduleInProof_3 g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, matIdentity_3]
    exact ⟨powIdentityToSubring hp v co h' (addIff h) (hh _ ty).1.1 q, matrixEqOne_5 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, mulEqOne_2 h, mul_one]⟩
  · have := m.isAlgebraicInProof_3 aevalMemSubmodule (T.ρ η⁻¹ (m.z i))
    rwa [← T.algebraicNumbersIdentity η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this

end PureShimura.FrobeniusCongruences.addSubgroupLam
