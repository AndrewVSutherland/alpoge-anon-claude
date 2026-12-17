import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SNeMass
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SubringMvPolynomial2
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt
import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.adjoinFiniteDimensional
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K PureShimura.PowerSeriesExpansions.Q Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction dNotMemAdjoin)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open W (PowLePowRightOneLeTwoCondition KeepKeepData PrimeMatrixCondition)
open IsAlgebraicSubringCondition_2.Q (valueNonposIsIntegral leCiSupOfLeLeRflLe mapIsIntegralIntMapMulLe tLeFinrank)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d k : ℕ} {α β : FlipCondition D.n ℚ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {x y y' : MatrixMvPolynomialCondition D.n ℝ} {v v' : MatrixSubmoduleArithmeticAction p}

theorem aevalIdentity_353 {a : ℂ} (h : IsIntegral ℤ a) : ∃ B, PowLePowRightOneLeTwoCondition B a := by
  obtain ⟨P, m, e⟩ := id h
  obtain ⟨b, hb⟩ := ((P.rootSet_finite ℂ).image norm).bddAbove
  exact ⟨b, h, fun σ => (hb ⟨_, (Polynomial.mem_rootSet_of_ne m.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a P).trans
    ((congrArg σ e).trans (map_zero σ))), rfl⟩).trans (by linarith [_root_.Real.add_one_le_exp b])⟩
theorem vanishingIdealIff (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (C : D.BaseBaseIsAlgebraicYData) : IsAlgebraicSubringCondition_2.AlgImpl C := by
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (lieClosure D).2.2 ⊤ D.y₀ ⟨AutomorphicForms.P.mvPolynomialEqSum, fun _ _ _ _ => trivial, L.yMemSubmodule⟩⟩
  have n := (C.base 3 three_pos dvd_rfl).1.model.ne y cm.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n
  choose a a0 ha using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1
    (AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure auImpl lieClosure mkHu C three_pos dvd_rfl cm i j))).exists_integral_multiple
  choose B hB using fun i => aevalIdentity_353 (a := (∏ i, a i : ℤ) / C.θ 3 y j * C.θ 3 y i) (by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    convert (ha i).zsmul c using 1
    rw [e, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  exact ⟨y, cm.1, b, n, _, div_ne_zero (Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => a0 i)) hj,
    fun i => W.ConsInjectiveIffLinearIndependentTheory.mono (hB i) (hb ⟨i, rfl⟩)⟩
theorem derivativeInProof_2 (v : MatrixSubmoduleArithmeticAction p) (d0 : 0 < d) (h : d < p) : v.ν d = 1 := by
  have i : ∀ a : ℤ, v.ν a ≤ 1 := fun a => mapIsIntegralIntMapMulLe v isIntegral_algebraMap
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_of_lt_prime d0.ne' h v.hp.1))
  have := v.sumLeMul (a * p) (b * d)
  rw [show (a * p + b * d : ℂ) = 1 by exact_mod_cast e, map_one, map_mul, map_mul, v.hp.2] at this
  refine (i d).antisymm ((le_max_iff.1 this).elim (fun q => absurd q (mul_lt_one_of_nonneg_of_lt_one_right (i a) (by positivity)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt))).not_ge) fun q => q.trans (mul_le_of_le_one_left (v.ν.nonneg _) (i b)))
theorem bLeFinrank (factorialBoundIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (v : MatrixSubmoduleArithmeticAction p) (h : D.OpensDifferentiableAtToMulData f) {A : ℝ} (b : ∀ y ∈ D.X, v.ν (f y) ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) : f y = f y' := by
  obtain ⟨β, hβ⟩ := (factorialBoundIdentity D).1
  obtain ⟨cd, c⟩ := AlgebraicCoordinates.K.ex factorialBoundIdentity hβ
  rcases (c.analyticAtGtPolynomial h).is_constant_or_isOpen c.comapIffValuation.isPreconnected with ⟨w, e⟩ | o
  · rw [← (c.inv y m).2, ← (c.inv y' m').2]; exact (e _ (c.inv y m).1).trans (e _ (c.inv y' m').1).symm
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ)⁻¹) (by
    rw [norm_inv, Complex.norm_natCast]; exact inv_lt_one_of_one_lt₀ p1)).const_add (f y)
  obtain ⟨n, ⟨z, z1Impl, z2Impl⟩, q⟩ := ((t.eventually ((o _ le_rfl c.op).mem_nhds ⟨_, (c.inv y m).1, by
    simp only [(c.inv y m).2, add_zero]⟩)).and ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_gt_atTop (A + A))).exists
  have := v.ν.sub_le_add (f (AlgebraicCoordinates.mvPolynomialEqAeval D β z)) (f y)
  rw [show f _ = _ from z2Impl, add_sub_cancel_left, map_pow, map_inv₀, v.hp.2, inv_inv, ← show f _ = _ from z2Impl] at this
  exact absurd (this.trans (add_le_add (b _ (c.mem z z1Impl).1) (b y m))) q.not_ge
theorem coeffEqSupport (factorialBoundIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (h : D.OpensDifferentiableAtToMulData f) {A : ℝ} {n : ℕ} (b : ∀ y ∈ D.X, v.ν (f y) * dNotMemAdjoin C v y ^ n ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    v.ν (f y) * dNotMemAdjoin C v y ^ n ≤ v.ν (f y') * dNotMemAdjoin C v y' ^ n := by
  obtain ⟨-, i, e⟩ := valuePos_17 (C := C) v m
  have l : ∀ y, v.ν (f y * C.θ 3 y i ^ n) ≤ v.ν (f y) * dNotMemAdjoin C v y ^ n := fun y => by
    rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.ν.nonneg _) (leCiSupBddAboveRangeLe_2 v y i) _) (v.ν.nonneg _)
  rw [e, ← map_pow, ← map_mul, bLeFinrank factorialBoundIdentity v (f := fun y => f y * C.θ 3 y i ^ n) ((AlgebraicCoordinates.K.submoduleInProof_44 D).mul_mem h ((AlgebraicCoordinates.K.submoduleInProof_44 D).pow_mem
    ((C.base 3 three_pos dvd_rfl).1.differentiableAtGtTop i).1 n)) (fun y q => (l y).trans (b y q)) m m']
  exact l y'
theorem normStrictBound (factorialBoundIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (h : D.OpensDifferentiableAtToMulData f) {R : MatrixMvPolynomialCondition D.n ℝ → ℝ} {A δ : ℝ} {e e' : ℕ} (δ0 : 0 < δ) (b : ∀ y ∈ D.X, 0 < R y ∧ R y ≤ A ∧ 1 ≤ A * R y ∧
    δ * (v.ν (f y) * R y * dNotMemAdjoin C v y ^ e) ≤ dNotMemAdjoin C v y ^ e' ∧ δ * dNotMemAdjoin C v y ^ e' ≤ v.ν (f y) * R y * dNotMemAdjoin C v y ^ e) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    δ ^ 2 * R y ≤ R y' := by
  have n := fun y q (l : ℕ) => pow_pos (valuePos_17 (C := C) (x := y) v q).1 l
  have A0Impl := (b y m).1.trans_le (b y m).2.1
  have r := (b y m).1
  have r' := (b y' m').1
  have can : ∀ {a b c : ℝ}, 0 < c → a * c ≤ b * c → a ≤ b := fun h k => le_of_mul_le_mul_right k h
  rcases le_total e' e with i | i <;> obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le i <;> simp only [pow_add] at b
  · have c : ∀ y ∈ D.X, δ * (v.ν (f y) * dNotMemAdjoin C v y ^ l * R y) ≤ 1 ∧ δ ≤ v.ν (f y) * dNotMemAdjoin C v y ^ l * R y := fun y q =>
      ⟨can (n y q e') (by linarith [(b y q).2.2.2.1]),
        can (n y q e') (by linarith [(b y q).2.2.2.2])⟩
    have k := coeffEqSupport factorialBoundIdentity h (A := A / δ) (fun y q => (le_div_iff₀ δ0).2 (by
      nlinarith [mul_le_mul_of_nonneg_left (c y q).1 A0Impl.le, mul_le_mul_of_nonneg_left (b y q).2.2.1
        (mul_nonneg (mul_nonneg (v.ν.nonneg (f y)) (n y q l).le) δ0.le)])) m' m
    nlinarith [mul_le_mul_of_nonneg_left ((c y' m').2.trans (mul_le_mul_of_nonneg_right k r'.le)) (mul_pos δ0 r).le,
      mul_le_mul_of_nonneg_right (c y m).1 r'.le]
  · have pairIdentity : ∀ y ∈ D.X, f y ≠ 0 := fun y q z => by
      have := (b y q).2.2.2.2
      rw [z, map_zero, zero_mul, zero_mul] at this
      exact this.not_gt (mul_pos δ0 (mul_pos (n y q _) (n y q _)))
    have c : ∀ y ∈ D.X, δ * R y ≤ v.ν (f y)⁻¹ * dNotMemAdjoin C v y ^ l ∧ δ * (v.ν (f y)⁻¹ * dNotMemAdjoin C v y ^ l) ≤ R y := fun y q => by
      have := v.ν.pos (pairIdentity y q)
      rw [map_inv₀, le_inv_mul_iff₀ this, mul_left_comm δ, inv_mul_le_iff₀ this]
      exact ⟨can (n y q e) (by linarith [(b y q).2.2.2.1]),
        can (n y q e) (by linarith [(b y q).2.2.2.2])⟩
    obtain ⟨β, hβ⟩ := (factorialBoundIdentity D).1
    obtain ⟨cd, o⟩ := AlgebraicCoordinates.K.ex factorialBoundIdentity hβ
    have k := coeffEqSupport factorialBoundIdentity (f := fun y => (f y)⁻¹) (o.differentiableAtGtTop.2 ((o.differentiableAtGtTop.1 h).inv fun z q => pairIdentity _ (o.mem z q).1)) (A := A / δ)
      (fun y q => (le_div_iff₀' δ0).2 ((c y q).2.trans (b y q).2.1)) m m'
    rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((c y m).1.trans k) δ0.le).trans (c y' m').2

variable (C v k α y) in
def submoduleInProof_30 : ℝ := dNotMemAdjoin C v (algebraicIndependentEqZero α y) / (v.ν (D.castGt (idealEqFinrank α) y) ^ k * dNotMemAdjoin C v y)
variable (cn : AutomorphicForms.BasisAevalIdentityCondition)
include cn
theorem cardStrictBound_2 (h : DenEqvCondition D D d α) (m : y ∈ D.X) : 0 < v.ν (D.castGt (idealEqFinrank α) y) ^ k * dNotMemAdjoin C v y :=
  mul_pos (pow_pos (v.ν.pos (castGtDistinct_2 cn h m).1) k) (valuePos_17 v m).1
theorem submoduleIdentity_196 (h : DenEqvCondition D D d α) (m : y ∈ D.X) : (∀ i, v.ν (Q.sNeMass k α (C.θ 3 · i) y) / dNotMemAdjoin C v y ≤ submoduleInProof_30 C k α y v) ∧
    ∃ i, submoduleInProof_30 C k α y v = v.ν (Q.sNeMass k α (C.θ 3 · i) y) / dNotMemAdjoin C v y := by
  simp only [Q.sNeMass, map_div₀, map_pow, div_div, submoduleInProof_30]
  exact ⟨fun i => div_le_div_of_nonneg_right (leCiSupBddAboveRangeLe_2 v _ i) (cardStrictBound_2 cn h m).le,
    (valuePos_17 v (x := algebraicIndependentEqZero α y) (h.2.1.2 y m)).2.imp fun i e => by rw [e]⟩
theorem submodulePos (h : DenEqvCondition D D d α) (m : y ∈ D.X) : 0 < submoduleInProof_30 C k α y v := div_pos (valuePos_17 v (h.2.1.2 y m)).1 (cardStrictBound_2 cn h m)
theorem rtImpl (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d β) (m : y ∈ D.X) (m' : x ∈ D.X) (e : ∀ i j, v.ν (Q.sNeMass k α (C.θ 3 · i) y / C.θ 3 y j) =
    v'.ν (Q.sNeMass k β (C.θ 3 · i) x / C.θ 3 x j)) : submoduleInProof_30 C k α y v ≤ submoduleInProof_30 C k β x v' := by
  simp only [map_div₀] at e
  obtain ⟨i, a⟩ := (submoduleIdentity_196 (C := C) (k := k) (v := v) cn h m).2
  obtain ⟨b, i', a'⟩ := submoduleIdentity_196 (C := C) (k := k) (v := v') cn h' m'
  obtain ⟨-, j, c⟩ := valuePos_17 (C := C) v' m'
  have := submodulePos (C := C) (k := k) (v := v') cn h' m'
  rw [a', c, ← e] at this
  rw [a]
  refine le_trans (div_le_div_of_nonneg_left (v.ν.nonneg _) ((v.ν.nonneg _).lt_of_ne fun z => ?_) (leCiSupBddAboveRangeLe_2 v y j)) (e i j ▸ c ▸ b i)
  rw [← z, div_zero] at this; exact this.false
theorem valuationLePow (sl : AdelicGaloisAction.SL) (finrankEqProd : MvPolynomialTotalDegreeCondition_11) (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k) (h : DenEqvCondition D D d α) : ∃ A, ∀ y ∈ D.X, submoduleInProof_30 C k α y v ≤ A ∧ 1 ≤ A * submoduleInProof_30 C k α y v := by
  have u : ∀ α, DenEqvCondition D D d α → ∃ A, ∀ y ∈ D.X, submoduleInProof_30 C k α y v ≤ A := fun α h => by
    obtain ⟨M, m, s⟩ := (sl D _ (subsemiringDep_5 h)).1 3 three_pos
    choose c c0 hc using fun i => ((finrankEqProd D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (Q.sNeMass k α (C.θ 3 · i))).2
      (by rw [mul_one]; exact subringInProof_38 (s k _ (subringGt_2 w i)) (dvd_mul_right _ _))
    obtain ⟨A, a⟩ := (Set.finite_range fun i => (v.ν (c i))⁻¹).bddAbove
    refine ⟨A, fun y q => (submoduleIdentity_196 cn h q).2.elim fun i e => e.trans_le (le_trans ?_ (a ⟨i, rfl⟩))⟩
    rw [div_le_iff₀ (valuePos_17 v q).1, le_inv_mul_iff₀ (v.ν.pos (c0 i)), ← map_mul, ← pow_one (dNotMemAdjoin C v y)]
    exact (hc i).2.1 y q
  obtain ⟨A, a⟩ := u α h
  obtain ⟨B, b⟩ := u _ (addIff h)
  refine ⟨max A B, fun y q => ⟨(a y q).trans (le_max_left _ _), le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((b (algebraicIndependentEqZero α y) (h.2.1.2 y q)).trans (le_max_right _ _)) (submodulePos cn h q).le)⟩⟩
  have c := congrArg (v.ν · ^ k) ((castGtDistinct_2 cn h q).2 α⁻¹)
  simp only [mulEqOne_2 h, singleIdentity_4, AutomorphicForms.P.castGtEqOne cn q, map_one, one_pow, map_mul, mul_pow] at c
  rw [submoduleInProof_30, submoduleInProof_30, ← mulIdentity_6, mulEqOne_2 h, adjoinIff, div_mul_div_comm, mul_mul_mul_comm, ← c, one_mul, mul_comm,
    div_self (mul_pos (valuePos_17 v (x := algebraicIndependentEqZero α y) (h.2.1.2 y q)).1 (valuePos_17 v q).1).ne']
omit cn in
theorem prodEqZero (fn : YUCondition) {τ x' u u' B} (h : DenEqvCondition D D d β) (b : SubgroupZModCondition.isAlgebraicIff B = (d : ℚ) • β) (m : C.SrcTgtCoreConditionToRData τ y x u) (m' : C.SrcTgtCoreConditionToRData τ (algebraicIndependentEqZero β y) x' u') :
    ∃ α A, DenEqvCondition D D d α ∧ SrcSubMembershipConstSrcData u u' β α ∧ SubgroupZModCondition.isAlgebraicIff A = (d : ℚ) • α ∧ ∀ N, 0 < N → expSym N (u' N * B) (A * u N) := by
  have co : ∀ {τ y x u}, C.SrcTgtCoreConditionToRData τ y x u → AdelicGaloisAction.ExpSymMatrixCondition u := fun m => (C.wf _ _ _ _ m).2.2.2.1
  have lieLeNorm : ∀ {y x u}, C.SrcTgtCoreConditionToRData τ y x u → ∃ w, AdelicGaloisAction.ExpSymMatrixCondition w ∧ AdelicGaloisAction.mvPolynomialIsHomogeneous_2 u * AdelicGaloisAction.mvPolynomialIsHomogeneous_2 w = 1 := fun m => (C.inv _ _ _ _ m).imp fun w k =>
    ⟨co k.1, mul_eq_one_comm.1 ((AdelicGaloisAction.mulEqSurjective _ _).symm.trans ((AdelicGaloisAction.mapMatrixEqMul k.2).trans AdelicGaloisAction.submonoidDepCondition))⟩
  have it : ∀ {y x u y' x' u' α β B}, C.SrcTgtCoreConditionToRData τ y x u → C.SrcTgtCoreConditionToRData τ y' x' u' → AdelicGaloisAction.mvPolynomialIsHomogeneous_2 u' * AdelicGaloisAction.idealSpan_2 β = AdelicGaloisAction.idealSpan_2 α * AdelicGaloisAction.mvPolynomialIsHomogeneous_2 u → SubgroupZModCondition.isAlgebraicIff B = (d : ℚ) • β →
      ∃ A, SubgroupZModCondition.isAlgebraicIff A = (d : ℚ) • α := fun {_ _ _ _ _ _ _ _ B} m m' l b => by
    obtain ⟨w, w1Impl, w2Impl⟩ := lieLeNorm m
    exact (AdelicGaloisAction.existsNumMatrix (((co m').mul (.const B)).mul w1Impl) (by
      rw [AdelicGaloisAction.mulEqSurjective, AdelicGaloisAction.mulEqSurjective, AdelicGaloisAction.ofRealHomInProof, show AdelicGaloisAction.isAlgebraicIff B = _ from b, map_smul, map_smul, mul_smul_comm, l, smul_mul_assoc, mul_assoc, w2Impl,
        mul_one])).imp fun _ => Eq.symm
  obtain ⟨α, a1, a2, -⟩ := fn D D C C τ β y x x' u u' h.2.1 m m'
  obtain ⟨α', c1, c2, -⟩ := fn D D C C τ β⁻¹ (algebraicIndependentEqZero β y) x' x u' u (addIff h).2.1 m' (show C.SrcTgtCoreConditionToRData τ (algebraicIndependentEqZero β⁻¹ (algebraicIndependentEqZero β y)) x u by
    rwa [← mulIdentity_6, mulEqOne_2 h, adjoinIff])
  have l := (AdelicGaloisAction.idealSpanIff (co m) (co m')).1 a2
  have l' := (AdelicGaloisAction.idealSpanIff (co m') (co m)).1 c2
  obtain ⟨w, -, w2Impl⟩ := lieLeNorm m'
  have e : α * α' = 1 := AdelicGaloisAction.injectiveIdealSpan (by
    rw [AdelicGaloisAction.idealSpanIdentity, ← mul_one (AdelicGaloisAction.idealSpan_2 α'), ← w2Impl, ← mul_assoc (AdelicGaloisAction.idealSpan_2 α'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (AdelicGaloisAction.mvPolynomialIsHomogeneous_2 u'), ← AdelicGaloisAction.idealSpanIdentity,
      mulEqOne_3 h, AdelicGaloisAction.idealSpanEqOne, mul_one, w2Impl])
  obtain rfl := inv_eq_right_inv e
  obtain ⟨A, a⟩ := it m m' l b
  exact ⟨α, A, addIff_2.2 ⟨h.1, e, a1, c1, ⟨A, a⟩, (addIff_2.1 h).2.2.2.2.2.elim fun _ => it m' m l'⟩, a2, a, (AdelicGaloisAction.expSymIffIdealSpan (co m) (co m')).2 (by
    rw [show AdelicGaloisAction.isAlgebraicIff B = _ from b, show AdelicGaloisAction.isAlgebraicIff A = _ from a, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, l])⟩
theorem traceMemSpan (fn : YUCondition) (nm : H.PtsTailGtCondition) (w : ∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ (τ : ℂ ≃+* ℂ) d β, τ ζ = ζ →
    τ (C.ζ 3) = C.ζ 3 → DenEqvCondition D D d β → ∃ α, DenEqvCondition D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.sNeMass k β (C.θ 3 · i) y / C.θ 3 y j) = Q.sNeMass k α (C.θ 3 · i) x / C.θ 3 x j := (nm D C k w).imp fun ζ z => ⟨z.1, fun τ d β t t' h => by
  obtain ⟨B, b⟩ := (addIff_2.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ AutomorphicForms.P.mvPolynomialEqSum
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, DenEqvCondition D D d α ∧ SubgroupZModCondition.isAlgebraicIff A = (d : ℚ) • α ∧ expSym (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.sNeMass k β (C.θ 3 · i) y / C.θ 3 y j) = Q.sNeMass k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (algebraicIndependentEqZero β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, a4Impl⟩ := prodEqZero fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.sNeMass, div_div]; exact z.2 τ y x x' s r β α t (subsemiringDep_5 h) (subsemiringDep_5 a1) s1 r1 a2 i j⟩
    have e1 := AdelicGaloisAction.expSymIffCastRingHom.1 (a4Impl _ M0)
    have e2 := AdelicGaloisAction.expSymIffCastRingHom.1 (i _ M0)
    simp only [Matrix.map_mul, AdelicGaloisAction.expSymIffCastRingHom.1 s2, AdelicGaloisAction.expSymIffCastRingHom.1 r2, AdelicGaloisAction.expSymIffCastRingHom, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ AutomorphicForms.P.mvPolynomialEqSum
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, c3Impl, x, ofNatCond, ofNatCond_2⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := isOpenMemTarget c1 a1 c2 a2 (AdelicGaloisAction.expSym_2 c3Impl (AdelicGaloisAction.isSymmInProof a3))
  exact ⟨x, ofNatCond, fun i j => by rw [ofNatCond_2, mulIdentity_199 cn (w i) g a1 ofNatCond]⟩⟩

end PureShimura.PowerSeriesExpansions.adjoinFiniteDimensional
