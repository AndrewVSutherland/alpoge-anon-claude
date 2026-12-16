import P.MixedShimuraVarieties.LieAlgebraLifts.SubMembershipValuationPrimes
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.AbsOneTrace
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.MixedShimuraVarieties.LieAlgebraLifts.KillToR

set_option autoImplicit false
noncomputable section
namespace MixedShimura.DvdNatAbsTraceTransposeTheory
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.MonodromyBounds PureShimura.MonodromyBounds.Ab PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow cardInProof_3 normSubLeAddLeAdd normOneClassMatrix powBoundInProof_26 tracePos fromBlocksIdentity)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {D : Dt}

theorem adjugateEqPerm (κ : Type) [Fintype κ] : ∃ c : ℕ, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  obtain ⟨c, hc⟩ := powBoundInProof_26 (Fintype.card κ).factorial (Fintype.card κ)
  refine ⟨c, fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, toOverBaseChange, mvPolynomialAeval_74⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact toOverBaseChange (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (mvPolynomialAeval_74 (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert f3Impl.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem traceIdentity_52 {R : Type} [CommRing R] (x s : FlipCondition n R) :
    (x * s).trace = (fun k : Fin n × Fin n => s k.2 k.1) ⬝ᵥ fun k => x k.1 k.2 := by
  simp [trace, mul_apply, dotProduct, Fintype.sum_prod_type, mul_comm]
theorem singleEqMul_5 {R : Type} [CommRing R] (u x : FlipCondition n R) (a b : Fin n) :
    (u * (single a b 1 * x - x * single a b 1)).trace = (x * u - u * x) b a := by
  rw [mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← trace_sub, ← sub_mul, trace_mul_single]
  simp
theorem mulIdentity_7 (a b : FlipCondition n ℤ) : isAlgebraicIff (a * b) = isAlgebraicIff a * isAlgebraicIff b := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem weierstrassPIdentity (W K : FlipCondition n ℤ) : ∃ c : ℕ, ∀ (τ : Type) (x : τ → FlipCondition n ℤ) (B : ℝ), 2 ≤ B → (∀ i, Bd B (x i)) →
    (∀ u : FlipCondition n ℚ, (∀ i, Commute (isAlgebraicIff (x i)) u) → (∀ z, (∀ i, Commute (isAlgebraicIff (x i)) z) → (u * (isAlgebraicIff W * zᵀ * isAlgebraicIff K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : FlipCondition n ℤ), (∀ z, (∀ i, Commute (isAlgebraicIff (x i)) (isAlgebraicIff z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, Dv l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  obtain ⟨c, hc⟩ := adjugateEqPerm (Fin n × Fin n)
  obtain ⟨c₁, H⟩ := ThetaFunctions.Z.z1Impl (Fin n)
  obtain ⟨a, ha⟩ := powBoundInProof_26 (2 * Fintype.card (Fin n)) 1
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin n × Fin n => max ‖W p.1 p.2‖ ‖K p.1 p.2‖
  obtain ⟨k, hk⟩ := powBoundInProof_26 (Fintype.card (Fin n) * Fintype.card (Fin n) * C * C) ((a + 2) * c₁)
  refine ⟨(k + a + 1) * c, fun τ x B hB hx nd => ?_⟩
  have b1Impl := one_le_two.trans hB
  let S : Set (FlipCondition n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, Bd (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : Bd 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact xLePow (normSubLeAddLeAdd (cardInProof_3 this (hx i)) (cardInProof_3 (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : FlipCondition n ℚ, (∀ s ∈ S, (u * isAlgebraicIff s).trace = 0) ↔ ∀ i, Commute (isAlgebraicIff (x i)) u := fun u => by
    have e : ∀ i a b, (u * isAlgebraicIff (single a b 1 * x i - x i * single a b 1)).trace = (isAlgebraicIff (x i) * u - u * isAlgebraicIff (x i)) b a := fun i a b => by
      rw [← singleEqMul_5, isAlgebraicIff, Matrix.map_sub _ Int.cast_sub, ← isAlgebraicIff, ← isAlgebraicIff, mulIdentity_7, mulIdentity_7, show isAlgebraicIff (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have smImpl := (H (Submodule.span ℚ (isAlgebraicIff '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, prodEqMul⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (isAlgebraicIff (x i)) (isAlgebraicIff z)) ∧ Bd ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ b1Impl (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ b1Impl (by omega))
    · exact (cardInProof_3 (cardInProof_3 (fun i j => (le_max_left _ _).trans (hC (i, j))) (normOneClassMatrix (xLePow h (ThetaFunctions.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ b1Impl (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * isAlgebraicIff s).trace = 0 := fun s m => (traceIdentity_52 _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : FlipCondition n ℚ, (of (Function.curry u) * (isAlgebraicIff W * zᵀ * isAlgebraicIff K)).trace = ((isAlgebraicIff K * of (Function.curry u) * isAlgebraicIff W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (ThetaFunctions.Z.traceEqZero_3 ?_ (smImpl fun y hy => ThetaFunctions.Z.traceEqZero_3 (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [mulIdentity_7, mulIdentity_7]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => prodEqMul l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← traceIdentity_52]
  · exact singleEqMul_5 w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _

section
variable {R : Type} [CommRing R]
variable (D) in
def isNilpotentMemSubmodule (S v : FlipCondition D.n R) : FlipCondition D.n R := ∑ i, ∑ j, S i j • ⁅ad D.L R (Pi.single i 1), ⁅ad D.L R (Pi.single j 1), v⁆⁆
theorem mulEqSum_23 (P Q v : FlipCondition D.n R) : isNilpotentMemSubmodule D (P * Qᵀ) v = ∑ k, ⁅ad D.L R (Pᵀ k), ⁅ad D.L R (Qᵀ k), v⁆⁆ := by
  have e : ∀ a : MatrixMvPolynomialCondition D.n R, ad D.L R a = ∑ i, a i • ad D.L R (Pi.single i 1) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a, sumIdentity_2]
    simp only [matrixMapSmulEq]
  simp only [isNilpotentMemSubmodule, e (Pᵀ _), e (Qᵀ _), sum_lie, lie_sum, smul_lie, lie_smul, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    transpose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
  simp only [mul_comm]
theorem smulSumMatrixEq (c : R) (S v : FlipCondition D.n R) : isNilpotentMemSubmodule D (c • S) v = c • isNilpotentMemSubmodule D S v := by
  simp only [isNilpotentMemSubmodule, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]
theorem singleCastEq {S : Type} [CommRing S] (f : R →+* S) (P v : FlipCondition D.n R) : (isNilpotentMemSubmodule D P v).map f = isNilpotentMemSubmodule D (P.map f) (v.map f) := by
  have e : ∀ (R : Type) [CommRing R] i, ad D.L R (Pi.single i 1) = (D.L.c i).map Int.cast := fun R _ i => by
    rw [matrixIdentity_13, matrixInProof_14, Fintype.linearCombination_apply_single, one_smul]
  ext a b
  simp [isNilpotentMemSubmodule, Ring.lie_def, e, Matrix.sum_apply, mul_apply]
theorem matrixEqMul_24 (g P : FlipCondition n R) (k : Fin n) : (g * P)ᵀ k = g *ᵥ Pᵀ k := rfl
theorem mulIdentity_1161 {g g' K : FlipCondition D.n R} (h : MvPolynomialIsHomogeneousCondition D.L g) (e : g * g' = 1) (k : K * isKillingDistinct D.L R = 1) (P v : FlipCondition D.n R) :
    isNilpotentMemSubmodule D (g * P * g' * K) (g * v * g') = g * isNilpotentMemSubmodule D (P * K) v * g' := by
  have e' := mul_eq_one_comm.1 e
  have a : g' * K = K * gᵀ := by
    rw [← one_mul (g' * K), ← k, ← h.isKillingDistinct e, ← mul_one (K * gᵀ), ← mul_eq_one_comm.1 k]
    simp only [mul_assoc, ← mul_assoc g g', e, one_mul]
  have b : ∀ A B : FlipCondition D.n R, ⁅g * A * g', g * B * g'⁆ = g * ⁅A, B⁆ * g' := fun A B => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc g' g, e', one_mul]
  rw [mul_assoc _ g', a, ← mul_assoc, mul_assoc g P, ← mul_one g, mulEqSum_23, mul_one, ← mul_one (P * K), ← transpose_one, mulEqSum_23,
    transpose_one, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [matrixEqMul_24, h.singleIdentity_3 e, ← b, ← b, ← h.singleIdentity_3 e ((1 : FlipCondition D.n R) i), ← transpose_one, ← matrixEqMul_24, mul_one]
end
theorem matrixInProof_58 : (isKillingDistinct D.L ℚ)⁻¹ * isKillingDistinct D.L ℚ = 1 := nonsing_inv_mul _ (detNeZero D.mem).isUnit

theorem hpMvPolynomial (m0 : modelInProof_2) (mvPolynomialInProof : K) (addBound_52 : ValuationPrimesExpSymCondition) : SubgroupSubalgebraStabCondition_2 := by
  rintro D C s v w h ⟨V, N, p, q, t, hp, e⟩ σ u m
  obtain ⟨u', wf, -⟩ := (m0 D (linExpSym C) σ s s u m).1
  obtain ⟨p', hp', c⟩ := ((mvPolynomialInProof D u u' wf V V (addBound_52 D C σ s u V m t)).2.2.2.2 le_rfl).2 N p N hp ⟨hp.1, fun a => ⟨_, hp.2 a⟩⟩
  have : isAlgebraicIff p' = isAlgebraicIff p := mulVec_injective (funext fun x => sub_eq_zero.1 (matrixLeBot hp ⟨sub_mem ((matrixIff_13.1 hp').2 x).1
    ((matrixIff_13.1 hp).2 x).1, by
      have := sub_mem ((matrixIff_13.1 hp).2 x).2 ((matrixIff_13.1 hp').2 x).2
      rwa [sub_mulVec, sub_mulVec, sub_sub_sub_cancel_left] at this⟩))
  have c := (expSymIffIdealSpan wf.c wf.c).1 c
  have k := mulIdentity_1161 wf.h wf.i (K := idealSpan_2 (isKillingDistinct D.L ℚ)⁻¹) (by rw [idealSpanIdentity_6, ← idealSpanIdentity, matrixInProof_58, idealSpanEqOne]) (idealSpan_2 (isAlgebraicIff p)) (idealSpan_2 (isAlgebraicIff v))
  rw [c, this, (expSymIffIdealSpan wf.c wf.c).1 (h σ u m), mul_assoc _ _ (mvPolynomialIsHomogeneous_2 u'), mul_assoc _ _ (mvPolynomialIsHomogeneous_2 u'), wf.i, mul_one, mul_one, ← idealSpanIdentity,
    ← show idealSpan_2 _ = isNilpotentMemSubmodule D (idealSpan_2 _) (idealSpan_2 _) from singleCastEq (algebraMap ℚ AdImpl) _ _] at k
  rw [expSymIffIdealSpan wf.c wf.c, show isAlgebraicIff w = q • isNilpotentMemSubmodule D _ _ from e, map_smul, mul_smul_comm, smul_mul_assoc]
  conv_rhs => rw [k, mul_assoc, wf.symm.i, mul_one]

theorem mulNonsingInvCancelRightNegMulEq {K A A' : FlipCondition n ℝ} (k : IsUnit K.det) (h : Aᵀ * K = -(K * A')) (u v : FlipCondition n ℝ) :
    fromBlocksIdentity K⁻¹ K ⁅A', u⁆ v = -fromBlocksIdentity K⁻¹ K u ⁅A, v⁆ := by
  have h' : K⁻¹ * Aᵀ = -(A' * K⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right K Aᵀ k, h, neg_mul, mul_neg, mul_assoc K, nonsing_inv_mul_cancel_left _ _ k]
  have := trace_mul_comm A' (u * K⁻¹ * vᵀ * K)
  rw [← sub_eq_zero, ← trace_sub] at this
  rw [eq_neg_iff_add_eq_zero, SiegelModularVarieties.GaloisOrbitLemmas.G.traceIdentity_14, SiegelModularVarieties.GaloisOrbitLemmas.G.traceIdentity_14, ← trace_add, ← this, Ring.lie_def, Ring.lie_def, transpose_sub,
    transpose_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) u * K⁻¹ * vᵀ * h - u * h' * vᵀ * K
section
variable {V : CoeffConstantZeroCondition D.n} {y y' : MatrixMvPolynomialCondition D.n ℝ} {N : ℕ} {p : FlipCondition D.n ℤ} (hp : D.AddSubmonoidFormIsHomogeneousData V N p) {v z : FlipCondition D.n ℝ}
include hp
theorem supportIdentity (h : ∀ a ∈ submoduleInProof_2 V, Dd a a z = 0) : fromBlocksIdentity (isKillingDistinct D.L ℝ)⁻¹ (isKillingDistinct D.L ℝ) (isNilpotentMemSubmodule D (spanInsert p * (isKillingDistinct D.L ℝ)⁻¹) v) z = 0 := by
  rw [← mul_one (spanInsert p * _), ← transpose_one, mulEqSum_23, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [mulNonsingInvCancelRightNegMulEq isUnitDet_3 (mulIdentity_13 _), matrixEqMul_24, show ⁅_, z⁆ = 0 from h _ (valuationEqOne_3 hp _), map_zero, neg_zero]
theorem aIdentity (o : D.SubSubmoduleCondition V y) (h : isNilpotentMemSubmodule D (spanInsert p * (isKillingDistinct D.L ℝ)⁻¹) v = 0) : ∀ a ∈ submoduleInProof_2 V, Dd a a v = 0 := by
  have M := TorCondition.posDefInProof o.1
  have k := (TorCondition.xMemPts o.1).1
  have mu := M.det_pos.ne'.isUnit
  obtain ⟨B, eB⟩ : ∃ B : FlipCondition D.n ℝ, B * Bᵀ = (D.summableGtExp y)⁻¹ := ⟨CFC.sqrt _, (congrArg _ (CFC.sqrt_nonneg _).posSemidef.1).trans
    (CFC.sqrt_mul_sqrt_self _ M.inv.posSemidef.nonneg)⟩
  have c0 : Commute (ad D.L ℝ y) (spanInsert p) := sub_eq_zero.1 ((spanInsertIffSubmodule hp o y).2 o.2.2)
  have c1 : matrixInProof_21 D.L y * spanInsert p = spanInsert p * matrixInProof_21 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  have e : spanInsert p * B * (spanInsert p * B)ᵀ = (N : ℝ) • (spanInsert p * (D.summableGtExp y)⁻¹) := by
    rw [transpose_mul, mul_assoc, ← mul_assoc B, eB, ← mul_nonsing_inv_cancel_right _ (spanInsert p)ᵀ mu, show (spanInsert p)ᵀ * _ = _ * spanInsert p from primrecGtPair hp o,
      mul_assoc (D.summableGtExp y), nonsing_inv_mul_cancel_left _ _ mu, ← mul_assoc, show spanInsert p * spanInsert p = _ • spanInsert p from natDegreeEqEval hp o, smul_mul_assoc]
  have s := mulEqSum_23 (matrixInProof_21 D.L y * (spanInsert p * B)) (spanInsert p * B) v
  rw [mul_assoc, e, matrixIdentity_446 o.1, mul_smul_comm, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, c1, mul_assoc _ _ (matrixInProof_21 D.L y), matrixEqOne_6 k, mul_one,
    smul_neg, ← neg_smul, smulSumMatrixEq, h, smul_zero] at s
  have s := congrArg (fromBlocksIdentity (D.summableGtExp y)⁻¹ (D.summableGtExp y) · v) s
  have j : ∀ b, (ad D.L ℝ b)ᵀ * D.summableGtExp y = -(D.summableGtExp y * ad D.L ℝ (matrixInProof_21 D.L y *ᵥ b)) := fun b => by
    rw [(matrixInProof_71 k).singleIdentity_3 (matrixEqOne_6 k), show D.summableGtExp y = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) from rfl, mul_neg, ← mul_assoc, mulIdentity_13]
    simp only [neg_mul, mul_assoc, ← mul_assoc (matrixInProof_21 D.L y) (matrixInProof_21 D.L y), matrixEqOne_6 k, one_mul]
  simp only [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply, matrixEqMul_24 (matrixInProof_21 D.L y), mulNonsingInvCancelRightNegMulEq mu (j _), Finset.sum_neg_distrib,
    zero_eq_neg] at s
  have t : ∀ i, ⁅ad D.L ℝ ((spanInsert p * B)ᵀ i), v⁆ = 0 := fun i => by_contra fun q => (tracePos M.inv M q).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (eq_or_ne ⁅ad D.L ℝ ((spanInsert p * B)ᵀ i), v⁆ 0).elim
      (fun z => by rw [z]; simp) fun z => (tracePos M.inv M z).le).1 s i (Finset.mem_univ i))
  intro a m
  have : ((N : ℝ) * N) • a = ∑ i, ((spanInsert p * B)ᵀ *ᵥ (D.summableGtExp y *ᵥ a)) i • (spanInsert p * B)ᵀ i := by
    rw [mul_smul, ← p3Impl hp o m, ← smul_mulVec, show SiegelModularVarieties.matrixInProof_33 p = spanInsert p from rfl, ← nonsing_inv_mul_cancel_right _ (spanInsert p) mu, ← smul_mul_assoc,
      ← e, nonsing_inv_mul_cancel_right _ _ mu, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_sum]
    simp only [op_smul_eq_smul]
  have := congrArg (fun b => ⁅ad D.L ℝ b, v⁆) this
  simp only [sumIdentity_2, matrixMapSmulEq, sum_lie, smul_lie, t, smul_zero, Finset.sum_const_zero] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 (valuationBound_7 hp).ne')
theorem submoduleBound_69 (addBound_3 : F.LieSubmoduleCondition) {A : CoeffConstantZeroCondition D.n} (o : D.SubSubmoduleCondition A y) (o' : D.SubSubmoduleCondition A y') (t : D.valuationPrimes V y) (le : V ≤ A)
    (h : submoduleInProof_2 A ⊓ D.pp y ≤ submoduleInProof_2 V) : submoduleInProof_2 A ⊓ D.pp y' ≤ submoduleInProof_2 V := by
  have k := (TorCondition.xMemPts o.1).1
  have le' := submoduleIff_2.2 le
  have id : V ≤ V ⊓ matrixInProof_96 D A V := t.2 _ (fun u a w b => ⟨t.1.2.1 u a.1 w b.1, FiniteDimensionalMatrixCondition.submoduleIffMul.2 fun x c => by
      rw [arithmeticEqMvPolynomial]
      exact add_mem (t.1.2.1 _ (FiniteDimensionalMatrixCondition.submoduleIffMul.1 a.2 x c) w b.1) (t.1.2.1 u a.1 _ (FiniteDimensionalMatrixCondition.submoduleIffMul.1 b.2 x c))⟩) (by
    rintro _ ⟨a, c, rfl⟩
    refine submoduleIdentity_4.ge ⟨a, toRMemSubmodule.2 fun φ => FiniteDimensionalMatrixCondition.submoduleIffMul.2 fun x m => ?_⟩
    have prodEqMul := TorCondition.submoduleMembership_21 o (o.2.2 x m)
    have z : ad D.L ℝ y *ᵥ (isAdicCompleteIdeal x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ isAdicCompleteIdeal x) = 0 := by
      rw [mulVec_add, mulVecLinApplyMulVecMulVecEq (x := ad D.L ℝ y *ᵥ isAdicCompleteIdeal x) o.1 ⟨_, rfl⟩, add_neg_cancel]
    rw [← matrixIdentity_24, ← matrixIdentity_12, ← add_sub_cancel_right (isAdicCompleteIdeal x) (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ isAdicCompleteIdeal x), subIdentity, sub_mulVec]
    refine toRMemSubmodule.1 (sub_mem (h ⟨lieSub_2 o.2.1 _ (add_mem (submoduleMembership m) prodEqMul) _ (le' a), _, (arithmeticEqMvPolynomial _ (isAdicCompleteIdeal x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ isAdicCompleteIdeal x) c).trans ?_⟩)
      (lieSub_2 t.1.2.1 _ (h ⟨prodEqMul, _, rfl⟩) _ a)) φ
    rw [z, valueEqZero, zero_mulVec, zero_add]; rfl)
  obtain ⟨a, a1, a2⟩ := (addBound_3 D A y' o').2.2.1
  have normedFieldEqNorm : ∀ b ∈ submoduleInProof_2 V, ad D.L ℝ y' *ᵥ b ∈ submoduleInProof_2 V := fun b m => by
    have := submoduleIff_4.1 a2 b (le' m)
    rw [mulVecDotProductEq, neg_eq_zero, subIdentity, sub_mulVec, sub_eq_zero] at this
    exact this ▸ submoduleMembership_3 (fun x c w d => submoduleMembership (FiniteDimensionalMatrixCondition.submoduleIffMul.1 (id d).2 x c)) a a1 b m
  rintro b ⟨m, q⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ad D.L ℝ y' *ᵥ ((N : ℝ) • ad D.L ℝ y' *ᵥ b - spanInsert p *ᵥ ad D.L ℝ y' *ᵥ b) := ⟨_, rfl⟩
  have w1Impl : w ∈ submoduleInProof_2 A := hw ▸ TorCondition.submoduleMembership_21 o' (sub_mem (Submodule.smul_mem _ _ (TorCondition.submoduleMembership_21 o' m)) (le' (valuationEqOne_3 hp _)))
  have w2Impl : ad D.L ℝ y *ᵥ w = 0 := mulEqZero t.1 (h ⟨TorCondition.submoduleMembership_21 o w1Impl, _, rfl⟩) fun z c => by
    rw [vecMulTransposeDotProductMulVecEq, hw, vecMulTransposeDotProductMulVecEq, sub_dotProduct, smul_dotProduct, show (spanInsert p *ᵥ _) ⬝ᵥ _ = _ from subInProof_7 hp _ (normedFieldEqNorm _ (TorCondition.submoduleMembership_21 t.1 c)),
      smul_eq_mul, sub_self, neg_zero, neg_zero]
  have submoduleExpSym : w = 0 := by_contra fun z => by
    have u := (TorCondition.posDefInProof o.1).dotProduct_mulVec_pos z
    have u' := (TorCondition.posDefInProof o'.1).dotProduct_mulVec_pos z
    rw [star_trivial, TorCondition.traceIdentity_2, matrixInProof_21, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec] at u u'
    rw [w2Impl, mulVec_zero, smul_zero, add_zero] at u
    rw [mulVecLinApplyMulVecMulVecEq o'.1 ⟨_, hw.symm⟩, mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at u'
    linarith
  rw [submoduleExpSym, mulVec_sub, mulVec_smul, mulVecLinApplyMulVecMulVecEq o'.1 q, eq_comm, sub_eq_zero] at hw
  exact neg_mem_iff.1 (((submoduleInProof_2 V).smul_mem_iff (valuationBound_7 hp).ne').1 (hw ▸ normedFieldEqNorm _ (valuationEqOne_3 hp _)))
end

theorem mvPolynomialEqMul_3 (φ : ℝ →ₗ[ℚ] ℚ) (A : FlipCondition n ℚ) (z : FlipCondition n ℝ) : (matrixInProof_4 A * z).map φ = A * z.map φ :=
  Matrix.ext fun i j => congrFun (matrixIdentity_24 φ A (zᵀ j)) i
theorem mvPolynomialEqMul_4 (φ : ℝ →ₗ[ℚ] ℚ) (A : FlipCondition n ℚ) (z : FlipCondition n ℝ) : (z * matrixInProof_4 A).map φ = z.map φ * A := transpose_injective (by
  rw [← transpose_map, transpose_mul, transpose_mul]
  exact mvPolynomialEqMul_3 φ Aᵀ zᵀ)
theorem matrixEqCast_2 (A : FlipCondition n ℤ) : matrixInProof_4 (isAlgebraicIff A) = spanInsert A := Matrix.ext fun _ _ => Rat.cast_intCast _
variable {τ : Type} {x : τ → FlipCondition D.n ℤ} {y a : MatrixMvPolynomialCondition D.n ℝ} {z : FlipCondition D.n ℝ}
theorem commuteInProof_18 (h : ∀ i, Commute (spanInsert (x i)) z) (φ : ℝ →ₗ[ℚ] ℚ) (i : τ) : Commute (isAlgebraicIff (x i)) (z.map φ) := by
  rw [Commute, SemiconjBy, ← mvPolynomialEqMul_3, ← mvPolynomialEqMul_4, matrixEqCast_2, (h i).eq]
theorem commuteSpanInsert {u : FlipCondition D.n ℚ} (h : ∀ i, Commute (isAlgebraicIff (x i)) u) (i : τ) : Commute (spanInsert (x i)) (matrixInProof_4 u) := by
  rw [Commute, SemiconjBy, ← matrixEqCast_2, ← mulIdentity_4, ← mulIdentity_4, (h i).eq]
theorem mulIdentity_1247 (h : ∀ i, Commute (spanInsert (x i)) z) : ∀ u ∈ submoduleInProof_67 (Set.range x), u * z = z * u := fun u m => sub_eq_zero.1
  (uMembership_2 (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.2 (h i).eq) u m)
theorem commuteSpanInsert_2 {g g' : FlipCondition D.n ℝ} (e : g' * g = 1) (s : ∀ i, g * spanInsert (x i) * g' ∈ submoduleInProof_67 (Set.range x)) (h : ∀ i, Commute (spanInsert (x i)) z) (i : τ) :
    Commute (spanInsert (x i)) (g' * z * g) := by
  have := congrArg (g' * · * g) (mulIdentity_1247 h _ (s i))
  simpa only [Commute, SemiconjBy, mul_assoc, ← mul_assoc g' g, e, one_mul, mul_one] using this
variable (x) in
def finiteDimensionalNeIsIntegral : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) where
  carrier := {a | ∀ z, (∀ i, Commute (spanInsert (x i)) z) → ⁅ad D.L ℝ a, z⁆ = 0}
  zero_mem' z _ := by rw [valueEqZero, zero_lie]
  add_mem' u v z h := by rw [addIdentity_2, add_lie, u z h, v z h, add_zero]
  smul_mem' c _ u z h := by rw [matrixMapSmulEq, smul_lie, u z h, smul_zero]
variable (x) in
def aaImpl : CoeffConstantZeroCondition D.n := ((finiteDimensionalNeIsIntegral x).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)
theorem submoduleIff_58 : a ∈ submoduleInProof_2 (aaImpl x) ↔ a ∈ finiteDimensionalNeIsIntegral x := ⟨fun h => submoduleIff.2 (fun _ h => h) h, fun h => toRMemSubmodule.2 fun φ z c =>
  Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => by
    have e : ad D.L ℚ (φ ∘ a) = (ad D.L ℝ a).map φ := Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h _ (commuteSpanInsert (commuteInProof_18 c ψ))))
    simp only [mvPolynomialEqMul_3, mvPolynomialEqMul_4, ← e] at this
    change (ad D.L ℝ (isAdicCompleteIdeal (φ ∘ a)) * z - z * ad D.L ℝ (isAdicCompleteIdeal (φ ∘ a))).map ψ i j = 0
    rw [Matrix.map_sub _ ψ.map_sub, matrixIdentity_12, mvPolynomialEqMul_3, mvPolynomialEqMul_4, this, sub_self, Matrix.zero_apply]⟩
theorem mulIdentityLieDefMem (s : ∀ z, (∀ i, Commute (spanInsert (x i)) z) → ∀ i, Commute (spanInsert (x i)) ⁅ad D.L ℝ y, z⁆) (h : a ∈ finiteDimensionalNeIsIntegral x) : ad D.L ℝ y *ᵥ a ∈ finiteDimensionalNeIsIntegral x :=
  fun z c => by rw [mulIdentity_3, ← Ring.lie_def, lie_lie, h z c, h _ (s z c), lie_zero, sub_self]
theorem commuteZeroRight (m : y ∈ D.X) (st : Stab (Dd y y) (Set.range x)) : D.SubSubmoduleCondition (aaImpl x) y :=
  ⟨m, fun u h w k => show isAdicCompleteIdeal _ ∈ finiteDimensionalNeIsIntegral x from matrixIdentityMapNegEq_2 u w ▸ mulIdentityLieDefMem (fun z c i => (show ⁅ad D.L ℝ (isAdicCompleteIdeal u), z⁆ = 0 from h z c) ▸ Commute.zero_right _) k,
    fun u h => submoduleIff_58.2 (mulIdentityLieDefMem (fun z c i => by
      have e := mulIdentity_1247 c _ (st _ (spanInsertMemSubmodule ⟨i, rfl⟩))
      have f := (c i).eq
      rw [mulIdentity_55] at e
      rw [Commute, SemiconjBy, Ring.lie_def]
      linear_combination (norm := noncomm_ring) -e + ad D.L ℝ y * f - f * ad D.L ℝ y) h)⟩

theorem adjugateSub (addBound_3 : F.LieSubmoduleCondition) : SubgroupSubalgebraStabCondition := fun D => by
  obtain ⟨c, hc⟩ := weierstrassPIdentity (isKillingDistinct D.L ℤ).adjugate (isKillingDistinct D.L ℤ)
  refine ⟨c, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := commuteZeroRight o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ submoduleInProof_2 (aaImpl x) ⊓ D.pp y ≤ submoduleInProof_2 V ∧ ∀ U', D.Sub U' → submoduleInProof_2 (aaImpl x) ⊓ D.pp y ≤ submoduleInProof_2 U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ submoduleInProof_2 (aaImpl x) ⊓ D.pp y ≤ submoduleInProof_2 U'}, subSInf fun _ => And.left, fun x a => submoduleIff_9.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.valuationPrimes V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ submoduleInProof_2 V, a ∈ finiteDimensionalNeIsIntegral x := fun a m => submoduleIff_58.1 (submoduleIff_2.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨submoduleIff_58.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (addBound_3 D V y t.1).1
  obtain ⟨p, hp⟩ := existsSingleMatrixIff d
  have δ0 : ((isKillingDistinct D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (detNeZero (R := ℝ) D.mem)
  have eW : ∀ u z : FlipCondition D.n ℝ, (u * (spanInsert (isKillingDistinct D.L ℤ).adjugate * zᵀ * spanInsert (isKillingDistinct D.L ℤ))).trace =
      (isKillingDistinct D.L ℤ).det * fromBlocksIdentity (isKillingDistinct D.L ℝ)⁻¹ (isKillingDistinct D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (spanInsert (isKillingDistinct D.L ℤ).adjugate) isUnitDet_3, show spanInsert _ * isKillingDistinct D.L ℝ = _ from (spanInsertIdentity _ (isKillingDistinct D.L ℤ)).symm,
      adjugate_mul, show spanInsert (_ • 1) = _ • spanInsert 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, spanInsertEqOne, SiegelModularVarieties.GaloisOrbitLemmas.G.traceIdentity_14]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have eCImpl : matrixInProof_4 (isNilpotentMemSubmodule D (isAlgebraicIff p * (isKillingDistinct D.L ℚ)⁻¹) (isAlgebraicIff v)) = isNilpotentMemSubmodule D (spanInsert p * (isKillingDistinct D.L ℝ)⁻¹) (spanInsert v) := by
    rw [inv_eq_left_inv (show matrixInProof_4 (isKillingDistinct D.L ℚ)⁻¹ * isKillingDistinct D.L ℝ = 1 by
      rw [show isKillingDistinct D.L ℝ = matrixInProof_4 (isKillingDistinct D.L ℚ) from (matrixEqCast_2 (isKillingDistinct D.L ℤ)).symm, ← mulIdentity_4, matrixInProof_58, matrixEqOne]), ← matrixEqCast_2, ← matrixEqCast_2, ← mulIdentity_4]
    exact singleCastEq (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, prodEqMul⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := matrixEqOne_6 (TorCondition.xMemPts o.1).1
    have f := natDegreeIdentity (δ := 1) ((nonsing_inv_mul _ isUnitDet_3).trans (one_smul _ _).symm) o.1 (matrixInProof_4 u) (matrixInProof_4 u)
    have q := commuteSpanInsert_2 k (fun i => matrixMemSubmodule_3 o.1 st (spanInsertMemSubmodule ⟨i, rfl⟩)) (commuteSpanInsert a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (tracePos (TorCondition.posDefInProof o.1).inv (TorCondition.posDefInProof o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((eW _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (commuteInProof_18 q ψ))))
    rw [← transpose_map, ← mvPolynomialEqMul_3, ← mvPolynomialEqMul_4, ← mvPolynomialEqMul_3, matrixEqCast_2, matrixEqCast_2]
    exact map_sum ψ _ _
  generalize hC : isNilpotentMemSubmodule D (isAlgebraicIff p * (isKillingDistinct D.L ℚ)⁻¹) (isAlgebraicIff v) = C at eCImpl
  obtain ⟨r, w, e⟩ := arithmeticActionSubring.monicEqAlgebraMap fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (aIdentity hp t.1 (eCImpl.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have vAddRingChar : isAlgebraicIff (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, vAddRingChar.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((prodEqMul l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => zModIntCastZmodEqZeroIffDvd (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← matrixEqTrace_2, show SiegelModularVarieties.matrixInProof_33 _ = _ from spanInsertIdentity _ _, spanInsertIdentity, spanInsertIdentity, show spanInsert zᵀ = (spanInsert z)ᵀ from rfl, eW, ← matrixEqCast_2 (of _), vAddRingChar,
    show matrixInProof_4 (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • matrixInProof_4 C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, eCImpl,
    supportIdentity hp fun a m => h5 a m _ (matrixEqCast_2 z ▸ commuteSpanInsert q), smul_zero, mul_zero, Int.cast_zero]

theorem valuationPrimesMulVecLin_2 (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) : SubMembershipValuationPrimes := fun D y γ m => by
  have g := (((lv D 3).1 γ).1 m).1
  have tt : ∀ V, D.valuationPrimes V y → D.valuationPrimes (V.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) := fun V t =>
    TorCondition.matrixEqArithmeticAction γ ▸ (mulVecLinArithmeticAction D D _ V y ((lv D 1).2 γ g) t.1).2.2.2.2 t
  have eq : ∀ V : CoeffConstantZeroCondition D.n, V.map (algebraMapIffMul γ).mulVecLin ≤ V → V.map (algebraMapIffMul γ).mulVecLin = V := fun V h => Submodule.eq_of_le_of_finrank_eq h
    (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (idealIdentityIdentity γ).1)) V).finrank_eq.symm
  refine ⟨fun n x V t st h s => eq V ?_, ?_⟩
  · have o := commuteZeroRight t.1.1 st
    have le : V ≤ aaImpl x := t.2 _ o.2.1 fun a k => submoduleIff_58.2 ((h a k.2).1 k.1)
    have e := eq (aaImpl x) (by
      rintro _ ⟨a, k, rfl⟩ z c
      have := congrArg (idealIdentity ℝ γ * · * idealIdentity ℝ γ⁻¹) (show ⁅ad D.L ℝ (isAdicCompleteIdeal a), idealIdentity ℝ γ⁻¹ * z * idealIdentity ℝ γ⁆ = 0 from k _ (commuteSpanInsert_2 (idealIdentityIdentity γ).2 (fun i => by
        have := s i
        rwa [spanInsertIdentity, spanInsertIdentity] at this) c))
      change ⁅ad D.L ℝ (isAdicCompleteIdeal (algebraMapIffMul γ *ᵥ a)), z⁆ = 0
      rw [arithmeticActionSubring.arithmeticActionIdentity_125, show arithmeticAction γ (isAdicCompleteIdeal a) = idealIdentity ℝ γ *ᵥ isAdicCompleteIdeal a from rfl, MvPolynomialIsHomogeneousCondition.singleIdentity_3 (idealIdentityIdentity_3 g) (idealIdentityIdentity γ).1]
      simpa only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc (idealIdentity ℝ γ) (idealIdentity ℝ γ⁻¹), (idealIdentityIdentity γ).1, one_mul, mul_one, mul_zero,
        zero_mul] using this)
    obtain ⟨N, d⟩ := (addBound_3 D V y t.1).1
    obtain ⟨p, hp⟩ := existsSingleMatrixIff d
    exact (tt V t).2 V t.1.2.1 ((inf_le_inf_right _ (submoduleIff_2.2 ((Submodule.map_mono le).trans e.le))).trans
      (submoduleBound_69 hp addBound_3 o (e ▸ (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1) t le fun a k => (h a k.2).2 (submoduleIff_58.1 k.1)))
  · rintro v w ⟨V, N, p, q, t, hp, e⟩
    refine ⟨_, N, _, q, tt V t, mulVecLinInProof_4 g hp, show isAlgebraicIff _ = q • isNilpotentMemSubmodule D (isAlgebraicIff _ * _) (isAlgebraicIff _) from ?_⟩
    simp only [mulIdentity_7]
    rw [mulIdentity_1161 (idealIdentityIdentity_3 g) (idealIdentityIdentity γ).1 matrixInProof_58, show isAlgebraicIff w = q • isNilpotentMemSubmodule D _ _ from e, mul_smul_comm, smul_mul_assoc]
end MixedShimura.DvdNatAbsTraceTransposeTheory
