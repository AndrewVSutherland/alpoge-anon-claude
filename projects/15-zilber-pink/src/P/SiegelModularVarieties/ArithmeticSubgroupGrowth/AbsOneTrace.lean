import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.StabEqv
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.ProveClosedDistanceConstraints
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.IdealIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.Ab
open Matrix PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory Filter
open PureShimura.TorCondition (castInProof)
open SiegelModularVarieties (matrixInProof_33)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow cardInProof_3 powBoundInProof_75 matrixNormOneClass normOneClassMatrix iffCast powBoundInProof_26 traceLeCard_2 hIdentity_3 tracePos traceIdentity_15 fromBlocksIdentity traceCard matrixMulApply_2
  matrixMulApply)
variable {n : ℕ} {D : Dt}

section
variable {X R : Type} [NormedField R] (w : X → ℝ → Prop) (m : X → ℝ)
def SubmoduleMapMatrixCondition (A : X → FlipCondition n R) : Prop := ∃ c : ℕ, ∀ x B, 2 ≤ B → w x B → Bd (B ^ c * |m x|) (A x)
variable {w m} {A A' : X → FlipCondition n R}
theorem SubmoduleMapMatrixCondition.subringLinearMap (K : ℝ) (c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → Bd (K * B ^ c * |m x|) (A x)) : SubmoduleMapMatrixCondition w m A :=
  (powBoundInProof_26 K c).imp fun _ k x B b p => xLePow (h x B b p) (mul_le_mul_of_nonneg_right (k B b) (abs_nonneg _))
theorem SubmoduleMapMatrixCondition.ev : SubmoduleMapMatrixCondition w m A → ∀ᶠ c : ℕ in atTop, ∀ x B, 2 ≤ B → w x B → Bd (B ^ c * |m x|) (A x) := fun ⟨c, h⟩ =>
  (eventually_ge_atTop c).mono fun _ l x B b p => xLePow (h x B b p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem SubmoduleMapMatrixCondition.submatrixIdentity : SubmoduleMapMatrixCondition w 1 A → SubmoduleMapMatrixCondition w m A' → SubmoduleMapMatrixCondition w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .subringLinearMap (Fintype.card (Fin n)) (c + c') fun x B b p => xLePow (cardInProof_3 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem SubmoduleMapMatrixCondition.r : SubmoduleMapMatrixCondition w m A → SubmoduleMapMatrixCondition w 1 A' → SubmoduleMapMatrixCondition w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .subringLinearMap (Fintype.card (Fin n)) (c + c') fun x B b p => xLePow (cardInProof_3 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem SubmoduleMapMatrixCondition.add (h : SubmoduleMapMatrixCondition w m A) (k : SubmoduleMapMatrixCondition w m A') : SubmoduleMapMatrixCondition w m fun x => A x + A' x := (h.ev.and k.ev).exists.elim fun c e =>
  .subringLinearMap 2 c fun x B b p => xLePow (powBoundInProof_75 (e.1 x B b p) (e.2 x B b p)) (le_of_eq (by ring))
theorem SubmoduleMapMatrixCondition.existsCharZeroIsAlgClosed (h : SubmoduleMapMatrixCondition w m A) : SubmoduleMapMatrixCondition w m fun x => -A x := h.imp fun _ e x B b p => matrixNormOneClass (e x B b p)
theorem SubmoduleMapMatrixCondition.algebraicIndependentEqZero (h : SubmoduleMapMatrixCondition w m A) : SubmoduleMapMatrixCondition w m fun x => (A x)ᵀ := h.imp fun _ e x B b p => normOneClassMatrix (e x B b p)
theorem SubmoduleMapMatrixCondition.intermediateFieldGt (h : SubmoduleMapMatrixCondition w m A) (k : SubmoduleMapMatrixCondition w m A') : SubmoduleMapMatrixCondition w m fun x => A x - A' x := by
  simpa only [sub_eq_add_neg] using h.add k.existsCharZeroIsAlgClosed
theorem SubmoduleMapMatrixCondition.smul (r : R) : SubmoduleMapMatrixCondition w m A → SubmoduleMapMatrixCondition w m fun x => r • A x := fun ⟨c, h⟩ => .subringLinearMap ‖r‖ c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul_of_nonneg_left (h x B b p i j) (norm_nonneg r)).trans_eq (mul_assoc _ _ _).symm)
theorem SubmoduleMapMatrixCondition.const (C : FlipCondition n R) : SubmoduleMapMatrixCondition w 1 fun _ => C := (Finite.exists_le fun p : Fin n × Fin n => ‖C p.1 p.2‖).elim fun K h =>
  .subringLinearMap K 0 fun _ _ _ _ i j => (h (i, j)).trans_eq (by simp)
theorem SubmoduleMapMatrixCondition.existsArithmeticAbelianHeights (h : ∀ x B, w x B → Bd B (A x)) : SubmoduleMapMatrixCondition w 1 A := ⟨1, fun x B _ p => xLePow (h x B p) (by simp)⟩
theorem SubmoduleMapMatrixCondition.wt (h : ∀ x B, w x B → Bd (m x) (A x)) : SubmoduleMapMatrixCondition w m A :=
  ⟨0, fun x B _ p => xLePow (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)⟩
theorem SubmoduleMapMatrixCondition.countableLeIntermediateField {v : X → MatrixMvPolynomialCondition D.n R} (K : ℝ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ K * B) : SubmoduleMapMatrixCondition w 1 fun x => ad D.L R (v x) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => ‖(D.L.c p.1 p.2.1 p.2.2 : R)‖
  refine .subringLinearMap (D.n * (K * C)) 1 fun x B b p i j => ?_
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * B * C) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC (l, i, j)) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  ring
end

theorem spanInsertIdentity (a b : FlipCondition n ℤ) : spanInsert (a * b) = spanInsert a * spanInsert b := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem spanInsertIdentity_3 (a b : FlipCondition n ℤ) : spanInsert (a - b) = spanInsert a - spanInsert b := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem spanInsertEqOne : spanInsert (1 : FlipCondition n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem spanInsertMemSubmodule {Λ : Set (FlipCondition n ℤ)} {y : FlipCondition n ℤ} (h : y ∈ Λ) : spanInsert y ∈ submoduleInProof_67 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem uMembership_2 {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (FlipCondition n ℤ)} (f : FlipCondition n ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (spanInsert y) ∈ U) : ∀ y ∈ submoduleInProof_67 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem spanInsertMemSubmodule_2 {Λ : Set (FlipCondition n ℤ)} {P Q : FlipCondition n ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ) : ∀ y ∈ submoduleInProof_67 Λ, spanInsert P * y * spanInsert Q ∈ submoduleInProof_67 Λ :=
  uMembership_2 (LinearMap.mulRight ℝ (spanInsert Q) ∘ₗ LinearMap.mulLeft ℝ (spanInsert P)) _ fun y hy => by
    have := spanInsertMemSubmodule (h y hy)
    rwa [spanInsertIdentity, spanInsertIdentity] at this
theorem submoduleIdentity_59 {ι : Type} (x : ι → FlipCondition n ℤ) : submoduleInProof_67 (Set.range x) = Submodule.span ℝ (Set.range fun i => spanInsert (x i)) := by
  rw [submoduleInProof_67, ← Set.range_comp]; rfl
theorem mulIdentity_55 (a b : MatrixMvPolynomialCondition D.n ℝ) (z : FlipCondition D.n ℝ) : Dd a b z = ad D.L ℝ a * z - z * ad D.L ℝ b := rfl
theorem subIdentity_12 (a b a' b' : MatrixMvPolynomialCondition D.n ℝ) (z : FlipCondition D.n ℝ) : Dd (a - a') (b - b') z + Dd a' b' z = Dd a b z := by
  simp only [mulIdentity_55, subIdentity]; noncomm_ring

variable {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} {N : ℕ} {v : FlipCondition D.n ℤ} {γ : memPts D.n}
theorem isUnitDet_3 : IsUnit (isKillingDistinct D.L ℝ).det := (detNeZero D.mem).isUnit
theorem matrixIdentity_446 (h : y ∈ D.X) : (D.summableGtExp y)⁻¹ = -(matrixInProof_21 D.L y * (isKillingDistinct D.L ℝ)⁻¹) := inv_eq_right_inv (by
  change -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) * _ = 1
  rw [neg_mul_neg, mul_assoc, ← mul_assoc (matrixInProof_21 D.L y), matrixEqOne_6 (TorCondition.xMemPts h).1, one_mul, mul_nonsing_inv _ isUnitDet_3])
theorem natDegreeEqEval (p : D.AddSubmonoidFormIsHomogeneousData U N v) (o : D.SubSubmoduleCondition U y) : matrixInProof_33 v * matrixInProof_33 v = (N : ℝ) • matrixInProof_33 v := Matrix.ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, p3Impl p o (valuationEqOne_3 p _), smul_mulVec]
theorem spanInsertIffSubmodule (p : D.AddSubmonoidFormIsHomogeneousData U N v) (o : D.SubSubmoduleCondition U y) (x : MatrixMvPolynomialCondition D.n ℝ) :
    Dd x x (spanInsert v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ isAdicCompleteIdeal a ∈ submoduleInProof_2 U := by
  rw [mulIdentity_55, sub_eq_zero]
  change _ * matrixInProof_33 v = matrixInProof_33 v * _ ↔ _
  refine ⟨fun e a m => ((submoduleInProof_2 U).smul_mem_iff (valuationBound_7 p).ne').1 ?_, fun h => ((isUnit_iff_isUnit_det _).2 isUnitDet_3).mul_left_cancel
    (mvPolynomialIdentity_4 fun u w => mul_left_cancel₀ (valuationBound_7 p).ne' ?_)⟩
  · rw [← mulVec_smul, ← p3Impl p o (submoduleMembership m), mulVec_mulVec, e, ← mulVec_mulVec]
    exact valuationEqOne_3 p _
  · have s := fun w => wMembership h _ (valuationEqOne_3 p w)
    simp only [← mulVec_mulVec]
    rw [← subInProof_7 p u (s w), ← subInProof_7 p u (valuationEqOne_3 p _), traceIdentityTraceMulCommEq _ (matrixInProof_33 v *ᵥ ad D.L ℝ x *ᵥ w), subInProof_7 p _ (valuationEqOne_3 p u), vecMulTransposeDotProductMulVecEq x w, mul_neg,
      ← subInProof_7 p w (s u), ← vecMulTransposeDotProductMulVecEq, traceIdentityTraceMulCommEq]
theorem mulVecLinInProof_4 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (p : D.AddSubmonoidFormIsHomogeneousData U N v) : D.AddSubmonoidFormIsHomogeneousData (U.map (algebraMapIffMul γ).mulVecLin) N (γ.1 * v * γ⁻¹.1) := by
  refine ⟨p.1, fun a => ?_⟩
  obtain ⟨hb, o⟩ := p.2 (γ⁻¹.1 *ᵥ a)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  generalize v *ᵥ γ⁻¹.1 *ᵥ a = b at hb o ⊢
  refine ⟨⟨_, hb, (castInProof _ _).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have e : (N : ℚ) • zeroLocusGt a - zeroLocusGt (γ.1 *ᵥ b) = idealIdentity ℚ γ *ᵥ ((N : ℚ) • zeroLocusGt (γ⁻¹.1 *ᵥ a) - zeroLocusGt b) := by
    rw [mulVec_sub, mulVec_smul, castInProof, castInProof, mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]
  rw [e, ← o u hu, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ idealIdentity ℚ γ *ᵥ u = _
  rw [mulVec_mulVec, mulVec_mulVec, idealIdentityIdentity_4 h]

theorem continuousLinearMapProj (lv : F.CanonicalHeightsImpl) : MatrixContainsSpecialLinearCondition := fun D => by
  have a : SubmoduleMapMatrixCondition (fun (y : MatrixMvPolynomialCondition D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => ad D.L ℝ y := .countableLeIntermediateField 1 fun _ _ _ h => by rwa [one_mul]
  have t : SubmoduleMapMatrixCondition (fun (y : MatrixMvPolynomialCondition D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => matrixInProof_21 D.L y := by
    simp only [matrixInProof_21, pow_two]
    exact (SubmoduleMapMatrixCondition.const 1).add ((a.submatrixIdentity a).smul 2)
  obtain ⟨c, h, h'⟩ := (((SubmoduleMapMatrixCondition.const (isKillingDistinct D.L ℝ)).submatrixIdentity t).existsCharZeroIsAlgClosed.ev.and (t.submatrixIdentity (.const (isKillingDistinct D.L ℝ)⁻¹)).existsCharZeroIsAlgClosed.ev).exists
  obtain ⟨k, hk⟩ := powBoundInProof_26 (Fintype.card (Fin D.n)) (c * 2)
  refine ⟨k, fun U y N v o p => ⟨fun B b q => ?_, spanInsertIffSubmodule p o, fun γ m => mulVecLinInProof_4 (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine xLePow (iffCast.1 ((traceCard (TorCondition.posDefInProof o.1) (valuationBound_7 p) (primrecGtPair p o) (natDegreeEqEval p o)).2 _ (h y B b q)
    (by rw [matrixIdentity_446 o.1]; exact h' y B b q))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (valuationBound_7 p).le))
  rw [Pi.one_apply, abs_one]
  ring

theorem zModIntCastZmodEqZeroIffDvd {l : ℕ} {a b : FlipCondition n ℤ} (h : Commute (H.fractionRingAlgebraMap l a) (H.fractionRingAlgebraMap l b)) : Dv l (a * b - b * a) := fun i j =>
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun₂ (show (Int.castRingHom (ZMod l)).mapMatrix (a * b - b * a) = 0 by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 h) i j)
theorem natDegreeIdentity {W : FlipCondition D.n ℝ} {δ : ℝ} (e : W * isKillingDistinct D.L ℝ = δ • 1) (h : y ∈ D.X) (u w : FlipCondition D.n ℝ) :
    fromBlocksIdentity W (isKillingDistinct D.L ℝ) u (matrixInProof_21 D.L y * w * matrixInProof_21 D.L y) = δ * (u * (D.summableGtExp y)⁻¹ * wᵀ * D.summableGtExp y).trace := by
  have s1 : (matrixInProof_21 D.L y)ᵀ * isKillingDistinct D.L ℝ = -D.summableGtExp y := by
    rw [← subIsSymm h]
    change _ = -(-(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y))ᵀ
    rw [transpose_neg, neg_neg, transpose_mul, matrixCastEq]
  have s2 : W * (matrixInProof_21 D.L y)ᵀ = -(δ • (D.summableGtExp y)⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right _ (matrixInProof_21 D.L y)ᵀ isUnitDet_3, s1, matrixIdentity_446 h, smul_neg, neg_neg]
    change _ * (-(-(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y)) * _) = _
    rw [neg_neg, ← mul_assoc, ← mul_assoc, e, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [SiegelModularVarieties.GaloisOrbitLemmas.G.traceIdentity_14, show u * W * (matrixInProof_21 D.L y * w * matrixInProof_21 D.L y)ᵀ * isKillingDistinct D.L ℝ =
    u * (W * (matrixInProof_21 D.L y)ᵀ) * wᵀ * ((matrixInProof_21 D.L y)ᵀ * isKillingDistinct D.L ℝ) by simp only [transpose_mul, mul_assoc], s1, s2]
  simp only [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
theorem matrixMemSubmodule_3 {Λ : Set (FlipCondition D.n ℤ)} (h : y ∈ D.X) (st : Stab (Dd y y) Λ) {z : FlipCondition D.n ℝ} (m : z ∈ submoduleInProof_67 Λ) :
    matrixInProof_21 D.L y * z * matrixInProof_21 D.L y ∈ submoduleInProof_67 Λ := by
  have k := (TorCondition.xMemPts h).1
  have a := st _ (st _ m)
  refine ((submoduleInProof_67 Λ).smul_mem_iff (show ((3 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert add_mem (nsmul_mem m 3) (nsmul_mem (add_mem (st _ (st _ a)) (nsmul_mem a 4)) 2) using 1
  simp only [mulIdentity_55, matrixInProof_21, two_smul ℝ]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) 8 * k * z * A + 8 * A * z * k - 2 * A * k * z - 2 * z * A * k

theorem idealIdentityCard : LieLinearIndependentCondition := fun D => by
  let W := (isKillingDistinct D.L ℤ).det • (isKillingDistinct D.L ℤ).adjugate
  obtain ⟨e, he⟩ := (((SubmoduleMapMatrixCondition.existsArithmeticAbelianHeights (w := fun (p : FlipCondition D.n ℝ × FlipCondition D.n ℝ) B => Bd B p.1 ∧ Bd B p.2) fun _ _ => And.left).submatrixIdentity
    (.const (spanInsert W))).submatrixIdentity (SubmoduleMapMatrixCondition.existsArithmeticAbelianHeights fun _ _ => And.right).algebraicIndependentEqZero).submatrixIdentity (.const (isKillingDistinct D.L ℝ))
  obtain ⟨c, hc⟩ := powBoundInProof_26 ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((isKillingDistinct D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (detNeZero (R := ℝ) D.mem))
  have eW : spanInsert W * isKillingDistinct D.L ℝ = ((isKillingDistinct D.L ℤ).det : ℝ) ^ 2 • 1 := (spanInsertIdentity W (isKillingDistinct D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← spanInsertEqOne]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have toAffinePoint : ∀ a b, ((a * W * bᵀ * isKillingDistinct D.L ℤ).trace : ℤ) = fromBlocksIdentity (spanInsert W) (isKillingDistinct D.L ℝ) (spanInsert a) (spanInsert b) := fun a b => by
    rw [← matrixEqTrace_2]
    change (spanInsert _).trace = _
    rw [spanInsertIdentity, spanInsertIdentity, spanInsertIdentity]
    rfl
  refine ⟨c, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := TorCondition.posDefInProof o.1
  have q1Impl := natDegreeIdentity eW o.1
  have c0 : Commute (ad D.L ℝ y) (spanInsert v) := sub_eq_zero.1 ((spanInsertIffSubmodule p o y).2 o.2.2)
  have c1 : matrixInProof_21 D.L y * spanInsert v = spanInsert v * matrixInProof_21 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (FlipCondition D.n ℝ) := LinearMap.mulRight ℝ (spanInsert v) - LinearMap.mulLeft ℝ (spanInsert v)
  have hφ : ∀ z, φ (spanInsert z) = spanInsert (z * v - v * z) := fun z => by rw [spanInsertIdentity_3, spanInsertIdentity, spanInsertIdentity]; rfl
  let ContainsSpecialLinearPrimeCondition : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * isKillingDistinct D.L ℤ).trace
  let matrixInProof_960 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * isKillingDistinct D.L ℤ).trace
  have := SiegelModularVarieties.GaloisOrbitLemmas.idealIdentity_2 _ (fromBlocksIdentity (spanInsert W) (isKillingDistinct D.L ℝ)) (LinearMap.mulRight ℝ (matrixInProof_21 D.L y) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_21 D.L y)) φ n
    (fun i => spanInsert (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition) ((Int.castRingHom ℝ).mapMatrix matrixInProof_960)
    (fun u w => (q1Impl u w).trans ((congrArg _ (traceIdentity_15 (hIdentity_3 hH.inv.posSemidef) (subIsSymm o.1) _ _)).trans (q1Impl w u).symm))
    (fun u hu => (mul_pos δ0 (tracePos hH.inv hH hu)).trans_eq (q1Impl u u).symm)
    (LinearMap.ext fun z => by
      change matrixInProof_21 D.L y * (z * spanInsert v - spanInsert v * z) * matrixInProof_21 D.L y =
        matrixInProof_21 D.L y * z * matrixInProof_21 D.L y * spanInsert v - spanInsert v * (matrixInProof_21 D.L y * z * matrixInProof_21 D.L y)
      linear_combination (norm := noncomm_ring) -(matrixInProof_21 D.L y * z * c1) - c1 * z * matrixInProof_21 D.L y)
    (fun u => (q1Impl _ _).trans_le ((mul_le_mul_of_nonneg_left ((traceCard hH (valuationBound_7 p) (primrecGtPair p o) (natDegreeEqEval p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (q1Impl u u).symm)))) li
    (fun i => submoduleIdentity_59 x ▸ matrixMemSubmodule_3 o.1 st (spanInsertMemSubmodule ⟨i, rfl⟩)) (fun i j => ⟨toAffinePoint _ _, by rw [hφ, hφ]; exact toAffinePoint _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (uMembership_2 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition).adjugate * (Int.castRingHom ℝ).mapMatrix matrixInProof_960).trace =
      ((ContainsSpecialLinearPrimeCondition.adjugate * matrixInProof_960).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(ContainsSpecialLinearPrimeCondition.adjugate * matrixInProof_960).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have b1Impl : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := traceLeCard_2 (he (spanInsert (x i), spanInsert (x j)) B hB ⟨iffCast.2 (hx i), iffCast.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (toAffinePoint (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) b1Impl
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : FlipCondition m ℤ}, Dv l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (matrixMulApply_2 _ fun i j =>
      t (matrixMulApply (matrixMulApply (matrixMulApply (zModIntCastZmodEqZeroIffDvd (hl i)) W) (x j * v - v * x j)ᵀ) (isKillingDistinct D.L ℤ))))

end PureShimura.MonodromyBounds.Ab
