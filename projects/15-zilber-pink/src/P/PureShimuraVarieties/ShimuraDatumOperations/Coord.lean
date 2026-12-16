import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.PureShimuraVarieties.LieLattices.CanonicalHeights
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
variable {n n' : ℕ} {U V : CoeffConstantZeroCondition n} {y : MatrixMvPolynomialCondition n ℝ}

theorem submoduleIff_3 {R : Type} [Field R] [CharZero R] {y : MatrixMvPolynomialCondition n R} :
    y ∈ Submodule.span R ((fun x i => (x i : R)) '' (U : Set (MatrixMvPolynomialCondition n ℚ))) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
theorem toRMemSubmodule : y ∈ submoduleInProof_2 U ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := submoduleIff_3
theorem toCMemIntegralBound {y : MatrixMvPolynomialCondition n ℂ} : y ∈ integralBound U ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := submoduleIff_3
theorem submoduleMembership {x : MatrixMvPolynomialCondition n ℚ} (h : x ∈ U) : isAdicCompleteIdeal x ∈ submoduleInProof_2 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem submoduleIff_8 {x : MatrixMvPolynomialCondition n ℚ} : isAdicCompleteIdeal x ∈ submoduleInProof_2 U ↔ x ∈ U := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact ⟨fun h => (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e (x i))).mp (toRMemSubmodule.1 h φ), submoduleMembership⟩
theorem submoduleIff {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} : submoduleInProof_2 U ≤ W ↔ ∀ x ∈ U, isAdicCompleteIdeal x ∈ W := Submodule.span_le.trans Set.image_subset_iff
theorem submoduleIff_2 : submoduleInProof_2 U ≤ submoduleInProof_2 V ↔ U ≤ V := submoduleIff.trans (forall₂_congr fun _ _ => submoduleIff_8)
theorem yMemSubmodule : y ∈ submoduleInProof_2 ⊤ := toRMemSubmodule.2 fun _ => trivial
theorem submoduleIdentity_4 : submoduleInProof_2 (U ⊓ V) = submoduleInProof_2 U ⊓ submoduleInProof_2 V := Submodule.ext fun _ => by
  simp only [toRMemSubmodule, Submodule.mem_inf, forall_and]
theorem integralBoundIdentity : integralBound (U ⊓ V) = integralBound U ⊓ integralBound V := Submodule.ext fun _ => by
  simp only [toCMemIntegralBound, Submodule.mem_inf, forall_and]
theorem submoduleIff_9 {S : Set (CoeffConstantZeroCondition n)} : y ∈ submoduleInProof_2 (sInf S) ↔ ∀ U ∈ S, y ∈ submoduleInProof_2 U := by
  simp only [toRMemSubmodule, Submodule.mem_sInf]
  exact ⟨fun h U a φ => h φ U a, fun h φ U a => h U a φ⟩
theorem addIdentity_26 (x x' : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal (x + x') = isAdicCompleteIdeal x + isAdicCompleteIdeal x' := funext fun _ => Rat.cast_add _ _
theorem submoduleIdentity_9 : submoduleInProof_2 (U ⊔ V) = submoduleInProof_2 U ⊔ submoduleInProof_2 V := by
  refine le_antisymm (submoduleIff.2 fun x h => ?_) (sup_le (submoduleIff_2.2 le_sup_left) (submoduleIff_2.2 le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact addIdentity_26 a b ▸ Submodule.add_mem_sup (submoduleMembership ha) (submoduleMembership hb)
theorem matrixIdentity_8 (α : Matrix (Fin n') (Fin n) ℚ) (x : MatrixMvPolynomialCondition n ℚ) : matrixInProof_4 α *ᵥ isAdicCompleteIdeal x = isAdicCompleteIdeal (α *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm
theorem mulIdentity_4 {m : ℕ} (α : Matrix (Fin m) (Fin n') ℚ) (β : Matrix (Fin n') (Fin n) ℚ) : matrixInProof_4 (α * β) = matrixInProof_4 α * matrixInProof_4 β :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrixEqOne : matrixInProof_4 (1 : FlipCondition n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrixIdentity_24 (φ : ℝ →ₗ[ℚ] ℚ) (α : Matrix (Fin n') (Fin n) ℚ) (y : MatrixMvPolynomialCondition n ℝ) : φ ∘ (matrixInProof_4 α *ᵥ y) = α *ᵥ (φ ∘ y) :=
  funext fun i => by simp [matrixInProof_4, mulVec, dotProduct, ← Rat.smul_def]
theorem submoduleIffMatrix {α : Matrix (Fin n') (Fin n) ℚ} {U' : CoeffConstantZeroCondition n'} : y ∈ submoduleInProof_2 (U'.comap α.mulVecLin) ↔ matrixInProof_4 α *ᵥ y ∈ submoduleInProof_2 U' := by
  simp only [toRMemSubmodule, matrixIdentity_24, Submodule.mem_comap, mulVecLin_apply]
theorem submoduleIdentity_3 (α : Matrix (Fin n') (Fin n) ℚ) : submoduleInProof_2 (U.map α.mulVecLin) = (submoduleInProof_2 U).map (matrixInProof_4 α).mulVecLin := by
  simp only [submoduleInProof_2, Submodule.map_span, Submodule.map_coe, Set.image_image, mulVecLin_apply, matrixIdentity_8]
theorem finrankIdentity_30 : finrank ℝ (submoduleInProof_2 U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : submoduleInProof_2 U = Submodule.span ℝ (Set.range fun k => isAdicCompleteIdeal (b k)) := le_antisymm (submoduleIff.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [isAdicCompleteIdeal, -Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℝ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => submoduleMembership (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)

variable {L : LieLattice n}
theorem matrixIdentity_12 (x : MatrixMvPolynomialCondition n ℚ) : ad L ℝ (isAdicCompleteIdeal x) = matrixInProof_4 (ad L ℚ x) := Matrix.ext fun i j => by
  simp [ad, matrixInProof_4, isAdicCompleteIdeal, Matrix.sum_apply]
theorem matrixIdentityMapNegEq_2 (x x' : MatrixMvPolynomialCondition n ℚ) : ad L ℝ (isAdicCompleteIdeal x) *ᵥ isAdicCompleteIdeal x' = isAdicCompleteIdeal (ad L ℚ x *ᵥ x') := by
  rw [matrixIdentity_12, matrixIdentity_8]
theorem matrixIdentityMapNegEq (φ : ℝ →ₗ[ℚ] ℚ) (y : MatrixMvPolynomialCondition n ℝ) (x : MatrixMvPolynomialCondition n ℚ) : φ ∘ (ad L ℝ y *ᵥ isAdicCompleteIdeal x) = ad L ℚ (φ ∘ y) *ᵥ x := by
  rw [mulVecDotProductEq (φ ∘ y), ← matrixIdentity_24, ← matrixIdentity_12, mulVecDotProductEq y]
  exact funext fun i => φ.map_neg _
theorem wMembership {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} (h : ∀ x ∈ U, ad L ℝ y *ᵥ isAdicCompleteIdeal x ∈ W) : ∀ x ∈ submoduleInProof_2 U, ad L ℝ y *ᵥ x ∈ W :=
  (submoduleIff (W := W.comap (ad L ℝ y).mulVecLin)).2 h
theorem submoduleMembership_3 {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} (h : ∀ x ∈ U, ∀ x' ∈ V, isAdicCompleteIdeal (ad L ℚ x *ᵥ x') ∈ W) :
    ∀ x ∈ submoduleInProof_2 U, ∀ x' ∈ submoduleInProof_2 V, ad L ℝ x *ᵥ x' ∈ W := by
  refine fun x a => wMembership fun x' b => ?_
  rw [mulVecDotProductEq]
  refine neg_mem (wMembership (fun z c => ?_) x a)
  rw [mulVecDotProductEq, matrixIdentityMapNegEq_2]
  exact neg_mem (h z c x' b)

variable {D : Dt} {U V : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}
theorem lieSub_2 (h : D.Sub U) : Lie.Sub D.L (submoduleInProof_2 U) := submoduleMembership_3 fun x a x' b => submoduleMembership (h x a x' b)
theorem cenIff {z : MatrixMvPolynomialCondition D.n ℚ} : z ∈ D.cenImpl U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  simp [Dt.cenImpl]
theorem submoduleIff_4 : y ∈ submoduleInProof_2 (D.cenImpl U) ↔ ∀ x ∈ submoduleInProof_2 U, ad D.L ℝ x *ᵥ y = 0 := by
  refine ⟨fun h x a => submoduleMembership_3 (W := ⊥) (fun x a z b => ?_) x a y h, fun h => toRMemSubmodule.2 fun φ => cenIff.2 fun x a => ?_⟩
  · rw [cenIff.1 b x a]
    exact funext fun _ => Rat.cast_zero
  · rw [← matrixIdentity_24, ← matrixIdentity_12, h _ (submoduleMembership a)]
    exact funext fun _ => φ.map_zero
theorem subSInf {S : Set (CoeffConstantZeroCondition D.n)} (h : ∀ U ∈ S, D.Sub U) : D.Sub (sInf S) :=
  fun x a x' b => Submodule.mem_sInf.2 fun U c => h U c x (Submodule.mem_sInf.1 a U c) x' (Submodule.mem_sInf.1 b U c)
theorem subDep_2 (h : y ∈ D.X) : D.IntegralIdentityLogCondition (D.subDep y) y := ⟨h, subSInf fun _ => And.left, submoduleIff_9.2 fun _ => And.right⟩
theorem submoduleSpanInduction (h : D.IntegralIdentityLogCondition U y) : D.SubSubmoduleCondition U y := ⟨h.1, h.2.1, fun _ a => lieSub_2 h.2.1 y h.2.2 _ (submoduleMembership a)⟩
theorem submoduleIdentityMulVecLinApply (h : D.SubSubmoduleCondition U y) (h' : D.SubSubmoduleCondition V y) : D.SubSubmoduleCondition (U ⊓ V) y :=
  ⟨h.1, fun x a z b => ⟨h.2.1 x a.1 z b.1, h'.2.1 x a.2 z b.2⟩, fun x a => submoduleIdentity_4.ge ⟨h.2.2 x a.1, h'.2.2 x a.2⟩⟩
theorem mulVecLinApplyMulVecMulVecEq (h : y ∈ D.X) (a : x ∈ D.pp y) : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x = -x := by
  obtain ⟨z, rfl⟩ := a
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', (connectedComponentIn_subset _ _ h).1, neg_mulVec]
theorem finrankEqMinpolyIdentity (h : D.SubSubmoduleCondition U y) : finrank ℝ ↥(submoduleInProof_2 U ⊓ D.pp y) = 2 * D.minpolyIdentity U y := by
  let J := (ad D.L ℝ y).mulVecLin.restrict (p := submoduleInProof_2 U ⊓ D.pp y) (q := submoduleInProof_2 U ⊓ D.pp y) fun x a =>
    ⟨wMembership h.2.2 x a.1, x, rfl⟩
  have e : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun x => Subtype.ext ((mulVecLinApplyMulVecMulVecEq h.1 x.2.2).trans (neg_one_smul ℝ _).symm)
  have k := mul_self_nonneg (LinearMap.det J)
  rw [← map_mul, e, LinearMap.det_smul, map_one, mul_one] at k
  exact (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun o => (k.trans_eq o.neg_one_pow).not_gt
    neg_one_lt_zero)).symm
theorem coordImpl (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) (h : y ∈ D.X) (h' : x ∈ D.X) : ∃ b ∈ D.pp y, ∀ W, Lie.Sub D.L W →
    (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨k1Impl, -, -, -, -, -, k2Impl⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  obtain ⟨b, b1Impl, rfl⟩ := k1Impl.surjOn ((co D y h).1.ge h')
  exact ⟨b, (co D y h).2.1.le b1Impl.1, (k2Impl b b1Impl).2.2⟩

end PureShimura.L
