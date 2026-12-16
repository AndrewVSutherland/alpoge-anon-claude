import P.PureShimuraVarieties.ShimuraDatumOperations.MinpolyIdentityMvPolynomialCondition
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
namespace TorCondition
open PureShimura.L
variable {n : ℕ} {D : Dt} {U U' : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}

theorem arithmeticActionIdentity (γ δ : memPts n) (v : MatrixMvPolynomialCondition n ℝ) : arithmeticAction (γ * δ) v = arithmeticAction γ (arithmeticAction δ v) := by
  change idealIdentity ℝ (γ * δ) *ᵥ v = idealIdentity ℝ γ *ᵥ idealIdentity ℝ δ *ᵥ v
  rw [idealIdentityIdentity_2, mulVec_mulVec]
theorem arithmeticActionEqEval (v : MatrixMvPolynomialCondition n ℝ) : arithmeticAction 1 v = v := by
  change idealIdentity ℝ 1 *ᵥ v = v
  rw [idealIdentityEqOne, one_mulVec]
theorem matrixEqArithmeticAction (γ : memPts n) : (matrixInProof_4 (algebraMapIffMul γ)).mulVec = arithmeticAction γ := by
  have : matrixInProof_4 (algebraMapIffMul γ) = idealIdentity ℝ γ := by ext i j; simp [matrixInProof_4, algebraMapIffMul]
  rw [this]; rfl
theorem xInclusion (Γ : Subgroup (memPts n)) (S : Set (MatrixMvPolynomialCondition n ℝ)) : S ⊆ fixedFieldMemIcc Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (arithmeticActionEqEval v).symm⟩
theorem aevalMemO (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (hx : x ∈ D.X) : arithmeticAction γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem xMemPts (hx : x ∈ D.X) : x ∈ pts D.L := connectedComponentIn_subset _ _ hx
theorem matrixIdentity_113 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal (A *ᵥ a) = matrixInProof_4 A *ᵥ isAdicCompleteIdeal a := by
  funext i; simp [isAdicCompleteIdeal, matrixInProof_4, mulVec, dotProduct]
theorem castInProof {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : MatrixMvPolynomialCondition n ℤ) : zeroLocusGt (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ zeroLocusGt a := by
  funext i; simp [zeroLocusGt, mulVec, dotProduct]
theorem matrixIdentity_12 (a : MatrixMvPolynomialCondition D.n ℚ) : ad D.L ℝ (isAdicCompleteIdeal a) = matrixInProof_4 (ad D.L ℚ a) := by
  ext p q; simp [ad, isAdicCompleteIdeal, matrixInProof_4, Matrix.sum_apply]
theorem mulVecDotProductEq_3 (a b : MatrixMvPolynomialCondition D.n ℚ) : isAdicCompleteIdeal a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal b = ((a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [isAdicCompleteIdeal, isKillingDistinct, mulVec, dotProduct]
theorem toRMemSubmodule {V : CoeffConstantZeroCondition n} {a : MatrixMvPolynomialCondition n ℚ} (h : a ∈ V) : isAdicCompleteIdeal a ∈ submoduleInProof_2 V := Submodule.subset_span ⟨a, h, rfl⟩
theorem submoduleBound {V V' : CoeffConstantZeroCondition n} (h : V ≤ V') : submoduleInProof_2 V ≤ submoduleInProof_2 V' := Submodule.span_mono (Set.image_mono h)
theorem submoduleIdentity_3 {V : CoeffConstantZeroCondition n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (isAdicCompleteIdeal a) ∈ W) {v : MatrixMvPolynomialCondition n ℝ} (hvImpl : v ∈ submoduleInProof_2 V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) hvImpl
theorem submoduleMembership_21 (h : D.SubSubmoduleCondition U y) {v : MatrixMvPolynomialCondition D.n ℝ} (hvImpl : v ∈ submoduleInProof_2 U) : ad D.L ℝ y *ᵥ v ∈ submoduleInProof_2 U :=
  submoduleIdentity_3 (ad D.L ℝ y).mulVecLin _ h.2.2 hvImpl
theorem matrixMemSubmodule (h : D.SubSubmoduleCondition U y) {v : MatrixMvPolynomialCondition D.n ℝ} (hvImpl : v ∈ submoduleInProof_2 U) : matrixInProof_21 D.L y *ᵥ v ∈ submoduleInProof_2 U := by
  rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem hvImpl (Submodule.smul_mem _ _ (submoduleMembership_21 h (submoduleMembership_21 h hvImpl)))
theorem submoduleSpanInduction (h : D.IntegralIdentityLogCondition U y) : D.SubSubmoduleCondition U y := ⟨h.1, h.2.1, fun a ha => by
  rw [mulVecDotProductEq]
  exact neg_mem (submoduleIdentity_3 (ad D.L ℝ (isAdicCompleteIdeal a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, matrixIdentity_12, ← matrixIdentity_113]; exact toRMemSubmodule (h.2.1 a ha b hb)) h.2.2)⟩
theorem submoduleMemBot (h : y ∈ D.X) : D.SubSubmoduleCondition ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 by funext i; simp [isAdicCompleteIdeal], mulVec_zero]; exact zero_mem _⟩
theorem yMemSubmoduleSubmodule (h : y ∈ D.X) : y ∈ D.submoduleSubmodule U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem matrixIdentity_28 (h : x - y ∈ submoduleInProof_2 U) : D.submoduleSubmodule U x = D.submoduleSubmodule U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem isClosedSubmoduleSubmodule (h : IsClosed D.X) : IsClosed (D.submoduleSubmodule U y) :=
  h.inter ((submoduleInProof_2 U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem traceIdentity_2 (u v : MatrixMvPolynomialCondition D.n ℝ) : u ⬝ᵥ D.summableGtExp y *ᵥ v = -(u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L y *ᵥ v) := by
  rw [Dt.summableGtExp, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem posDefInProof (h : y ∈ D.X) : (D.summableGtExp y).PosDef := (xMemPts h).2
theorem wEqZero (h : D.SubSubmoduleCondition U y) {w : MatrixMvPolynomialCondition D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (posDefInProof h.1).dotProduct_mulVec_pos (x := isAdicCompleteIdeal w) fun e => ne (funext fun i => by simpa [isAdicCompleteIdeal] using congrFun e i)
  have z := submoduleIdentity_3 (Matrix.toLinearMap₂' ℝ (isKillingDistinct D.L ℝ) (isAdicCompleteIdeal w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', mulVecDotProductEq_3, o a ha]; simp) (matrixMemSubmodule h (toRMemSubmodule hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, traceIdentity_2, z, neg_zero] at p
  exact p.false
theorem mulVecLinInProof (h : ArithmeticActionCondition_2 D.L D.y₀ γ) {N : ℕ} (d : D.MatrixSubmoduleCondition U N) : D.MatrixSubmoduleCondition (U.map (algebraMapIffMul γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (castInProof _ _).symm⟩, ?_⟩
  rintro _ ⟨v, hvImpl, rfl⟩
  have e : (N : ℚ) • zeroLocusGt a - zeroLocusGt (γ.1 *ᵥ b) = idealIdentity ℚ γ *ᵥ ((N : ℚ) • zeroLocusGt (γ⁻¹.1 *ᵥ a) - zeroLocusGt b) := by
    rw [mulVec_sub, mulVec_smul, castInProof, castInProof, mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]
  rw [e, ← o v hvImpl, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ idealIdentity ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, idealIdentityIdentity_4 h]
theorem algebraicIndependentEqZero (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (o : D.SubSubmoduleCondition U y) :
    D.SubSubmoduleCondition (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) ∧ arithmeticAction γ '' D.submoduleSubmodule U y = D.submoduleSubmodule (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) ∧
      D.minpolyIdentity (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) = D.minpolyIdentity U y := by
  obtain ⟨a, b, c, -⟩ := mulVecLinArithmeticAction D D _ U y ((lv D 1).2 γ h) o
  rw [matrixEqArithmeticAction] at a b c
  exact ⟨a, b, c⟩
theorem arithmeticActionMemSubmodule {v : MatrixMvPolynomialCondition D.n ℝ} (hvImpl : v ∈ submoduleInProof_2 U) : arithmeticAction γ v ∈ submoduleInProof_2 (U.map (algebraMapIffMul γ).mulVecLin) := by
  rw [← matrixEqArithmeticAction]
  exact submoduleIdentity_3 (matrixInProof_4 (algebraMapIffMul γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← matrixIdentity_113]; exact toRMemSubmodule ⟨a, ha, rfl⟩) hvImpl

theorem mulIdentityAndCongrRight (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (alg : CharZeroFamCondition) : F.LieArithmeticActionCondition := by
  rintro D _ κ _ θ 𝒯 m0 maxLeMaxRightMap b rfl
  have mulIdentity_9 : ∀ U y, D.IntegralIdentityLogCondition U y → existsSurjectiveMapRingHom D.L D.y₀ U = D.submoduleSubmodule U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.subMembershipSubalgebra S ↔ ∃ U y, D.IntegralIdentityLogCondition U y ∧ S = fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← mulIdentity_9 U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [mulIdentity_9 U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (addBound_3 D ⊥ p (submoduleMemBot hp)).2.2.2.2.1
  have le : ∀ U, D.IntegralIdentityLogCondition U p → D.submoduleSubmodule (D.subDep p) p ⊆ D.submoduleSubmodule U p := fun U a v h => ⟨h.1, submoduleBound (V := D.subDep p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.IntegralIdentityLogCondition U y → p ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y) → ∃ γ ∈ D.subMembership 3, D.IntegralIdentityLogCondition (U.map (algebraMapIffMul γ).mulVecLin) p ∧
      arithmeticAction γ '' D.submoduleSubmodule U y = D.submoduleSubmodule (U.map (algebraMapIffMul γ).mulVecLin) p ∧ D.minpolyIdentity (U.map (algebraMapIffMul γ).mulVecLin) p = D.minpolyIdentity U y := by
    rintro U y a ⟨γ, hγ, v, hvImpl, rfl⟩
    obtain ⟨o, e⟩ := (dimInProof_3 D U y (submoduleSpanInduction a)).1 v hvImpl
    obtain ⟨c, d, f⟩ := algebraicIndependentEqZero lv mulVecLinArithmeticAction (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, arithmeticActionMemSubmodule (by simpa using add_mem hvImpl.2 a.2.2)⟩, by rw [← d, matrixIdentity_28 hvImpl.2], f.trans e⟩
  have zilberPinkConjectureEqToL := fun U y (a : D.IntegralIdentityLogCondition U y) => (alg D 3 κ θ 𝒯 m0 maxLeMaxRightMap b U y (submoduleSpanInduction a)).2
  have toSubmoduleInProof_2 : p ∈ D.lieMvPolynomial p := xInclusion _ _ (yMemSubmoduleSubmodule hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, toSubmoduleInProof_2⟩, fun S h => ?_⟩, zilberPinkConjectureEqToL _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, hvImpl, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c hvImpl)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (arithmeticActionIdentity _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ toSubmoduleInProof_2)
    exact ⟨_, c, f.trans ((zilberPinkConjectureEqToL U y a).symm.trans ((congrArg _ e.symm).trans (zilberPinkConjectureEqToL _ _ am))),
      mulVecLinInProof (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (fixedFieldMemIcc (D.subMembership 3)) (((dimInProof_3 D _ p (submoduleSpanInduction am)).2.1 U (submoduleSpanInduction a) (le U a)).2 e.le)⟩
end TorCondition

end PureShimura
