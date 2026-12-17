import P.SpecialClosureComplexity.HilbertFunctionBounds.RelativeInequalityAt
import P.SpecialClosureComplexity.HilbertFunctionBounds.NormMulLeCoeUnitsInv

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module NumberField
open PureShimura.AdelicGaloisAction (PrimrecConstCondition injectiveMatrix castInProof)
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
variable {F : Type} [Field F] [NumberField F] {D₀ D : Dt} {α β : submoduleInProof_31 D₀ D} {y : MatrixMvPolynomialCondition D₀.n ℝ} {U : CoeffConstantZeroCondition D.n}
theorem appIdentity_13 (a : SubalgebraMatrixCondition_2 D₀.L D.L α) (b : SubalgebraMatrixCondition_2 D₀.L D.L β) (e : aevalIff_2 α y = aevalIff_2 β y) : ∀ x ∈ D₀.subDep y, α *ᵥ x = β *ᵥ x :=
  sInf_le (s := {U | D₀.Sub U ∧ y ∈ submoduleInProof_2 U}) (a := LinearMap.eqLocus α.mulVecLin β.mulVecLin) ⟨fun x u z v =>
    show α *ᵥ _ = β *ᵥ _ by rw [a.colIdentity, b.colIdentity, show α *ᵥ x = β *ᵥ x from u, show α *ᵥ z = β *ᵥ z from v],
    toRMemSubmodule.2 fun φ => (matrixIdentity_24 φ α y).symm.trans ((congrArg _ e).trans (matrixIdentity_24 φ β y))⟩
theorem powIff_20 (f : Top.SubfieldWittVectorCondition D U) {V : CoeffConstantZeroCondition D.n} (h : ∀ ω ∈ prodGt D.L ℚ, ∀ x ∈ U, ω *ᵥ x ∈ V) (v : MatrixMvPolynomialCondition D.n ℚ) : v ∈ V :=
  (f.2.trans (Submodule.span_le.2 fun _ ⟨ω, w, x, u, e⟩ => e ▸ h ω (mvPolynomialIff_2.2 w) x u)) trivial
theorem evalIdentity_11 {U₀ : CoeffConstantZeroCondition D₀.n} (f : Top.SubfieldWittVectorCondition D₀ U₀) (e : ∀ x ∈ U₀, α *ᵥ x = β *ᵥ x)
    (c : ∀ ω ∈ W.TrdegOverCondition_2 D₀, ∃ ω' : FlipCondition D.n ℚ, α * ω = ω' * α ∧ β * ω = ω' * β) : α = β :=
  ext_iff_mulVec.2 (powIff_20 f (V := LinearMap.eqLocus α.mulVecLin β.mulVecLin) fun ω w x u => show α *ᵥ _ = β *ᵥ _ by
    obtain ⟨ω', p, q⟩ := c ω (mvPolynomialIff_2.1 w)
    rw [mulVec_mulVec, mulVec_mulVec, p, q, ← mulVec_mulVec, e x u, mulVec_mulVec])
theorem traceIdentity_12 (f : Top.SubfieldWittVectorCondition D U) (K : Type) [Field K] [CharZero K] : ∃ (A : FlipCondition D.n ℚ) (G : FlipCondition D.n K →ₗ[K] FlipCondition D.n K),
    (∀ a, A *ᵥ a ∈ U) ∧ ∀ g ∈ isHomogeneousMemAlgebraMap D.L K, G (g * mvPolynomialInProof_5 K A) = g := by
  obtain ⟨A, A1, A2⟩ := mulMemLinearMap U
  choose φ h using fun j => yMemV (V := fractionRingAlgebraMap D.L (mvPolynomialInProof_5 K A)) (fun v => symplecticGroupMembership (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22]
    exact mulVecLinMulVecBilinMem (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w)) _) v (f.2 trivial)) (Pi.single j 1)
  exact ⟨A, (transposeLinearEquiv _ _ K _).toLinearMap ∘ₗ (ofLinearEquiv K).toLinearMap ∘ₗ LinearMap.pi φ, A1, fun g q =>
    Matrix.ext fun p j => (congrFun (h j g (coefficientNormIffAddSubgroup.1 q)) p).trans (by simp)⟩
theorem isomorphicImpl_2 (isHomogeneousIdentity : Top.SubfieldWittVectorCondition D U) (f : MatrixMvPolynomialCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℚ) (h1 : ∀ x ∈ U, ∀ z ∈ U, ad D.L ℚ (f x) *ᵥ z = ad D.L ℚ x *ᵥ f z)
    (h2 : ∀ x ∈ U, ∀ z ∈ U, f (ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ f z) : ∃ c ∈ prodGt D.L ℚ, ∀ x ∈ U, c *ᵥ x = f x := by
  choose g hg using powIff_20 isHomogeneousIdentity (V := ⟨⟨⟨{v | ∃ w, ∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z}, fun ⟨w, p⟩ ⟨w', q⟩ =>
    ⟨w + w', fun z u => by rw [addIdentity_2, addIdentity_2, add_mulVec, add_mulVec, p z u, q z u]⟩⟩, 0, fun z _ => by simp [valueEqZero]⟩,
    fun c _ ⟨w, p⟩ => ⟨c • w, fun z u => by rw [matrixMapSmulEq, matrixMapSmulEq, smul_mulVec, smul_mulVec, p z u]⟩⟩) fun ω w x u =>
      ⟨ω *ᵥ f x, fun z v => by rw [polynomialEqCastHom w, polynomialEqCastHom w, ← mulVec_mulVec, ← mulVec_mulVec, h1 x u z v]⟩
  have u : ∀ v w, (∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z) → g v = w := fun v w p => injectiveLieAlgebra D.mem (ext_iff_mulVec.2
    (powIff_20 isHomogeneousIdentity (V := LinearMap.eqLocus (ad D.L ℚ (g v)).mulVecLin (ad D.L ℚ w).mulVecLin) fun ω c z q =>
      (polynomialIdentity_9 c _ _).symm.trans ((congrArg _ ((hg v z q).trans (p z q).symm)).trans (polynomialIdentity_9 c _ _))))
  have l : IsLinearMap ℚ g := ⟨fun a b => u _ _ fun z q => by rw [addIdentity_2, addIdentity_2, add_mulVec, add_mulVec, hg a z q, hg b z q],
    fun c a => u _ _ fun z q => by rw [matrixMapSmulEq, matrixMapSmulEq, smul_mulVec, smul_mulVec, hg a z q]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' g) *ᵥ z = g z := LinearMap.toMatrix'_mulVec _
  generalize LinearMap.toMatrix' (l.mk' g) = c at e
  refine ⟨c, mvPolynomialIff_2.2 (powIff_20 isHomogeneousIdentity (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ c ∘ₗ matrixInProof_14 D.L ℚ) (LinearMap.mulRight ℚ c ∘ₗ matrixInProof_14 D.L ℚ))
    fun ω w x q => show c * ad D.L ℚ _ = ad D.L ℚ _ * c from ext_iff_mulVec.2 fun v => ?_), fun x q => (e x).trans (u _ _ (h1 x q))⟩
  rw [polynomialEqCastHom w]
  simp only [← mulVec_mulVec, e]
  refine u _ _ fun z r => ?_
  simp only [polynomialEqCastHom w, mulIdentity_3, ← mulVec_mulVec, sub_mulVec]
  rw [hg v z r, hg v _ (isHomogeneousIdentity.1 x q z r), h2 x q z r]
variable {l : ℕ} [Fact l.Prime] {ι : submoduleInProof_31 D₀ D} {ω : F →+* FlipCondition D.n ℚ} {e : FlipCondition D₀.n F} {P : PrimrecConstCondition D₀.n D.n F} {j : F →+* intermediateFieldInProof_12 l}
  {ε : FlipCondition D.n ℚ_[l]}
theorem PrImpl.valuationLeCard_2 (h : PrImpl ι ω e P) (isHomogeneousIdentity : Top.SubfieldWittVectorCondition D U) {z} (n : D.SubSubmoduleCondition U z) (t : U ≠ ⊤) : ∃ F₄ : Subfield F, F₄ ≠ ⊤ ∧
    ∀ i j : F →+* intermediateFieldInProof_12 l, (∀ a ∈ F₄, i a = j a) → ∃ Θ : FlipCondition D₀.n (intermediateFieldInProof_12 l), ∀ u ∈ U, mulIdentity_5 P j (submoduleMatrixProjectiveVarieties u) = Θ *ᵥ mulIdentity_5 P i (submoduleMatrixProjectiveVarieties u) := by
  let A : Subalgebra ℚ F :=
    { carrier := {b | ∀ u ∈ U, ω b *ᵥ u ∈ U}
      mul_mem' := fun p q u v => by rw [map_mul, ← mulVec_mulVec]; exact p _ (q u v)
      add_mem' := fun p q u v => by rw [map_add, add_mulVec]; exact add_mem (p u v) (q u v)
      algebraMap_mem' := fun q u v => by
        rw [ω.map_rat_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact U.smul_mem q v }
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  let ρ := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin D.n)
  have toPArithmeticAction : ∀ b x, ρ (ω b *ᵥ x) = b • ρ x := fun b x => show P *ᵥ subIffIdeal F _ = b • P *ᵥ subIffIdeal F x by
    rw [← mvPolynomialIdentity_22, mulVec_mulVec, h.om, smul_mulVec]
  have pr : ∀ b, ∃ c : E, ∀ u ∈ U, ∀ x ∈ U, (ω c *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = (ω b *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x := fun b => by
    choose p p1 p2 using subEqZero_6 U fun w u => TorCondition.wEqZero n u
    simp only [sub_dotProduct, sub_eq_zero] at p2
    have q : ∀ x ∈ U, ∀ z, p (ω b *ᵥ ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ p (ω b *ᵥ z) := fun x u z => sub_eq_zero.1 (TorCondition.wEqZero n
      (sub_mem (p1 _) (isHomogeneousIdentity.1 x u _ (p1 _))) fun a v => by
        rw [sub_dotProduct, ← p2 _ a v, polynomialIdentity_9 (h.optionEquivLeftEqPolynomial b), vecMulTransposeDotProductMulVecEq, vecMulTransposeDotProductMulVecEq, ← p2 _ _ (isHomogeneousIdentity.1 x u a v), sub_self])
    obtain ⟨c, m, r⟩ := isomorphicImpl_2 isHomogeneousIdentity (fun x => p (ω b *ᵥ x)) (fun x u z v => by
      rw [mulVecDotProductEq, ← q z v, ← q x u]
      exact sub_eq_zero.1 (TorCondition.wEqZero n (sub_mem (neg_mem (p1 _)) (p1 _)) fun a w => by
        rw [sub_dotProduct, neg_dotProduct, ← p2 _ a w, ← p2 _ a w, mulVecDotProductEq x, mulVec_neg, neg_dotProduct, sub_self])) fun x u z _ => q x u z
    obtain ⟨c, rfl⟩ := h.cenImpl.ge (mvPolynomialIff_2.1 m)
    exact ⟨⟨c, fun u v => (r u v).symm ▸ p1 _⟩, fun u v x w => by rw [r u v, ← p2 _ x w]⟩
  choose c hc using pr
  let M : Submodule E (MatrixMvPolynomialCondition D₀.n F) := ⟨(U.map ρ).toAddSubmonoid, fun b _ ⟨u, v, q⟩ => ⟨_, b.2 u v, q ▸ toPArithmeticAction b u⟩⟩
  let B := finBasis E M
  choose u u1 primrecGtUnpair using fun k => (B k).2
  let N : PrimrecConstCondition D₀.n _ F := (Matrix.of fun k => (B k).1)ᵀ
  have normedFieldEqNorm : ∀ b, N *ᵥ b = ∑ k, b k • (B k).1 := fun b => funext fun a => by simp [N, mulVec, dotProduct, mul_comm]
  obtain ⟨Q, q⟩ := N.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun b z => funext fun k => by_contra fun b0Impl => by
    have z1Impl : ∑ m, ω ((b k)⁻¹ * b m) *ᵥ u m = 0 := h.lt.inj _ (show ρ _ = 0 by
      simp only [map_sum, toPArithmeticAction, primrecGtUnpair, mul_smul, ← Finset.smul_sum, ← normedFieldEqNorm]
      exact (congrArg _ z).trans (smul_zero _))
    have z2Impl : ∑ m, ω (c ((b k)⁻¹ * b m)) *ᵥ u m = 0 := TorCondition.wEqZero n (sum_mem fun m _ => (c _).2 _ (u1 m)) fun a w => by
      rw [sum_dotProduct, Finset.sum_congr rfl fun m _ => hc _ _ (u1 m) a w, ← sum_dotProduct, z1Impl, zero_dotProduct]
    have powMemAddSubmonoid := Fintype.linearIndependent_iff.1 B.linearIndependent (fun m => c ((b k)⁻¹ * b m)) (Subtype.ext (by
      have := congrArg ρ z2Impl
      simp only [map_sum, toPArithmeticAction, primrecGtUnpair, map_zero] at this
      rw [Submodule.coe_sum]
      exact this)) k
    rw [inv_mul_cancel₀ b0Impl] at powMemAddSubmonoid
    refine B.ne_zero k (Subtype.ext ((primrecGtUnpair k).symm.trans ((congrArg ρ (TorCondition.wEqZero n (u1 k) fun a w => ?_)).trans (map_zero ρ))))
    rw [← one_mulVec (u k), ← map_one ω, ← hc 1 _ (u1 k) a w, powMemAddSubmonoid, ZeroMemClass.coe_zero, map_zero, zero_mulVec, zero_dotProduct])
  refine ⟨E.toSubfield, fun z => t (Submodule.eq_top_iff'.2 (powIff_20 isHomogeneousIdentity fun X w x v => ?_)), fun i j s =>
    ⟨N.map j * (LinearMap.toMatrix' Q).map i, fun x v => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := h.cenImpl.ge (mvPolynomialIff_2.1 w)
    exact z.ge (Subfield.mem_top b) x v
  · have r : ρ x = N *ᵥ fun k => (B.repr ⟨ρ x, x, v, rfl⟩ k).1 := by
      rw [normedFieldEqNorm]
      exact (congrArg Subtype.val (B.sum_repr ⟨ρ x, x, v, rfl⟩)).symm.trans (Submodule.coe_sum _ _ _)
    have p : ∀ i : F →+* intermediateFieldInProof_12 l, mulIdentity_5 P i (submoduleMatrixProjectiveVarieties x) = i ∘ ρ x := fun i =>
      (congrArg _ ((mapRatCastCoeffIdentityEq (ackBound_6 l) x).trans (mapRatCastCoeffIdentityEq i x).symm)).trans (mapMatrixIdentity i P _).symm
    rw [p, p, ← mulVec_mulVec, ← mapMatrixIdentity, LinearMap.toMatrix'_mulVec, r, show Q (N *ᵥ _) = _ from LinearMap.congr_fun q _, mapMatrixIdentity]
    exact congrArg _ (funext fun k => (s _ (B.repr _ k).2).symm)
theorem topEqAlgebraMap (s : IsStarProjectionCondition D) (t : submoduleZModEqCol ι) (isHomogeneousIdentity : Top.SubfieldWittVectorCondition D₀ (D₀.subDep y)) (n : D.SubSubmoduleCondition U (aevalIff_2 ι y)) (z : U ≠ ⊥) : Top.SubfieldWittVectorCondition D U := by
  have k : D₀.subDep y ≤ (inlEqMvPolynomial D.L U).comap ι.mulVecLin := sInf_le ⟨fun a u b v => show ι *ᵥ _ ∈ _ by
    rw [t.varLocalHeight.colIdentity]; exact lieSub_8 _ u _ v, toRMemSubmodule.2 fun φ => subDepIff.2 fun b v => by
      rw [mulVecLin_apply, ← matrixIdentity_24, ← matrixIdentityMapNegEq]; exact toRMemSubmodule.1 (n.2.2 b v) φ⟩
  have o : ∀ X ∈ prodGt D.L ℚ, ∀ a ∈ inlEqMvPolynomial D.L U, X *ᵥ a ∈ inlEqMvPolynomial D.L (aevalIdentity_2 D U) := fun X c a u => subDepIff.2 ((Submodule.span_le
    (p := (aevalIdentity_2 D U).comap (ad D.L ℚ (X *ᵥ a)).mulVecLin)).2 fun _ ⟨Y, c', b, v, q⟩ => Submodule.subset_span ⟨_, mvPolynomialIff_2.1 (mul_mem c
      (mvPolynomialIff_2.2 c')), _, subDepIff.1 u b v, by rw [q, mulVecLin_apply, polynomialEqCastHom c, ← mulVec_mulVec, ← polynomialIdentity_9 (mvPolynomialIff_2.2 c'), mulVec_mulVec]⟩)
  refine ⟨n.2.1, ((s.2 (aevalIdentity_2 D U) fun x => subDepIff.1 (t.top (K := ℚ) (fun X c => powIff_20 isHomogeneousIdentity (V := (inlEqMvPolynomial D.L (aevalIdentity_2 D U)).comap
    (X.mulVecLin ∘ₗ ι.mulVecLin)) fun Y c' a u => show X *ᵥ ι *ᵥ Y *ᵥ a ∈ inlEqMvPolynomial D.L (aevalIdentity_2 D U) from ?_) x)).resolve_left fun q => z (le_bot_iff.1 fun x u =>
      q.le (Submodule.subset_span ⟨1, mvPolynomialIff_2.1 (one_mem _), x, u, (one_mulVec x).symm⟩))).ge⟩
  obtain ⟨Y', c'', q⟩ := t.cenImpl (mvPolynomialIff_2.1 c')
  rw [mulVec_mulVec _ ι, q, ← mulVec_mulVec, mulVec_mulVec _ X]
  exact o _ (mul_mem c (mvPolynomialIff_2.2 c'')) _ (k u)
theorem PrImpl.gen (ul : PrimeCoprimeCondition) (h : PrImpl ι ω e P) (t : IdempotentMatchingKernel P j ε) (pl : valuationSubringInProof D ε)
    (detIdentity_2 : ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* intermediateFieldInProof_12 l, (∃ a, ‖j a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j a) (hy : y ∈ D₀.X)
    (isHomogeneousIdentity : Top.SubfieldWittVectorCondition D₀ (D₀.subDep y)) {M : ℕ} (m : 3 ≤ M) (c : M.Coprime l) : GeneralPositionImpl D M ε (aevalIff_2 ι y) := by
  obtain ⟨X, toAffinePoint⟩ := h.toAffinePoint
  obtain ⟨x⟩ := submoduleMemSpanSet toAffinePoint h.aevalEqSpan
  have andCongrAddMem : ∀ α ∈ subfieldInProof_2 D l M, α ∈ isHomogeneousMemAlgebraMap D.L ℚ := fun α u => mulIff_10.2 (ul D l M Fact.out m c α u)
  refine ⟨toAffinePoint.2.2.2.1 y hy, ⟨0, fun α u => ?_⟩, fun U n z evalEqSuccAbove => ?_⟩
  · rw [x.toPIdentity (K := ℚ) (andCongrAddMem α u.1.1) (one_mem _) ((evalIdentity_11 isHomogeneousIdentity (appIdentity_13 (x.varLocalHeight.mul u.1.1.1.1) x.varLocalHeight ((aevalIffIdentity _ _ _).trans u.2)) fun ω w =>
      (x.cenImpl w).imp fun ω' q => ⟨by rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, mulIff_10.1 (andCongrAddMem α u.1.1) _ q.1, Matrix.mul_assoc],
        q.2⟩).trans (Matrix.one_mul ι).symm)]
    exact ⟨one_pos, by simp, 1, 1, by simp [SubgroupZModCondition.isAlgebraicIff], by simp [SubgroupZModCondition.isAlgebraicIff]⟩
  · have primeInProof := topEqAlgebraMap h.smImpl x isHomogeneousIdentity n.1 z
    obtain ⟨F₄, f, q⟩ := h.valuationLeCard_2 (l := l) primeInProof n.1 evalEqSuccAbove
    obtain ⟨i, d, s⟩ := detIdentity_2 F₄ f
    obtain ⟨Θ, q⟩ := q i j s
    obtain ⟨G, r⟩ := ((1 - ε).mulVecLin ∘ₗ (Submodule.span ℚ_[l] (submoduleMatrixProjectiveVarieties '' (U : Set _))).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun b (z : (1 - ε) *ᵥ b.1 = 0) => Subtype.ext (by
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at z
        refine z.trans ((t.ker _).1 (Eq.trans ((Submodule.span_le (p := LinearMap.eqLocus (mulIdentity_5 P j) (Θ.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
          mulIdentity_5 P i))).2 (Set.image_subset_iff.2 q) b.2) (show Θ *ᵥ mulIdentity_5 P i b.1 = 0 from ?_)))
        rw [z, h.supportIdentity t d, mulVec_zero]))
    obtain ⟨A, Ψ, a1, a2⟩ := traceIdentity_12 primeInProof ℚ_[l]
    obtain ⟨R, intermediateFieldFrame, hR⟩ := SemilinearMapClass.bound_of_continuous (Ψ ∘ₗ LinearMap.mulLeftRight ℚ_[l]
      (LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ G), mvPolynomialInProof_5 _ A)) (LinearMap.continuous_of_finiteDimensional _)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (ExistsSubsetImageFiniteAndNonsingTheory.expLeY (l := l))
    have valuationLePow : ∀ g ∈ subfieldInProof_2 D l M, (∀ u ∈ U, g *ᵥ u ∈ U) → ‖(1 - ε) * IsRegularIsAdicCompleteCondition.idealEqFinrank ℚ_[l] g‖ ≤ 1 → ‖IsRegularIsAdicCompleteCondition.idealEqFinrank ℚ_[l] g‖ ≤ l ^ k := fun g u v w => by
      refine le_trans (le_of_eq (congrArg _ ((a2 _ (mvPolynomialMembership_21 (andCongrAddMem g u))).symm.trans (congrArg Ψ (ext_of_mulVec_single fun a => ?_)))))
        ((hR _).trans ((mul_le_of_le_one_right intermediateFieldFrame.le w).trans hk.le))
      rw [LinearMap.mulLeftRight_apply, ← singleIdentity_27]
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, mvPolynomialIdentity_22]
      rw [show IsRegularIsAdicCompleteCondition.idealEqFinrank ℚ_[l] g *ᵥ _ = _ from mvPolynomialIdentity_22 g _]
      exact (congrArg Subtype.val (LinearMap.congr_fun r ⟨_, Submodule.subset_span ⟨_, v _ (a1 _), rfl⟩⟩)).symm
    refine ⟨k, fun α u => ?_⟩
    obtain ⟨u1, primrecGtUnpair, wittVector⟩ := (ExistsSubsetImageFiniteAndNonsingTheory.subfieldIff_3 pl).1 u.1
    refine (ExistsSubsetImageFiniteAndNonsingTheory.detIff u1).2 ⟨valuationLePow α u1 (fun a v => u.2.le ⟨a, v, rfl⟩) primrecGtUnpair, valuationLePow _ (ExistsSubsetImageFiniteAndNonsingTheory.arithmeticActionEqPow u1) (fun a v => ?_) wittVector⟩
    obtain ⟨b, w, rfl⟩ := u.2.ge v
    rwa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ u1.2.1.choose_spec.2.1.isUnit, one_mulVec]
end PureShimura.E7
