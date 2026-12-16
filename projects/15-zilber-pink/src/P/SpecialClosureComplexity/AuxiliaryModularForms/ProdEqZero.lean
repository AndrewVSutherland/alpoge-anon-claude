import P.SpecialClosureComplexity.AuxiliaryModularForms.SumCongrDotProductSmulEq
import P.SpecialClosureComplexity.AuxiliaryModularForms.ExtFullConditionCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.FinProdFinEquivEnd

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module PureShimura.AdelicGaloisAction PureShimura.SpecialClosureComplexity.R
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
variable {l : ℕ} [Fact l.Prime] {S : EvenAevalIdentityValuationData} {D D₁ : Dt} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {C : D.BaseBaseIsAlgebraicYData}
variable (l C k y) in
def prodEqZero : adjoinFiniteDimensional D.n (intermediateFieldInProof_12 l) := Submodule.span (intermediateFieldInProof_12 l) ((algebraMap ℚ_[l] (intermediateFieldInProof_12 l) ∘ ·) '' (lieSub l C k y : Set _))
theorem ackBoundMembership_2 {a} (h : a ∈ lieSub l C k y) : ackBound_6 l ∘ a ∈ prodEqZero l k y C := Submodule.subset_span ⟨a, h, rfl⟩
theorem ackBoundMembership_3 {g : FlipCondition D.n ℚ_[l]} (h : ∀ a ∈ lieSub l C k y, g *ᵥ a ∈ lieSub l C k y) : ∀ v ∈ prodEqZero l k y C, g.map (ackBound_6 l) *ᵥ v ∈ prodEqZero l k y C :=
  (Submodule.span_le (p := (prodEqZero l k y C).comap (g.map (ackBound_6 l)).mulVecLin)).2 fun _ ⟨a, u, e⟩ =>
    Submodule.subset_span ⟨_, h a u, e ▸ mapMatrixIdentity (ackBound_6 l) g a⟩
theorem ackBoundSubmoduleMem {X} (c : X ∈ prodGt D.L (intermediateFieldInProof_12 l)) : ∀ v ∈ prodEqZero l k y C, X *ᵥ v ∈ prodEqZero l k y C :=
  vMembership_11 (fun ω w => mvPolynomialIdentity_44 (ackBound_6 l) ω ▸ ackBoundMembership_3 (canonicalHeightsMemLieSub (mvPolynomialIff_2.1 w))) c
theorem submoduleSpanLeLe (tendstoGtAtTop_2 : ExpSymSubgroupCondition) : prodEqZero l k y C ≤ inlEqMvPolynomial D.L (prodEqZero l k y C) := Submodule.span_le.2 fun _ ⟨a, u, e⟩ => E7.subDepIff.2 fun v w => by
  have := ackBoundMembership_3 (E7.subDepIff.1 (lieSubBound tendstoGtAtTop_2 u)) v w
  rwa [algebraMapIdentity_2, show ackBound_6 l ∘ a = _ from e] at this
theorem evalNeBall (mulMemToSubmodule : PrimeIntermediateFieldCondition) (residueEqZero : PrimeIntermediateFieldCondition_3 S) (selImpl : Top.SubmoduleForAllDataCondition D U) (cr : InvariantKernel.PlaceValuationIdentityCondition D) (mt : D.subDep y = U) (aevalEqZero : IntermediateFieldBaseSubmoduleSum D y U) (ikImpl : (S.C D).subalgebraInProof k y)
    (notBallCountable : ¬ ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)) (a) : a ∈ lieSub l (S.C D) k y :=
  xMemV (B := intermediateFieldInProof_12 l) ((vEqTop D.mem (V := prodEqZero l k y (S.C D)) fun ε c i d x => nBound_2 (fun _ u => ackBoundSubmoduleMem c _ (ackBoundMembership_2 u))
    (((residueEqZero D U y k l ε selImpl cr mt aevalEqZero ikImpl ⟨i, mvPolynomialIff_2.1 c, d⟩).resolve_right fun ⟨minimalInProof_3, a, h, lieInProof_140, _, _, a0, ht, hl, valuationIdentity_7⟩ => valuationIdentity_7 (mulMemToSubmodule D l ε minimalInProof_3 a
      (nBound_2 (fun _ _ => LinearMap.mem_range_self ε.mulVecLin _) a0) h lieInProof_140 y ikImpl.1 (cutNBound cr) notBallCountable ⟨i, mvPolynomialIff_2.1 c, d⟩ hl ht)).ge
        ⟨x, rfl⟩)).ge trivial)
omit [Fact l.Prime] in
theorem mulEqOne_8 {α : submoduleInProof_31 D₁ D} (h : ∀ a, α *ᵥ a = 0 → a = 0) (K : Type) [Field K] [CharZero K] : ∃ ψ : PrimrecConstCondition D₁.n D.n K, ψ * mvPolynomialInProof_5 K α = 1 := by
  obtain ⟨f, e⟩ := α.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨mvPolynomialInProof_5 K (LinearMap.toMatrix' f), (mvPolynomialIdentity_15 _ _).symm.trans ((congrArg _ (ext_iff_mulVec.2 fun a => ?_)).trans mvPolynomialEqOne)⟩
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
  exact LinearMap.congr_fun e a
theorem rNeDistBound (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (primeInProof : YUCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (mulMemToSubmodule : PrimeIntermediateFieldCondition) (residueEqZero : PrimeIntermediateFieldCondition_3 S) (matrixIdentityDec : SpecialClosureComplexity.MatrixSubmoduleCondition_3) (hm : SubalgebraFinrankCondition_2 S) (logLeNatAbs : EncArrCondition) (smImpl : IsStarProjectionCondition D)
    (t : D.valuationPrimes ⊤ y) (mt : D.subDep y = ⊤) (ikImpl : (S.C D).subalgebraInProof k y) (evalEqOne : ¬ SubmoduleSystemMatrixCondition D ⊤ y) (a) : a ∈ lieSub l (S.C D) k y := by
  obtain ⟨D₂, ι, X, selImpl, cr, toAffinePoint⟩ := matrixIdentityDec D smImpl fun ⟨_, _, ⟨c⟩⟩ => evalEqOne (topCoefficientNorm on c ikImpl.1)
  have hι : D.Hom D₂ ι := ⟨toAffinePoint.2.2.1, toAffinePoint.2.2.2.1⟩
  have varLocalHeight : Top.U.SubalgebraMatrixCondition_2 D.L D₂.L ι := hι.1
  have inj : ∀ a, ι *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rwa [show finrank ℚ (LinearMap.range ι.mulVecLin) = _ from toAffinePoint.2.1, finrank_fin_fun, add_eq_left] at this))
  obtain ⟨η, hη⟩ := existsNeIffBase ikImpl
  obtain ⟨k', k1Impl, -, i2Impl, -⟩ := (hm D D₂ ι hι).choose_spec y k η ikImpl hη
  have i1Impl := E7.valuationLeOne_6 ikImpl k1Impl i2Impl.2.1
  have prodEqMul : D₂.subDep (aevalIff_2 ι y) = LinearMap.range ι.mulVecLin := le_antisymm (subDepLeU ⟨i2Impl.1, selImpl.1.1, by
    rw [← Submodule.map_top, submoduleIdentity_3]; exact ⟨y, yMemSubmodule, rfl⟩⟩) (by rw [← Submodule.map_top, ← mt]; exact subDepBound hι ikImpl.1)
  have aevalEqZero : IntermediateFieldBaseSubmoduleSum D₂ (aevalIff_2 ι y) (LinearMap.range ι.mulVecLin) := by
    refine ⟨⟨Submodule.map_top ι.mulVecLin ▸ (matrixInProof_281 hι ikImpl.1).valuationPrimesMulVecLin t, fun z => smImpl.1 (funext fun i => absurd (congrFun
      (inj (Pi.single i 1) (z.le ⟨_, rfl⟩)) i) (by simp))⟩, fun V v le _ ⟨b, e⟩ => e ▸ ((smImpl.2 (V.comap ι.mulVecLin) fun x z u =>
        show ι *ᵥ _ ∈ V from ?_).resolve_left fun z => v.2 (eq_bot_iff.2 fun c u => ?_)).ge (Submodule.mem_top (x := b))⟩
    · rw [varLocalHeight.colIdentity]
      exact submoduleIffMul.1 (subDepLeU (matrixInProof_313 v.1.1) (prodEqMul.ge ⟨x, rfl⟩)) _ u
    · obtain ⟨c, rfl⟩ := le u
      rw [(Submodule.mem_bot ℚ).1 (z.le u), map_zero]
      exact zero_mem _
  obtain ⟨ψ, i⟩ := mulEqOne_8 inj ℚ_[l]
  have e : evalFderiv ι ℚ_[l] *ᵥ ((isKillingDistinct D₂.L ℚ_[l])⁻¹ * ψᵀ * isKillingDistinct D.L ℚ_[l]) *ᵥ a = a := by
    rw [mulVec_mulVec, evalFderiv, Matrix.mul_assoc _ ψᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (isKillingDistinct D₂.L _), mul_nonsing_inv _ (detNeZero D₂.mem).isUnit,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ψᵀ, ← transpose_mul, i, transpose_one, Matrix.one_mul,
      nonsing_inv_mul _ (detNeZero D.mem).isUnit, one_mulVec]
  rw [← e, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine lieSubLeV (fun ω w g' ⟨u', ⟨σ, f, q⟩, t'⟩ b s => ?_) (evalNeBall mulMemToSubmodule residueEqZero selImpl cr prodEqMul aevalEqZero i2Impl (fun ⟨_, _, ⟨c⟩⟩ => evalEqOne ((matrixInProof_281 hι ikImpl.1).sSupInsert
    (U' := ⊤) (fun a _ => inj a) (fun _ _ => trivial) (topCoefficientNorm on c i2Impl.1))) _)
  obtain ⟨u, p⟩ := (univPiFinset D _ k' y i1Impl).2.1 σ f
  obtain ⟨g, tg⟩ := existsSubfield (l := l) p
  have m : g ∈ subfieldOneMem l (S.C D) k y := gMembership_9 k1Impl ⟨u, ⟨σ, f, p⟩, tg⟩
  obtain ⟨β, b1Impl, b2Impl, b3Impl⟩ := aevalIffIdentity_10 primeInProof hι p q tg t'
  obtain rfl : ι = β := ext_iff_mulVec.2 fun x => appIdentity_13 varLocalHeight b1Impl.1 b2Impl x (mt.ge trivial)
  obtain ⟨a₁, s₁, r⟩ := finrankBoundIdentity D.mem i (expConditionAdjugateMatrix m) b3Impl s
  obtain rfl : b = mvPolynomialInProof_5 _ ι *ᵥ a₁ := injectiveLieAlgebra D₂.mem (ext_iff_mulVec.2 (yMemV (V := LinearMap.eqLocus (ad D₂.L _ b).mulVecLin
    (ad D₂.L _ (mvPolynomialInProof_5 _ ι *ᵥ a₁)).mulVecLin) fun v => symplecticGroupMembership (by
      rintro _ ⟨X, x, c, rfl⟩
      show ad D₂.L _ b *ᵥ _ = ad D₂.L _ (mvPolynomialInProof_5 _ ι *ᵥ a₁) *ᵥ _
      rw [← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22, ← polynomialIdentity_9 (mvPolynomialMemProdGt (mvPolynomialIff_2.2 c)), ← polynomialIdentity_9 (mvPolynomialMemProdGt (mvPolynomialIff_2.2 c)), ← (varLocalHeight.ofRealIdentity_3 _).colIdentity, mulVec_mulVec _ (ad _ _ b), r,
        ← mulVec_mulVec]) v (toAffinePoint.2.2.2.2.2 trivial)))
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
  exact vMembership_11 (fun ω w => canonicalHeightsMemLieSub (mvPolynomialIff_2.1 w)) (evalFderivMemProdGt varLocalHeight (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w))) _ (lie_mem' m s₁)
set_option maxHeartbeats 800000 in
theorem bMemV (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (primeInProof : YUCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (mulMemToSubmodule : PrimeIntermediateFieldCondition) (residueEqZero : PrimeIntermediateFieldCondition_3 S) (X : SpecialClosureComplexity.Ext S) (logLeNatAbs : EncArrCondition) (ex : PushLamCondition D U y) (aevalEqZero : IntermediateFieldBaseSubmoduleSum D y U)
    (ikImpl : (S.C D).subalgebraInProof k y) : ∃ (D₁ : Dt) (φ : submoduleInProof_31 D₁ D), Top.U.SubalgebraMatrixCondition_2 D₁.L D.L φ ∧ LinearMap.range φ.mulVecLin = U ∧
      ∀ V : adjoinFiniteDimensional D₁.n ℚ_[l], (∀ ω ∈ prodGt D₁.L ℚ, ∀ g ∈ subfieldOneMem l (S.C D) k y, ∀ a a₁, submoduleInProof_23 D.L g a →
        ad D.L ℚ_[l] a * mvPolynomialInProof_5 ℚ_[l] φ = mvPolynomialInProof_5 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁ → mvPolynomialInProof_5 _ ω *ᵥ a₁ ∈ V) → ∀ b, b ∈ V := by
  obtain ⟨D₁, φ, smImpl, em, hx, hy, hk⟩ := X.selImpl.2.2.1 D U y aevalEqZero
  obtain ⟨k', k1Impl, i1Impl, hk⟩ := hk k ikImpl
  have varLocalHeight : Top.U.SubalgebraMatrixCondition_2 D₁.L D.L (AdelicGaloisAction.isAlgebraicIff φ) := matrixSingle_3 (Int.castRingHom ℚ) em.2
  have coeffIffRange : LinearMap.range (AdelicGaloisAction.isAlgebraicIff φ).mulVecLin = U := by
    refine le_antisymm ?_ fun x u => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨d, A, -, p, q, -⟩ := existsElimInl x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne'), ← map_smul, ← q, mulVecLin_apply, ← castInProof]
      exact (hx _).2 ⟨A, rfl⟩
    · obtain ⟨d, A, -, p, q, -⟩ := existsElimInl x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne')]
      obtain ⟨B, r⟩ := (hx A).1 (q ▸ U.smul_mem _ u)
      exact ⟨zeroLocusGt B, (castInProof φ B).symm.trans (r ▸ q)⟩
  have inj : ∀ a, AdelicGaloisAction.isAlgebraicIff φ *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 ((smImpl.2 (LinearMap.ker (AdelicGaloisAction.isAlgebraicIff φ).mulVecLin) fun x z u =>
    (varLocalHeight.colIdentity x z).trans ((congrArg _ u).trans (mulVec_zero _))).resolve_right fun z => aevalEqZero.1.2 (by
      rw [← coeffIffRange, LinearMap.ker_eq_top.1 z, LinearMap.range_zero]))
  rw [show Lie.matrixInProof_65 φ = matrixInProof_4 (AdelicGaloisAction.isAlgebraicIff φ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm] at hy
  have r1 : SubmoduleSpanCondition_3 D₁ D ⊤ (AdelicGaloisAction.isAlgebraicIff φ) D₁.y₀ y := ⟨ikImpl.1, fun x _ => ⟨fun x' _ => varLocalHeight.colIdentity x x', by
    rw [subIdentity, Matrix.sub_mul, sub_eq_zero] at hy
    rw [← matrixIdentity_8, mulVec_mulVec, hy, ← mulVec_mulVec]
    exact ((varLocalHeight.ofRealIdentity_3 ℝ).colIdentity D₁.y₀ (isAdicCompleteIdeal x)).symm⟩⟩
  obtain ⟨β, b1Impl, r2⟩ := r1.symm ⟨i1Impl.1, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩ fun a _ => inj a
  rw [Submodule.map_top, coeffIffRange] at r2
  have mt : D₁.subDep D₁.y₀ = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    have cs : ∀ b, ∀ c ∈ D.cenImpl U, ad D.L ℚ (AdelicGaloisAction.isAlgebraicIff φ *ᵥ b) *ᵥ c = 0 := fun b c u => cenIff.1 u _ (coeffIffRange.le ⟨b, rfl⟩)
    obtain ⟨_, ⟨b, u, rfl⟩, c, v, e⟩ := Submodule.mem_sup.1 (subDepLeU (V := (D₁.subDep D₁.y₀).map (AdelicGaloisAction.isAlgebraicIff φ).mulVecLin ⊔ D.cenImpl U) ⟨ikImpl.1,
      fun x p z q => by
        obtain ⟨_, ⟨b, u, rfl⟩, c, v, rfl⟩ := Submodule.mem_sup.1 p
        obtain ⟨_, ⟨b', u', rfl⟩, c', v', rfl⟩ := Submodule.mem_sup.1 q
        rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, mulVecLin_apply, mulVecLin_apply, cs b c' v', mulVecDotProductEq c, cs b' c v, neg_zero,
          add_zero, zero_add, ← varLocalHeight.colIdentity]
        exact Submodule.add_mem_sup ⟨_, (subDep_2 i1Impl.1).2.1 b u b' u', rfl⟩ (cenIff.2 fun x w => by
          rw [arithmeticEqMvPolynomial, cenIff.1 v x w, cenIff.1 v' x w, valueEqZero, zero_mulVec, mulVec_zero, add_zero]), by
        rw [submoduleIdentity_9, submoduleIdentity_3, ← add_sub_cancel (matrixInProof_4 (AdelicGaloisAction.isAlgebraicIff φ) *ᵥ D₁.y₀) y]
        refine Submodule.add_mem_sup ⟨_, (subDep_2 i1Impl.1).2.2, rfl⟩ (submoduleIff_4.2 fun x w => ?_)
        rw [← coeffIffRange, ← Submodule.map_top, submoduleIdentity_3] at w
        obtain ⟨x, -, rfl⟩ := w
        rw [mulVecDotProductEq, mulVecLin_apply, mulVec_mulVec, hy, zero_mulVec, neg_zero]⟩ (ex.2.1 (coeffIffRange.le ⟨a, rfl⟩)))
    rwa [sub_eq_zero.1 (xEqZero_2 D₁.mem (x := a - b) (ext_iff_mulVec.2 fun x => (inj _ (by
      rw [varLocalHeight.colIdentity, mulVecDotProductEq, show AdelicGaloisAction.isAlgebraicIff φ *ᵥ (a - b) = c from (mulVec_sub _ _ _).trans (sub_eq_of_eq_add' e.symm), cs x c v, neg_zero])).trans
        (zero_mulVec x).symm))]
  have evalEqSuccAbove : U.map β.mulVecLin = ⊤ := Submodule.eq_top_iff'.2 fun a => ⟨_, coeffIffRange.le ⟨a, rfl⟩, b1Impl a trivial⟩
  obtain ⟨ψ, i⟩ := mulEqOne_8 inj ℚ_[l]
  refine ⟨D₁, _, varLocalHeight, coeffIffRange, fun V h b => lieSubLeV (fun ω w g₁ m a₁ s => ?_) (rNeDistBound on primeInProof univPiFinset mulMemToSubmodule residueEqZero X.selImpl.1 X.selImpl.2.1 logLeNatAbs smImpl (evalEqSuccAbove ▸ r2.valuationPrimesMulVecLin ex.1) mt i1Impl
    (fun s => (pushIff.1 ex).2.2 U le_rfl aevalEqZero.1.2 ex.1 (r2.sSupInsert (U' := ⊤) (fun a u z => ?_) (fun _ _ => trivial) s)) b)⟩
  · obtain ⟨u₁, ⟨σ, f, q⟩, t₁⟩ := id m
    obtain ⟨u, p⟩ := (univPiFinset D _ k y ikImpl).2.1 σ fun a v => f a (k1Impl v)
    obtain ⟨g, t⟩ := existsSubfield (l := l) p
    have m' : g ∈ subfieldOneMem l (S.C D) k y := ⟨u, ⟨σ, fun a v => f a (k1Impl v), p⟩, t⟩
    obtain ⟨a, s'⟩ := (logLeNatAbs _ D.L l g ⟨_, D.mem⟩ (adjugateMatrix_3 m')).1
    obtain ⟨a', s₁, r⟩ := finrankBoundIdentity D₁.mem i (expConditionAdjugateMatrix m) (by
      rw [mvPolynomialCast]; exact (ExpCondition_3.mul t (.const φ)).eq ((ExpCondition_3.const φ).mul t₁) fun j => hk σ u u₁ f p q _ (mvPolynomialPolynomial j)) s'
    obtain ⟨c, -, rfl⟩ := ((logLeNatAbs _ D₁.L l _ ⟨_, D₁.mem⟩ (adjugateMatrix_3 m)).2 a' s₁).2.1 a₁ s
    rw [mulVec_smul]
    exact V.smul_mem _ (h ω (mvPolynomialIff_2.2 w) g m' a a' s' r)
  · obtain ⟨a, rfl⟩ := coeffIffRange.ge u
    rw [(b1Impl a trivial).symm.trans z, map_zero]
end PureShimura.E7
