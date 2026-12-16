import P.PureShimuraVarieties.AdicGaloisImages.IsComplCast
import P.PureShimuraVarieties.AdicGaloisImages.ToBasisAdj
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicGaloisImages.PriorityBleLeOfBleEqTrueBleClass
open Matrix Finset PureShimura.L Module
open scoped ComplexOrder

variable {n : ℕ} {L : LieLattice n}
theorem mulEqDiagonal (z u : MatrixMvPolynomialCondition n ℂ) : star (ad L ℂ z *ᵥ u) = ad L ℂ (star z) *ᵥ star u := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem starEqComapIdentity_2 (y : MatrixMvPolynomialCondition n ℝ) : star (comapIdentity y) = comapIdentity y := funext fun i => Complex.conj_ofReal (y i)
theorem polynomialMvPolynomial (y : MatrixMvPolynomialCondition n ℂ) (w : MatrixMvPolynomialCondition n ℂ) : matrixInProof_21 L y *ᵥ w = w + (2 : ℂ) • ad L ℂ y *ᵥ ad L ℂ y *ᵥ w := by
  rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem starEqMatrix_5 (y : MatrixMvPolynomialCondition n ℝ) (w : MatrixMvPolynomialCondition n ℂ) : star (matrixInProof_21 L (comapIdentity y) *ᵥ w) = matrixInProof_21 L (comapIdentity y) *ᵥ star w := by
  rw [polynomialMvPolynomial, polynomialMvPolynomial, star_add, star_smul, mulEqDiagonal, mulEqDiagonal, starEqComapIdentity_2, star_ofNat]
variable (L) in
def endInProof : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] End ℂ (MatrixMvPolynomialCondition n ℂ) := toLin'.toLinearMap ∘ₗ matrixInProof_14 L ℂ
theorem colIdentity (x v : MatrixMvPolynomialCondition n ℂ) : endInProof L x v = ad L ℂ x *ᵥ v := rfl
theorem integralBoundLeLinearMap {U : CoeffConstantZeroCondition n} {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ x ∈ U, comapIdentity (isAdicCompleteIdeal x) ∈ W) : integralBound U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem cenImpl {D : Dt} {U : CoeffConstantZeroCondition D.n} {c : MatrixMvPolynomialCondition D.n ℂ} : Cc (endInProof D.L) (integralBound U) c ↔ c ∈ integralBound (D.cenImpl U) := by
  refine ⟨fun h => toCMemIntegralBound.2 fun φ => cenIff.2 fun x a => funext fun i => ?_, fun h => integralBoundLeLinearMap (W := LinearMap.ker ((endInProof D.L).flip c))
    fun x a => integralBoundLeLinearMap (W := LinearMap.ker (endInProof D.L (comapIdentity (isAdicCompleteIdeal x)))) (fun z b => ?_) h⟩
  · have := congrArg φ (congrFun (h _ (Submodule.subset_span ⟨x, a, rfl⟩)) i)
    rw [colIdentity, comapIdentityEqOfRealHom, matrixIdentity_12] at this
    simpa [matrixInProof_4, mulVec, dotProduct, ← Rat.smul_def] using this
  · rw [LinearMap.mem_ker, colIdentity, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, matrixIdentityMapNegEq_2, cenIff.1 b x a]
    exact funext fun _ => by simp [comapIdentity, isAdicCompleteIdeal]

theorem centerInvariant (o : BasisIntermediateFieldCondition) {𝔥 : Set (FlipCondition n ℂ)} {U : CoeffConstantZeroCondition n} {V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (i : ∀ x ∈ 𝔥, ∃ a ∈ V, x = ad L ℂ a)
    (H : ∀ T P, SubalgebraEndIdemSupportIdentityData L T P → (∀ x ∈ 𝔥, filterPadicAlgCl P x) → ElimInrCondition_2 P U) (h : MatrixMvPolynomialCondition n ℂ) (evalEqSuccAbove : ⨆ t : ℝ, End.eigenspace (endInProof L h) t = ⊤)
    (v : V ≤ submoduleInProof_35 (endInProof L h)) : ∀ a ∈ integralBound U, a ∈ submoduleInProof_35 (endInProof L h) ∧ (a ∈ submoduleInProof_35 (endInProof L (-h)) → endInProof L h a = 0) := by
  obtain ⟨T, P, t, g, m, t0, e⟩ := o n L (ad L ℂ h) (fun x => (mulIdentity_3 h x).symm) evalEqSuccAbove
  have smImpl : ∀ a, ∑ k ∈ T, P k *ᵥ a = a := fun a => by rw [← sum_mulVec, g.sum, one_mulVec]
  have ev : ∀ k a, ad L ℂ h *ᵥ P k *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by rw [mulVec_mulVec, e, smul_mulVec]
  have PpImpl : ∀ k a, P k *ᵥ ad L ℂ h *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by
    rw [← smImpl a, mulVec_sum, mulVec_sum, mulVec_sum, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [ev, mulVec_smul]
    by_cases q : k = l
    · rw [q]
    · rw [mulVec_mulVec, g.killingFormEqZero k l q, zero_mulVec, smul_zero, smul_zero]
  have kl : ∀ k (s : ℝ) a, ad L ℂ h *ᵥ a = (s : ℂ) • a → (k ∈ T → t k ≠ s) → P k *ᵥ a = 0 := fun k s a q z => by
    by_cases c : k ∈ T
    · have := PpImpl k a
      rw [q, mulVec_smul, ← sub_eq_zero, ← sub_smul] at this
      exact (smul_eq_zero.1 this).resolve_left fun w => z c (Complex.ofReal_injective (sub_eq_zero.1 w)).symm
    · rw [g.off k c, zero_mulVec]
  have valuationSubringInProof_2 : ∀ k < 0, submoduleInProof_35 (endInProof L h) ≤ LinearMap.ker (P k).mulVecLin := fun k mvPolynomialInProof => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k s a q fun c => ((m (Or.inr c) (Or.inl rfl) mvPolynomialInProof).trans_le (t0.trans_le s0)).ne
  have psImpl : ∀ k > 0, submoduleInProof_35 (endInProof L (-h)) ≤ LinearMap.ker (P k).mulVecLin := fun k mvPolynomialInProof => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k (-s) a (by rw [Complex.ofReal_neg, neg_smul, ← q, colIdentity, matrixMapNegEq, neg_mulVec, neg_neg])
      fun c => (((neg_nonpos.2 s0).trans t0.ge).trans_lt (m (Or.inl rfl) (Or.inr c) mvPolynomialInProof)).ne'
  have evalIdentity_4 := H T P g fun x hx k l kl => by
    obtain ⟨a, b, rfl⟩ := i x hx
    rw [← smImpl a, sumIdentity_2, mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    by_cases q : l = j + k
    · rw [show P j *ᵥ a = 0 from valuationSubringInProof_2 j (by omega) (v b), valueEqZero, mul_zero, zero_mul]
    · exact g.colIdentity j k l a q
  intro a ha
  have z : ∀ k < 0, P k *ᵥ a = 0 := fun k mvPolynomialInProof => integralBoundLeLinearMap (W := LinearMap.ker (P k).mulVecLin) (fun x b =>
    (congrArg (P k *ᵥ ·) (funext fun i => Complex.ofReal_ratCast (x i))).trans (evalIdentity_4 x b k mvPolynomialInProof)) ha
  refine ⟨smImpl a ▸ Submodule.sum_mem _ fun k c => ?_, fun w => ?_⟩
  · rcases lt_or_ge k 0 with q | q
    · rw [z k q]; exact zero_mem _
    · exact Submodule.subset_span ⟨t k, t0.ge.trans (m.monotoneOn (Or.inl rfl) (Or.inr c) q), ev k a⟩
  · rw [colIdentity, ← smImpl a, mulVec_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_trichotomy k 0 with q | rfl | q
    · rw [z k q, mulVec_zero]
    · rw [ev, t0, Complex.ofReal_zero, zero_smul]
    · rw [show P k *ᵥ a = 0 from psImpl k q w, mulVec_zero]

theorem submoduleSpanInProof_27 : PrimeSubmonoidCondition := fun o D y hy 𝔥 h1 h2 => by
  have h := yMemPts hy
  have i : ∀ x ∈ 𝔥, ∃ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, x = ad D.L ℂ a := fun x m => by
    obtain ⟨a, rfl⟩ := existsIsUnitTraceLinearMap h fun a => ((h1 x m).1 a).symm
    exact ⟨a, Submodule.subset_span m, rfl⟩
  have sp : ∀ (W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)) w, (∀ x ∈ 𝔥, x *ᵥ w ∈ W) → ∀ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, endInProof D.L a w ∈ W :=
    fun W w k => Submodule.span_le (p := W.comap ((endInProof D.L).flip w)) |>.2 fun a m => k _ m
  obtain ⟨Q, q, e⟩ : ∃ Q : FlipCondition D.n ℂ, Q.PosDef ∧ Q = -(isKillingDistinct D.L ℂ * matrixInProof_21 D.L (comapIdentity y)) := ⟨_, ofRealPosDef h.2, by
    rw [matrixInProof_21, ofRealIdentity_10, comapIdentityEqOfRealHom]
    ext a b
    simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite]⟩
  have ay : ∀ a ∈ integralBound (D.subDep y), ad D.L ℂ (comapIdentity y) *ᵥ a ∈ integralBound (D.subDep y) :=
    integralBoundLeLinearMap (W := (integralBound (D.subDep y)).comap (endInProof D.L (comapIdentity y))) fun x b => by
      rw [Submodule.mem_comap, colIdentity, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal]
      exact toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 ((submoduleSpanInduction (subDep_2 hy)).2.2 x b) (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)
  obtain ⟨σ, hσ⟩ : ∃ σ : MatrixMvPolynomialCondition D.n ℂ →ₛₗ[starRingEnd ℂ] MatrixMvPolynomialCondition D.n ℂ, ∀ a, σ a = -(matrixInProof_21 D.L (comapIdentity y) *ᵥ star a) :=
    ⟨⟨⟨fun a => -(matrixInProof_21 D.L (comapIdentity y) *ᵥ star a), fun a b => by rw [star_add, mulVec_add, neg_add]⟩, fun c a => by
      simp only [star_smul, mulVec_smul, smul_neg, starRingEnd_apply]⟩, fun _ => rfl⟩
  obtain ⟨A, B⟩ := adjoinIdentity_8 (σ := σ)
    { inner := fun u v => star u ⬝ᵥ Q *ᵥ v
      conj_inner_symm := fun u v => by
        rw [star_dotProduct v, starRingEnd_apply, star_star, star_mulVec, q.1.eq, ← dotProduct_mulVec]
      re_inner_nonneg := fun u => q.posSemidef.re_dotProduct_nonneg u
      add_left := fun u v w => by rw [star_add, add_dotProduct]
      smul_left := fun u v c => by rw [star_smul, smul_dotProduct]; rfl
      definite := fun u z => by_contra fun k => (q.dotProduct_mulVec_pos k).ne' z }
    ⟨mulVecDotProductEq, fun a b => LinearMap.ext fun v => by
      simp only [colIdentity, mulIdentity_3, LinearMap.sub_apply, End.mul_apply, sub_mulVec, mulVec_mulVec], toLin'.injective.comp (injectiveLieAlgebra h), fun d k => by
        obtain ⟨δ, rfl⟩ := toLin'.surjective d
        obtain ⟨a, rfl⟩ := existsIsUnitTraceLinearMap (δ := δ) h fun x => toLin'.injective (by rw [map_sub, toLin'_mul, toLin'_mul]; exact k x)
        exact ⟨a, rfl⟩, fun a m c k => sp ⊥ c (fun x b => (h1 x b).2 c (cenImpl.1 k)) a m, centerInvariant o i h2⟩
    (fun a u v => by
      show star (ad D.L ℂ (σ a) *ᵥ u) ⬝ᵥ Q *ᵥ v = star u ⬝ᵥ Q *ᵥ ad D.L ℂ a *ᵥ v
      rw [mulEqDiagonal, hσ, star_neg, starEqMatrix_5, star_star, e, matrixMapNegEq, neg_mulVec, neg_mulVec, neg_mulVec, neg_dotProduct_neg, ← mulVec_mulVec,
        ← mulVec_mulVec, vecMulTransposeDotProductMulVecEq, (matrixInProof_71 (comapIdentityIdentity h)).colIdentity, dotProduct_neg])
    (integralBoundLeLinearMap (W := (integralBound (D.subDep y)).comap σ) fun x b => by
      have m : comapIdentity (isAdicCompleteIdeal x) ∈ integralBound (D.subDep y) := Submodule.subset_span ⟨x, b, rfl⟩
      rw [Submodule.mem_comap, hσ, starEqComapIdentity_2, polynomialMvPolynomial]
      exact neg_mem (add_mem m (Submodule.smul_mem _ _ (ay _ (ay _ m)))))
  refine ⟨fun a k => cenImpl.1 (A a (sp ⊥ a k)), fun W k => (B W fun a m w b => sp W w (fun x c => k x c w b) a m).imp fun W' c =>
    ⟨c.1, fun x m w b => ?_⟩⟩
  obtain ⟨a, d, rfl⟩ := i x m
  exact c.2 a d w b

end PureShimura.AdicGaloisImages.PriorityBleLeOfBleEqTrueBleClass
