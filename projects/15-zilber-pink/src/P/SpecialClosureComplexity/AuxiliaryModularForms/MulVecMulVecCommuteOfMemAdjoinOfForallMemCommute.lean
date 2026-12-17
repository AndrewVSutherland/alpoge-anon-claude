import P.SpecialClosureComplexity.HilbertFunctionBounds.Isomorphic
import P.SpecialClosureComplexity.Eigenspaces.MemEigenspaceIffIsNilpotent

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module NumberField Polynomial
open PureShimura.AdelicGaloisAction (PrimrecConstCondition)
open PureShimura.LT.A.K (subgroupInProof_4 vMemSubgroup_2 vMemW vMemSubgroup_3 rangeIdentityIffSubgroup)
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
open Algebra (adjoin)
section
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {h v : MatrixMvPolynomialCondition n K} {p : ℤ → Prop} {g g' A M : FlipCondition n K}
theorem mulMemAdjoin_3 (i : g * g' = 1) (m : M ∈ adjoin K {A}) : g * M * g' ∈ adjoin K {g * A * g'} := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ rfl)
  | algebraMap c => rw [← Algebra.commutes, mul_assoc _ g, i, mul_one]; exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ p q => rw [mul_add, add_mul]; exact add_mem p q
  | mul a b _ _ p q =>
    have := mul_mem p q
    rwa [mul_assoc (g * a), ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc (g * a), mul_assoc g a] at this
variable [CharZero K]
theorem subgroupIffAeval : v ∈ subgroupInProof_4 L h p ↔ ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0 := by
  have e : ∀ (i : ℤ) w, aeval (ad L K h) (X - C i : ℤ[X]) *ᵥ w = ad L K h *ᵥ w - (i : K) • w := fun i w => by
    rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  have d : ∀ s t : Finset ℤ, s ⊆ t → ∀ w, aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ w = 0 →
      aeval (ad L K h) (∏ i ∈ t, (X - C i) : ℤ[X]) *ᵥ w = 0 := fun s t u w z => by
    rw [← Finset.prod_sdiff u, map_mul, ← mulVec_mulVec, z, mulVec_zero]
  refine ⟨vMemW ⟨⟨⟨{v | ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0},
    fun ⟨s, a, b⟩ ⟨t, a', b'⟩ => ⟨s ∪ t, fun i u => (Finset.mem_union.1 u).elim (a i) (a' i), by
      rw [mulVec_add, d _ _ Finset.subset_union_left _ b, d _ _ Finset.subset_union_right _ b', add_zero]⟩⟩, ∅, by simp, mulVec_zero _⟩,
    fun c _ ⟨s, a, b⟩ => ⟨s, a, by rw [mulVec_smul, b, smul_zero]⟩⟩ fun i u w z => ⟨{i}, by simpa using u, by
      rw [Finset.prod_singleton, e, z, sub_self]⟩, ?_⟩
  rintro ⟨s, a, b⟩
  refine vMemSubgroup_3 a ?_
  clear a
  induction s using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.prod_empty, map_one, one_mulVec] at b
    exact b ▸ zero_mem _
  | insert i s u ih =>
    rw [Finset.prod_insert u, mul_comm, map_mul, ← mulVec_mulVec] at b
    obtain ⟨w, m, q⟩ := vMemW ((subgroupInProof_4 L h (· ∈ s)).map (aeval (ad L K h) (X - C i : ℤ[X])).mulVecLin) (fun j r w z =>
      ⟨((j : K) - i)⁻¹ • w, Submodule.smul_mem _ _ (vMemSubgroup_2 r z), by
        rw [map_smul, mulVecLin_apply, e, z, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 fun q => u ((Int.cast_injective (α := K) q : j = i) ▸ r))]⟩) (ih b)
    rw [← sub_add_cancel v w]
    refine add_mem (vMemSubgroup_2 (Finset.mem_insert_self i s) (sub_eq_zero.1 ?_)) (vMemSubgroup_3 (fun _ => Finset.mem_insert_of_mem) m)
    rw [← e, mulVec_sub, ← q, mulVecLin_apply, sub_self]
theorem vEqZero_17 (a : v ∈ wt L h 0) (b : v ∈ subgroupInProof_4 L h (· > 0)) : v = 0 := by
  obtain ⟨M, -, q⟩ := LT.A.K.continuousLinearMapProj L h (· = 0)
  have e1 := vMemW ⊥ (fun i k => absurd k.2 k.1.ne') (q _ v b).1
  have e2 := vMemW ⊥ (fun i k => absurd k.1 k.2) (q (· = 0) v (vMemSubgroup_2 rfl (End.mem_eigenspace_iff.1 a))).2
  rwa [(Submodule.mem_bot K).1 e1, sub_zero] at e2
omit [CharZero K] in
theorem countableInProof : v ∈ wt L h 0 ↔ ad L K h *ᵥ v = 0 := End.mem_eigenspace_iff.trans (by simp)
variable {D : Dt} (𝔱 : CoeffConstantZeroCondition D.n) (K)
def tA : Subalgebra K (FlipCondition D.n K) := adjoin K (ad D.L K '' (subIffIdeal K '' (𝔱 : Set _)))
variable {𝔱 K} {M N : FlipCondition D.n K}
theorem spanLeAdjoinSubmoduleMem {b} (m : b ∈ Submodule.span K (subIffIdeal K '' (𝔱 : Set _))) : ad D.L K b ∈ tA K 𝔱 :=
  Algebra.span_le_adjoin _ _ (Submodule.apply_mem_span_image_of_mem_span (matrixInProof_14 D.L K) m)
theorem adjoinInductionMemMem_4 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (m : M ∈ tA K 𝔱) : M.map f ∈ tA K' 𝔱 := by
  induction m using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨_, ⟨t, u, rfl⟩, rfl⟩ := m
    exact Algebra.subset_adjoin ⟨_, ⟨t, u, rfl⟩, by rw [algebraMapIdentity_2, mapRatCastCoeffIdentityEq]⟩
  | algebraMap c =>
    rw [show (algebraMap K (FlipCondition D.n K) c).map f = algebraMap K' _ (f c) from diagonal_map (map_zero f)]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ p q => rw [Matrix.map_add _ (map_add f)]; exact add_mem p q
  | mul a b _ _ p q => rw [Matrix.map_mul]; exact mul_mem p q
theorem commuteInProof_38 (c : D.cenImpl 𝔱 = 𝔱) (m : M ∈ tA K 𝔱) (m' : N ∈ tA K 𝔱) : Commute M N := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute m' fun _ ⟨_, ⟨t, u, e⟩, e'⟩ =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute m fun _ ⟨_, ⟨t', u', f⟩, f'⟩ => sub_eq_zero.1 ?_).symm
  rw [← e', ← e, ← f', ← f, ← mulIdentity_3, mvPolynomialIdentity_24, mvPolynomialIdentity_22, cenIff.1 (c.ge u') t u, mvPolynomialIdentity_24, valueEqZero, mvPolynomialEqZero_4]
theorem starIdentity_25 (re : SubfieldOverCondition) {x} (p : D.IntegralIdentityLogCondition 𝔱 x) (c : D.cenImpl 𝔱 = 𝔱) (m : M ∈ tA K 𝔱) (a : Lie.IsUnitCondition D.L M) (o : IsOfFinOrder M)
    (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have m' := adjoinInductionMemMem_4 τ.toRingHom m
  have a' := lieInProof_21 τ.toRingHom a
  refine congrFun₂ (re _ D.L x (connectedComponentIn_subset _ _ p.1) _ (MvPolynomialIsHomogeneousCondition.isKillingDistinct a'.2 (mulEqLie a').1) (commuteInProof_38 c m' ?_)
    (commuteInProof_38 c m' (adjoinInductionMemMem_4 (starRingEnd ℂ) m')) (τ.toRingHom.mapMatrix.toMonoidHom.isOfFinOrder o)) i j
  rw [comapIdentityEqOfRealHom]
  exact adjoinInductionMemMem_4 Complex.ofRealHom (spanLeAdjoinSubmoduleMem p.2.2)
theorem starIdentity_33 (re : SubfieldOverCondition) (c : M ∈ prodGt D.L K) (d : M * M = M) (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have c' := sub_mem (one_mem _) (add_mem (coeffIdentity_19 τ.toRingHom c) (coeffIdentity_19 τ.toRingHom c))
  have d' : M.map τ.toRingHom * M.map τ.toRingHom = M.map τ.toRingHom := by rw [← Matrix.map_mul, d]
  have q : ∀ s, s = 1 - (M.map τ.toRingHom + M.map τ.toRingHom) → s * s = 1 := fun s e => by
    simp only [e, mul_sub, sub_mul, mul_add, add_mul, d', mul_one, one_mul]
    abel
  have := congrFun₂ (re _ D.L _ D.mem _ (mvPolynomialIdentity_4 fun u v => by
    rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, traceIdentityMulAssocEq c', mulVec_mulVec v, q _ rfl, one_mulVec])
    (mvPolynomialIff_2.1 c' _) (mulIdentity_40 D.mem c' (coeffIdentity_19 (starRingEnd ℂ) c')) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (sq _).trans (q _ rfl)⟩)) i j
  simp only [map_apply, Matrix.sub_apply, Matrix.add_apply, star_sub, star_add, one_apply, apply_ite star, star_one, star_zero,
    sub_right_inj] at this
  rw [← two_mul, ← two_mul] at this
  exact mul_left_cancel₀ two_ne_zero this
end
variable {F : Type} [Field F] [NumberField F] {D₀ D : Dt} {l : ℕ} [Fact l.Prime] {ι : submoduleInProof_31 D₀ D} {ω : F →+* FlipCondition D.n ℚ} {e : FlipCondition D₀.n F}
  {P : PrimrecConstCondition D₀.n D.n F} {i : F →+* intermediateFieldInProof_12 l} {ε : FlipCondition D.n ℚ_[l]} {a b : MatrixMvPolynomialCondition D.n ℚ_[l]} {p : ℤ → Prop}
namespace PrImpl
variable (h : PrImpl ι ω e P)
include h
theorem ev (Q : ℤ[X]) : ∀ b, mulIdentity_5 P i (aeval (ad D.L ℚ_[l] a) Q *ᵥ b) = aeval (ad D₀.L _ (mulIdentity_5 P i a)) Q *ᵥ mulIdentity_5 P i b := by
  induction Q using Polynomial.induction_on with
  | C c =>
    intro b
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]
  | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_mulVec]
  | monomial k c u =>
    intro b
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.colIdentity, mulVec_mulVec]
theorem mulIdentityMemSubgroup (m : b ∈ subgroupInProof_4 D.L a p) : mulIdentity_5 P i b ∈ subgroupInProof_4 D₀.L (mulIdentity_5 P i a) p :=
  subgroupIffAeval.2 ((subgroupIffAeval.1 m).imp fun _ q => ⟨q.1, (h.ev _ b).symm.trans ((congrArg (mulIdentity_5 P i) q.2).trans (map_zero _))⟩)
theorem evalIffAeval_2 (t : IdempotentMatchingKernel P i ε) (u : ε *ᵥ b = b) {Q : ℤ[X]} (z : aeval (ad D₀.L _ (mulIdentity_5 P i a)) Q *ᵥ mulIdentity_5 P i b = 0) :
    aeval (ad D.L ℚ_[l] a) Q *ᵥ b = 0 := by
  have := (t.ker _).1 ((h.ev Q b).trans z)
  rwa [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ _) (mvPolynomialIff_2.1 t.c a)).eq,
    ← mulVec_mulVec, u] at this
theorem bMemSubgroup (t : IdempotentMatchingKernel P i ε) (u : ε *ᵥ b = b) (m : mulIdentity_5 P i b ∈ subgroupInProof_4 D₀.L (mulIdentity_5 P i a) p) : b ∈ subgroupInProof_4 D.L a p :=
  subgroupIffAeval.2 ((subgroupIffAeval.1 m).imp fun _ q => ⟨q.1, h.evalIffAeval_2 t u q.2⟩)
theorem toRingEquivIdentity (t : IdempotentMatchingKernel P i ε) (u : ε *ᵥ a = a) (m : rangeIdentity_2 D₀.L (mulIdentity_5 P i a) = ⊤) : rangeIdentity_2 D.L a = ⊤ := Submodule.eq_top_iff'.2 fun b => by
  rw [← add_sub_cancel (ε *ᵥ b) b, rangeIdentityIffSubgroup]
  refine add_mem (h.bMemSubgroup t (by rw [mulVec_mulVec, t.id]) (rangeIdentityIffSubgroup.1 (m.ge trivial))) (LT.A.K.vMemSubgroup trivial ?_)
  rw [mulVec_sub, ← mulVecMulVecPolynomialIdentityEq t.c, u, sub_self]
theorem aevalEqZero_2 (t : IdempotentMatchingKernel P i ε) (u : ε *ᵥ a = a) (m : IsNilpotent (ad D₀.L _ (mulIdentity_5 P i a))) : IsNilpotent (ad D.L ℚ_[l] a) :=
  m.elim fun k q => ⟨k + 1, ext_iff_mulVec.2 fun b => by
    have := h.evalIffAeval_2 (a := a) (Q := X ^ k) t (show ε *ᵥ ad D.L _ a *ᵥ b = _ by rw [polynomialIdentity_9 t.c, ← mulVecMulVecPolynomialIdentityEq t.c, u]) (by
      rw [aeval_X_pow, q, zero_mulVec])
    rwa [aeval_X_pow, mulVec_mulVec, ← pow_succ, ← zero_mulVec b] at this⟩
theorem computablePredGt_4 (x : submoduleZModEqCol ι) {g} (u : g ∈ isHomogeneousMemAlgebraMap D₀.L ℚ_[l]) : ∀ b, mulIdentity_5 P i (x.ex _ g *ᵥ b) = g.map (ackBound_6 l) *ᵥ mulIdentity_5 P i b :=
  x.top (V := LinearMap.eqLocus (mulIdentity_5 P i ∘ₗ (x.ex _ g).mulVecLin) ((g.map (ackBound_6 l)).mulVecLin.restrictScalars ℚ_[l] ∘ₗ mulIdentity_5 P i))
    fun X c b => show mulIdentity_5 P i (x.ex _ g *ᵥ _) = g.map (ackBound_6 l) *ᵥ mulIdentity_5 P i _ by
      rw [mulVec_mulVec, coefficientNormIffAddSubgroup.1 (x.injMatrixMem u) _ (mvPolynomialMemProdGt c), ← mulVec_mulVec, mulVec_mulVec b, x.mvPolynomialIdentity_84 u, ← mulVec_mulVec]
      obtain ⟨f, rfl⟩ := h.cenImpl.ge (mvPolynomialIff_2.1 c)
      rw [h.evalIdentity_4, h.evalIdentity_4, h.productSubmodules, h.productSubmodules, mulVec_smul, mapMatrixIdentity, mulVec_mulVec, mulVec_mulVec, coefficientNormIffAddSubgroup.1 (commuteMatrixMem (ackBound_6 l) u) _ h.polynomialEqMvPolynomial.1]
omit [Fact l.Prime] in
theorem mulEqIsOfFinOrder {s : FlipCondition D₀.n F} (c : s * e = e * s) (a : MvPolynomialIsHomogeneousCondition D₀.L s) (o : IsOfFinOrder s) {𝔱 : CoeffConstantZeroCondition D₀.n} {x} (p : D₀.IntegralIdentityLogCondition 𝔱 x)
    (f : ∀ b ∈ 𝔱, s *ᵥ subIffIdeal F b = subIffIdeal F b) : ∃ t, P * mvPolynomialInProof_5 F t = s * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ isHomogeneousMemAlgebraMap D.L ℚ ∧
      ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := by
  obtain ⟨t, q⟩ := h.lt.mvPolynomialEqMul (s * P)
  rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc, h.lt.aevalEqU] at q
  obtain ⟨N, inlInr_2, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have o' : t ^ N = 1 := h.lt.injectiveMatrixZMod (by
    rw [mvPolynomialEqOne, Matrix.mul_one, ← Matrix.one_mul P, ← o, Matrix.mul_assoc, o, Matrix.one_mul, ← o]
    clear o inlInr_2
    induction N with
    | zero => rw [pow_zero, pow_zero, mvPolynomialEqOne, Matrix.mul_one, Matrix.one_mul]
    | succ N ih => rw [pow_succ, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, q, pow_succ, Matrix.mul_assoc])
  have f' : ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := fun b u => h.lt.xEqY_12 (by
    rw [← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22, mulVec_mulVec, q, mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec, h.io, c, ← mulVec_mulVec, f b u])
  obtain ⟨X, toAffinePoint⟩ := h.toAffinePoint
  have m := toAffinePoint.2.2.2.1 x p.1
  refine ⟨t, q, existsIsFractionRingAeval (fun z => h.lt.injectiveMatrixZMod ?_) ((mul_pow_sub_one inlInr_2.ne' t).trans o') m ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨N, inlInr_2, o'⟩,
    mulIff_10.2 fun X c => h.lt.injectiveMatrixZMod ?_, f'⟩
  · rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, ← mvPolynomialIdentity_24, ← mvPolynomialIdentity_24, h.varLocalHeight, Matrix.mul_assoc, h.varLocalHeight, Matrix.mul_assoc, q,
      ← Matrix.mul_assoc, a, ← mvPolynomialIdentity_22, mulVec_mulVec, mulVec_mulVec, q, Matrix.mul_assoc]
  · rwa [← aevalIffIdentity, show aevalIff_2 (t * ι) x = aevalIff_2 ι x from (submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 (t * ι)).mulVecLin (matrixInProof_4 ι).mulVecLin)).2
      (fun b u => (matrixIdentity_8 _ b).trans ((congrArg isAdicCompleteIdeal ((mulVec_mulVec _ _ _).symm.trans (f' b u))).trans (matrixIdentity_8 _ b).symm)) p.2.2]
  · obtain ⟨f, rfl⟩ := h.cenImpl.ge c
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, h.om, Matrix.mul_assoc, h.om, Matrix.smul_mul, q, Matrix.mul_smul]
theorem oneLtLog (t : IdempotentMatchingKernel P i ε) {h₁ : MatrixMvPolynomialCondition D₀.n (intermediateFieldInProof_12 l)} {s : Finset (MatrixMvPolynomialCondition D₀.n (intermediateFieldInProof_12 l))} (f : rangeIdentity_2 D₀.L h₁ = ⊤)
    (u : ∀ w ∈ insert h₁ (s : Set _), ∃ b, ε *ᵥ b = b ∧ mulIdentity_5 P i b = w)
    (v : ∀ a ∈ s, rangeIdentity_2 D₀.L a = ⊤ ∧ ∀ b, Lie.colIdentity D₀.L _ h₁ b = 0 → Lie.colIdentity D₀.L _ a b = 0)
    (w : ∀ b ∈ LinearMap.range (e.map i).mulVecLin, Lie.colIdentity D₀.L _ h₁ b = 0 → b ∈ Submodule.span (intermediateFieldInProof_12 l) (s : Set _)) : InjInjectivePadicValNatData D ε := by
  obtain ⟨a, a1, rfl⟩ := u h₁ (.inl rfl)
  have z : ∀ b, Lie.colIdentity D.L _ a b = 0 → Lie.colIdentity D₀.L _ (mulIdentity_5 P i a) (mulIdentity_5 P i b) = 0 := fun b q =>
    (h.colIdentity a b).symm.trans ((congrArg _ q).trans (map_zero _))
  refine ⟨a, a1, h.toRingEquivIdentity t a1 f, fun b b1Impl b2Impl => b1Impl ▸ h.centerInvariant t (fun f v m => ?_) (Submodule.span_mono (fun c m => ?_) (w _ ⟨_, h.valuationLtOne_3 b⟩ (z b b2Impl)))⟩
  · rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ m
    rintro _ ⟨X, c, s, s1, s2, s3Impl, rfl⟩
    exact Submodule.subset_span ⟨_, mvPolynomialIff_2.1 (mul_mem (h.optionEquivLeftEqPolynomial f) (mvPolynomialIff_2.2 c)), s, s1, s2, s3Impl, (mulVec_mulVec _ _ _).trans
      (congrArg (· *ᵥ s) (mvPolynomialIdentity_15 _ _).symm)⟩
  · obtain ⟨c, c1, rfl⟩ := u c (.inr m)
    have k : ∀ b, Lie.colIdentity D.L _ a b = 0 → Lie.colIdentity D.L _ c b = 0 := fun b q => by
      have := (t.ker _).1 ((h.colIdentity c b).trans ((v _ m).2 _ (z b q)))
      rwa [polynomialIdentity_9 t.c, ← mulVecMulVecPolynomialIdentityEq t.c, c1] at this
    exact ⟨c, Submodule.subset_span ⟨1, mvPolynomialIff_2.1 (one_mem _), c, h.toRingEquivIdentity t c1 (v _ m).1, LT.A.K.valueEqZero_82 (k a (valueEqZero_5 a)), k,
      ((congrArg (· *ᵥ c) mvPolynomialEqOne).trans (one_mulVec c)).symm⟩, rfl⟩
end PrImpl
end PureShimura.E7
