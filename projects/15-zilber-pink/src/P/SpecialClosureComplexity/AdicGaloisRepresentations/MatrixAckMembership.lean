import P.SpecialClosureComplexity.AdicGaloisRepresentations.FactorialBoundCut
import P.SpecialClosureComplexity.AdicGaloisRepresentations.Inj
import P.SpecialClosureComplexity.AdicGaloisRepresentations.Submonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory B Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof MatrixTranslateIsSymmPhaseCases)
open E (snocLast PushLamCondition canonicalHeights_3 CoreConditionGeneralPosition SubalgebraNumberFieldCondition ModelSequenceOfBlowupsCondition_2)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open SpecialClosureComplexity.R (valuationLeOne_6 normLeHeight coeffLeCard integralBoundLeLinearMap integralBoundBound integralBoundMembership qParamIff matrixIdentity_62 colIdentity_2 matrixIdentity_94)
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open PureShimura.LT (linearMapCompLeft algebraMapIdentity_14 algebraMapMapMulVecEq)
open InvariantKernel (matrixInProof_8)
open scoped IntermediateField
open AdicIndexBounds (MatrixCastCondition matrixInProof_9 subringInProof_5)
section
variable {n n' : ℕ} {a b : Type}
theorem valuePos_269 {ι : Type} [Fintype ι] {z : ι → ℂ} (h : ∀ i, IsAlgebraic ℚ (z i)) : ∃ N : ℕ, 0 < N ∧ EvalElimCondition ((N : ℂ) • z) := by
  choose d d0 d1 using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h i)).exists_integral_multiple
  refine ⟨(∏ i, d i).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), fun i => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have := (d1 i).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this
theorem isAlgebraicInProof_23 {N : ℕ} {z : ℂ} (o : 0 < N) (h : IsIntegral ℤ (N * z)) : IsAlgebraic ℚ z :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (.of_mul (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 o.ne')) (isAlgebraic_natCast N) h.isAlgebraic)
theorem isIntegralInProof_46 {M N : ℕ} {z : ℂ} (c : M.Coprime N) (p : IsIntegral ℤ (M * z)) (q : IsIntegral ℤ (N * z)) : IsIntegral ℤ z := by
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 c
  convert (p.smul u).add (q.smul w) using 1
  have := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at this
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul, this, one_mul]
theorem castMulMulSmul [Fintype b] {M N : ℕ} {A : Matrix a b ℂ} {x : b → ℂ} (p : MatrixCastCondition M A) (q : EvalElimCondition ((N : ℂ) • x)) :
    EvalElimCondition (((M * N : ℕ) : ℂ) • A *ᵥ x) := fun i => by
  rw [Nat.cast_mul, mul_smul, ← mulVec_smul, ← smul_mulVec]
  exact IsIntegral.sum _ fun j _ => (p i j).mul (q j)
theorem diagonalMemSubring (A : FlipCondition n ℤ) : MatrixCastCondition 1 (matrixInProof_8 (isAlgebraicIff A)) := fun i j => by simpa [matrixInProof_8, isAlgebraicIff] using isIntegral_intCast (R := ℤ) (B := ℂ) (A i j)
theorem subringInProof_175 (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) (v : Val ℂ) {M N : ℕ} {x : a → ℂ} (p : EvalElimCondition ((M : ℂ) • x)) (d : M ∣ N) (o : 0 < N) : AdicIndexBounds.subringInProof v (v.ν N)⁻¹ x := fun i => by
  obtain ⟨c, rfl⟩ := d
  rw [← mul_one (_)⁻¹, le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 o.ne')), ← map_mul, Nat.cast_mul, mul_right_comm]
  exact (pxImpl 3).2.1 v _ ((p i).mul (isIntegral_natCast c))
open Polynomial in
theorem traceLeCard {δ : FlipCondition n ℚ} (s : (minpoly ℚ δ).Separable) : ∃ N : ℕ, 0 < N ∧ ∀ π ∈ Algebra.adjoin ℂ {matrixInProof_8 δ}, π * π = π → MatrixCastCondition N π := by
  classical
  have finsuppAntidiagIffDegree := minpoly.monic (Matrix.isIntegral (matrixInProof_8 δ))
  have natDegreeBound : minpoly ℂ (matrixInProof_8 δ) ∣ (minpoly ℚ δ).map (algebraMap ℚ ℂ) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  generalize hT : (minpoly ℂ (matrixInProof_8 δ)).roots.toFinset = T
  have rtImpl : ∀ z ∈ T, ∀ {P}, minpoly ℂ (matrixInProof_8 δ) ∣ P → P.eval z = 0 := fun z m P d =>
    (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (hT ▸ m))).dvd d
  let 𝔸 := algebraicClosure ℚ ℂ
  have al : ∀ z ∈ T, z ∈ 𝔸 := fun z m => mem_algebraicClosure_iff.2 ⟨_, s.ne_zero, (eval_map_algebraMap _ z).symm.trans (rtImpl z m natDegreeBound)⟩
  let 𝓜 := 𝔸.toSubfield.toSubring.matrix.comap (aeval (matrixInProof_8 δ) : ℂ[X] →ₐ[ℂ] _).toRingHom
  have c : ∀ z ∈ 𝔸, C z ∈ 𝓜 := fun z m i j => by
    show aeval (matrixInProof_8 δ) (C z) i j ∈ 𝔸
    rw [aeval_C, algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem _]
  obtain ⟨N, o, h⟩ := valuePos_269 (z := fun i : T × _ × _ => aeval (matrixInProof_8 δ) (Lagrange.basis T id i.1) i.2.1 i.2.2) fun i =>
    mem_algebraicClosure_iff.1 (𝓜.prod_mem (fun z m => have := al z (Finset.mem_of_mem_erase m)
      mul_mem (c _ (inv_mem (sub_mem (al _ i.1.2) this))) (sub_mem (fun a b => Set.mem_of_eq_of_mem (congrFun₂ (aeval_X (R := ℂ) (matrixInProof_8 δ)) a b)
        (SubfieldClass.ratCast_mem 𝔸 _)) (c _ this))) _ _)
  refine ⟨N, o, fun π m e i j => ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl⟩ := m
  change aeval _ P * aeval _ P = aeval _ P at e
  change IsIntegral ℤ (N * aeval (matrixInProof_8 δ) P i j)
  rw [← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval ℂ (matrixInProof_8 δ))] at e ⊢
  rw [Lagrange.eq_interpolate (s := T) (v := id) (f := P %ₘ _) (Set.injOn_id _) ((degree_modByMonic_lt _ finsuppAntidiagIffDegree).trans_eq (by
    rw [← hT, Multiset.toFinset_card_of_nodup (nodup_roots (s.map.of_dvd natDegreeBound)), IsAlgClosed.card_roots_eq_natDegree, degree_eq_natDegree finsuppAntidiagIffDegree.ne_zero])),
    Lagrange.interpolate_apply, map_sum, Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun z m => ?_
  have := rtImpl z m (minpoly.dvd _ _ ((map_sub _ _ _).trans (sub_eq_zero.2 ((map_mul _ _ _).trans e))))
  rw [eval_sub, eval_mul, sub_eq_zero] at this
  rw [map_mul, aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact IsIntegral.mul ((IsIdempotentElem.iff_eq_zero_or_one.1 this).elim (· ▸ isIntegral_zero) (· ▸ isIntegral_one)) (h (⟨z, m⟩, i, j))
variable {ψ : Matrix (Fin n') (Fin n) ℂ} {e : FlipCondition n ℂ}
theorem intermediateFieldEqTop_3 (h : ∀ a, ψ *ᵥ a = 0 → e *ᵥ a = 0) (p : ∀ i j, IsAlgebraic ℚ (ψ i j)) (q : ∀ i j, IsAlgebraic ℚ (e i j)) :
    ∃ (X : Matrix (Fin n) (Fin n') ℂ) (N : ℕ), X * ψ = e ∧ 0 < N ∧ MatrixCastCondition N X := by
  obtain ⟨f, hf⟩ := ψ.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := f.exists_extend
  have k : e * LinearMap.toMatrix' g * ψ = e := ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, LinearMap.toMatrix'_mulVec]
    exact h _ ((mulVec_sub _ _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hf ⟨_, a, rfl⟩))))
  generalize e * LinearMap.toMatrix' g = X at k
  let 𝔸 := algebraicClosure ℚ ℂ
  obtain ⟨φ, u⟩ := (Algebra.linearMap 𝔸 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨N, o, z⟩ := valuePos_269 (z := fun i : _ × _ => φ (X i.1 i.2)) fun i => mem_algebraicClosure_iff.1 (φ _).2
  refine ⟨X.map fun x => φ x, N, Matrix.ext fun i j => ?_, o, fun i j => z (i, j)⟩
  refine Eq.trans ?_ (congrArg Subtype.val (LinearMap.congr_fun u ⟨_, mem_algebraicClosure_iff.2 (q i j)⟩))
  show _ = (φ (e i j) : ℂ)
  rw [← k, mul_apply, mul_apply, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_comm, mul_comm (X i x)]
    exact (congrArg Subtype.val (φ.map_smul ⟨_, mem_algebraicClosure_iff.2 (p x j)⟩ (X i x))).symm
theorem valuationEqOne_17 (v : Val ℂ) (N : ℕ) : v.ν N ≤ 1 := v.sumLeMul.apply_natCast_le_one (by simp) (by simp)
theorem evalMemMul {v : Val ℂ} {W G π : FlipCondition n ℂ} {π' : FlipCondition n' ℂ} {u} {d : ℕ} {r s : ℝ} (h : ψ * W * π = π' * (ψ * W)) (s1 : 1 ≤ s) (tendstoGtAtTop : 0 ≤ r)
    (o : s * (r * (s * s)) ≤ 1) (a : matrixInProof_25 v s ψ) (b : matrixInProof_25 v s π) (c : matrixInProof_25 v r (W - G)) (f : matrixInProof_25 v 1 ((d : ℂ) • π')) (p : AdicIndexBounds.subringInProof v s u)
    (q : AdicIndexBounds.subringInProof v 1 (ψ *ᵥ G *ᵥ u)) : AdicIndexBounds.subringInProof v 1 ((d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u) := by
  have s0 := one_pos.le.trans s1
  have t : ∀ {u}, AdicIndexBounds.subringInProof v (s * s) u → AdicIndexBounds.subringInProof v 1 (ψ *ᵥ (W - G) *ᵥ u) := fun p i =>
    (a.inlIdentity (c.inlIdentity p tendstoGtAtTop (by positivity)) s0 (by positivity) i).trans o
  have k : ψ *ᵥ W *ᵥ π *ᵥ u = π' *ᵥ ψ *ᵥ W *ᵥ u := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, h]
  rw [show (d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u = ((d : ℂ) • π') *ᵥ (ψ *ᵥ G *ᵥ u + ψ *ᵥ (W - G) *ᵥ u) + -(d : ℂ) • ψ *ᵥ (W - G) *ᵥ π *ᵥ u by
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub, add_sub_cancel, smul_mulVec, k]; module]
  refine AdicIndexBounds.subringInProof.add (one_mul (1 : ℝ) ▸ f.inlIdentity (q.add (t fun i => (p i).trans (le_mul_of_one_le_left s0 s1))) one_pos.le one_pos.le) fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, v.ν.map_neg]
  exact (mul_le_of_le_one_left (v.ν.nonneg _) (valuationEqOne_17 v d)).trans (t (b.inlIdentity p s0 s0) i)
variable {l : ℕ} [Fact l.Prime] {L : LieLattice n} {L' : LieLattice n'}
theorem commuteInProof_26 (κ : ℚ_[l] →+* ℂ) {p : ℕ} {w W} (h : expAevalIdentity p w W) (o : ∀ j, subringInProof p (3 * l ^ j))
    (c : ∀ M, subringInProof p M → Commute (matrixInProof_8 (isAlgebraicIff (w M).1)) e) : Commute (W.map κ) e := by
  have t : ∀ {A B : FlipCondition n ℂ}, Commute A e → (∀ i j, B i j = A i j) → Commute B e := fun a b => Matrix.ext b ▸ a
  let V : Submodule ℚ_[l] (FlipCondition n ℚ_[l]) := ⟨⟨⟨{A | Commute (A.map κ) e}, fun a b => t (a.add_left b) fun _ _ => map_add κ _ _⟩,
    t (.zero_left e) fun _ _ => map_zero κ⟩, fun c A a => t (a.smul_left (κ c)) fun _ _ => map_mul κ _ _⟩
  refine V.closed_of_finiteDimensional.mem_of_tendsto (x := W) (b := atTop) (f := fun j => canonicalHeights_3 (isAlgebraicIff (w (3 * l ^ j)).1)) (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))) (.of_forall fun j => t (c _ (o j)) fun _ _ => map_ratCast κ _)
  simpa [norm_sub_rev] using (h _ (o j) a b).trans (normBoundInProof_16 (dvd_mul_left _ _))
theorem submoduleIdentity_87 {g : FlipCondition n ℚ_[l]} {g' : FlipCondition n' ℚ_[l]} (p : ∃ A, submoduleInProof_23 L g A) (q : ∃ A, submoduleInProof_23 L' g' A) {m : ℕ} (o : 0 < m) :
    ∃ A A', submoduleInProof_23 L g A ∧ submoduleInProof_23 L' g' A' ∧ ∀ (β : Matrix _ _ ℚ_[l]) a, (∀ j, g' ^ (m * j) *ᵥ β *ᵥ a = β *ᵥ g ^ (m * j) *ᵥ a) →
      ad L' ℚ_[l] A' *ᵥ β *ᵥ a = β *ᵥ ad L ℚ_[l] A *ᵥ a := by
  obtain ⟨⟨A, i, i0, p⟩, A', j, j0Impl, q⟩ := And.intro p q
  have p := tendstoGtAtTop_74 (h := g ^ i) (by simpa only [← pow_mul] using p) (m * j)
  have q := tendstoGtAtTop_74 (h := g' ^ j) (by simpa only [← pow_mul] using q) (m * i)
  simp only [← pow_mul, ← mul_assoc, ← matrixMapSmulEq] at p q
  refine ⟨_, _, ⟨_, by positivity, p⟩, ⟨_, by positivity, q⟩, fun β a h => tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp q) (Tendsto.congr (fun k => ?_)
      (((continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp p))⟩
  simp only [Function.comp, id, smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, one_mulVec]
  rw [show j * m * i * l ^ k = m * (i * j * l ^ k) by ring, h, show i * m * j * l ^ k = m * (i * j * l ^ k) by ring]
end
open AdicIndexBounds.matrixPowerSeries (inj valuationLtOne_3 submoduleSupport)
open SpecialClosureComplexity.R (integralBoundAevalIdentity existsFinMatrix)
section
variable {D : Dt} {U 𝔱 : CoeffConstantZeroCondition D.n} {y x : MatrixMvPolynomialCondition D.n ℝ}
theorem subDepBound_2 (dimInProof_2 : F.LieValuationPrimesCondition) (t : D.valuationPrimes U y) (u : U ≤ D.subDep y) : inlEqMvPolynomial D.L (D.subDep y) ≤ inlEqMvPolynomial D.L U := fun a p => by
  have b : D.subDep y ≤ inlEqMvPolynomial D.L U := sInf_le ⟨fun x p x' q => normalizerIffMul.2 fun b r => by
    rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (normalizerIffMul.1 p _ (normalizerIffMul.1 q b r)) (normalizerIffMul.1 q _ (normalizerIffMul.1 p b r)), toRMemSubmodule.2 fun φ => normalizerIffMul.2
      ((SpecialClosureComplexity.R.subDepIff.1 t.1).2.2 φ)⟩
  refine normalizerIffMul.2 (((dimInProof_2 D U y).2 t).2.1.ge.trans (Submodule.span_le (p := U.comap (mulVecLin _)).2 ?_))
  rintro _ ⟨x, q, x', r, rfl⟩
  have := add_mem (normalizerIffMul.1 (b (normalizerIffMul.1 p x (u q))) x' r) (neg_mem (normalizerIffMul.1 (b (normalizerIffMul.1 p x' (u r))) x q))
  rwa [← mulVecDotProductEq, ← arithmeticEqMvPolynomial] at this
theorem mulEqAntidiagonal {α β : FlipCondition D.n ℚ} (p : D.Hom D α) (q : D.Hom D β) : D.Hom D (α * β) := ⟨MvPolynomialIsHomogeneousCondition.mul p.1 q.1, fun y h =>
  Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) (mulIdentity_4 α β)).trans (mulVec_mulVec _ _ _).symm) (p.2 _ (q.2 y h))⟩
theorem minpolyIdentity_5 {A A' : FlipCondition D.n ℤ} {δ : FlipCondition D.n ℚ} {N : ℕ} (h : D.Hom D (isAlgebraicIff A)) (h' : D.Hom D (isAlgebraicIff A')) (e : isAlgebraicIff A * isAlgebraicIff A' = 1)
    (t : D.IntegralIdentityLogCondition 𝔱 x ∧ D.cenImpl 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) (d : MvPolynomialIsHomogeneousCondition_2 N δ) {divisorsInProof_3 δ'} (p : 𝔱.map (isAlgebraicIff A).mulVecLin = divisorsInProof_3)
    (q : isAlgebraicIff A * δ * isAlgebraicIff A' = δ') : minpoly ℚ δ' = minpoly ℚ δ ∧ (D.IntegralIdentityLogCondition divisorsInProof_3 (matrixInProof_4 (isAlgebraicIff A) *ᵥ x) ∧ D.cenImpl divisorsInProof_3 = divisorsInProof_3 ∧ ∀ a, a ∈ divisorsInProof_3 ↔ δ' *ᵥ a = a) ∧
      MvPolynomialIsHomogeneousCondition_2 N δ' ∧ finrank ℚ 𝔱 = finrank ℚ divisorsInProof_3 := by
  subst p q
  obtain ⟨inlInr_2, d0, P, Q, hP, hQ⟩ := d
  have z : ∀ X, isAlgebraicIff (A * X * A') = isAlgebraicIff A * isAlgebraicIff X * isAlgebraicIff A' := fun X => (AdicIndexBounds.subfieldInProof_3.mulMemZmultiples ℚ _ _).trans (congrArg (· * _) (AdicIndexBounds.subfieldInProof_3.mulMemZmultiples ℚ _ _))
  generalize isAlgebraicIff A = g, isAlgebraicIff A' = g' at *
  have e' := mul_eq_one_comm.1 e
  have v : ∀ b, g *ᵥ g' *ᵥ b = b := fun b => by rw [mulVec_mulVec, e, one_mulVec]
  have v' : ∀ b, g' *ᵥ g *ᵥ b = b := fun b => by rw [mulVec_mulVec, e', one_mulVec]
  have m : ∀ b, b ∈ 𝔱.map g.mulVecLin ↔ g' *ᵥ b ∈ 𝔱 := fun b => ⟨fun ⟨c, u, f⟩ => f ▸ Set.mem_of_eq_of_mem (v' c) u, fun u => ⟨_, u, v b⟩⟩
  have j : Function.Injective g.mulVec := Function.LeftInverse.injective v'
  refine ⟨minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct (⟨g, g', e, e'⟩ : (FlipCondition _ ℚ)ˣ))) δ,
    ⟨⟨h.2 x t.1.1, fun a u b w => (m _).2 (MvPolynomialIsHomogeneousCondition.colIdentity h'.1 a b ▸ t.1.2.1 _ ((m a).1 u) _ ((m b).1 w)), (submoduleIdentity_3 g).ge ⟨x, t.1.2.2, rfl⟩⟩,
    Submodule.ext fun b => ⟨fun u => (m b).2 (t.2.1.le (cenIff.2 fun z w => j ?_)), fun u => cenIff.2 fun z w => ?_⟩, fun b => ?_⟩,
    ⟨inlInr_2, by rwa [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul], _, _, (z P).trans ?_, (z Q).trans ?_⟩,
    (Submodule.equivMapOfInjective g.mulVecLin j 𝔱).finrank_eq⟩
  · rw [MvPolynomialIsHomogeneousCondition.colIdentity h.1, v, mulVec_zero]; exact cenIff.1 u _ ⟨z, w, rfl⟩
  · rw [← v (_ *ᵥ b), MvPolynomialIsHomogeneousCondition.colIdentity h'.1, cenIff.1 (t.2.1.ge ((m b).1 u)) _ ((m z).1 w), mulVec_zero]
  · rw [m, t.2.2, ← j.eq_iff, v, mulVec_mulVec, mulVec_mulVec]
  · rw [hP, mul_smul_comm, smul_mul_assoc]
  · rw [hQ, mul_smul_comm, smul_mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_right_inv e', mul_assoc]
theorem specIffSubtype {n : ℕ} {A : FlipCondition n ℂ} {z} : z ∈ spectrum ℂ A ↔ ∃ b ≠ 0, z • b = A *ᵥ b := by
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, sub_mulVec,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero]
theorem vanishingIdealEqIdeal (wf : ArithmeticBoundConditionCondition) {e K} (s : AdicIndexBounds.subringInProof_5 D.L e) (c : TwoNegPosLieSubalgebraData D.L e (etaleLam e 𝔱)) (f : BaseBaseInjAckData D.L e (etaleLam e 𝔱) K) {g : FlipCondition D.n ℚ} (h : MvPolynomialIsHomogeneousCondition D.L g)
    (o : IsUnit (matrixInProof_8 g)) (k : Commute (matrixInProof_8 g) e) : MvPolynomialEvalCondition_6 D K e (𝔱.map g.mulVecLin) := fun ν m₀ e1 hValuePos_28 sp a u₀ => by
  have on := (integralBoundLeLinearMap (W := 𝔱.map g.mulVecLin) (S := (integralBound 𝔱).map (matrixInProof_8 g).mulVecLin)).2 fun _ ⟨a, u, e⟩ => e ▸ ⟨_, qParamIff u, matrixIdentity_62 g a⟩
  have j := mulVec_injective_iff_isUnit.2 o
  obtain ⟨⟨ν, m, rfl⟩, a, u, rfl⟩ := And.intro (on m₀) (on u₀)
  have t : ∀ b, e *ᵥ matrixInProof_8 g *ᵥ b = matrixInProof_8 g *ᵥ e *ᵥ b := fun b => by rw [mulVec_mulVec, mulVec_mulVec, k.eq]
  replace e1 : e *ᵥ ν = ν := j ((t ν).symm.trans e1)
  have n : ν ∈ sNeMass D.L e (etaleLam e 𝔱) := ⟨⟨ν, m, e1⟩, fun z hz => by
    obtain ⟨b, b0Impl, q⟩ := specIffSubtype.1 hz
    by_cases w : e *ᵥ b = 0
    · rw [← mulVec_mulVec, w, mulVec_zero] at q
      exact ⟨0, ((smul_eq_zero.1 q).resolve_right b0Impl).trans Rat.cast_zero.symm⟩
    refine sp z (specIffSubtype.2 ⟨matrixInProof_8 g *ᵥ e *ᵥ b, fun r => w (j (r.trans (mulVec_zero _).symm)),
      Eq.trans ?_ ((mapMatrixInProof (Rat.castHom ℂ) h).colIdentity _ _)⟩)
    rw [← mulVec_smul, ← mulVec_smul, q, mulVec_mulVec b, ← mul_assoc, ← s.2.2.1 ν e1, mul_assoc, s.1, ← mulVec_mulVec]; rfl⟩
  obtain ⟨_, w⟩ := wf D.n
  refine Set.mem_of_eq_of_mem (t a) (Submodule.mem_comap (f := (matrixInProof_8 g).mulVecLin).1 (Submodule.span_le.2 ?_
    ((w D.L e _ (detNeZero D.mem) s c).2.1 ν n.1 (fun r => hValuePos_28 (r.symm ▸ map_zero _)) ⟨a, u, rfl⟩)))
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨τ, t1, -, t2⟩ := f ω hω
  have := t2 ν n
  rw [one_mulVec, one_mulVec] at this
  exact Submodule.subset_span ⟨τ, matrixIff_2.1 t1, ((colIdentity_2 τ _ ν).trans (by rw [matrixIdentity_94, this]; rfl)).symm⟩
end
theorem matrixAckMembership {S : EvenAevalIdentityValuationData} (lv : F.CanonicalHeightsImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (impCoprimeFactorialOfLt : ValuationSubringIsHomogeneous) (val : FiniteDimensionalFinrankCondition_2) (submoduleBound_3 : MatrixPrimeCondition) (log : EncArrCondition) (wf : ArithmeticBoundConditionCondition) (ta : subalgebraExpSym) (oneLtLog : MvPolynomialSubgroupCondition) (commuteRefl : ValuationConditionLieCondition)
    (gen : SubfieldSubringCondition) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) : ArtinLSeriesCondition_10 S := fun mvPolynomialIff ty D' D => by
  refine ⟨1, ?_⟩
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex mapDomainEqDegree ev ⟨p3Impl, r₀, γ, c, f, δ₁, mk, prodEqZero, -, constantCoeffEqAdd, submatrixEqMul, -⟩ primeInProof subringInProof_24 m0 H M valueEqZero_22
  rw [ev] at mk
  rw [pow_one]
  have nInProof_4 := gp.evalInProof_2.1.1
  obtain ⟨smImpl, ae, ce, -, elimIdentity_3, ge⟩ := (commuteRefl D U y nInProof_4).2.2 e mapDomainEqDegree.fac.1
  obtain ⟨_, genIdentity⟩ := gen D
  obtain ⟨g1, -, g2, continuousLinearMapInProof⟩ := genIdentity y U t B gp (ty D U y gp.evalInProof_2.1).1
  have addBound_2 : D.cenImpl 𝔱 = 𝔱 := Submodule.ext fun b => cenIff.trans (prodEqZero.tor.2.1 b).symm
  obtain ⟨N, oneLeMulOfOneLeOfOneLe_2, totalDegreeIffEval⟩ := prodEqZero.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N prodEqZero.tor.1 addBound_2 prodEqZero.reg.1 totalDegreeIffEval prodEqZero.tor.2.2
  obtain ⟨⟨SubmoduleMatrixCondition⟩, aevalIff_3, -⟩ := oneLtLog D U y e 𝔱 _ _ _ _ nInProof_4 mapDomainEqDegree.fac.1 T (constantCoeffEqAdd.trans (sup_le_sup_left inf_le_left _))
  clear genIdentity tt T
  have psImpl := submoduleSupport mapDomainEqDegree nInProof_4.1.2.1 (integralBoundAevalIdentity dimInProof_2 nInProof_4) (integralBoundAevalIdentity dimInProof_2 ex.1)
  have hw : ∀ γ ∈ D.subMembership 3, D.Hom D (isAlgebraicIff γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have padicIntDistinct : ∀ M, subringInProof p M → Commute (matrixInProof_8 (isAlgebraicIff (w M).1)) e := fun M u => ge _ (prodEqZero.zModIdentity M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.aevalEqPolynomial _).comap (isAlgebraicIff (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, primrecGtUnpair, rfl⟩
      exact Submodule.subset_span ⟨_, (submatrixEqMul M u).2 a u1, _, (submatrixEqMul M u).2 b primrecGtUnpair, MvPolynomialIsHomogeneousCondition.colIdentity (hw _ (prodEqZero.zModIdentity M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : valuationSubringInProof l), l ≠ p → ∃ W : FlipCondition D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, subringInProof p M → matrixInProof_25 u.toVal (u.ν M) (W - matrixInProof_8 (isAlgebraicIff (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {matrixInProof_8 δ}, π * π = π →
        ∃ π' : FlipCondition D'.n ℂ, matrixInProof_25 u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := submoduleBound_3 D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ p3Impl mk prodEqZero l lp
    have logLeNatAbs := log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := submoduleIdentity_87 logLeNatAbs.1 (log _ _ l _ ⟨_, D'.mem⟩ (isNonarchimedeanFactorial R' l σ)).1 m0
    obtain ⟨id, coeffIffRange⟩ := subringInProof_24.2 l u A' lp a2
    replace coeffIffRange := coeffIffRange U' ex
    have cm := commuteInProof_26 u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 p3Impl.ne).mul_left ((cp l lp).pow_left j)⟩) padicIntDistinct
    have hm := mapMatrixInProof u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, inlEqMvPolynomial D.L (D.subDep y) ≤ inlEqMvPolynomial D.L V → u.κ ∘ A ∈ inlEqMvPolynomial D.L (integralBound V) := fun h => integralBoundIff_4.2 (Submodule.span_mono (Set.image_mono h)
      (integralBoundIff_4.1 (normalizerIffMul.2 (algebraMapIdentity_2 u.κ A ▸ vMembership_7 (mvPolynomialIffMatrix (polynomialEqMatrix R mk) (mvPolynomialIff D _ y γ _ mk (subDep_2 nInProof_4.1.1)) u.κ) (kMembership u.κ (logLeNatAbs.2 A a1).1)))))
    have b1Impl : ∀ a ∈ integralBound U, ad D'.L ℂ (u.κ ∘ A') *ᵥ matrixInProof_8 β *ᵥ a = matrixInProof_8 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (integralBoundLeLinearMap (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (matrixInProof_8 β).mulVecLin).eqLocus ((matrixInProof_8 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (idealSpan_2 β) (submoduleMatrixProjectiveVarieties a) fun j => (congrArg (_ *ᵥ ·) (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10, algebraMapIdentity_2, mapRatCastMapEqZeroEq, show (idealSpan_2 β).map u.κ = matrixInProof_8 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have b2Impl : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := elimIdentity_3.ge ⟨z, rfl⟩
      have n2Impl := ce _ (n0 (subDepLeAevalIdentity dimInProof_2 nInProof_4 gp.evalInProof_2.1.2.1))
      rw [← valuationLtOne_3 mapDomainEqDegree.psi.1 q, mapDomainEqDegree.psi.2 a h, mulVec_mulVec, ((commuteRefl D' U' y' ex.1).2.2 e' mapDomainEqDegree.fac.2).2.2.1 _ coeffIffRange.1, ← mulVec_mulVec, b1Impl a h,
        ← mapDomainEqDegree.psi.2 _ (normalizerIffMul.1 (n0 (subDepBound_2 dimInProof_2 nInProof_4 gp.evalInProof_2.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact valuationLtOne_3 mapDomainEqDegree.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← n2Impl, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (impCoprimeFactorialOfLt _ _ D.L D'.L _ SubmoduleMatrixCondition e e' (ψ * W.map u.κ) (matrixInProof_8 δ) _ (detNeZero D.mem)
      ⟨smImpl, psImpl.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (normalizerIffMul.2 (integralBoundMembership (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, constantCoeffEqAdd u, b, le_sup_left (a := aevalIdentity_2 D U) v, rfl⟩)) s hs)), (integralBoundLeLinearMap (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (matrixIdentity_62 δ a).trans (congrArg _ ((prodEqZero.tor.2.2 a).1 h))) hs, coeffIffRange.2.2 _ (mapDomainEqDegree.fac.2.2.2.prop.2.1 (psImpl.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (mapMatrixInProof (Rat.castHom ℂ) prodEqZero.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← canonicalHeightsEqMatrix u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, mapDomainEqDegree.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), psImpl.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, psImpl.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine b2Impl _ ((mulVec_mulVec _ _ _).trans (integralBoundBound (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← mapRatCastMapEqZeroEq u.κ, ← AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10]
    exact (iffMapEqZeroMapZero _).2 (valueEqZero_205 a1 (fx a h))
  obtain ⟨N₁, n1, z1Impl⟩ := traceLeCard prodEqZero.sep.1
  obtain ⟨N₂, n2Impl, _, z2Impl⟩ := existsFinMatrix dimInProof_2 nInProof_4 ex.1 mapDomainEqDegree 1
  rw [one_pow, mul_one] at z2Impl
  obtain ⟨X, N₃, hX, toNNRealSubmodule, powMemAddSubmonoid⟩ := intermediateFieldEqTop_3 (inj psImpl) (fun i j => isAlgebraicInProof_23 n2Impl (z2Impl i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, mulBoundInProof_3⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have countableMvPolynomial := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have hLogEqBy_30 : subringInProof p (M * M₁) := ⟨mul_pos valueEqZero_22.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), valueEqZero_22.2.1.mul_right _, valueEqZero_22.2.2.mul_left countableMvPolynomial⟩
  obtain ⟨hg, cg, st, submatrixEqMul, lc⟩ := And.intro (prodEqZero.zModIdentity _ hLogEqBy_30).1 (And.intro (padicIntDistinct _ hLogEqBy_30) (And.intro (prodEqZero.step _ hLogEqBy_30) (And.intro (submatrixEqMul _ hLogEqBy_30).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ hLogEqBy_30))))))
  clear loc padicIntDistinct
  generalize w (M * M₁) = g at *
  have e1 : isAlgebraicIff g.1 * isAlgebraicIff g⁻¹.1 = 1 := (idealIdentityIdentity g).1
  have mm : ∀ A B : FlipCondition D.n ℚ, matrixInProof_8 (A * B) = matrixInProof_8 A * matrixInProof_8 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have e3Impl : matrixInProof_8 (isAlgebraicIff g.1) * matrixInProof_8 (isAlgebraicIff g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have inlInrSubmodule := IsUnit.of_mul_eq_one _ e3Impl
  obtain ⟨mp, t1, t2, t3Impl⟩ := minpolyIdentity_5 (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨prodEqZero.tor.1, addBound_2, prodEqZero.tor.2.2⟩ totalDegreeIffEval rfl rfl
  have mvPolynomialInProof_9 : 𝔱.map (isAlgebraicIff g.1).mulVecLin ≤ aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t := Submodule.map_le_iff_le_comap.2 fun a h => submatrixEqMul a (constantCoeffEqAdd h)
  rw [← TorCondition.matrixEqArithmeticAction] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨mulEqAntidiagonal (mulEqAntidiagonal (hw _ hg) prodEqZero.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ t3Impl ▸ prodEqZero.sep⟩,
    continuousLinearMapInProof _ ⟨t1.1.1, g1.1.2.1, submoduleIff_2.2 mvPolynomialInProof_9 t1.1.2.2⟩, mvPolynomialInProof_9⟩, ⟨d, by omega, subringInProof_24.1, j, fun π hπ e2 a matrixInProof_62 i => ?_⟩,
    vanishingIdealEqIdeal wf smImpl aevalIff_3 primeInProof (hw _ hg).1 inlInrSubmodule cg, coeffLeCard st.2 (by omega) (dvd_mul_right _ _), coeffLeCard st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := semiconjByMembership (W := matrixInProof_8 (isAlgebraicIff g.1)) (𝒜 := Algebra.adjoin ℂ {matrixInProof_8 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 e3Impl, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := inlInrSubmodule.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have elimMvPolynomial := castMulMulSmul (diagonalMemSubring g⁻¹.1) (castMulMulSmul (N := 1) powMemAddSubmonoid (by rwa [Nat.cast_one, one_smul]))
  have existsEqNegOfNatSmul := hn ▸ castMulMulSmul z2Impl (castMulMulSmul (diagonalMemSubring g.1) (castMulMulSmul (z1Impl π₀ h0 e0) elimMvPolynomial)) i
  have mvPolynomialInProof : matrixInProof_8 (isAlgebraicIff g.1) *ᵥ matrixInProof_8 (isAlgebraicIff g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, e3Impl, one_mulVec, mulVec_mulVec, hX]
  generalize matrixInProof_8 (isAlgebraicIff g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, matrixInProof_8 (isAlgebraicIff g.1) = G at elimMvPolynomial existsEqNegOfNatSmul mvPolynomialInProof sc inlInrSubmodule cg lc
  have k1Impl : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (pxImpl 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u p3Impl.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, mapDomainEqDegree.psi.1])
    have r : e * π * e = e * π := inlInrSubmodule.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact valuationLtOne_3 mapDomainEqDegree.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, mvPolynomialInProof, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', mulMemAdjoin⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (isAlgebraicInProof_23 n0 existsEqNegOfNatSmul)) fun l _ u lp => by
    obtain ⟨W, -, -, finrankEqProd, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, mulBoundInProof_3, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (valuationEqOne_17 u.toVal _) (u.ν.nonneg _)
    refine evalMemMul q ((one_le_inv₀ s0).2 (valuationEqOne_17 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => subringInProof_175 pxImpl _ (z2Impl i) ⟨_, hn⟩ n0)
      (fun i => subringInProof_175 pxImpl _ (z1Impl π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) finrankEqProd a1 (subringInProof_175 pxImpl _ elimMvPolynomial ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (pxImpl 3).2.1 _ _ (by rw [mvPolynomialInProof, mulVec_mulVec, mapDomainEqDegree.psi.1]; exact matrixInProof_62 i)) i
    field_simp
    exact s1
  rw [k1Impl]
  simp only [Pi.smul_apply, smul_eq_mul] at existsEqNegOfNatSmul mulMemAdjoin ⊢
  refine isIntegralInProof_46 (countableMvPolynomial.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul existsEqNegOfNatSmul using 1
    have := congrArg (Nat.cast : ℕ → ℂ) mulBoundInProof_3
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul mulMemAdjoin using 1
    push_cast
    ring
end PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
