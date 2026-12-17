import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SinCommute
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DecMemOne
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LagrangeStarRingEnd
import P.PureShimuraVarieties.RootsAndWeights.StarExpSeriesHasSumExp

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.OperatorTraceMulCommTheory
open Matrix Polynomial TraceFormEmbeddings InvariantKernel.A Topology
open W (aevalIff_2 matrixInProof_6 subgroupInProof_4 Pair)
open NormedSpace (exp)
variable {D : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z A B : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {g h : FlipCondition D.n ℝ} {x y : MatrixMvPolynomialCondition D.n ℝ}
def ofRealIdentity : FlipCondition m ℝ →ₐ[ℝ] FlipCondition m ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
theorem injectiveInProof_51 : Function.Injective (ofRealIdentity (m := m)) := Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
theorem matrixIdentity_621 (σ : ℂ →+* ℂ) (c : FlipCondition m ℚ) : (ofRealIdentity (matrixInProof_6 c)).map σ = ofRealIdentity (matrixInProof_6 c) := Matrix.ext fun i j => map_ratCast σ (c i j)
theorem starIdentity_10 (v : MatrixMvPolynomialCondition m ℂ) : ofRealIdentity A *ᵥ star v = star (ofRealIdentity A *ᵥ v) := funext fun i => by simp [ofRealIdentity, mulVec, dotProduct]
theorem mulVecDotProductGt_8 (v : MatrixMvPolynomialCondition m ℝ) : ofRealIdentity A *ᵥ (fun i => (v i : ℂ)) = fun i => ((A *ᵥ v) i : ℂ) := funext fun i => by simp [ofRealIdentity, mulVec, dotProduct]
theorem matrixEqRank (c : FlipCondition m ℚ) : (ofRealIdentity (matrixInProof_6 c)).rank = c.rank ∧ (matrixInProof_6 c).rank = c.rank :=
  ⟨LT.M.rankIdentity_3 (algebraMap ℚ ℂ) c, LT.M.rankIdentity_3 (algebraMap ℚ ℝ) c⟩
theorem finrankLeMinpoly {U : FlipCondition m ℝ} (u : IsUnit U) (h : A * U = U * B) : A.rank = B.rank := by
  rw [← rank_mul_eq_left_of_isUnit_det U A ((isUnit_iff_isUnit_det U).1 u), h,
    rank_mul_eq_right_of_isUnit_det U B ((isUnit_iff_isUnit_det U).1 u)]
theorem mk {s : Finset ℂ} {P : ℂ → FlipCondition m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, diagonalFMembership (ofRealIdentity A) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0)
    {ε : ℂ → ℂ} (h : ∀ l ∈ s, ε l * ε l = -1) : ∃ u, (u ∈ Algebra.adjoin ℝ {A} ∧ u ^ 2 = -1) ∧
      ∀ l ∈ s, 0 < l.im → ∀ v, ofRealIdentity A *ᵥ v = l • v → ofRealIdentity u *ᵥ v = ε l • v := by
  obtain ⟨Q, k⟩ := rel (s := s) (ε := fun l => if 0 < l.im then ε l else starRingEnd ℂ (ε (starRingEnd ℂ l))) fun l a =>
    ⟨(hs l a).2.1, by rcases (hs l a).2.2.lt_or_gt with b | b <;> simp [b, b.not_gt]⟩
  have c : ofRealIdentity (aeval A Q) = aeval (ofRealIdentity A) (Q.map (algebraMap ℝ ℂ)) := by rw [aeval_map_algebraMap, aeval_algHom_apply]
  refine ⟨_, ⟨aeval_mem_adjoin_singleton ℝ A (p := Q), injectiveInProof_51 ?_⟩, fun l a b v w => by rw [c, aevalEqEval_4 w, k l a]; simp [b]⟩
  rw [map_pow, map_neg, map_one, c, ← map_pow, ← mul_one (aeval _ _), ← s1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l a => ?_
  rw [ev (hs l a).1.1, eval_pow, k l a, ← neg_one_smul ℂ, sq]
  congr 1
  split_ifs
  exacts [h l a, by rw [← map_mul, h _ (hs l a).2.1, map_neg, map_one]]
variable (ρ) in
def matrixInProof_12 : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] FlipCondition m ℂ := ofRealIdentity.toLinearMap ∘ₗ continuousLinearMapProj_2 ρ
variable (ρ z y) in
def adjoinFiniteDimensional : Set (FlipCondition m ℂ) := {T ∈ Set.range (matrixInProof_12 ρ) | Commute (ofRealIdentity (Jy ρ z y)) T}
variable (p : Pair D m ρ ψ a z t e)
include p
theorem singleIdentity (i) : Commute (matrixInProof_6 (e i)) (matrixInProof_6 a) := Commute.map (p.inv i).2.2.2.2.2.1.symm matrixInProof_82
theorem detNeAlgebraMap (u : Lift ρ ψ a g A) : IsUnit A := .of_mul_eq_one _ (mulEqDet p u).2.1
theorem countableLeIntermediateField (u : Lift ρ ψ a g A) {i} (h : B * A = A * matrixInProof_6 (e i)) : Bᵀ * matrixInProof_6 ψ = matrixInProof_6 ψ * B := by
  refine (detNeAlgebraMap p u).mul_right_cancel (((isUnit_transpose A).2 (detNeAlgebraMap p u)).mul_left_cancel ?_)
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, h, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc Aᵀ, u.1, mul_assoc, h,
    ← mul_assoc, ← mul_assoc, u.1]
  simpa only [map_mul, matrixIdentity_248, matrixIdentity_81] using congrArg matrixInProof_82 (p.inv i).2.2.2.2.1
theorem rangeIdentity_2 (i) (v : MatrixMvPolynomialCondition D.n ℝ) : Commute (elimCard_3 ρ (matrixInProof_6 (1 + t i) *ᵥ v)) (matrixInProof_6 (e i)) := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (matrixInProof_6 (e i)) ∘ₗ continuousLinearMapProj_2 ρ)
    (LinearMap.mulLeft ℝ (matrixInProof_6 (e i)) ∘ₗ continuousLinearMapProj_2 ρ))).2 (Set.forall_mem_range.2 fun k => ?_) ((range_mulVecLin (matrixInProof_6 (1 + t i))).le ⟨v, rfl⟩)
  have := Commute.map (((p.inv i).2.2.2.2.2.2 ((1 + t i).col k)).1 (funext fun j => congrFun₂
    (by rw [mul_add, mul_one, (p.inv i).2.1, add_comm] : t i * (1 + t i) = 1 + t i) j k)) matrixInProof_82
  rwa [← matrixIdentity_81, matrixEqElimCard] at this
theorem mulEqSubring (hy : y ∈ D.X) (fderivEqAdd : ∀ v ∈ D.pp y, (∀ i, aevalIff_2 (t i) v = -v) → v = 0) (x : MatrixMvPolynomialCondition D.n ℝ) : ∃ (w : Fin 2 → _) (k : _),
    x = w 0 + w 1 + k ∧ (∀ i, Commute (elimCard_3 ρ (w i)) (matrixInProof_6 (e i))) ∧ Commute (elimCard_3 ρ k) (Jy ρ z y) := by
  have top : LinearMap.range (matrixInProof_6 (1 + t 0)).mulVecLin ⊔ LinearMap.range (matrixInProof_6 (1 + t 1)).mulVecLin ⊔
      LinearMap.range (1 + ad D.L ℝ y ^ 2).mulVecLin = ⊤ := by
    by_contra n
    obtain ⟨φ, pairIdentity, f⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have d := L.detNeZero (R := ℝ) (L.yMemPts hy)
    obtain ⟨v, hvImpl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) fun i => φ (Pi.single i 1)
    have stepSub : ∀ x, φ x = x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [hvImpl, dotProduct]
    have k : ∀ M : FlipCondition D.n ℝ, (∀ x, (M *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v = x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ M *ᵥ v) → (∀ x, φ ((1 + M) *ᵥ x) = 0) →
        M *ᵥ v = -v := fun M s h => eq_neg_of_add_eq_zero_right (eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero _ fun x => by
      rw [dotProduct_comm, mulVec_add, dotProduct_add, ← s, ← add_dotProduct, ← stepSub, ← h x, add_mulVec, one_mulVec]))
    simp only [sup_le_iff] at f
    refine pairIdentity (LinearMap.ext fun x => ?_)
    rw [stepSub, fderivEqAdd v ⟨-(ad D.L ℝ y *ᵥ v), ?_⟩ fun i => k (matrixInProof_6 (t i)) (fun x => ?_) fun x => ?_]
    · simp
    · rw [mulVecLin_apply, mulVec_neg, mulVec_mulVec, ← sq, k _ (fun x => by
        rw [sq, ← mulVec_mulVec, L.vecMulTransposeDotProductMulVecEq, L.vecMulTransposeDotProductMulVecEq, neg_neg, mulVec_mulVec v]) fun x => f.2 ⟨x, rfl⟩, neg_neg]
    · have s : matrixInProof_6 (t i) * matrixInProof_6 (t i) = 1 := by rw [matrixIdentity_81, ← map_mul, (p.inv i).2.1, map_one]
      have c : ∀ x, ad D.L ℝ (matrixInProof_6 (t i) *ᵥ x) = matrixInProof_6 (t i) * ad D.L ℝ x * matrixInProof_6 (t i) := fun x => by
        rw [show matrixInProof_6 (t i) * ad D.L ℝ x = ad D.L ℝ (matrixInProof_6 (t i) *ᵥ x) * matrixInProof_6 (t i) from L.matrixIdentity_14 (p.inv i).1.2.2 x, mul_assoc, s, mul_one]
      rw [L.traceIdentity, L.traceIdentity, c, c, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
    · rw [matrixIdentity_81, ← map_one matrixInProof_82, ← map_add]
      fin_cases i
      exacts [f.1.1 ⟨x, rfl⟩, f.1.2 ⟨x, rfl⟩]
  obtain ⟨_, h, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := x)))
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨![_, _], _, rfl, Fin.forall_fin_two.2 ⟨rangeIdentity_2 p 0 u, rangeIdentity_2 p 1 v⟩, commuteInProof_7 p (commuteElimCard p _) (sub_eq_zero.1 ((elimCardIdentity p y _).symm.trans ?_)).symm⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_add, mul_one, ← pow_succ', (L.yMemPts hy).1, add_neg_cancel, zero_mulVec, castInProof_3, map_zero]
theorem vEqZero_11 (k : ElimInrCondition_2 ρ ψ z y) {c : ℝ} (c0 : c ≠ 0) {v : MatrixMvPolynomialCondition m ℝ} (h : matrixInProof_6 a *ᵥ v = c • v) : v = 0 := by_contra fun n => by
  have := k.dotProduct_mulVec_pos n
  have s : (matrixInProof_6 a *ᵥ v) ⬝ᵥ (matrixInProof_6 ψ * wyImpl ρ z y) *ᵥ v = -(v ⬝ᵥ (matrixInProof_6 ψ * wyImpl ρ z y) *ᵥ matrixInProof_6 a *ᵥ v) := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, matrixIdentity_128 p, neg_mul, mul_assoc,
      (commuteInProof_3 p (.refl _) (commuteElimCard p y).symm).eq, mul_assoc, neg_mulVec, dotProduct_neg]
  rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, self_eq_neg, mul_eq_zero] at s
  exact this.ne' (s.resolve_left c0)
theorem adjoinLeSubmodule (hy : y ∈ D.X) (u : g ∈ subgroupInProof_4 D) (v : g *ᵥ y = y) : ∃ B, Lift ρ ψ a g B ∧ ofRealIdentity B ∈ Submonoid.closure (exp '' adjoinFiniteDimensional ρ z y) := by
  refine vMemW (P := fun g => ∃ B, Lift ρ ψ a g B ∧ ofRealIdentity B ∈ Submonoid.closure (exp '' adjoinFiniteDimensional ρ z y)) ((mvPolynomialIdentity_8 D).2.2.2.2 y hy).2.1
    (Set.sep_subset _ _) ⟨oneMemSubgroup, one_mulVec _⟩ (((continuousLinearMapProj_2 ρ).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually
    (detLog (Jy ρ z y))) (fun g a x o b => ?_) ⟨1, liftEqOne, by rw [map_one]; exact one_mem _⟩ g ⟨u, v⟩
  have c : Commute (Jy ρ z y) (elimCard_3 ρ x) := o (by
    have := mulIdentity_211 p (liftExp p x) y
    rw [show exp (ad D.L ℝ x) *ᵥ y = y by simpa only [← mulVec_mulVec, a.2] using b.2] at this; exact this.symm)
  have k : ∀ x, Commute (Jy ρ z y) (elimCard_3 ρ x) → ofRealIdentity (exp (elimCard_3 ρ x)) ∈ Submonoid.closure (exp '' adjoinFiniteDimensional ρ z y) := fun x c => by
    open scoped Matrix.Norms.Operator in
    exact Submonoid.subset_closure ⟨_, ⟨⟨x, rfl⟩, c.map ofRealIdentity⟩,
      (NormedSpace.map_exp ofRealIdentity ofRealIdentity.toLinearMap.continuous_of_finiteDimensional _).symm⟩
  exact ⟨fun ⟨_, u, v⟩ => ⟨_, liftIdentity_2 (liftExp p x) u, by rw [map_mul]; exact mul_mem (k x c) v⟩, fun ⟨_, u, v⟩ => ⟨_, by
    simpa only [← mul_assoc, L.matrixMapNegEq, mul_eq_one_comm.1 (L.expEqOne_2 (ad D.L ℝ x)), one_mul] using liftIdentity_2 (liftExp p (-x)) u, by
    rw [map_mul]; exact mul_mem (k _ (by rw [castInProof_3, map_neg]; exact c.neg_right)) v⟩⟩
theorem centerInvariant (hy : y ∈ D.X) (ty : ∀ i, aevalIff_2 (t i) y = y) (fderivEqAdd : ∀ v ∈ D.pp y, (∀ i, aevalIff_2 (t i) v = -v) → v = 0) {s : Finset ℂ}
    {P : ℂ → FlipCondition m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, diagonalFMembership (ofRealIdentity (matrixInProof_6 a)) l (P l) ∧ ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, σ l = l') {l₀ l : ℂ}
    (h₀ : l₀ ∈ s) (d : ∀ i, (ofRealIdentity (Jy ρ z y) * (P l₀ * ofRealIdentity (matrixInProof_6 (e i)))).trace ≠ (ofRealIdentity (Jy ρ z y) * (P l₀ * ofRealIdentity (matrixInProof_6 (e (i + 1))))).trace)
    (i) (h : l ∈ s) : ∃ ε : ℂ, ε * ε = -1 ∧ ∀ B ∈ Submonoid.closure (exp '' adjoinFiniteDimensional ρ z y), Commute B (ofRealIdentity (matrixInProof_6 a)) → ∃ v, v ≠ 0 ∧
      ofRealIdentity (matrixInProof_6 a) *ᵥ v = l • v ∧ ofRealIdentity (matrixInProof_6 (e i)) *ᵥ v = v ∧ ofRealIdentity (Jy ρ z y) *ᵥ v = ε • v ∧ ofRealIdentity (matrixInProof_6 (e (i + 1))) *ᵥ B *ᵥ v = 0 := by
  have eeImpl : ∀ i, ofRealIdentity (matrixInProof_6 (e i)) * ofRealIdentity (matrixInProof_6 (e i)) = ofRealIdentity (matrixInProof_6 (e i)) := fun i => by rw [← map_mul, matrixIdentity_81, ← map_mul, (p.inv i).2.2.2.1]
  have valuationLtOne_3 := fun l h i => (hs l h).1.mvPolynomialNeAeval ((singleIdentity p i).map ofRealIdentity)
  have id : ∀ l ∈ s, ∀ i, P l * ofRealIdentity (matrixInProof_6 (e i)) * (P l * ofRealIdentity (matrixInProof_6 (e i))) = P l * ofRealIdentity (matrixInProof_6 (e i)) := fun l h i => by
    rw [(valuationLtOne_3 l h i).mul_mul_mul_comm, eeImpl, (hs l h).1.mul (hs l h).1]
  have mv : ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, ∀ i, (P l * ofRealIdentity (matrixInProof_6 (e i))).map σ = P l' * ofRealIdentity (matrixInProof_6 (e i)) := fun l' h' =>
    ((hs l h).2 l' h').imp fun σ k i => by
      subst k; rw [Matrix.map_mul, matrixIdentity_621, ((hs l h).1.map σ (matrixIdentity_621 σ a)).eq (hs _ h').1]
  have tr : ∀ i, (s.card : ℂ) * (P l * ofRealIdentity (matrixInProof_6 (e i))).trace = (e 0).rank := fun i => by
    rw [show (e 0).rank = (e i).rank by fin_cases i; exacts [rfl, p.cross.1], ← (matrixEqRank _).1, ← injectivePolynomial (eeImpl i), ← nsmul_eq_mul,
      ← Finset.sum_const]
    conv_rhs => rw [← one_mul (ofRealIdentity _), ← s1, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun l' h' => by
      obtain ⟨σ, k⟩ := mv l' h'
      rw [injectivePolynomial (id l h i), injectivePolynomial (id l' h' i), ← k, LT.M.rankIdentity_3]
  have mulIdentity_28 : ∀ i, Commute (Jy ρ z y) (matrixInProof_6 (e i)) := fun i => (commuteInProof_7 p (singleIdentity p i) (by
    have := (rangeIdentity_2 p i ((2 : ℝ)⁻¹ • y)).symm
    rwa [matrixIdentity_81 (1 + _), map_add, map_one, mulVec_smul, add_mulVec, one_mulVec, show matrixInProof_82 (t i) *ᵥ y = y from ty i, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero] at this)).symm
  have cp : ∀ l ∈ s, ∀ i T, Commute T (matrixInProof_6 a) → Commute T (matrixInProof_6 (e i)) → Commute (ofRealIdentity T) (P l * ofRealIdentity (matrixInProof_6 (e i))) := fun l h i T u v =>
    ((hs l h).1.mvPolynomialNeAeval (u.map ofRealIdentity)).mul_right (v.map ofRealIdentity)
  have ja := (commuteInProof_7 p (.refl _) (commuteElimCard p y).symm).symm
  obtain ⟨σ, k⟩ := mv l₀ h₀
  have V := valuationBound_4 (matrixInProof_12 ρ) (fun x y => ⟨_, (congrArg ofRealIdentity (elimCardIdentity p x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩) σ
    (fun k => by change (ofRealIdentity (elimCard_3 ρ _)).map σ = ofRealIdentity (elimCard_3 ρ _); rw [elimCardEqMatrix, matrixIdentity_621]) (id l h i) (id l h (i + 1))
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h)) ((tr i).trans (tr _).symm)) (j := ofRealIdentity (Jy ρ z y))
  simp only [k] at V
  obtain ⟨ε, e1, e2⟩ := mulEqSubmonoid (S := adjoinFiniteDimensional ρ z y) (fun _ ⟨⟨x, u⟩, v⟩ => ⟨v, fun t => ⟨⟨t • x, u ▸ map_smul _ t x⟩, v.smul_right t⟩⟩) (id l h i)
    (cp l h i _ ja (mulIdentity_28 i)) (by
      rw [← (valuationLtOne_3 l h i).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sq, show Jy ρ z y ^ 2 * _ = _ from (p.two i y hy (ty i)).1,
        map_neg, neg_mul]) (cp l h _ _ ja (mulIdentity_28 _)) fun B b => V (cp l₀ h₀ _ _ ja (mulIdentity_28 _)) (cp l₀ h₀ _ _ ja (mulIdentity_28 _)) (d i) (fun x => by
      obtain ⟨w, c, rfl, u, v⟩ := mulEqSubring p hy fderivEqAdd x
      exact ⟨w (i + 1), c, w i, by fin_cases i <;> simp <;> abel, cp l₀ h₀ _ _ (commuteElimCard p _) (u _), v.map ofRealIdentity,
        cp l₀ h₀ _ _ (commuteElimCard p _) (u _)⟩) B (Submonoid.closure_mono (Set.image_mono (Set.sep_subset _ _)) b)
  refine ⟨ε, e1, fun B b c => (e2 B b).imp fun v ⟨v0, v1, v2, v3⟩ => ⟨v0, ?_, ?_, v2, ?_⟩⟩
  · rw [← v1, mulVec_mulVec, ← mul_assoc, (hs l h).1.1, smul_mul_assoc, smul_mulVec]
  · rw [← v1, mulVec_mulVec, ← (valuationLtOne_3 l h i).eq, ← mul_assoc, eeImpl]
  · rwa [← (valuationLtOne_3 l h _).eq, ← mulVec_mulVec, mulVec_mulVec v, ← ((hs l h).1.mvPolynomialNeAeval c).eq, ← mulVec_mulVec, ← v1, mulVec_mulVec v,
      ← mul_assoc, (hs l h).1.mul (hs l h).1, v1] at v3
end PureShimura.FixedLocusForms.OperatorTraceMulCommTheory
