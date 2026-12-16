import P.PureShimuraVarieties.GeneralPosition.ElimZeroCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CastAddHomCompLeftTheory
open Matrix PureShimura.L
variable {D : Dt}

theorem mulIdentity_7 {n : ℕ} (A : FlipCondition n ℤ) (a : MatrixMvPolynomialCondition n ℤ) : isAdicCompleteIdeal (zeroLocusGt (A *ᵥ a)) = cardIdentity_2 A *ᵥ isAdicCompleteIdeal (zeroLocusGt a) := funext fun i => by
  simp [isAdicCompleteIdeal, zeroLocusGt, mulVec, dotProduct]
theorem cardIdentityIdentity (g : MatrixMvPolynomialCondition D.n ℤ) : cardIdentity_2 (ad D.L ℤ g) = ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt g)) := Matrix.ext fun i j => by
  simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    Int.cast_id, eq_intCast, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast]
theorem cardIdentityIdentity_12 (t : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ t = ∑ i, t i • cardIdentity_2 (ad D.L ℤ (Pi.single i 1)) := by
  rw [congrArg (ad D.L ℝ) (pi_eq_sum_univ' t), sumIdentity_2]
  exact Finset.sum_congr rfl fun i _ => by
    rw [matrixMapSmulEq, cardIdentityIdentity, singleIdentity_25]
    exact congrArg (t i • ad D.L ℝ ·) (funext fun j => by simp [isAdicCompleteIdeal, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])
theorem cardIdentityIdentity_5 {z : FlipCondition D.n ℤ} (h : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) (t : MatrixMvPolynomialCondition D.n ℝ) :
    cardIdentity_2 z * ad D.L ℝ t = ad D.L ℝ t * cardIdentity_2 z := by
  simp only [cardIdentityIdentity_12 t, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, h]
theorem matrixIdentity_191 {z : FlipCondition D.n ℝ} (h : ∀ t, z * ad D.L ℝ t = ad D.L ℝ t * z) (y : MatrixMvPolynomialCondition D.n ℝ) :
    zᵀ * matrixInProof_17 D.L y = matrixInProof_17 D.L y * z := by
  have e : ∀ t, ad D.L ℝ (z *ᵥ t) = z * ad D.L ℝ t := fun t => ext_iff_mulVec.2 fun w => by
    rw [mulVecDotProductEq, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq t, mulVec_neg]
  have k : zᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * z := mvPolynomialIdentity_4 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, traceIdentity, traceIdentity, e, e, h a, mul_assoc]
  simp only [matrixInProof_17, matrixInProof_21, two_smul]
  linear_combination (norm := noncomm_ring) -(2 * (isKillingDistinct D.L ℝ * (h y * ad D.L ℝ y + ad D.L ℝ y * h y))) -
    k * (1 + 2 * ad D.L ℝ y ^ 2)
theorem intermediateFieldEqTop_4 {x : MatrixMvPolynomialCondition D.n ℝ} (c : D.FiniteDimensionalStarCondition x) (I : Submodule ℤ (MatrixMvPolynomialCondition D.n ℤ)) (h1 : ∀ a, HdImpl D x (zeroLocusGt a) → a ∈ I)
    (h2 : ∀ g, ∀ a ∈ I, ad D.L ℤ g *ᵥ a ∈ I) (a : MatrixMvPolynomialCondition D.n ℤ) : ∃ t : ℤ, t ≠ 0 ∧ t • a ∈ I := by
  let ι : MatrixMvPolynomialCondition D.n ℤ →ₗ[ℤ] MatrixMvPolynomialCondition D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨V, hV⟩ : ∃ V : CoeffConstantZeroCondition D.n, V = Submodule.span ℚ (I.map ι : Set _) := ⟨_, rfl⟩
  have m : ∀ a ∈ I, zeroLocusGt a ∈ V := fun a k => hV ▸ Submodule.subset_span ⟨a, k, rfl⟩
  have smImpl : ∀ (r : ℚ) (w : MatrixMvPolynomialCondition D.n ℚ), isAdicCompleteIdeal (r • w) = (r : ℝ) • isAdicCompleteIdeal w := fun r w => funext fun i => Rat.cast_mul _ _
  have hd : ∀ w, HdImpl D x w → w ∈ V := fun w k => by
    obtain ⟨⟨d, d0⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w
    choose A e using e
    replace e : zeroLocusGt A = (d : ℚ) • w := funext fun i => (e i).trans (zsmul_eq_mul _ _)
    exact (V.smul_mem_iff (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))).1 (e ▸ m A (h1 A (by
      rw [HdImpl, e, smImpl, mulVec_smul, k, smul_zero])))
  have id : ∀ t, ∀ w ∈ V, ad D.L ℝ t *ᵥ isAdicCompleteIdeal w ∈ submoduleInProof_2 V := fun t w k => by
    rw [hV] at k
    induction k using Submodule.span_induction with
    | mem w k =>
      obtain ⟨a, k, rfl⟩ := k
      rw [cardIdentityIdentity_12, sum_mulVec]
      refine sum_mem fun i _ => ?_
      rw [smul_mulVec]
      exact (submoduleInProof_2 V).smul_mem _ ((congrArg (· ∈ submoduleInProof_2 V) (mulIdentity_7 _ a)).mp (submoduleMembership (m _ (h2 _ a k))))
    | zero => rw [show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
    | add v w _ _ a b => rw [addIdentity_26, mulVec_add]; exact add_mem a b
    | smul r w _ a => rw [smImpl, mulVec_smul]; exact (submoduleInProof_2 V).smul_mem _ a
  have M := subDep_2 c.1
  have x1 : x ∈ submoduleInProof_2 V := submoduleIff_2.2 (fun w k => hd w (submoduleEqZero_5 c.2 x M.2.2 _ (submoduleMembership k))) M.2.2
  have z : ∀ w, (∀ v ∈ V, w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ v = 0) → w = 0 := fun w k => funext fun j => Rat.cast_eq_zero.1 (congrFun
    (wEqZero_2 ⟨c.1, fun a _ b e => submoduleIff_8.1 (matrixIdentityMapNegEq_2 a b ▸ id _ b e), id x⟩ _ (submoduleMembership (hd w (wEqZero_2 (U := ⊤)
      ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩ _ yMemSubmodule fun t _ => by
        rw [vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, mulVec_neg, dotProduct_neg, neg_neg, valueEqZero_60 k _ (wMembership (id t) x x1)]))) (valueEqZero_60 k)) j)
  obtain ⟨b, b1Impl, b2Impl⟩ := subEqZero_6 V (fun w _ => z w) (zeroLocusGt a)
  rw [← sub_eq_zero.1 (z _ b2Impl), hV] at b1Impl
  obtain ⟨⟨t, t0⟩, e⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ b1Impl
  rw [Submodule.span_eq] at e
  obtain ⟨A, k, e⟩ := e
  exact ⟨t, nonZeroDivisors.ne_zero t0, (show A = t • a from funext fun i => Int.cast_injective (α := ℚ)
    ((congrFun e i).trans (congrFun (ι.map_smul t a) i).symm)) ▸ k⟩

theorem evalIff_19 (f3Impl : hscalarImpl) (m0 : modelInProof_2) (prodEqZero : SubgroupZModCondition) (pc : submoduleInProof_14) (subgroupZMod_3 : SubringSubmoduleConditionCondition) (lieClosure : F.LieClosureCondition) : ExpSymSubgroupCondition := by
  intro D C σ y y' u h z hz N p
  have hMulVecMulVec : ∀ σ x x' v a, C.SrcTgtCoreConditionToRData σ x x' v → HdImpl D x (zeroLocusGt a) → ∃ a', HdImpl D x' (zeroLocusGt a') ∧
      ∀ N, 0 < N → idealEqTop N (v N) *ᵥ evalIff_4 N a = evalIff_4 N a' := fun σ x x' v a k H => by
    obtain ⟨v', w, -⟩ := (m0 D (linExpSym C) σ x x' v k).1
    obtain ⟨a', H', l⟩ := subgroupZMod_3 D (linExpSym C) σ x x' v _ (pc D D C C) k H
    obtain ⟨a', rfl, e⟩ := ((prodEqZero D v v' w).1 _ _ l).2.2.2.2.2 a rfl
    exact ⟨a', H', fun N p => evalIffIdentity_17.symm.trans (subIffEvalIff.1 (e N p))⟩
  obtain ⟨x, -, c⟩ := closure_nonempty_iff.1 ⟨y, (lieClosure D).2.2 ⊤ y ⟨(C.wf _ _ _ _ h).1, fun _ _ _ _ => trivial, yMemSubmodule⟩⟩
  have q : 0 < 3 * N := by omega
  obtain ⟨x', v, k, e⟩ := (linExpSym C).tot _ σ y y' u q (dvd_mul_right _ _) h x c.1
  obtain ⟨v', w, k', -⟩ := (m0 D (linExpSym C) σ x x' v k).1
  have i1Impl := fun N p => subalgebraIffIdeal.1 (w.inv N p).1
  have i2Impl := fun N p => subalgebraIffIdeal.1 (w.inv N p).2
  simp only [map_mul, map_one] at i1Impl i2Impl
  have st : ∀ z ∈ {z : FlipCondition D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, (cardIdentity_2 z)ᵀ * matrixInProof_17 D.L x = matrixInProof_17 D.L x * cardIdentity_2 z ∧
      ∃ z' ∈ {z : FlipCondition D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, ElimZeroCondition v' z z' := fun z hz => by
    have cm : ∀ N, 0 < N → ∀ g, idealEqTop N (v' N * z * v N) * idealEqTop N (ad D.L ℤ g) = idealEqTop N (ad D.L ℤ g) * idealEqTop N (v' N * z * v N) :=
      fun N p g => by
        have a := subalgebraIffIdeal.1 (w.colIdentity N p g).1
        have b := congrArg (idealEqTop N) (hz (v N *ᵥ g))
        have j1Impl := i1Impl N p
        have j2Impl := i2Impl N p
        simp only [map_mul] at a b ⊢
        generalize idealEqTop N (v N) = V, idealEqTop N (v' N) = V', idealEqTop N z = Z, idealEqTop N (ad D.L ℤ g) = G,
          idealEqTop N (ad D.L ℤ (v N *ᵥ g)) = G' at a b j1Impl j2Impl ⊢
        linear_combination (norm := noncomm_ring) V' * Z * a + V' * b * V - V' * G' * j2Impl * Z * V - V' * a * V' * Z * V +
          j1Impl * G * V' * Z * V
    let I : Submodule ℤ (MatrixMvPolynomialCondition D.n ℤ) := AddSubgroup.toIntSubmodule
      { carrier := {a | ∃ b, ∀ N, 0 < N → idealEqTop N (v' N * z * v N) *ᵥ evalIff_4 N a = evalIff_4 N b}
        add_mem' := fun ⟨a, s⟩ ⟨b, t⟩ => ⟨a + b, fun N p => by rw [map_add, map_add, mulVec_add, s N p, t N p]⟩
        zero_mem' := ⟨0, fun N p => by rw [map_zero, mulVec_zero]⟩
        neg_mem' := fun ⟨a, s⟩ => ⟨-a, fun N p => by rw [map_neg, map_neg, mulVec_neg, s N p]⟩ }
    have s : ∀ i j, ∃ c, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ (v' N * z * v N) i j - c := fun i j => by
      obtain ⟨t, t0, b, hb⟩ := intermediateFieldEqTop_4 c I (fun a H => by
        obtain ⟨a', H', s⟩ := hMulVecMulVec _ _ _ _ a k H
        obtain ⟨b, -, t⟩ := hMulVecMulVec _ _ _ _ (z *ᵥ a') k' (by
          rw [HdImpl, mulIdentity_7, mulVec_mulVec, ← cardIdentityIdentity_5 hz, ← mulVec_mulVec, H', mulVec_zero])
        exact ⟨b, fun N p => by rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, s N p, ← t N p, evalIffIdentity_17]⟩)
        (fun g a ⟨b, s⟩ => ⟨ad D.L ℤ g *ᵥ b, fun N p => by
          rw [evalIffIdentity_17, evalIffIdentity_17, mulVec_mulVec, cm N p, ← mulVec_mulVec, s N p]⟩) (Pi.single j 1)
      exact (inrBound (f := fun N => (v' N * z * v N) i j) (c := b i) (fun N N' p d => (subalgebraIffIdeal.2 (by
        simp only [map_mul, subalgebraIffIdeal.1 (w.zModIdentity N N' p d).1, subalgebraIffIdeal.1 (w.zModIdentity N N' p d).2]) :
          expSym N (v' N * z * v N) (v' N' * z * v N')) i j) t0 fun N p => by
            have := subIffEvalIff.2 (evalIffIdentity_17.trans (hb N p)) i
            rwa [mulVec_smul, mulVec_single_one] at this).imp fun _ => And.right
    choose z' s using s
    replace s : ∀ N, 0 < N → idealEqTop N (v' N * z * v N) = idealEqTop N (of z') := fun N p => subalgebraIffIdeal.1 fun i j => s i j N p
    exact ⟨matrixIdentity_191 (cardIdentityIdentity_5 hz) x, of z', fun g => aEqB_77 fun N p => by rw [map_mul, map_mul, ← s N p, cm N p],
      fun N p => by rw [← s N p, map_mul, map_mul, mul_assoc _ (idealEqTop N (v N)), i2Impl N p, mul_one]⟩
  obtain ⟨z', -, r⟩ := (st z hz).2
  obtain rfl := intermediateFieldAdjoinSimpleLeIffEq f3Impl (matrixPosDef (connectedComponentIn_subset _ _ c.1)) (fun N N' p d => (w.zModIdentity N N' p d).2)
    (fun N p => (w.inv N p).1) (C.wf _ _ _ _ k').2.2.1 _ st z hz z' r
  have d := dvd_mul_left N 3
  rw [subalgebraIffIdeal, map_mul, map_mul, subalgebraIffIdeal.1 ((C.wf _ _ _ _ h).2.2.2.1 N _ q d),
    ← subalgebraIffIdeal.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (e i j), ← subalgebraIffIdeal.1 (w.zModIdentity N _ q d).1]
  linear_combination (norm := noncomm_ring) i2Impl N p * idealEqTop N z' * idealEqTop N (v N) - idealEqTop N (v N) * r N p * idealEqTop N (v N) -
    idealEqTop N (v N) * idealEqTop N z' * i1Impl N p

end PureShimura.AdelicGaloisAction.CastAddHomCompLeftTheory
