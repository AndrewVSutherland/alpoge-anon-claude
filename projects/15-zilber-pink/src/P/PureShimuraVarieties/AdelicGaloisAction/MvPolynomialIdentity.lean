import P.PureShimuraVarieties.AdelicGaloisAction.TransposeMulEquivFun
import P.PureShimuraVarieties.AdelicGaloisAction.PtsMatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n m r : ℕ} {L : LieLattice n} {L' : LieLattice m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : MatrixMvPolynomialCondition m ℝ}

theorem xEqZero_20 (h : J ∈ pts L') {x : MatrixMvPolynomialCondition m ℂ} (z : ∀ y, B L' x y = 0) : x = 0 :=
  xEqZero_2 h (ext_iff_mulVec.2 fun y => (z y).trans (zero_mulVec y).symm)
theorem continuousLinearMapProj (h : J ∈ pts L') (P : IntermediateFieldMatrixSubmoduleData L' J E' A ⊤) (t : ConstVarSaturationData L' E A P.e P.f P.c) (cm : FiniteDimensionalStarCondition E) : ∃ π : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ,
    (∀ x, π x ∈ submoduleInProof_24 L' P.e P.f) ∧ (∀ w ∈ submoduleInProof_24 L' P.e P.f, π w = w) ∧ (∀ x y, B L' (π x) (π y) = B L' x (π y)) ∧
      (∀ x y, π (B L' x y) = B L' (π x) (π y)) ∧ ∀ σ, valuationSubringInProof E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x) := by
  have i : ∀ x, ∀ w ∈ submoduleInProof_24 L' P.e P.f, B L' x w ∈ submoduleInProof_24 L' P.e P.f := fun x w => colLeSpan P (toCMemIntegralBound.2 fun _ => trivial)
  choose u u1 primrecGtUnpair using fun j => mulEqSubring h (fun _ => t.submoduleMembership_60) (i _) lieSub_3 (i (Pi.single j 1))
  obtain ⟨π, p1, p2⟩ : ∃ π : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ, (∀ x, π x ∈ submoduleInProof_24 L' P.e P.f) ∧ ∀ x, ∀ w ∈ submoduleInProof_24 L' P.e P.f, B L' (π x) w = B L' x w :=
    ⟨Fintype.linearCombination ℂ u, fun x => show ∑ j, x j • u j ∈ _ from sum_mem fun j _ => Submodule.smul_mem _ _ (u1 j), fun x w a => LinearMap.congr_fun
      (f := (B L').flip w ∘ₗ Fintype.linearCombination ℂ u) (g := (B L').flip w) ((Pi.basisFun ℂ _).ext fun j => by
        have := primrecGtUnpair j w a
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
        simpa using this.symm) x⟩
  have ch : ∀ x, ∀ v ∈ submoduleInProof_24 L' P.e P.f, (∀ w ∈ submoduleInProof_24 L' P.e P.f, B L' v w = B L' x w) → π x = v := fun x v a b =>
    sub_eq_zero.1 (xEqZero_20 h fun y => by
      rw [evalEqCoeff_2, ← p2 y _ (sub_mem (p1 x) a), evalEqCoeff_2, map_sub, LinearMap.sub_apply, p2 x _ (p1 y), b _ (p1 y), sub_self, neg_neg])
  refine ⟨π, p1, fun w a => ch w w a fun _ _ => rfl, fun x y => p2 x _ (p1 y), fun x y => ch _ _ (i _ _ (p1 y)) fun w a => ?_,
    fun σ p x => ch _ _ (t.submoduleMembership_20 cm p (p1 x)) fun w a => ?_⟩
  · rw [eq_sub_of_add_eq (evalInProof x y w).symm, eq_sub_of_add_eq (evalInProof (π x) (π y) w).symm, p2 x w a, p2 y w a, p2 x _ (i y w a),
      p2 y _ (i x w a)]
  · rw [← xIdentity_8 σ w, ← mulVecDotProductEq_2, ← mulVecDotProductEq_2, p2 _ _ (t.submoduleMembership_20 cm (fun u v w => σ.symm_apply_eq.2 (p u v w).symm) a)]

theorem traceLeCard {Θ : Matrix (Fin m) (Fin n) ℂ} {Ω : FlipCondition n ℤ} {θ : ℂ} (h : ∀ x, Θ *ᵥ matrixInProof_49 Ω *ᵥ x = θ • Θ *ᵥ x) (hEMembership_2 : θ ∈ E)
    (s : Finset ℂ) (a : ∀ z ∈ s, z ∈ E) : ∃ Q : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ, (∀ v, subalgebraInProof E v → subalgebraInProof E (Q v)) ∧
      ∀ (σ : valuationSubringArithmeticAction) v, Θ *ᵥ S σ (Q v) = (∏ z ∈ s, (θ - σ z) / (σ θ - σ z)) • Θ *ᵥ S σ v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.id, fun _ => id, by simp⟩
  | insert z s d ih =>
    obtain ⟨Q, q1Impl, q2Impl⟩ := ih fun y b => a y (Finset.mem_insert_of_mem b)
    have b := a z (Finset.mem_insert_self _ _)
    refine ⟨(θ - z)⁻¹ • ((matrixInProof_49 Ω).mulVecLin ∘ₗ Q + -z • Q), fun v c => (((q1Impl v c).matrixInProof_49 Ω).add ((q1Impl v c).smul (neg_mem b))).smul
      (inv_mem (sub_mem hEMembership_2 b)), fun σ v => ?_⟩
    change Θ *ᵥ S σ ((θ - z)⁻¹ • (matrixInProof_49 Ω *ᵥ Q v + -z • Q v)) = _
    rw [mapMulMulVecEq, map_add, mapMulMulVecEq, matrixIdentity_326, mulVec_smul, mulVec_add, mulVec_smul, h, q2Impl, Finset.prod_insert d, map_inv₀, map_sub, map_neg,
      div_eq_mul_inv (θ - σ z)]
    module

theorem hcoordEachSubmodule_2 (π : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ) {θ : ℂ} (i : IsIntegral ℤ θ) {Λ : Submodule ℤ (MatrixMvPolynomialCondition m ℂ)}
    (le : ∀ N : AddSubgroup (MatrixMvPolynomialCondition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (adjoinEqA x) ∈ N) → ∀ v ∈ Λ, v ∈ N) : Λ.FG := by
  obtain ⟨F, hcoordEach, NumberFieldLamCondition⟩ : ∃ F : Fin m → Submodule ℤ (MatrixMvPolynomialCondition m ℂ), (∀ j, (F j).FG) ∧ ∀ j, ∀ a ∈ Algebra.adjoin ℤ {θ},
      a • π (Pi.single j 1) ∈ F j := ⟨_, fun j => i.fg_adjoin_singleton.map
    ((LinearMap.toSpanSingleton ℂ _ (π (Pi.single j 1))).restrictScalars ℤ), fun j a u => ⟨a, u, rfl⟩⟩
  refine isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ (Submodule.fg_iSup F hcoordEach)) Λ fun v u =>
    (le (iSup F).toAddSubgroup (fun k x => ?_) v u :)
  rw [pi_eq_sum_univ' (adjoinEqA x), map_sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_smul]
  exact Submodule.mem_iSup_of_mem j (NumberFieldLamCondition j _ (mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton ℤ θ) k) (intCast_mem _ (x j))))
theorem factorialBound {π : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) :
    ∃ (n : ℕ) (L : LieLattice n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : FlipCondition n ℤ),
      (Function.Injective fun x => Θ *ᵥ adjoinEqA x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ matrixInProof_49 φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ matrixInProof_49 Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (MatrixMvPolynomialCondition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (adjoinEqA x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  obtain ⟨Λ, le, g⟩ : ∃ Λ : Submodule ℤ (MatrixMvPolynomialCondition m ℂ), (∀ N : AddSubgroup (MatrixMvPolynomialCondition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (adjoinEqA x) ∈ N) →
      ∀ v ∈ Λ, v ∈ N) ∧ ∀ (k : ℕ) x, θ ^ k • π (adjoinEqA x) ∈ Λ := by
    refine ⟨.span ℤ (Set.range fun q : ℕ × MatrixMvPolynomialCondition m ℤ => θ ^ q.1 • π (adjoinEqA q.2)), fun N a v u => ?_,
      fun k x => Submodule.subset_span ⟨(k, x), rfl⟩⟩
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨q, rfl⟩ := b; exact a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have cl : ∀ ψ : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (adjoinEqA x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have fg := hcoordEachSubmodule_2 π i le
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (adjoinEqA x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← mulVecDotProductEq_8]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨n, L, Θ, a, b, c⟩ := weierstrassPIdentity (L' := L') fg fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (singleIdentity_12 j)⟩
  obtain ⟨φ, hφ⟩ := algebraMapLeMul π fun j => (b _).1 (by simpa only [pow_zero, one_smul, singleIdentity_12] using g 0 (Pi.single j 1))
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ := algebraMapLeMul (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨n, L, Θ, φ, Ω, a, c, hφ, mvPowerSeriesPderiv, fun N e j => le N e _ (d j)⟩

theorem mvPolynomialIdentity_4 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) : Top.PtsMatrixCondition_2 := fun m L' J h E' r A P E _ cm le => by
  classical
  have t : ConstVarSaturationData L' E A P.e P.f P.c := { triImpl P with toSubmoduleInProof_2 := fun i k => le ((triImpl P).toSubmoduleInProof_2 i k), memSupportIffCoeffSum := fun i k => le ((triImpl P).memSupportIffCoeffSum i k) }
  obtain ⟨π, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := continuousLinearMapProj h P t cm
  obtain ⟨θ, hEMembership_2, valueNeZero_6, hStarIdentity, valuationSubringInProof_117, T, T1, T2Impl⟩ := mvPolynomialIffValuation cm
  obtain ⟨n, L, Θ, φ, Ω, inj, hm, hφ, mvPowerSeriesPderiv, ind⟩ := factorialBound primrecGtPair valueNeZero_6
  have ex : ∀ u v, (∀ σ, Θ *ᵥ S σ u = Θ *ᵥ S σ v) → u = v := fun u v a =>
    sub_eq_zero.1 (algebraMapIdentity_4 a2 inj _ fun σ => by rw [map_sub, mulVec_sub, a, sub_self])
  have valueNeZero_15 := algebraMapIdentity_4 a2 inj
  have hFinitePlaceIdentity_8 : ∀ v, π (Θ *ᵥ v) = Θ *ᵥ v := fun v => p2 _
    (wMembership_3 (ind (submoduleInProof_24 L' P.e P.f).toAddSubgroup fun k x => Submodule.smul_mem _ _ (p1 _)) v)
  have fx : ∀ σ : valuationSubringArithmeticAction, σ θ = θ → ∀ i j, σ (Θ i j) = Θ i j := fun σ a i j => by
    have := ind ((S σ).toAddMonoidHom.eqLocus (.id _)) (fun k x => show S σ _ = θ ^ k • π (adjoinEqA x) by
      rw [mapMulMulVecEq, map_pow, a, ← primrecGt σ (valuationSubringInProof_117 _ _ a), mapIntCastMapRatCastEq]) j
    rw [mulVec_single_one] at this
    exact congrFun this i
  have fx' : ∀ σ : valuationSubringArithmeticAction, σ θ = θ → ∀ v, S σ (Θ *ᵥ v) = Θ *ᵥ S σ v := fun σ a v =>
    (mulVecDotProductEq_5 σ v Θ).trans (congrArg (· *ᵥ _) (Matrix.ext (fx σ a)))
  have pl : ∀ σ ρ : valuationSubringArithmeticAction, σ θ = ρ θ → ∀ i j, σ (Θ i j) = ρ (Θ i j) := fun σ ρ a i j =>
    ρ.symm_apply_eq.1 (fx (σ.trans ρ.symm) (ρ.symm_apply_eq.2 a) i j)
  have subtypeMkInProof : ∀ σ x, Θ *ᵥ S σ (matrixInProof_49 φ *ᵥ x) = π (S σ x) := fun σ x => by rw [matrixIdentity_326, hφ]
  have arithmeticConstantTuple : ∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y) := fun σ x y => by rw [mulVecDotProductEq_2, hm]
  have hJBound_3 : ∀ σ x y, Θ *ᵥ S σ (B L (matrixInProof_49 φ *ᵥ x) y) = B L' (S σ x) (Θ *ᵥ S σ y) := fun σ x y => by
    rw [arithmeticConstantTuple, subtypeMkInProof, ← hFinitePlaceIdentity_8, p3Impl]
  obtain ⟨ι, complexInProof_18, ι2⟩ : ∃ ι : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ, (∀ x, subalgebraInProof E x → subalgebraInProof E (ι x)) ∧
      ∀ (σ : valuationSubringArithmeticAction) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0 := by
    obtain ⟨Q, q1Impl, q2Impl⟩ := traceLeCard mvPowerSeriesPderiv hEMembership_2 ((T.image fun τ => τ θ).erase θ) fun z a => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase a)
      exact (cm.2.2 τ θ hEMembership_2).1
    refine ⟨Q ∘ₗ (matrixInProof_49 φ).mulVecLin, fun x a => q1Impl _ (a.matrixInProof_49 φ), fun σ x => (q2Impl σ (matrixInProof_49 φ *ᵥ x)).trans ?_⟩
    rw [subtypeMkInProof]
    split_ifs with a
    · rw [Finset.prod_eq_one fun z b => by
        rw [a]; exact div_self (sub_ne_zero.2 (a.symm.trans_ne (σ.injective.ne (Finset.ne_of_mem_erase b).symm))), one_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun b => a (σ.symm_apply_eq.1 b).symm, Finset.mem_image.2 (T1 σ.symm)⟩)
        (by simp), zero_smul]
  have ιB : ∀ x y, ι (B L' x y) = B L (ι x) (ι y) := fun x y => ex _ _ fun σ => by
    rw [arithmeticConstantTuple, ι2, ι2, ι2]
    split_ifs
    exacts [by rw [mulVecDotProductEq_2, primrecGtPair], by simp]
  have t' : ConstVarSaturationData L E A (ι ∘ P.e) (ι ∘ P.f) P.c := ⟨t.two, fun i z => t.e0 i (by
      have := ι2 (.refl ℂ) (P.e i)
      rw [show ι _ = 0 from z, map_zero, mulVec_zero, if_pos (RingEquiv.refl_apply _ θ)] at this
      exact (this.trans (p2 _ (submoduleMembership_5 i))).symm), fun i => complexInProof_18 _ (t.toSubmoduleInProof_2 i), fun i => complexInProof_18 _ (t.memSupportIffCoeffSum i), fun i => ex _ _ fun σ => by
      simp only [Function.comp, ← map_smul, ← t.starIdentity_2, symmApplyApplyApplySymmApplyEq, ι2, RingEquiv.trans_apply, polynomialMemIdeal, hStarIdentity],
    fun i j => by simp only [Function.comp, ← ιB, t.he, map_smul], fun i j d => by simp only [Function.comp, ← ιB, t.efImpl i j d, map_zero]⟩
  have F : ∀ σ, ¬ valuationSubringInProof E σ (.refl ℂ) → ∀ x y, B L (S σ (ι x)) (ι y) = 0 := fun σ p x y => valueNeZero_15 _ fun ρ => by
    rw [arithmeticConstantTuple, symmApplyApplyApplySymmApplyEq, ι2, ι2]
    split_ifs with a b
    exacts [(p (valuationSubringInProof_117 _ _ (ρ.injective (a.trans b.symm)))).elim, map_zero _, by simp, by simp]
  have subalgebraPowerSeries : ∀ (σ : valuationSubringArithmeticAction) v, Θ.map σ *ᵥ v = S σ (Θ *ᵥ S σ.symm v) := fun σ v => by rw [mulVecDotProductEq_5, xIdentity_8]
  refine ⟨n, L, φ, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, jMemPts T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans cjImpl) σ ((cm.2.2 σ θ hEMembership_2).2.symm.trans (congrArg σ hStarIdentity))) (fun σ x y => by rw [subalgebraPowerSeries, subalgebraPowerSeries, subalgebraPowerSeries, arithmeticConstantTuple, mulVecDotProductEq_2])
    (fun σ y => by rw [subalgebraPowerSeries, subalgebraPowerSeries, comapIdentityEqMatrix_2, hJBound_3, mulVecDotProductEq_2, xIdentity_8 σ (comapIdentity J)]) (fun x a => valueNeZero_15 x fun ρ => ?_) fun x a => valueNeZero_15 x fun σ => xEqZero_20 h fun y => ?_,
    ?_, t'.mk' cm P.aevalIff_3 (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
      fun W s a v _ => ?_⟩
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ.mulVecLin).2 fun x (z : φ *ᵥ x = 0) => ?_)).trans
      (Module.finrank_fin_fun ℤ)
    have a : π (adjoinEqA x) = 0 := by
      rw [← hφ, ← mulIdentity_14, z, show adjoinEqA 0 = (0 : MatrixMvPolynomialCondition n ℂ) from funext fun _ => Int.cast_zero, mulVec_zero]
    have b := xEqZero_20 h fun y => (gen P (aevalEqPolynomial (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) submoduleMembership_18
      (adjoinEqA x)) (fun σ i => ⟨trivial, show B L' (adjoinEqA x) (S σ (P.e i)) = 0 by
        rw [← mapIntCastMapRatCastEq σ x, ← mulVecDotProductEq_2, ← p2 _ (submoduleMembership_5 i), ← p3Impl, a, map_zero, LinearMap.zero_apply, map_zero]⟩) (toCMemIntegralBound.2 fun _ => trivial : y ∈ integralBound ⊤)).2
    exact funext fun i => Int.cast_eq_zero.1 (congrFun b i)
  · simp only [← mulVec_mulVec, mulVecDotProductEq_8, mulIdentity_14 φ, hm, hφ, primrecGtPair]
  · obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have := a σ b
    rw [show Θ.map σ = Θ.map ρ.symm from Matrix.ext (pl _ _ c), subalgebraPowerSeries] at this
    exact by_contra fun d => valueNeZero_22 d this
  · rw [evalEqCoeff_2, ← xIdentity_8 σ y, ← hJBound_3, evalEqCoeff_2, a, neg_zero, map_zero, mulVec_zero, neg_zero]
  · have c : ∀ z, Commute (Ω.map (Int.cast : ℤ → ℚ)) (ad L ℚ z) := fun z => ext_iff_mulVec.2 fun y => injectiveInProof_12 (ex _ _ fun σ => by
      simp only [← mulVec_mulVec, mulVecDotProductEq_4, castEqMatrix, matrixIdentity_326, mvPowerSeriesPderiv, arithmeticConstantTuple, map_smul])
    rw [← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, y1Impl, y2⟩ := ind (AddSubgroup.map (AddMonoidHom.mk' (fun y => Θ *ᵥ idealEqFinrank y) fun x y =>
      (congrArg _ (funext fun _ => Rat.cast_add _ _)).trans (mulVec_add _ _ _)) (Submodule.span ℚ _).toAddSubgroup) (fun k x =>
      ⟨_, Submodule.subset_span (s := {v | ∃ (ω : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
        v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ⟨_, zeroLocusGt x, fun z => (c z).pow_left k, rfl⟩, show Θ *ᵥ idealEqFinrank _ = _ by
        induction k with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, castEqMatrix, hφ]; exact congrArg π (funext fun _ => Rat.cast_intCast _)
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, castEqMatrix, mvPowerSeriesPderiv, ih, pow_succ', mul_smul]⟩) j
    rwa [Pi.basisFun_apply, ← injectiveInProof_12 (ex _ _ fun σ => by rw [mapRatCastMatrixEq, mapRatCastMatrixEq, singleIdentity_4]; exact y2 : idealEqFinrank y = idealEqFinrank (Pi.single j 1))]
  · rw [comapIdentityEqMatrix_2, hJBound_3, mapMulMulVecEq, mulVec_smul, symmApplyApplyApplySymmApplyEq, Function.comp, ι2]
    split_ifs
    exacts [by rw [← p3Impl, ← primrecGtPair, ← symmApplyApplyApplySymmApplyEq, ← mulVecDotProductEq_2, torsionPoints, mapMulMulVecEq, map_smul], by simp]
  · rw [ex v (∑ τ ∈ T, S τ (ι (Θ *ᵥ S τ.symm v))) fun ρ => ?_]
    · exact sum_mem fun τ _ => a τ _ (powBoundInProof_71 (lieSub_6 ιB lieSub_3) (fun i => ⟨submoduleMembership_5 i, submoduleMembership_9 i⟩) (Set.mem_of_eq_of_mem (hFinitePlaceIdentity_8 _).symm (p1 _)))
    obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have d : (σ.trans ρ) θ = θ := ρ.eq_symm_apply.1 c
    rw [map_sum, mulVec_sum, Finset.sum_eq_single_of_mem σ b fun τ u w => by
      rw [symmApplyApplyApplySymmApplyEq, ι2, if_neg fun e => w (T2Impl τ u σ b (ρ.injective (e.trans d.symm)))], symmApplyApplyApplySymmApplyEq, ι2, if_pos d, fx' _ d, hFinitePlaceIdentity_8, ← symmApplyApplyApplySymmApplyEq, xIdentity_8]

end PureShimura.LT.A
