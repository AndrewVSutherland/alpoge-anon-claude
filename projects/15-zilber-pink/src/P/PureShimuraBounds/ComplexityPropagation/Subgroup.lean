import P.PureShimuraVarieties.AdelicGaloisAction.MvPolynomialIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n m r : ℕ} {L : LieLattice n} {L' : LieLattice m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : MatrixMvPolynomialCondition m ℝ}
theorem fullIdentity_3 {e f : Fin r → MatrixMvPolynomialCondition n ℂ} {c : Fin r → ℂ} (t : ConstVarSaturationData L E A e f c) (cm : FiniteDimensionalStarCondition E) (aevalIff_3 : TwoNegPosLieSubalgebraData A ∧ 0 < r) (F : BaseBaseInjAckData L E e f) {J : MatrixMvPolynomialCondition n ℝ} {μ : valuationSubringArithmeticAction → Fin r → ℤ}
    (h : ∀ σ i, B L (comapIdentity J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ submoduleInProof_24 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : IntermediateFieldMatrixSubmoduleData L J E A ⊤, P.FullImpl ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have evalEqSuccAbove : ∀ x, x ∈ integralBound (⊤ : CoeffConstantZeroCondition n) := fun x => toCMemIntegralBound.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, aevalIff_3, fun i => ⟨t.e0 i, fun k => ⟨t.toSubmoduleInProof_2 i k, t.memSupportIffCoeffSum i k⟩, t.starIdentity_2 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.efImpl i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => evalEqSuccAbove _, fun _ _ => evalEqSuccAbove _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => wMembership_8 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.SubringMonoCondition]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w1Impl w2Impl σ i j => (F σ).elim
    (fun p => powBoundInProof_71 w1Impl w2Impl (submoduleMembership_11 (t.submoduleMembership_20 cm p (submoduleMembership_5 i)) (submoduleMembership_5 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : valuationSubringInProof E σ (.refl ℂ)
  · rcases valuationSubringInProof.starIdentity cm p.symm with k | k
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).congr k]; exact t.prodMemF i j
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).conj k, show S cjImpl (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvPolynomialPolynomial_2 i, map_neg, LinearMap.neg_apply, t.prodMemF, neg_zero]
  · exact t.mvPolynomialNeAeval F p (submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_9 i)) (submoduleMembership_11 (submoduleMembership_5 j) (submoduleMembership_9 j))
theorem injectiveIdentity_20 {Λ : Submodule ℤ (MatrixMvPolynomialCondition m ℂ)} (b : Module.Basis (Fin n) ℤ Λ) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (L : LieLattice n) (Θ : Matrix (Fin m) (Fin n) ℂ), (∀ i j, Θ i j = (b j).1 i) ∧ (Function.Injective fun x => Θ *ᵥ adjoinEqA x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ adjoinEqA x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ adjoinEqA x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, adjoinEqA, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ adjoinEqA x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ adjoinEqA x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → FlipCondition n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * matrixInProof_49 (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have smImpl : ∀ x : MatrixMvPolynomialCondition n ℂ, Θ * ∑ i, x i • matrixInProof_49 (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [sumIdentity_2, matrixMapSmulEq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : FlipCondition n ℤ, Θ * matrixInProof_49 M = Θ * matrixInProof_49 N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, fun _ _ => rfl, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ adjoinEqA (w i j) = Θ *ᵥ adjoinEqA (-w j i) by
      rw [show adjoinEqA (-w j i) = -adjoinEqA (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, evalEqCoeff_2])) k
  · rw [show matrixInProof_49 (∑ k, c i k j • c k) = ∑ k, adjoinEqA (w i j) k • matrixInProof_49 (c k) from Matrix.ext fun p q => by
      simp only [matrixInProof_49, adjoinEqA, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show matrixInProof_49 (c i * c j - c j * c i) = matrixInProof_49 (c i) * matrixInProof_49 (c j) - matrixInProof_49 (c j) * matrixInProof_49 (c i) from
      Matrix.ext fun p q => by simp [matrixInProof_49, mul_apply], smImpl, hw, fderivIdentityEvalEq, mulIdentity_3, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec y, mulVec_mulVec y, ← smImpl]; rfl
def subgroupInProof_3 (π : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ) (θ : ℂ) (N : ℕ) : Set (MatrixMvPolynomialCondition m ℂ) := {v | ∃ k ≤ N, ∃ j, v = θ ^ k • π (Pi.single j 1)}
theorem injectiveMemN {π : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) {N : ℕ}
    (l : (minpoly ℤ θ).natDegree ≤ N) (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (subgroupInProof_3 π θ N))) :
    ∃ (L : LieLattice n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : FlipCondition n ℤ), (∀ i j, Θ i j = (β j).1 i) ∧
      (Function.Injective fun x => Θ *ᵥ adjoinEqA x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ matrixInProof_49 φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ matrixInProof_49 Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (MatrixMvPolynomialCondition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (adjoinEqA x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  have le : ∀ M : AddSubgroup (MatrixMvPolynomialCondition m ℂ), (∀ (k : ℕ) x, θ ^ k • π (adjoinEqA x) ∈ M) → ∀ v ∈ Submodule.span ℤ (subgroupInProof_3 π θ N), v ∈ M := fun M a v u => by
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨k, -, j, rfl⟩ := b; exact singleIdentity_12 j ▸ a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have g : ∀ (k : ℕ) x, θ ^ k • π (adjoinEqA x) ∈ Submodule.span ℤ (subgroupInProof_3 π θ N) := fun k x => by
    rw [pi_eq_sum_univ' (adjoinEqA x), map_sum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, smul_comm, adjoinEqA, Int.cast_smul_eq_zsmul, ← Polynomial.aeval_X_pow (R := ℤ), ← minpoly.aeval_modByMonic_minpoly,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le _ (minpoly.monic i)).trans l)), Finset.sum_smul]
    refine zsmul_mem (sum_mem fun t u => ?_) _
    rw [smul_assoc]
    exact zsmul_mem (Submodule.subset_span (s := subgroupInProof_3 π θ N) ⟨t, Finset.mem_range_succ_iff.1 u, j, rfl⟩) _
  generalize Submodule.span ℤ (subgroupInProof_3 π θ N) = Λ at β le g
  have cl : ∀ ψ : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (adjoinEqA x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (adjoinEqA x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← mulVecDotProductEq_8]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨L, Θ, z, a, b, c⟩ := injectiveIdentity_20 (L' := L') β fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (singleIdentity_12 j)⟩
  obtain ⟨φ, hφ⟩ := algebraMapLeMul π fun j => (b _).1 (by simpa only [pow_zero, one_smul, singleIdentity_12] using g 0 (Pi.single j 1))
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ := algebraMapLeMul (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨L, Θ, φ, Ω, z, a, c, hφ, mvPowerSeriesPderiv, fun N e j => le N e _ (d j)⟩
open scoped Classical in
theorem existsMatrixMatrix_2 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (h : J ∈ pts L') (P : IntermediateFieldMatrixSubmoduleData L' J E' A ⊤) (cm : FiniteDimensionalStarCondition E) (t : ConstVarSaturationData L' E A P.e P.f P.c) {π : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ}
    (p1 : ∀ x, π x ∈ submoduleInProof_24 L' P.e P.f) (p2 : ∀ w ∈ submoduleInProof_24 L' P.e P.f, π w = w) (p3Impl : ∀ x y, B L' (π x) (π y) = B L' x (π y))
    (primrecGtPair : ∀ x y, π (B L' x y) = B L' (π x) (π y)) (primrecGt : ∀ σ, valuationSubringInProof E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x)) {θ : ℂ} (hEMembership_2 : θ ∈ E)
    (valueNeZero_6 : IsIntegral ℤ θ) (hStarIdentity : star θ = θ) (valuationSubringInProof_117 : ∀ σ ρ : valuationSubringArithmeticAction, σ θ = ρ θ → valuationSubringInProof E σ ρ) {T : Finset valuationSubringArithmeticAction} (T1 : ∀ ρ : valuationSubringArithmeticAction, ∃ σ ∈ T, σ θ = ρ θ)
    (T2Impl : ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ) {N : ℕ} (l : (minpoly ℤ θ).natDegree ≤ N)
    (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (subgroupInProof_3 π θ N))) :
    ∃ (L : LieLattice n) (φ : Matrix (Fin n) (Fin m) ℤ) (Θ : Matrix (Fin m) (Fin n) ℂ) (ι : MatrixMvPolynomialCondition m ℂ → MatrixMvPolynomialCondition n ℂ), ((∀ i j, Θ i j = (β j).1 i) ∧
      (∀ v, (∀ σ, Θ *ᵥ S σ v = 0) → v = 0) ∧ (∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y)) ∧
      (∀ σ x, Θ *ᵥ S σ (matrixInProof_49 φ *ᵥ x) = π (S σ x)) ∧ ∀ (σ : valuationSubringArithmeticAction) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0) ∧
    RankMatrixCondition L L' φ ∧ matrixInProof_65 φ *ᵥ J ∈ pts L ∧ (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P' : IntermediateFieldMatrixSubmoduleData L (matrixInProof_65 φ *ᵥ J) E A ⊤, P'.FullImpl ∧ P'.μ = P.μ ∧ P'.e = ι ∘ P.e ∧ P'.f = ι ∘ P.f := by
  obtain ⟨L, Θ, φ, Ω, hβ, inj, hm, hφ, mvPowerSeriesPderiv, ind⟩ := injectiveMemN primrecGtPair valueNeZero_6 l β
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
  refine ⟨L, φ, Θ, ι, ⟨hβ, valueNeZero_15, arithmeticConstantTuple, subtypeMkInProof, ι2⟩, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, jMemPts T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans cjImpl) σ ((cm.2.2 σ θ hEMembership_2).2.symm.trans (congrArg σ hStarIdentity))) (fun σ x y => by rw [subalgebraPowerSeries, subalgebraPowerSeries, subalgebraPowerSeries, arithmeticConstantTuple, mulVecDotProductEq_2])
    (fun σ y => by rw [subalgebraPowerSeries, subalgebraPowerSeries, comapIdentityEqMatrix_2, hJBound_3, mulVecDotProductEq_2, xIdentity_8 σ (comapIdentity J)]) (fun x a => valueNeZero_15 x fun ρ => ?_) fun x a => valueNeZero_15 x fun σ => xEqZero_20 h fun y => ?_,
    ?_, fullIdentity_3 t' cm P.aevalIff_3 (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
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
theorem elimIff (h : J ∈ pts L') {e f : Fin r → MatrixMvPolynomialCondition m ℂ} {π : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ} (p1 : ∀ x, π x ∈ submoduleInProof_24 L' e f) (p2 : ∀ w ∈ submoduleInProof_24 L' e f, π w = w)
    (p3Impl : ∀ x y, B L' (π x) (π y) = B L' x (π y)) : (∀ x y, B L' x (π y) = B L' (π x) y) ∧
      ∀ y, (∀ i, B L' (Sum.elim e f i) y = 0) ↔ π y = 0 := by
  have a : ∀ x y, B L' x (π y) = B L' (π x) y := fun x y => by rw [← p3Impl, evalEqCoeff_2, p3Impl, ← evalEqCoeff_2]
  refine ⟨a, fun y => ⟨fun k => xEqZero_20 h fun z => (a y z).symm.trans (powBoundInProof_71 (aevalEqPolynomial (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) submoduleMembership_18 y) (fun i =>
    ⟨⟨trivial, (evalEqCoeff_2 _ _).trans (neg_eq_zero.2 (k (.inl i)))⟩, trivial, (evalEqCoeff_2 _ _).trans (neg_eq_zero.2 (k (.inr i)))⟩) (p1 z)).2, fun k i => ?_⟩⟩
  rw [← p2 (Sum.elim e f i) (by cases i; exacts [submoduleMembership_5 _, submoduleMembership_9 _]), ← a, k, map_zero]
end PureShimura.LT.A
