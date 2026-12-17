import P.InvariantKernelsAndNorms.TraceFormEmbeddings.TransitionMap2
import P.PureShimuraVarieties.DerivativeEstimates.RatLog
import P.SiegelModularVarieties.LieNormalizers.Term

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.sourceInProof
open Matrix Finset TraceFormEmbeddings PureShimura.L PureShimura.Top.U Polynomial NumberField Filter
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition PrimeMatrixCondition Pair DenMatrixCondition)
open InvariantKernel (instValuationSubringMax CardSubMembershipCondition IsFieldAdjoinCondition)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2 LtImpl elimSubmodule)
variable {F : Type} [Field F] [NumberField F] {b c d m Q i j : ℕ} {A : Matrix (Fin b) (Fin c) F}
variable (Q i A) in
def subalgebraInProof_22 : Prop := ∀ u v, (Q : F) ^ i * A u v ∈ integralClosure ℤ F
theorem subalgebraInProof_22.mul {B : Matrix (Fin c) (Fin d) F} (h : subalgebraInProof_22 Q i A) (k : subalgebraInProof_22 Q j B) : subalgebraInProof_22 Q (i + j) (A * B) := fun u v => by
  rw [mul_apply, mul_sum]
  exact sum_mem fun l _ => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (h u l) (k l v)
theorem subalgebraInProof_22.matrixZModEqEval_2 {ρ : Fin b → FlipCondition m ℚ} (h : subalgebraInProof_22 Q i A) (k : ∀ l, subalgebraInProof_22 Q j (mvPolynomialInProof_5 F (ρ l))) (l) : subalgebraInProof_22 Q (i + j) (matrixZModEqEval_2 F ρ (Aᵀ l)) := fun u v => by
  rw [mvPolynomialIdentity_143, Matrix.sum_apply, mul_sum]
  exact sum_mem fun l' _ => by rw [pow_add, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm]; exact mul_mem (h l' l) (k l' u v)
theorem subalgebraMvPolynomial_5 {A : Matrix (Fin b) (Fin c) ℚ} (h : ∀ u v, (A u v).den ∣ Q ^ i) : subalgebraInProof_22 Q i (mvPolynomialInProof_5 F A) := fun u v => by
  obtain ⟨k, e⟩ := h u v
  rw [← Nat.cast_pow, e, mul_comm _ k, Nat.cast_mul, mul_assoc, show (_ : F) * mvPolynomialInProof_5 F A u v = ((A u v).num : ℤ) by
    rw [← Rat.cast_intCast, ← Rat.den_mul_eq_num, Rat.cast_mul, Rat.cast_natCast]; rfl]
  exact mul_mem (natCast_mem _ _) (intCast_mem _ _)
theorem subalgebraInProof_22.algebraicIndependentEqZero (h : subalgebraInProof_22 Q i A) (u v) : ((Q ^ i : ℕ) : ℚ) * A.map (AddSubmonoidTotalDegreeCondition_2 F) u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (h u v))
  exact Subring.mem_bot.2 ⟨z, e.trans (by rw [← Nat.cast_pow, ← Rat.cast_natCast]; exact pm _ _ _)⟩
theorem subalgebraInProof_22.totalDegreeIffEval {L : LieLattice b} {η : FlipCondition b F} {P : Matrix (Fin b) (Fin m) F} (l : LtImpl L η P) (h : subalgebraInProof_22 Q i A) {B : Matrix (Fin m) (Fin c) ℚ}
    (e : P * mvPolynomialInProof_5 F B = η * A) (u v) :
    ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨Z, k⟩ := l.mvPolynomialEqElimSubmodule (of fun u v => ⟨_, h u v⟩)
  exact Subring.mem_bot.2 ⟨Z u v, congrFun₂ (l.injectiveMatrixZMod (B := ((Q ^ i : ℕ) : ℚ) • B) (k.trans (by
    rw [show mvPolynomialInProof_5 F (_ • B) = (Q : F) ^ i • mvPolynomialInProof_5 F B from Matrix.ext fun _ _ => by simp [mvPolynomialInProof_5], Matrix.mul_smul, e, ← Matrix.mul_smul]; rfl))) u v⟩
theorem evalEqDivX (A : Matrix (Fin b) (Fin c) ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem existsAevalCharpoly {A : FlipCondition b ℝ} {S : Matrix (Fin c) (Fin b) ℝ} {x : ℝ} (h : S * A = x • S) (n : S ≠ 0) : ∃ v ≠ 0, A *ᵥ v = x • v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 n
  obtain ⟨v, a, e⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨S u, hu, (congrFun (show S * (A - x • (1 : FlipCondition b ℝ)) = 0 by
    rw [Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_one, sub_self]) u :)⟩)
  exact ⟨v, a, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e⟩
theorem bMemO {ω : F →+* FlipCondition b ℚ} (i : Function.Injective ω) {w : F} {Z : FlipCondition b ℤ} (e : SubgroupZModCondition.isAlgebraicIff Z = ω w) : IsIntegral ℤ w :=
  ⟨Z.charpoly, Z.charpoly_monic, i (by
    rw [map_zero, ← map_zero (Int.castRingHom ℚ).mapMatrix, ← Z.aeval_self_charpoly]
    exact (aeval_algHom_apply ω.toIntAlgHom w _).symm.trans ((congrArg (aeval · Z.charpoly) e.symm).trans
      (aeval_algHom_apply (Int.castRingHom ℚ).mapMatrix.toIntAlgHom Z _)))⟩
theorem polynomialInProof_33 (τ : F →+* ℝ) (h : A ≠ 0) : A.map τ ≠ 0 := fun e => h (Matrix.ext fun u v => (map_eq_zero τ).1 (congrFun₂ e u v))
theorem matrixMapMulEq_2 (τ : F →+* ℝ) (f : F) : (f • A).map τ = τ f • A.map τ := Matrix.ext fun _ _ => map_mul τ _ _

theorem normLeC (existsMemPtsSubMembership : IsFieldAdjoinCondition) (mapMapEvalEq : ContainsSpecialLinearAevalIff) : BaseVarArithmeticActionCondition := fun D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ existsMvPolynomialIdeal pos n => by
  have p := existsMvPolynomialIdeal.pair.1
  obtain ⟨s₀, -, -, h₀⟩ := existsMvPolynomialIdeal.cut.existsMvPolynomialIdeal
  have f₀ := fun i => (existsMvPolynomialIdeal.cut.inv i).2.2.2
  have singleIdentity := fun i => (p.inv i).2.2.2.2.2.1
  obtain ⟨q, q0, hq⟩ := aevalIffEqElimCard p h₀ f₀
  obtain ⟨B, hB⟩ := natDegreeEqPolynomial p pos existsMvPolynomialIdeal.hcAnd s₀.1
  obtain ⟨Z₀, hZImpl⟩ := Algebra.adjoin_mem_exists_aeval _ _ p.cm.2.2.2.2.2.1
  obtain ⟨N, ⟨⟨n1, n2Impl⟩, toNNRealSubmodule, powBoundInProof_3⟩, addLePow, mulLePow_4, coreInProof_4⟩ := ((((eventually_all.2 fun k => evalEqDivX (ρ₀ k)).and (eventually_all.2 fun k => evalEqDivX (B k))).and
    ((eventually_all.2 fun k => evalEqDivX (e₀ k)).and (evalEqDivX matrixInProof_953))).and ((evalEqDivX matrixInProof_953⁻¹).and ((evalEqDivX a₀).and (evalEqDivX (isKillingDistinct D₀.L ℚ)⁻¹)))).exists
  have inlInr_2 := N.factorial_pos
  generalize N.factorial = N at *
  obtain ⟨C₁, c1⟩ := singleIdentity_8 (SiegelModularVarieties.ThetaGaloisAction.sumBound_22 (TorCondition.posDefInProof h₀)) (of fun k l => (matrixInProof_6 (ρ₀ k) * matrixInProof_6 (ρ₀ l)).trace)
  obtain ⟨C₂, c2⟩ := singleIdentity_8 (Q := 1) (SiegelModularVarieties.ThetaGaloisAction.sumBound_22 .one) (matrixInProof_6 a₀ * matrixInProof_6 a₀)
  obtain ⟨zeroLocusGt, existsMemPtsSubMembership⟩ := existsMemPtsSubMembership n
  obtain ⟨_, _, -, mapMapEvalEq⟩ := mapMapEvalEq D₀ y₀ t₀ existsMvPolynomialIdeal.cut n
  obtain ⟨caImpl, isIntegralDistinct⟩ := isIntegralDistinct (n * n)
  choose addBound_2 hct using fun i => Bc.ext s₀ (existsMvPolynomialIdeal.cut.inv i).2.2.1
  generalize hK : N + 1 + (zeroLocusGt + 1) * caImpl = K
  refine ⟨K * 20 + (addBound_2 0 + addBound_2 1 + C₁ + n * n * N ^ 2 * C₂ * m₀), q, fun D ι X t s₁ totalDegreeIffEval b ex => ?_⟩
  generalize hc : K * 20 + (addBound_2 0 + addBound_2 1 + C₁ + n * n * N ^ 2 * C₂ * m₀) = c
  have finrankEqSubmodule : ∀ {i j}, i ≤ j → (X + 2) ^ i ≤ (X + 2) ^ j := Nat.pow_le_pow_right (by omega)
  obtain ⟨factorialBound, -, fderivEqAdd, lieLeNorm⟩ := mapMapEvalEq D ι X t s₁ totalDegreeIffEval b ex
  obtain ⟨-, S, modularFormEta, matrixOfApply⟩ := existsMemPtsSubMembership D X totalDegreeIffEval s₁ b.2.2.2.2.1
  obtain ⟨F, _, _, _, ω, -, hω⟩ := InvariantKernel.onePoint_31.finrankIff s₁ factorialBound
  obtain ⟨ε, G, g⟩ := existsSubalgebra_2 s₀ b hω
  have h₁ := b.2.2.2.1 _ h₀
  obtain ⟨τ, hTraceIdentity_2⟩ : ∃ τ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ φ x, φ x = τ φ x := ⟨fun φ => (IsTotallyReal.complexEmbedding_isReal φ.toRingHom).embedding,
    fun φ x => (ComplexEmbedding.IsReal.coe_embedding_apply _ x).symm⟩
  have hτ : ∀ x, (AddSubmonoidTotalDegreeCondition_2 F x : ℝ) = ∑ φ, τ φ x := fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ← hTraceIdentity_2, Complex.ofReal_ratCast]; exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))
  obtain ⟨dimInProof_29, finsuppStrictBound, w1Impl, w2Impl⟩ := hat (R := F) p
  obtain ⟨η, a2, hη⟩ := w2Impl ε g.c
  obtain ⟨j, -, hj⟩ := g.matrixDep b s₀ finsuppStrictBound
  have j2Impl : mvPolynomialInProof_5 F a₀ * mvPolynomialInProof_5 F a₀ * η = j • η := (mulIdentity_34 rfl a2).trans (completeSpaceCoeMemConnected hB fun u =>
    (forallFinTwoSignIdentityMap hη w1Impl u).symm.trans ((congrArg (matrixZModEqEval_2 F ρ₀ <| · *ᵥ u) hj).trans (rangeMemSubring hη j u)))
  have hPowEqMulLeMulOfNonnegRight_3 : η * η = η := completeSpaceCoeMemConnected hB fun u => (forallFinTwoSignIdentityMap hη hη u).symm.trans ((congrArg (matrixZModEqEval_2 F ρ₀ <| · *ᵥ u) g.g.idImpl).trans (hη u))
  have hCardEqDivNonneg : ∀ k, η * mvPolynomialInProof_5 F (ρ₀ k) = matrixZModEqEval_2 F ρ₀ (εᵀ k) := fun k => by rw [← singleEqMvPolynomial, ← hη, mulVec_single_one]; rfl
  have hCod : (D₀.n : ℚ) • η.map (AddSubmonoidTotalDegreeCondition_2 F) = (D.n : ℚ) • 1 := by
    rw [← mul_one (η.map _), ← hB, mul_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := fun l => congrFun₂ (g.degreeEqValuation b s₀ s₁) l k
    rw [← mul_assoc, ← mvPolynomialEqMul_4, hCardEqDivNonneg, sumIdentity_226, ← smul_mul_assoc, ← smul_mul_assoc, smul_sum]
    simp only [Matrix.smul_apply, map_apply, smul_eq_mul, one_apply] at this
    simp [smul_smul, this]
  have := nontrivial_of_ne _ _ existsMvPolynomialIdeal.pair.2
  have n0 := Nat.cast_ne_zero (R := ℚ).2 (Bc.valuationIdentity_7 s₀).ne'
  have hValuePos_3 : η ≠ 0 := fun e => smul_ne_zero (Nat.cast_ne_zero.2 (Bc.valuationIdentity_7 s₁).ne') one_ne_zero (hCod.symm.trans (by simp [e]))
  have EvalEvalCondition : G ≠ 0 := fun e => hValuePos_3 (completeSpaceCoeMemConnected hB fun u => (hη u).symm.trans (by simp [← g.i, e]))
  have hMatrixIdentity_88 : ∀ σ : F →+* ℝ, matrixInProof_6 a₀ * matrixInProof_6 a₀ * η.map σ = σ j • η.map σ := fun σ => by
    rw [← matrixMapMulEq_2, ← j2Impl, Matrix.map_mul, Matrix.map_mul, mvPolynomialIdentity_76]; rfl
  have valuationSubringInProof_2 := fun σ => existsCharZeroIsAlgClosed p pos existsMvPolynomialIdeal.pair.2 (hMatrixIdentity_88 σ) (polynomialInProof_33 σ hValuePos_3)
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : Nonempty (Fin D.n) := ⟨⟨0, Bc.valuationIdentity_7 s₁⟩⟩
  have fr : Module.finrank ℚ F ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ω.toRatAlgHom.toLinearMap) ω.injective).trans (by
    simpa [Module.finrank_matrix] using Nat.mul_le_mul totalDegreeIffEval totalDegreeIffEval)
  obtain ⟨Δ, s, d0, d1, cod, s0, siImpl, constantCoeffEqAdd, pr⟩ := isIntegralDistinct F (ω.toRatAlgHom.toLinearMap ⁻¹' (SubgroupZModCondition.isAlgebraicIff '' S)) ((X + 2) ^ (zeroLocusGt + 1) : ℕ) (N ^ 2 * j) fr
    (by exact_mod_cast (show 2 ≤ (X + 2) ^ 1 by simp).trans (finrankEqSubmodule (by omega)))
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 inlInr_2.ne')) fun e => (valuationSubringInProof_2 (τ φ₀)).ne (by rw [e, map_zero])) (fun f _ => by
      rw [← Submodule.apply_mem_span_image_iff_mem_span (f := ω.toRatAlgHom.toLinearMap) ω.injective, Set.image_preimage_eq_of_subset
        (f := ω.toRatAlgHom.toLinearMap)
        fun w m => (hω w).1 (modularFormEta.le (Submodule.subset_span m))]
      exact modularFormEta.ge ((hω _).2 ⟨f, rfl⟩)) fun w ⟨A, m, e⟩ => ⟨bMemO ω.injective e, fun φ => by
      obtain ⟨v, v0, k⟩ := existsAevalCharpoly ((matrixEqMul_28 (τ φ) (g.subringIdentity w)).trans (by rw [← Matrix.map_mul, Matrix.smul_mul, Matrix.one_mul, matrixMapMulEq_2])) (polynomialInProof_33 _ EvalEvalCondition)
      have := matrixOfApply A m _ h₁ v
      rw [show A.map Int.cast = matrixInProof_6 (ω w) from (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm).trans (congrArg matrixInProof_6 e), k, instValuationSubringMax, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_smul] at this
      have := le_of_mul_le_mul_right this ((TorCondition.posDefInProof h₁).dotProduct_mulVec_pos v0)
      rw [hTraceIdentity_2, Complex.norm_real]
      exact abs_le_of_sq_le_sq ((pow_two _).trans_le (this.trans (by rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast finrankEqSubmodule (by omega)))) (by positivity)⟩
  obtain ⟨m, P, -, lt⟩ := E.TraceCompCommExtIffMulVecTheory.weierstrassPIdentity (L := ⟨0, by simp, by simp⟩) (mvPolynomialIff_2.2 fun x => by simp [ad]) hPowEqMulLeMulOfNonnegRight_3
  have lq : MulNeZeroMapMulCondition η P := ⟨lt.aevalEqU, lt.inj, lt.existsInlInrExistsIntegralMultiples⟩
  have commuteInProof_15 := fun A (h : Commute A (mvPolynomialInProof_5 F a₀)) => show Commute A η from mulIdentity_34 h (adjugateEqA a2)
  choose ρ hρ using fun k => lq.ex (commuteInProof_15 _ (commuteMvPolynomial p (Gᵀ k)))
  obtain ⟨a, ha⟩ := lq.ex (commuteInProof_15 _ ((Commute.refl _).smul_left (s * N)))
  have V : transLeExpLeExpLe ε G ρ₀ a₀ η P (s * N) j ρ a := ⟨lq, a2, hη, j2Impl, hρ, ha, mul_ne_zero s0 (Nat.cast_ne_zero.2 inlInr_2.ne'), hValuePos_3, by
    rwa [mul_pow, mul_assoc]⟩
  choose e he using fun i => lq.ex (V.isAdicCompleteIdeal (singleIdentity i))
  obtain ⟨a', aaImpl, ha'⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  have hz := fun Z φ => canonicalHeights_13.1 (aevalMemS (canonicalHeights_13.2 ((matrixEqMul_28 (τ φ) ha').trans (congrArg (· * _) (mvPolynomialIdentity_76 _ _))) :) Z :)
  have hz₀ := fun φ => (hz Z₀ φ).trans (congrArg (· * P.map (τ φ)) hZImpl)
  have ht := fun i => g.mapDomainEqDegree b (ex i).1 (ex i).2 (existsMvPolynomialIdeal.cut.inv i).2.2.1
  have hTraceIdentity_9 : ∀ x y, (mvPolynomialInProof_5 F x, y) ∈ subalgebraInProof_9 P → D₀.n * y.trace = D.n * x.trace := fun x y h => by
    rw [lq.algebraicIndependentEqZero h, AddMonoidHom.map_trace (AddSubmonoidTotalDegreeCondition_2 F), mvPolynomialEqMul_3, ← smul_eq_mul, ← trace_smul, ← mul_smul_comm, hCod, mul_smul_comm, mul_one, trace_smul,
      smul_eq_mul]
  have pp := V.evalEqZero hτ p g he ht f₀ (valuationSubringInProof_2 (τ φ₀)) hz₀ (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mvPolynomialMemAdjoin aaImpl)) (aeval_mem_adjoin_singleton _ _))
    h₀ h₁ (fun i => ⟨(lieLeNorm i).1, (lieLeNorm i).2.1, (ex i).2, (lieLeNorm i).2.2.1⟩) fderivEqAdd (mul_left_cancel₀ n0 (by
      rw [hTraceIdentity_9 _ _ (he 0), hTraceIdentity_9 _ _ (he 1), traceEqRank (p.inv 0).2.2.2.1, traceEqRank (p.inv 1).2.2.2.1, p.cross.1]))
  have d := V.det p
  obtain ⟨r, tendstoGtAtTop, r1, r2⟩ := b.1
  generalize hQ : N * r * Δ = Q
  have fin : ∀ i ≤ 20, ∀ A : FlipCondition m ℚ, (∀ u v, ((Q ^ i : ℕ) : ℚ) * A u v ∈ (⊥ : Subring ℚ)) → DenMatrixCondition ((X + 2) ^ c) A := fun i l A h =>
    Bc.denIffCastRingHom.2 ⟨_, by rw [← hQ]; positivity, (Nat.pow_le_pow_left (show Q ≤ (X + 2) ^ K by
      rw [← hQ, ← hK, pow_add, pow_succ, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Bc.bLePow_2 _ _) (by omega)) (by exact_mod_cast d1)) _).trans
      ((pow_mul _ _ _).symm.trans_le (finrankEqSubmodule ((Nat.mul_le_mul_left _ l).trans (by omega)))), h⟩
  have iN : ∀ {b} {A : FlipCondition b ℚ}, (∀ u v, (A u v).den ∣ N) → subalgebraInProof_22 Q 1 (mvPolynomialInProof_5 F A) := fun h => subalgebraMvPolynomial_5 fun u v =>
    (h u v).trans ⟨r * Δ, by rw [← hQ, pow_one, mul_assoc]⟩
  have frameFrame : ∀ {b c} {A : Matrix (Fin b) (Fin c) F}, (∀ w, ∀ Z ∈ S, SubgroupZModCondition.isAlgebraicIff Z = ω w → ∀ u v, (r : ℚ) * (w • A).map (AddSubmonoidTotalDegreeCondition_2 F) u v ∈ (⊥ : Subring ℚ)) →
      subalgebraInProof_22 Q 1 A := fun {_ _ A} h u v => by
    have := cod (r * A u v) fun w ⟨Z, m, e⟩ => (Subring.mem_bot.1 (h w Z m e u v)).imp fun z e => by
      rw [e, mul_left_comm, ← Rat.cast_natCast]; exact pm _ _ _
    convert mul_mem (natCast_mem _ N) (show _ ∈ integralClosure ℤ F from this) using 1
    rw [← hQ]; push_cast; ring
  have cl : ∀ {b c} {ψ : FlipCondition b ℚ} (A : Matrix (Fin b) (Fin c) F), ψ.det ≠ 0 → mvPolynomialInProof_5 F ψ⁻¹ * (mvPolynomialInProof_5 F ψ * A) = A := fun A h => by
    rw [← Matrix.mul_assoc, ← mvPolynomialIdentity_15, nonsing_inv_mul _ h.isUnit, mvPolynomialEqOne, Matrix.one_mul]
  have hProdMemIdentity := (iN coreInProof_4).mul (frameFrame (A := mvPolynomialInProof_5 F (isKillingDistinct D₀.L ℚ) * G) fun w Z _ e u v => by
    have k : mvPolynomialInProof_5 F (isKillingDistinct D₀.L ℚ) = isKillingDistinct D₀.L F := Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [g.g.evalIdentity_3 (k ▸ GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.subalgebraMatrix.isKillingDistinct fun x => (mvPolynomialIff_2.1 g.c x).symm) (C := ω w * ι) (by
      rw [mvPolynomialIdentity_15, ← Matrix.mul_assoc, g.o, Matrix.smul_mul, g.i]), ← g.isKillingDistinct, ← e]
    simp only [mul_apply, transpose_apply, mul_sum, sum_mul, ← mul_assoc, mul_right_comm (r : ℚ)]
    refine sum_mem fun _ _ => sum_mem fun l _ => mul_mem (mul_mem ?_ (intCast_mem _ _)) (intCast_mem _ _)
    obtain ⟨k, e⟩ := r2 l u
    rw [e, mul_comm _ k, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
    exact mul_mem (natCast_mem _ _) (intCast_mem _ _))
  rw [cl _ (detNeZero D₀.mem)] at hProdMemIdentity
  have hIsIntegralIdentity_11 : subalgebraInProof_22 Q 5 η := fun u v => by
    rw [← mul_one η, ← mvPolynomialEqOne, ← hB, mvPolynomialIdentity_51, mul_sum, Matrix.sum_apply, mul_sum]
    refine sum_mem fun k _ => ?_
    rw [mvPolynomialIdentity_15, ← mul_assoc η, hCardEqDivNonneg, ← g.i]
    exact (((hProdMemIdentity.mul (subalgebraMvPolynomial_5 (i := 1) fun u v => (r2 u v).trans ⟨N * Δ, by rw [← hQ]; ring⟩)).matrixZModEqEval_2 (fun l => iN (n1 l)) k).mul (iN (n2Impl k))) u v
  obtain ⟨O, hO⟩ := lt.int
  have algebraMapCodRestrict_7 : subalgebraInProof_22 Q 0 (O.map (elimSubmodule F)) := fun u v => by rw [pow_zero, one_mul]; exact (O u v).2
  have hEvalDistinctEqPull : subalgebraInProof_22 Q 5 P := hO ▸ hIsIntegralIdentity_11.mul algebraMapCodRestrict_7
  have totalDegreeIffEval : ∀ i A B, (A, B) ∈ subalgebraInProof_9 P → Commute A η → subalgebraInProof_22 Q i A → ∀ u v, ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := fun i A B h c k =>
    (k.mul algebraMapCodRestrict_7).totalDegreeIffEval lt ((pderivGt.1 h).trans (by rw [hO, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc]))
  have cbImpl : ∀ x : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)), a₀ * x = x * a₀ := fun x => Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
    (by rintro _ (rfl | ⟨k, rfl⟩); exacts [rfl, (p.lie k k).2.2])
  choose κ hκ using fun x => lq.ex (V.isAdicCompleteIdeal (cbImpl x))
  refine ⟨m, ρ, isHomogeneousIdentity P matrixInProof_953, a, _, e, ⟨⟨s₁, h₁, b.2.2.2.2.1.trans (by exact_mod_cast (show X ≤ (X + 2) ^ 1 by simp).trans (finrankEqSubmodule (by omega))),
    fun i => (lieLeNorm i).2.2.1⟩, ⟨pp, (V.mvPolynomialIdentity p (valuationSubringInProof_2 (τ φ₀))).1, ?_⟩, fun x h k => ?_, fun i x h k => ?_, ⟨fun k => fin 3 (by omega) _
      (totalDegreeIffEval _ _ _ (hρ k) (commuteInProof_15 _ (commuteMvPolynomial p _)) (hProdMemIdentity.matrixZModEqEval_2 (fun l => iN (n1 l)) k)), fin 11 (by omega) _
      (((show subalgebraInProof_22 Q 5 Pᵀ from fun u v => hEvalDistinctEqPull v u).mul (iN powBoundInProof_3)).mul hEvalDistinctEqPull).algebraicIndependentEqZero, fin 2 (by omega) _ ?_, Bc.denIffCastRingHom.2 ⟨_, one_pos, le_rfl,
      totalDegreeIffEval 0 _ _ ha (commuteInProof_15 _ ((Commute.refl _).smul_left _)) fun u v => ?_⟩, ?_, fun i => ⟨?_, fin 1 (by omega) _
      (totalDegreeIffEval _ _ _ (he i) (V.isAdicCompleteIdeal (singleIdentity i)) (iN (toNNRealSubmodule i)))⟩⟩, q0, fun i v h f => ?_, fun v => ?_⟩,
    ⟨⟨⟨⟨κ, lq.submoduleEqM (hκ 1) sMembership_12 mvPolynomialEqOne⟩, fun x y => lq.submoduleEqM (hκ _) (forallFinTwoSignIdentityMap (hκ x) (hκ y)) (mvPolynomialIdentity_15 _ _)⟩, lq.submoduleEqM (hκ 0) iffMapZero mvPolynomialEqZero_4,
      fun x y => lq.submoduleEqM (hκ _) (linearMapAddApply (hκ x) (hκ y)) (map_add (subringMonomial F) _ _)⟩, fun r => lq.submoduleEqM (A' := algebraMap ℚ _ r) (hκ _) (algebraMap_mem (subalgebraInProof_9 P) r)
      ((subringMonomial F).commutes r)⟩, fun x => ⟨lq.mvPolynomialNeAeval (hκ x) ha ((Commute.map (cbImpl x).symm (subringMonomial F)).smul_right _), fun ⟨k, mvPolynomialInProof, k1Impl, h⟩ => fin 0 (by omega) _
      (totalDegreeIffEval _ _ _ (hκ x) (V.isAdicCompleteIdeal (cbImpl x)) (subalgebraMvPolynomial_5 fun u v => (h u v).trans (le_antisymm k1Impl mvPolynomialInProof).dvd)), fun k h => lq.submoduleEqM (hκ x) (V.mvPolynomialMemSubalgebra p g k) (congrArg _ h),
      fun i h => lq.submoduleEqM (hκ x) (he i) (congrArg _ h), fun y h => countableLeIntermediateField (hκ x) (hκ y) ((mvPolynomialIdentity_15 _ᵀ _).symm.trans ((congrArg _ h).trans (mvPolynomialIdentity_15 _ _))),
      fun h => ?_⟩, ?_⟩
  · have J := fun φ => canonicalHeights_13.1 (normedSpaceMemS (rangeMemSubring (canonicalHeights_13.2 (V.J (y := aevalIff_2 ι y₀) (y₀ := y₀) p (τ φ) (hz₀ φ)) :) (Real.pi / 2)) :)
    simp only [g.isUnitEqResidue] at J
    exact .of_dotProduct_mulVec_pos ((matrixIdentity_512 hτ J).symm ▸ isSelfAdjoint_sum _ fun φ _ => isHermitian_conjTranspose_mul_mul _ pos.1 :
      IsHermitian (_ * wyImpl ρ _ _)) fun v n => primrecGtRange hτ d J n fun φ => pos.dotProduct_mulVec_pos
  · obtain ⟨C, u, w, l⟩ := V.transitionMapImpl h
    obtain ⟨B, m, h⟩ := V.up (xMemW_3 (Algebra.adjoin F {mvPolynomialInProof_5 F a₀}).toSubmodule fun φ => mvPolynomialMemAdjoin (existsMvPolynomialIdeal.hcAnd _ (arithmeticGeneratorsConditionEq φ w) fun i =>
      l _ _ (V.mvPolynomialMemSubalgebra p g i) (p.lie i i).2.2 (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (k i) _) φ))
    exact lq.submoduleEqM h u rfl ▸ m
  · obtain ⟨C, u, w, l⟩ := V.transitionMapImpl h
    exact lq.mvPolynomialNeAeval u (he i) (xMemW_3 (LinearMap.eqLocus (.mulRight F (mvPolynomialInProof_5 F (e₀ i))) (.mulLeft F (mvPolynomialInProof_5 F (e₀ i)))) fun φ => Commute.map
      (existsMvPolynomialIdeal.cenImpl i _ (arithmeticGeneratorsConditionEq φ w) fun y f => l _ _ (V.relIndexNeZero p g y) (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (p.lie i i).2.2 _)
        (k _ (by rw [mulVec_mulVec, (ex i).1, ← mulVec_mulVec, f])) φ) (subringMonomial F))
  · have := (iN addLePow).mul (frameFrame (A := mvPolynomialInProof_5 F matrixInProof_953 * (P * mvPolynomialInProof_5 F (isHomogeneousIdentity P matrixInProof_953)⁻¹)) fun w Z m e u v => by
      obtain ⟨C, k⟩ := lq.mvPolynomialEqMul (w • 1 : FlipCondition m₀ F)
      have := subalgebraInProof_22.totalDegreeIffEval (Q := 1) (i := 0) lt (fun u v => by
        rw [pow_zero, one_mul, Matrix.smul_apply, one_apply]; split_ifs
        exacts [mul_mem (bMemO ω.injective e) (one_mem _), mul_mem (bMemO ω.injective e) (zero_mem _)]) k v u
      rw [← Matrix.mul_assoc, ← Matrix.smul_mul, mvPolynomialEqMul_4, lq.evalIdentity_3 (V.mulBoundInProof p) (k.trans (by rw [mul_smul_comm, mul_one])),
        mul_nonsing_inv_cancel_right _ _ d.isUnit]
      exact mul_mem (natCast_mem _ _) (by simpa using this))
    rw [cl _ p.cm.2.1] at this
    exact this.totalDegreeIffEval lt (by rw [← Matrix.mul_assoc, lq.fix])
  · rw [pow_zero, one_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_mem siImpl (by simpa using subalgebraMvPolynomial_5 (F := F) (Q := N) (i := 1) (by simpa using mulLePow_4) u v)
  · rw [lq.algebraicIndependentEqZero V.aaImpl, smul_mul_assoc, one_mul, trace_smul, traceEqRank hPowEqMulLeMulOfNonnegRight_3, ← Rat.cast_le (K := ℝ), Rat.cast_neg, hτ, ← sum_neg_distrib]
    refine (sum_le_card_nsmul _ _ (((X + 2) ^ (K * 2) * (N ^ 2 * C₂ * m₀) : ℕ) : ℝ) fun φ _ => ?_).trans ?_
    · obtain ⟨v, hvImpl⟩ := not_forall.1 (mt ext_iff_mulVec.2 (polynomialInProof_33 (τ φ) hValuePos_3))
      have k := c2 (η.map (τ φ) *ᵥ v)
      have l := PosDef.one.dotProduct_mulVec_pos (zero_mulVec v ▸ hvImpl)
      rw [star_trivial, one_mulVec] at l
      rw [mulVec_mulVec, hMatrixIdentity_88, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, one_mulVec, abs_of_pos l, abs_of_neg (valuationSubringInProof_2 _)] at k
      have k1Impl := constantCoeffEqAdd φ
      rw [hTraceIdentity_2, Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_pow, ← pow_mul] at k1Impl
      have k2Impl := pow_le_pow_left₀ (abs_nonneg _) (k1Impl.trans (Nat.cast_le.2 (finrankEqSubmodule (show _ ≤ K by omega)))) 2
      have k3 : (η.rank : ℝ) ≤ m₀ := Nat.cast_le.2 η.rank_le_width
      have := (valuationSubringInProof_2 (τ φ)).le
      rw [smul_eq_mul, map_mul, map_mul, map_pow, map_mul, map_natCast, map_natCast, mul_pow, ← sq_abs (τ φ s), mul_assoc, mul_assoc, ← mul_neg,
        ← mul_neg, ← neg_mul, pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow N, mul_assoc]
      exact mul_le_mul k2Impl (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_mul_le_mul_right k l) k3 (by positivity) (by positivity)) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
    · rw [nsmul_eq_mul, Rat.cast_natCast, ← Nat.cast_mul, Nat.cast_le, card_univ, AlgHom.card, mul_left_comm]
      refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ fr).trans (Bc.bLePow_2 _ X))).trans ((pow_add _ _ _).symm.trans_le (finrankEqSubmodule ?_))
      rw [← mul_assoc, ← mul_assoc]; omega
  · obtain ⟨t', u, w, l⟩ := hct i D ι X X b
    exact Bc.toPIdentity b w (ex i).2 (u.trans (ex i).1.symm) ▸ Bc.impDenIdentity l (finrankEqSubmodule (by fin_cases i <;> simp <;> omega))
  · rw [instValuationSubringMax, traceIdentityMulVecNegEq ((iffMulVecNegNegEqIffEqNeg h₁).1 h)]
    exact V.mvPolynomialIffAeval hτ p g he ht f₀ (fun k => by rw [g.isUnitEqResidue]; exact hq i) h f
  · have := V.trdegEqM hτ p g (b := 1) (B := 1) (mvPolynomialEqOne (R := F) ▸ sMembership_12) (Commute.one_right _) v
    simp only [matrixIdentity_81, map_one, mul_one] at this
    rw [this, (g.instValuationSubringMax hτ).2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ((congrArg _ ?_).trans_le (c1 _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Bc.bLePow_2 _ X).trans (finrankEqSubmodule (by omega)))) (Bc.valueNonneg_24 h₀ _)))
    generalize G.map (τ φ) *ᵥ v = u
    rw [elimCard_3, pow_two, sum_mul_sum]
    simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, of_apply, mul_sum, smul_eq_mul, mul_assoc, mul_comm (trace _)]
  · obtain rfl : κ x = a' := lq.submoduleEqM (hκ x) ha' (congrArg _ h)
    exact ⟨aaImpl, fun Z k => injectiveEval hτ d fun φ => (hz₀ φ).trans (k ▸ (hz Z φ).symm)⟩
  · have := hTraceIdentity_9 1 1 (mvPolynomialEqOne (R := F) ▸ sMembership_12)
    rw [trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, mul_comm, mul_comm (D.n : ℚ)] at this
    exact_mod_cast this

end PureShimura.FixedLocusForms.sourceInProof
