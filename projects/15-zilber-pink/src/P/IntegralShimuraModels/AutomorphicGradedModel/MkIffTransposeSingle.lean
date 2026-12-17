import P.PureShimuraVarieties.SymplecticEmbeddings.VarLocalHeight
import P.PureShimuraVarieties.GeneralPosition.UnivPiFinset
import P.IntegralShimuraModels.AutomorphicGradedModel.SpecIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subgroupInProof_3
open Matrix Complex PureShimura.L PureShimura.SymplecticEmbeddings W Ab Filter Topology PadicInt
open PadicPlaces.M hiding algebraMapIdentity_2 mapMatrixIdentity
open SiegelModularVarieties (matrixSymplecticGroup derivationInProof ofRealIdentity)
open PadicPlaces (valuationSubringArithmeticAction intermediateFieldMatrix evalEqFderivGt)
open E (snocLast)
open AdelicGaloisAction.arithmeticActionSubring (rangeInclusion rangeInclusionIdentity_2)

variable {n g l : ℕ} [hl : Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev matrixInProof_16 (G X : Matrix ι ι ℚ_[l]) : Prop := Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (G ^ l ^ k - 1)) atTop (𝓝 X)
theorem analyticAtInProof (k : ℕ) : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
theorem tendstoGtAtTop : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem tendstoAtTop_18 {f : ℕ → Matrix ι ι ℚ_[l]} {X} (h : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (f k - 1)) atTop (𝓝 X)) :
    Tendsto f atTop (𝓝 1) := by
  simpa only [smul_inv_smul₀ (analyticAtInProof _), sub_add_cancel, zero_smul, zero_add] using
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l])) Padic.norm_p_lt_one).smul h).add_const 1
theorem fderivEqZero_3 {G X : FlipCondition n ℚ_[l]} {b Λ : Matrix ι ι ℚ_[l]} (p : matrixInProof_16 G X) (q : matrixInProof_16 b Λ) (r : MatrixMvPolynomialCondition n ℚ_[l] →ₗ[ℚ_[l]] Matrix ι ι ℚ_[l])
    {W : subringInProof_5 n ℚ_[l]} (k : ∀ x ∈ W, G *ᵥ x ∈ W ∧ b * r x = r (G *ᵥ x) * b) : ∀ x ∈ W, Λ * r x - r x * Λ = r (X *ᵥ x) := fun x m => by
  have e : ∀ j, G ^ j *ᵥ x ∈ W ∧ b ^ j * r x = r (G ^ j *ᵥ x) * b ^ j := fun j => by
    induction j with
    | zero => simpa using m
    | succ j h =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec]
      exact ⟨(k _ h.1).1, by rw [mul_assoc, h.2, ← mul_assoc, (k _ h.1).2, mul_assoc]⟩
  refine (tendsto_nhds_unique ((q.mul_const _).sub (q.const_mul _)) (((((r ∘ₗ (mulVecBilin ℚ_[l] ℚ_[l]).flip x
    ).continuous_of_finiteDimensional.tendsto X).comp p).mul (tendstoAtTop_18 q)).congr fun j => ?_)).trans (mul_one _)
  change r (_ *ᵥ x) * _ = _
  rw [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul,
    ← (e _).2]
  congr 1; noncomm_ring

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : SiegelModularVarieties.Pt g} {σ : valuationSubringArithmeticAction} {a : FlipCondition D.n ℤ_[l]}
  {b : matrixSymplecticGroup g ℤ_[l]} {k : snocLast} (P : valuationSubringInProof l)
theorem isPrimitiveRootIdentity {G : FlipCondition D.n ℚ_[l]} {b Λ : matrixSymplecticGroup g ℚ_[l]} {x} (p : matrixInProof_16 G (ad D.L _ x)) (q : matrixInProof_16 b Λ) (k : ∀ z ∈ integralBound U, G.map P.j *ᵥ z ∈ integralBound U ∧
    b.map P.j * matrixInProof_30 ρ ℂ z = matrixInProof_30 ρ ℂ (G.map P.j *ᵥ z) * b.map P.j) :
    ∀ z ∈ integralBound U, Λ.map P.j * matrixInProof_30 ρ ℂ z - matrixInProof_30 ρ ℂ z * Λ.map P.j = matrixInProof_30 ρ ℂ (ad D.L ℂ (P.j ∘ x) *ᵥ z) :=
  matrixIdentity_753 P.j fun z m => fderivEqZero_3 p q (matrixInProof_30 ρ _) (W := isPullbackSpec P.j (integralBound U)) (fun z m => ⟨xMembership_37 (mapMatrixIdentity _ _ _) (k _ m).1,
    Matrix.map_injective P.j.injective (by
      simp only [Matrix.map_mul, matrixIdentity_455, mapMatrixIdentity]; exact (k _ m).2)⟩) _ (xMembership_37 (comapIdentityIdentity_27 _ z) (toCMemIntegralBound_2 m))
theorem subfieldPure {u : ℕ → FlipCondition D.n ℤ} (r : ∀ j, fractionRingAlgebraMap j a = algebraMapEqSingle _ (u (l ^ j))) : subfieldInProof_3 u (evalEqFderivGt a) :=
  fun j => (normIff_11 (b := residueIdentity _)).2 ((r j).trans (residueIdentity_2 _).symm)
theorem q1Impl : evalEqFderivGt (1 : FlipCondition n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
theorem matrixMemAdjoin (logLeNatAbs : EncArrCondition) (m : intermediateFieldMatrix C σ y y a) (s : σ ∈ matrixInProof_61 k) (o : fractionRingAlgebraMap 2 a = fractionRingAlgebraMap 2 1) : ∃ x, matrixInProof_16 (evalEqFderivGt a) (ad D.L _ x) ∧
    evalEqFderivGt a ∈ Algebra.adjoin ℚ_[l] {ad D.L _ x} ∧ P.j ∘ x ∈ canonicalHeights_2 C k y P := by
  obtain ⟨A, h⟩ := (logLeNatAbs l _ P.j).1 (evalEqFderivGt a) (q1Impl (n := D.n) (l := l) ▸ normIff_11.2 o)
  obtain ⟨h1, -, h2⟩ := (logLeNatAbs l _ P.j).2.1 _ _ h
  obtain ⟨x, rfl⟩ := existsIsUnitTraceLinearMap D.mem fun x => (fderivEqZero_3 h2 h2 (matrixInProof_14 D.L _) (W := ⊤)
    (fun x _ => ⟨trivial, mapMatrixInProof Coe.ringHom (lieInProof_17 m).2 x⟩) x trivial).symm
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  exact ⟨x, h2, h1 ▸ Algebra.self_mem_adjoin_singleton _ _, Submodule.subset_span ⟨w, _, x, ⟨σ, s, m⟩, subfieldPure r, h, rfl⟩⟩
variable (l) in
theorem deep (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (i : C.subalgebraInProof k y) : ∃ E : snocLast, FiniteDimensional ℚ E ∧ ∀ σ ∈ matrixInProof_61 E, ∀ a : FlipCondition D.n ℤ_[l], intermediateFieldMatrix C σ y y a →
    fractionRingAlgebraMap 2 a = fractionRingAlgebraMap 2 1 := (fin D C k y i _ inlGtInr).2.imp fun _ h => ⟨h.1, fun σ s _ m => m.elim fun w q =>
      (expSym_10 m q.1 inlGtInr dvd_rfl (h.2 σ w s q.1)).trans ((map_one _).trans (map_one _).symm)⟩
theorem bMemV (logLeNatAbs : EncArrCondition) : SpecialClosureComplexity.lieSub l C k y ≤ isPullbackSpec P.j (Submodule.span ℂ
    {b | ∃ ω ∈ PureShimura.W.TrdegOverCondition_2 D, ∃ a ∈ canonicalHeights_2 C k y P, b = ω.map (Rat.castHom ℂ) *ᵥ a}) := Submodule.span_le.2 (by
  rintro _ ⟨ω, o, u, G, x, ⟨σ, s, m⟩, t, ⟨N, inlInr_2, h⟩, rfl⟩
  refine Submodule.subset_span ⟨ω, o, _, ?_, (mapMatrixIdentity _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast P.j _))⟩
  obtain ⟨a, r⟩ := powIdentity_205 (p := l) m
  obtain rfl : G = evalEqFderivGt a := tendsto_nhds_unique t (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (subfieldPure r k i j)) tendstoGtAtTop))
  have finrankEqSubmodule : ∀ M, intermediateFieldMatrix C (σ ^ (M + 1)) y y (a ^ (M + 1)) := fun M => by
    induction M with
    | zero => rw [zero_add, pow_one, pow_one]; exact mk_iff.2 ⟨u, m, r⟩
    | succ M h => rw [pow_succ σ, pow_succ a]; exact mulEqAdd_5 (mk_iff.2 ⟨u, m, r⟩) h
  have hPowEqMapPow : ∀ M, evalEqFderivGt (a ^ M) = evalEqFderivGt a ^ M := map_pow (Coe.ringHom (p := l)).mapMatrix a
  obtain ⟨j, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1
    (tendsto_pi_nhds.1 (tendstoAtTop_18 h) i) i')).eventually_le_const (inv_pos.2 (pow_pos (Nat.cast_pos.2 hl.out.pos) 2))).exists
  obtain ⟨M, mulBoundInProof_3⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos inlInr_2 (inlGtInr (p := l) (j := j)))
  obtain ⟨z, z1Impl, -, z2Impl⟩ := matrixMemAdjoin P logLeNatAbs (finrankEqSubmodule M) (pow_mem (show σ ∈ matrixInProof_61 k from s) _) (normIff_11.1 (by rwa [hPowEqMapPow, q1Impl, ← mulBoundInProof_3]))
  obtain rfl : z = (l : ℚ_[l]) ^ j • x := injectiveLieAlgebra D.mem ((tendsto_nhds_unique z1Impl (((h.comp (tendsto_add_atTop_nat j)).const_smul
    ((l : ℚ_[l]) ^ j)).congr fun i => by
      rw [Function.comp, hPowEqMapPow, ← mulBoundInProof_3, ← pow_mul, smul_smul, pow_add, pow_add, _root_.mul_inv_rev, mul_inv_cancel_left₀ (analyticAtInProof j),
        mul_comm (l ^ i), mul_assoc])).trans (matrixMapSmulEq _ _).symm)
  exact ((isPullbackSpec P.j _).smul_mem_iff (x := x) (analyticAtInProof j)).1 (xMembership_37 rfl z2Impl))
open MvPolynomial in
theorem ht0Impl {S : EvenAevalIdentityValuationData} (logLeNatAbs : EncArrCondition) (pl : ValuationSubringComapCondition) (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (ht : MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S) (i : (S.C D).subalgebraInProof k y) :
    ∀ W ≤ integralBound (D.aevalEqPolynomial (D.subDep y)), (∀ a ∈ canonicalHeights_2 (S.C D) k y P, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : valuationSubringArithmeticAction, ∃ s : List (FlipCondition D.n ℂ),
      (∀ A ∈ s, ∃ Z ∈ integralBound (D.subDep y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((s.prod * homogeneousComponentEqBind D.L (comapIdentity y) * s.prod⁻¹) *ᵥ w) ∈ W := fun W le st t => by
  obtain ⟨E, submoduleZMod, dp⟩ := deep l fin i
  have := i.2.1
  obtain ⟨v, hvImpl⟩ := (pl l).2 P t.symm
  obtain ⟨s, Z, G, z1Impl, rfl, z2Impl⟩ := ht D y (k ⊔ E) ⟨i.1, inferInstance, le_sup_left (a := k) i.2.2.1,
    fun a b => le_sup_left (a := k) (i.2.2.2 a b)⟩ l v
  refine ⟨_, List.forall_mem_ofFn_iff.2 fun j => ⟨Z j, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => comapIdentityMemIntegralBound.2) (z1Impl j).1,
    (z1Impl j).2, rfl⟩, fun w m => ?_⟩
  generalize (List.ofFn fun i => D.e2 (Z i)).prod = G at *
  obtain ⟨f, e⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := D.aevalEqPolynomial (D.subDep y)))
  let A := LinearMap.toMatrix' ((D.aevalEqPolynomial (D.subDep y)).subtype ∘ₗ f)
  have A1 : ∀ x, A *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  have A2 : A.map (Rat.castHom ℂ) *ᵥ w = w := integralBoundLeLinearMap (W := LinearMap.eqLocus (mulVecLin _) .id) (fun x p => by
    change A.map _ *ᵥ _ = comapIdentity _
    rw [comapIdentityEqCastHom]
    exact (mapMatrixIdentity (Rat.castHom ℂ) A x).symm.trans (congrArg _ ((A1 x).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, p⟩)))))
      (subIsSymm t.symm w ▸ integralBoundMembership_5 t.symm (le m))
  have k : ∀ z : ℂ, z ≠ 0 → (G * (1 + (z - 1) • D.natDegreeNeEval_2 y + (z⁻¹ - 1) • D.pm y) * G⁻¹) *ᵥ w ∈ isPullbackSpec (t : ℂ →+* ℂ) W := fun z z0 =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ p => by
      have ev : ∀ M : FlipCondition D.n ℂ, φ (M *ᵥ w) = ∑ q : Fin D.n × Fin D.n, φ (Pi.single q.1 1) * w q.2 * M q.1 q.2 := fun M => by
        rw [pi_eq_sum_univ' (M *ᵥ w), map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have evalEqZero_5 : ∀ M : FlipCondition D.n ℂ, eval (fun q => (M * A.map (Rat.castHom ℂ)) q.1 q.2)
          (∑ q : Fin D.n × Fin D.n, MvPolynomial.C (φ (Pi.single q.1 1) * w q.2) * X q) = φ (M *ᵥ w) := fun M => by
        simp only [map_sum, eval_mul, eval_C, eval_X]
        rw [← ev, ← mulVec_mulVec, A2]
      refine (evalEqZero_5 _).symm.trans (z2Impl A _ (fun x => A1 x ▸ (f x).2) (fun σ u s mu => ?_) z z0)
      obtain ⟨a, r⟩ := powIdentity_205 (p := l) mu
      have measureInProof_2 := mk_iff.2 ⟨u, mu, r⟩
      obtain ⟨x, -, x1, x2Impl⟩ := matrixMemAdjoin P logLeNatAbs measureInProof_2 (k := k) (fun c p => s c (le_sup_left (a := k) p)) (dp σ (fun c p => s c (le_sup_right (a := k) p)) a measureInProof_2)
      have o : φ (((evalEqFderivGt a).map P.j).map t.symm *ᵥ w) = 0 := (Submodule.mem_dualAnnihilator φ).1 p _ (xMembership_37
        ((mapMatrixIdentity _ _ _).trans (congrArg (· *ᵥ (t ∘ w)) (Matrix.ext fun _ _ => t.apply_symm_apply _))) (adjoinLeSubmodule (s := {ad D.L ℂ (P.j ∘ x)})
          (fun _ e => e ▸ st _ x2Impl) (kMembership P.j (fun _ e => e ▸ Algebra.subset_adjoin (algebraMapIdentity_2 _ x)) x1) _ m))
      refine squeeze_zero (fun _ => v.ν.nonneg _) (fun j => ?_) (mul_zero (∑ q : Fin D.n × Fin D.n, v.ν (φ (Pi.single q.1 1) * w q.2)) ▸
        (tendstoGtAtTop (l := l)).const_mul _)
      rw [show (fun q : Fin D.n × Fin D.n => ((SubgroupZModCondition.isAlgebraicIff (u (l ^ j)) * A) q.1 q.2 : ℂ)) = fun q => ((u (l ^ j)).map (Int.cast : ℤ → ℂ) *
        A.map (Rat.castHom ℂ)) q.1 q.2 from funext fun q => by simp [mul_apply, SubgroupZModCondition.isAlgebraicIff], evalEqZero_5, ← v.ν.map_neg, ← zero_sub, ← o, ← map_sub,
        ← sub_mulVec, ev, Finset.sum_mul]
      refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun q _ => (map_mul v.ν _ _).trans_le (mul_le_mul_of_nonneg_left
        (.trans (le_of_eq ?_) (subfieldPure r j q.1 q.2)) (v.ν.nonneg _)))
      rw [← hvImpl, map_sub, map_sub, map_intCast, map_intCast]; rfl
  refine Set.mem_of_eq_of_mem (congrArg (t ∘ ·) ?_) ((isPullbackSpec (t : ℂ →+* ℂ) W).smul_mem (2 / 3) (sub_mem (k 2⁻¹ (by simp)) (k 2 (by simp))))
  rw [← sub_mulVec, ← smul_mulVec, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, comapIdentityIdentity_2, comapIdentityIdentity_5, noncommRing, noncommRing_2]
  congr 3
  module

omit hl in
theorem submoduleMemSubring {c : matrixSymplecticGroup g ℂ} (h : ∀ A : matrixSymplecticGroup g ℚ, SiegelModularVarieties.SubringIsHomogeneousOneData A → Commute ((Rat.castHom ℂ).mapMatrix A) c) : ∃ r : ℂ, c = r • 1 := by
  have k : ∀ S : matrixSymplecticGroup g ℚ, Sᵀ = S → Commute ((Rat.castHom ℂ).mapMatrix S) c := fun S e => by
    have := ((h (S * J _ ℚ) (by rw [SiegelModularVarieties.SubringIsHomogeneousOneData, transpose_mul, e, J_transpose]; noncomm_ring)).mul_left (h _ AdelicGaloisAction.arithmeticActionSubring.mulIdentity_253)).neg_left
    rwa [← map_mul, ← map_neg, mul_assoc, J_squared, mul_neg, neg_neg, mul_one] at this
  obtain ⟨r, e⟩ := mem_range_scalar_of_commute_single (M := c) fun i j d => by
    have := (k _ (transpose_single i i 1)).mul_left (k (single i j 1 + single j i 1) (by
      rw [transpose_add, transpose_single, transpose_single, add_comm]))
    rwa [← map_mul, mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ d, add_zero, mul_one, RingHom.mapMatrix_apply,
      map_single, map_one] at this
  exact ⟨r, by rw [← e, smul_one_eq_diagonal, scalar_apply]⟩
variable {π : SiegelModularVarieties.Pt g → MatrixMvPolynomialCondition D.n ℝ} (s : AdelicGaloisAction.InjectiveLinearMapCondition D ρ π)
include s
open AdelicGaloisAction AdelicGaloisAction.ShimuraDatumOperations in
theorem matrixIdentity_804 (hk : YPairCondition) (psImpl : AdelicGaloisAction.submoduleInProof_10) (sk : SubringSpanBoundCondition) (z : σ (C.ζ 3) = C.ζ 3) {v} (m : SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v) (c : SiegelModularVarieties.CoreCondition 3 (v 3) 1)
    (hb : ∀ j, coeffIffRange j b = SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap _ (v (l ^ j))) : ∃ a : FlipCondition D.n ℤ_[l], intermediateFieldMatrix C σ (π τ) (π τ) a ∧
      ∀ x, b.map (padicAlgCl_2 P) * matrixInProof_30 ρ ℂ x = matrixInProof_30 ρ ℂ (a.map (padicAlgCl_2 P) *ᵥ x) * b.map (padicAlgCl_2 P) := by
  obtain ⟨T, t1, t2⟩ := sk g D ρ π s
  obtain ⟨w, toSubmoduleInProof_3, hw⟩ := t2 σ τ τ v m c
  obtain ⟨y', u, mu, wittVector⟩ := (C.ex 3 σ three_pos dvd_rfl z).1 _ (T.wf _ _ _ _ toSubmoduleInProof_3).1
  have o : ∀ x : MatrixMvPolynomialCondition D.n ℝ, matrixInProof_4 (1 : FlipCondition D.n ℚ) *ᵥ x = x := fun x => by rw [matrixEqOne, one_mulVec]
  obtain ⟨β, b1Impl, b2Impl, b3Impl, -⟩ := hk D D (linExpSym C) T σ 1 _ y' (π τ) u w (psImpl g D ρ π s T t1 D C) ⟨by simp, rfl, fun x => by simp,
    fun x p => Set.mem_of_eq_of_mem (o x) p⟩ mu (by rwa [o])
  obtain ⟨u', p, -⟩ := (matrixEqZero_4 D (linExpSym C) _ _ _ _ mu).1
  obtain ⟨w', q, -⟩ := (matrixEqZero_4 D T _ _ _ _ toSubmoduleInProof_3).1
  have isUnitComap : ExpSymMatrixCondition u := fun N N' a b => (p.zModIdentity N N' a b).1
  have padicIntDistinct : ExpSymMatrixCondition w := fun N N' a b => (q.zModIdentity N N' a b).1
  have valuationEqOne_8 : mvPolynomialIsHomogeneous_2 u * mvPolynomialIsHomogeneous_2 u' = 1 := (mulEqSurjective _ _).symm.trans ((mapMatrixEqMul fun N a => (p.inv N a).2).trans submonoidDepCondition)
  have submoduleInProof_59 : mvPolynomialIsHomogeneous_2 w * mvPolynomialIsHomogeneous_2 w' = 1 := (mulEqSurjective _ _).symm.trans ((mapMatrixEqMul fun N a => (q.inv N a).2).trans submonoidDepCondition)
  rw [idealSpanIff isUnitComap padicIntDistinct, AdelicGaloisAction.idealSpanEqOne, mul_one] at b2Impl
  obtain ⟨β', i, i'⟩ := subsemiringDepEqMul b1Impl.1 b1Impl.2.1
  obtain ⟨B, rfl⟩ := existsNumMatrix (β := β) (padicIntDistinct.mul fun N N' a b => (p.zModIdentity N N' a b).2) (by rw [mulEqSurjective, b2Impl, mul_assoc, valuationEqOne_8, mul_one])
  obtain ⟨B', rfl⟩ := existsNumMatrix (β := β') (isUnitComap.mul fun N N' a b => (q.zModIdentity N N' a b).2) (by
    rw [mulEqSurjective, ← mul_one (AdelicGaloisAction.idealSpan_2 β'), ← submoduleInProof_59, b2Impl, ← mul_assoc, ← mul_assoc, ← AdelicGaloisAction.idealSpanIdentity, i', AdelicGaloisAction.idealSpanEqOne, one_mul])
  have gg : B * B' = 1 := injectiveInProof_5 ((mulIdentity_7 _ _).trans (i.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have cg := (subalgebraIffIdeal ((ExpSymMatrixCondition.const B).mul isUnitComap) padicIntDistinct).2 (by rw [mulEqSurjective, ofRealHomInProof, b2Impl])
  have ac : arithmeticAction ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ = (matrixInProof_4 (isAlgebraicIff B)).mulVec := funext fun x => congrArg (· *ᵥ x)
    (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have mk := ((matrixEqZero_4 D (linExpSym C) _ _ _ _ mu).2.2.1 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ (((canonicalHeights D 3).1 _).2 ⟨⟨fun x => injectiveInProof_5 (by
    rw [mulIdentity_7, mulIdentity_7, castRingHomEq_3, castRingHomEq_3, castInProof]; exact b1Impl.2.2.1 _), ac ▸ (specIdentity_2 D D _ b1Impl).1⟩, expSym_2 (isSymmInProof
      (by simpa only [mul_one] using expSym_8 B wittVector))
      (expSym_2 (cg 3 three_pos) (T.wf _ _ _ _ toSubmoduleInProof_3).2.2.1)⟩)).1
  rw [ac, ← b3Impl] at mk
  obtain ⟨a, r⟩ := powIdentity_205 (p := l) (C := C) mk
  refine ⟨a, mk_iff.2 ⟨_, mk, r⟩, fun x => ?_⟩
  obtain ⟨E, e1, e2⟩ := weierstrassPIdentity (U := ⊤) (ρ := ρ) (m := 1) fun a _ => ((s.2.2.1 _).1 ⟨a, rfl⟩).imp fun _ e => by rw [e, Nat.cast_one, one_smul]
  simp only [Nat.cast_one, one_smul] at e1 e2
  have evalEqSuccAbove : ∀ x : MatrixMvPolynomialCondition D.n ℂ, x ∈ integralBound ⊤ := fun x => toCMemIntegralBound.2 fun _ => trivial
  rw [← e2 _ (evalEqSuccAbove _), ← e2 _ (evalEqSuccAbove _)]
  refine (wMembership_6 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (padicAlgCl_2 P)) ∘ₗ rangeInclusion ℂ E) (LinearMap.mulRight ℂ (b.map (padicAlgCl_2 P)) ∘ₗ
    rangeInclusion ℂ E ∘ₗ (a.map (padicAlgCl_2 P)).mulVecLin))).2 (fun x _ => ?_) (evalEqSuccAbove x)
  have e : b * rangeInclusion _ E (isIntegrallyClosedMvPolynomial _ x) = rangeInclusion _ E (a *ᵥ isIntegrallyClosedMvPolynomial _ x) * b := bIdentity_26 fun j => by
    have := SiegelModularVarieties.MumfordTateBounds.coreConditionIff.1 (hw _ (inlGtInr (p := l) (j := j)) x _ _ (e1 _ trivial) (e1 _ trivial))
    have r₀ : ∀ x, coeffIffRange j (rangeInclusion _ E x) = rangeInclusion _ E (toZModPow (p := l) j ∘ x) := fun x => rangeInclusionIdentity_2 _ x
    have r' : ∀ x, SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap (l ^ j) (rangeInclusion _ E x) = rangeInclusion _ E (isIntegrallyClosedMvPolynomial _ x) := fun x => rangeInclusionIdentity_2 _ x
    simp only [map_mul, r₀, r', hb, mapIntCastComapIdentityEq] at this ⊢
    rwa [Ab.polynomialIdentity ((r j).trans (expSymIffCastRingHom.1 (cg _ inlGtInr)))]
  change b.map (padicAlgCl_2 P) * rangeInclusion ℂ E _ = rangeInclusion ℂ E (_ *ᵥ _) * b.map (padicAlgCl_2 P)
  rw [submoduleSubgroupZModEq, ← mapIntCastComapIdentityEq (padicAlgCl_2 P), ← rangeInclusionIdentity_2, ← rangeInclusionIdentity_2, ← Matrix.map_mul, ← Matrix.map_mul, e]
omit hl in
theorem nMembership_14 (pairIdentity : ∀ c : ℂ, (∀ σ : valuationSubringArithmeticAction, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (h : τ ∈ SiegelModularVarieties.pNeEval g) {N : Submodule ℂ (matrixSymplecticGroup g ℂ)}
    (n1 : 1 ∈ N) (n2Impl : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) (toNNRealSubmodule : ∀ t : valuationSubringArithmeticAction, ∀ a ∈ N, a.map t ∈ N) (powBoundInProof_3 : (ofRealIdentity τ).map ofReal ∈ N)
    {Λ : matrixSymplecticGroup g ℂ} {x} (m : x ∈ integralBound (D.subDep (π τ))) (e : ∀ z ∈ integralBound ⊤, Λ * matrixInProof_30 ρ ℂ z - matrixInProof_30 ρ ℂ z * Λ = matrixInProof_30 ρ ℂ (ad D.L ℂ x *ᵥ z)) : Λ ∈ N := by
  have evalEqSuccAbove : ∀ x : MatrixMvPolynomialCondition D.n ℂ, x ∈ integralBound ⊤ := fun x => toCMemIntegralBound.2 fun _ => trivial
  have hom := fun x z => integralBoundEqMatrix_3 (U := ⊤) (fun x _ z _ => s.2.2.2.1 x z) x (evalEqSuccAbove x) z (evalEqSuccAbove z)
  obtain ⟨r, p⟩ := submoduleMemSubring (c := Λ - matrixInProof_30 ρ ℂ x) fun A p => by
    obtain ⟨z, rfl⟩ := (s.2.1 A).1 p
    rw [RingHom.mapMatrix_apply, show (ρ z).map (Rat.castHom ℂ) = _ from (matrixEqCast ρ ℂ z).symm]
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -((e _ (evalEqSuccAbove fun i => z i)).trans (hom _ _))
  rw [eq_add_of_sub_eq p]
  refine add_mem (N.smul_mem r n1) (integralBoundLeLinearMap (W := N.comap (matrixInProof_30 ρ ℂ)) (fun z p => comapIdentityEqCastHom z ▸ (sInf_le ⟨fun a p b q => ?_, comapIdentityMemIntegralBound.1
    (algebraMapIdentity_4 pairIdentity (W := N.comap (matrixInProof_30 ρ ℂ)) (fun t w p =>
      Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (matrixIdentity_455 (t : ℂ →+* ℂ) ρ w).symm (toNNRealSubmodule t _ p))) (fun q p => comapIdentityEqCastHom q ▸ toCMemIntegralBound_2 p) ?_)⟩ :
        D.subDep (π τ) ≤ isPullbackSpec (Rat.castHom ℂ) (N.comap (matrixInProof_30 ρ ℂ))) p) m)
  · exact xMembership_37 (colIdentityEqAlgebraMap _ a b) (Submodule.mem_comap.2 (hom _ _ ▸ n2Impl _ p _ q))
  · refine (N.smul_mem_iff (two_ne_zero (α := ℂ))).1 (Set.mem_of_eq_of_mem ?_ powBoundInProof_3)
    rw [matrixIdentity_176, s.2.2.2.2.2 τ h]
    exact Matrix.ext fun _ _ => (ofReal_mul 2 _).symm

end PureShimura.BinaryPolynomialImpl.subgroupInProof_3
