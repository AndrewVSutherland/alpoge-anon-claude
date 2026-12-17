import Mathlib
import P.PureShimuraVarieties.LieLattices.ExtMulVecLin
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard
import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModEqSingle
import P.PureShimuraVarieties.AdicGaloisImages.MvPolynomial

set_option autoImplicit false

namespace PureShimura.SpecialClosureComplexity
open Matrix
variable (S : EvenAevalIdentityValuationData)

theorem normLeC_26 {α : ℂ} (h : IsAlgebraic ℚ α) : ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, ‖σ α‖ ≤ C := by
  have hp : minpoly ℚ α ≠ 0 := minpoly.ne_zero h.isIntegral
  obtain ⟨C, hC⟩ := ((Polynomial.rootSet_finite (minpoly ℚ α) ℂ).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨C, fun σ => hC ⟨σ α, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  have e := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom α (minpoly ℚ α)
  rw [minpoly.aeval, map_zero] at e
  exact e

theorem dNeIsIntegral_3 {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  have h' : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have key : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • z) := by
    first
    | exact h'.exists_integral_multiple
    | exact IsAlgebraic.exists_integral_multiple h'
    | (obtain ⟨d, hd, hi⟩ := h'.exists_integral_multiple; exact ⟨d, hd, hi⟩)
    | (obtain ⟨x, d, hd, hx⟩ := hZsmulEqMulMulComm h'; exact ⟨d, hd, by rw [zsmul_eq_mul, mul_comm]; exact hx ▸ x.2⟩)
  obtain ⟨d, hd, hi⟩ := key
  exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩

theorem existsIntermediateFieldSubalgebra (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : PureShimura.F.LieClosureCondition) (mkHu : PureShimura.F.CardMvPolynomialCondition) (D : Dt) :
    ∃ (y : MatrixMvPolynomialCondition D.n ℝ) (k : IntermediateField ℚ ℂ) (η : ℝ), (S.C D).subalgebraInProof k y ∧ (S.C D).DerivationMvPolynomialCondition k y η := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have adm : D.IntegralIdentityLogCondition ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, PureShimura.L.yMemSubmodule⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, (lieClosure D).2.2 ⊤ D.y₀ adm⟩
  have cm : D.FiniteDimensionalStarCondition y := hy.2
  have alg : ∀ i j, IsAlgebraic ℚ ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := fun i j =>
    mem_algebraicClosure_iff.1 (PureShimura.AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure auImpl lieClosure mkHu (S.C D) (by norm_num) (dvd_refl 3) cm i j)
  have isAlgebraicInProof_23 : IsAlgebraic ℚ ((S.C D).ζ 3) := ((S.C D).base 3 (by norm_num) (dvd_refl 3)).2
  set T : Set ℂ := insert ((S.C D).ζ 3)
    (Set.range fun p : Fin ((S.C D).r 3) × Fin ((S.C D).r 3) => (S.C D).θ 3 y p.1 / (S.C D).θ 3 y p.2) with argumentInProof
  have hT : ∀ x ∈ T, IsIntegral ℚ x := by
    rintro x (rfl | ⟨p, rfl⟩)
    · exact isAlgebraicInProof_23.isIntegral
    · exact (alg p.1 p.2).isIntegral
  haveI : Finite T := ((Set.finite_range _).insert _).to_subtype
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin hT
  have mem : ∀ i j, (S.C D).θ 3 y i / (S.C D).θ 3 y j ∈ IntermediateField.adjoin ℚ T := fun i j =>
    IntermediateField.subset_adjoin ℚ T (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have hinImpl : (S.C D).subalgebraInProof (IntermediateField.adjoin ℚ T) y :=
    ⟨cm.1, fd, IntermediateField.subset_adjoin ℚ T (Set.mem_insert _ _), mem⟩
  refine ⟨y, IntermediateField.adjoin ℚ T, ?_⟩
  by_cases h0 : ∀ i, (S.C D).θ 3 y i = 0
  · refine ⟨0, hinImpl, le_refl _, 1, one_ne_zero, fun i => ?_⟩
    simp only [h0 i, mul_zero, map_zero, norm_zero, Real.exp_zero]
    exact ⟨zero_mem _, isIntegral_zero, fun _ => zero_le_one⟩
  push_neg at h0
  obtain ⟨j, hj⟩ := h0
  choose d hd hi using fun i => dNeIsIntegral_3 (alg i j)
  set d0 : ℤ := ∏ i, d i with hd0Impl
  have hD0NeProdNeZeroIff : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have integrableVolume : ∀ i, IsIntegral ℤ ((d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j)) := by
    intro i
    have e : (d0 : ℂ) = ((∏ i' ∈ Finset.univ.erase i, d i' : ℤ) : ℂ) * (d i : ℂ) := by
      rw [← Int.cast_mul, hd0Impl, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [e, mul_assoc]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i' ∈ Finset.univ.erase i, d i')).mul (hi i)
  choose C hC using fun i => normLeC_26 ((integrableVolume i).tower_top (A := ℚ)).isAlgebraic
  refine ⟨Real.log (1 + ∑ i, |C i|), hinImpl, Real.log_nonneg (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)]),
    (d0 : ℂ) / (S.C D).θ 3 y j, div_ne_zero (Int.cast_ne_zero.2 hD0NeProdNeZeroIff) hj, fun i => ?_⟩
  have e : (d0 : ℂ) / (S.C D).θ 3 y j * (S.C D).θ 3 y i = (d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := by ring
  rw [e]
  refine ⟨(IntermediateField.adjoin ℚ T).mul_mem (intCast_mem _ _) (mem i j), integrableVolume i, fun σ => ?_⟩
  rw [Real.exp_log (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)])]
  have h1 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i))
  linarith [hC i σ]

def AevalIffCondition_2 : Prop := ∀ D : Dt, InvariantKernel.PlaceValuationIdentityCondition D → ∃ b : ℕ, ∀ (x : MatrixMvPolynomialCondition D.n ℝ) (δ : FlipCondition D.n ℚ) (N : ℕ), D.Hom D δ → SubgroupZModCondition.MvPolynomialIsHomogeneousCondition_2 N δ →
  x ∈ D.X → (∀ y ∈ D.X, W.aevalIff_2 δ y = y ↔ y = x) →
    ∃ t : MatrixMvPolynomialCondition D.n ℤ, E.IntermediateFieldMatrixSubmoduleData D ⊤ t x ∧ |t ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ)

theorem cenEqTop (D : Dt) : D.cenImpl ⊥ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  refine (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun hz => ?_
  rw [(Submodule.mem_bot ℚ).1 hz]
  simp [LinearMap.mem_ker, ad]

theorem lieClosureMkHu_3 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : PureShimura.F.LieClosureCondition) (mkHu : PureShimura.F.CardMvPolynomialCondition) (fullEqSingle : AevalIffCondition_2) : DetRankCondition S := by
  intro leRflDep D cr
  obtain ⟨c, hc⟩ := leRflDep D cr
  obtain ⟨b, hb⟩ := fullEqSingle D cr
  obtain ⟨y, k, η, hinImpl, hh⟩ := existsIntermediateFieldSubalgebra S auImpl lieClosure mkHu D
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    ⟨⌈(Module.finrank ℚ k : ℝ) + η + 3⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  refine ⟨(m + b) * c, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) hinImpl hh ⟨TorCondition.submoduleMemBot hinImpl.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [zeroLocusGt]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [cenEqTop]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [cenEqTop]; exact PureShimura.L.yMemSubmodule⟩ (by rw [cenEqTop]; exact hp) ht
  obtain ⟨k', -, hfin, hin', hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have hXLeMax : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hXLeMax c
  refine ⟨k', hin', ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX

section fullEqSingle
variable {D : Dt}

def linearMapKer_2 (δ : FlipCondition D.n ℚ) : CoeffConstantZeroCondition D.n := LinearMap.ker (δ - 1).mulVecLin

theorem iffLinearMapMemKer {δ : FlipCondition D.n ℚ} {v : MatrixMvPolynomialCondition D.n ℚ} : v ∈ linearMapKer_2 δ ↔ δ *ᵥ v = v := by
  simp [linearMapKer_2, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem submoduleIffAevalIff {δ : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} : y ∈ submoduleInProof_2 (linearMapKer_2 δ) ↔ W.aevalIff_2 δ y = y := by
  constructor
  · intro h
    have hle : submoduleInProof_2 (linearMapKer_2 δ) ≤ LinearMap.eqLocus (SubgroupZModCondition.matrixInProof_4 δ).mulVecLin LinearMap.id := PureShimura.L.submoduleIff.2 fun v hvImpl => by
      show SubgroupZModCondition.matrixInProof_4 δ *ᵥ isAdicCompleteIdeal v = isAdicCompleteIdeal v
      have e : SubgroupZModCondition.matrixInProof_4 δ *ᵥ isAdicCompleteIdeal v = isAdicCompleteIdeal (δ *ᵥ v) := by
        funext i
        simp [SubgroupZModCondition.matrixInProof_4, isAdicCompleteIdeal, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [e, iffLinearMapMemKer.1 hvImpl]
    exact hle h
  · intro h
    refine PureShimura.L.toRMemSubmodule.2 fun φ => iffLinearMapMemKer.2 ?_
    rw [← PureShimura.L.matrixIdentity_24]
    exact congrArg (φ ∘ ·) h

theorem valueEqZero_919 : isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 := funext fun i => by simp [isAdicCompleteIdeal]

theorem submoduleMemTop (δ : FlipCondition D.n ℚ) (x : MatrixMvPolynomialCondition D.n ℝ) (hxp : x ∈ pts D.L) (hxV : x ∈ submoduleInProof_2 (linearMapKer_2 δ)) (j₀ : ℕ)
    (hlowImpl : ∀ j < j₀, ∀ a ∈ linearMapKer_2 δ, MvPolynomial.eval a (mvPolynomialInProof_425 D.L j) = 0) (t : MatrixMvPolynomialCondition D.n ℤ)
    (htV : E.IntermediateFieldMatrixSubmoduleData D (linearMapKer_2 δ) t x) (hP : MvPolynomial.eval (zeroLocusGt t) (mvPolynomialInProof_425 D.L j₀) ≠ 0) : E.IntermediateFieldMatrixSubmoduleData D ⊤ t x := by
  refine ⟨Submodule.mem_top, fun a _ ha => ?_⟩
  have hMulIdentityIdentity_3 : ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := htV.2 _ htV.1 (PureShimura.L.valueEqZero_5 _)
  have htx : ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt t)) *ᵥ x = 0 := by rw [PureShimura.L.mulVecDotProductEq, hMulIdentityIdentity_3, neg_zero]
  have normAddLe : isAdicCompleteIdeal (zeroLocusGt t) ∈ submoduleInProof_2 (linearMapKer_2 δ) := PureShimura.TorCondition.toRMemSubmodule htV.1
  have hcoefImpl : ∀ j : ℕ, (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt t))).charpoly.coeff j = ((ad D.L ℚ (zeroLocusGt t)).charpoly.coeff j : ℝ) := by
    intro j
    have e : ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt t)) = (ad D.L ℚ (zeroLocusGt t)).map (Rat.castHom ℝ) :=
      (matrixMapApplyEq_3 D.L (Rat.castHom ℝ) (zeroLocusGt t)).symm
    rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hP' : (ad D.L ℚ (zeroLocusGt t)).charpoly.coeff j₀ ≠ 0 := by
    rw [← mvPolynomialEqCharpoly]
    first
    | exact hP
    | simpa [MvPolynomial.coe_aeval_eq_eval] using hP
    | simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval] using hP
  have hminImpl : ∀ a b : ℝ, (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt t))).charpoly.natTrailingDegree ≤
      (ad D.L ℝ (a • isAdicCompleteIdeal (zeroLocusGt t) + b • x)).charpoly.natTrailingDegree := by
    intro a b
    have h1 : (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt t))).charpoly.natTrailingDegree ≤ j₀ := by
      apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [hcoefImpl]
      exact_mod_cast hP'
    refine h1.trans (Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun j hj => ?_)
    rw [← mvPolynomialEqCharpoly]
    exact mvPolynomialEqZero_62 _ _ (fun a' ha' => hlowImpl j hj a' ha') _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ normAddLe) (Submodule.smul_mem _ _ hxV))
  refine valueEqZero_636 D.L (isAdicCompleteIdeal (zeroLocusGt t)) x htx hxp.1 hminImpl (isAdicCompleteIdeal a) ?_
  rw [PureShimura.L.mulVecDotProductEq, PureShimura.TorCondition.matrixIdentity_12, ← PureShimura.TorCondition.matrixIdentity_113, ha, valueEqZero_919, neg_zero]

noncomputable def rangeTotalDegree (D : Dt) : ℕ := ∑ j ∈ Finset.range (D.n + 1), (mvPolynomialInProof_425 D.L j).totalDegree

theorem mvPolynomialNeZero_30 (D : Dt) (a : MatrixMvPolynomialCondition D.n ℚ) : MvPolynomial.eval a (mvPolynomialInProof_425 D.L D.n) ≠ 0 := by
  rw [show MvPolynomial.eval a (mvPolynomialInProof_425 D.L D.n) = MvPolynomial.aeval a (mvPolynomialInProof_425 D.L D.n) by
    first
    | rfl
    | simp [MvPolynomial.coe_aeval_eq_eval]]
  rw [mvPolynomialEqCharpoly]
  have hm := Matrix.charpoly_monic (ad D.L ℚ a)
  have hd : (ad D.L ℚ a).charpoly.natDegree = D.n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 := hm.coeff_natDegree
  rw [hd] at h1
  rw [h1]
  exact one_ne_zero

theorem subgroupZModLePow (D : Dt) : ∃ c : ℕ, ∀ (x : MatrixMvPolynomialCondition D.n ℝ) (δ : FlipCondition D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.aevalIff_2 δ y = y ↔ y = x) → AdelicGaloisAction.SubmoduleSpanCondition (linearMapKer_2 δ) B →
      ∃ t : MatrixMvPolynomialCondition D.n ℤ, E.IntermediateFieldMatrixSubmoduleData D ⊤ t x ∧ ∀ i, |t i| ≤ (B + rangeTotalDegree D + 2) ^ c := by
  classical
  obtain ⟨c, hc⟩ := PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition.subgroupZModEqSingle D
  refine ⟨c, fun x δ B hδ hx hfix hIdealExistsLeMaximal => ?_⟩
  have hxV : x ∈ submoduleInProof_2 (linearMapKer_2 δ) := submoduleIffAevalIff.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ linearMapKer_2 δ, MvPolynomial.eval a (mvPolynomialInProof_425 D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, mvPolynomialNeZero_30 D 0⟩
  have hMulLeAdd := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, mvPolynomialNeZero_30 D 0⟩
  have hlowImpl : ∀ j < Nat.find ex, ∀ a ∈ linearMapKer_2 δ, MvPolynomial.eval a (mvPolynomialInProof_425 D.L j) = 0 := by
    intro j hj a ha
    by_contra hNeInProof
    exact Nat.find_min ex hj ⟨a, ha, hNeInProof⟩
  have hsub : D.Sub (linearMapKer_2 δ) := fun u hu u' hu' => iffLinearMapMemKer.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, iffLinearMapMemKer.1 hu, iffLinearMapMemKer.1 hu'])
  have hNormalIdentity : D.SubSubmoduleCondition (linearMapKer_2 δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ submoduleInProof_2 (linearMapKer_2 δ), ad D.L ℝ y *ᵥ isAdicCompleteIdeal u ∈ submoduleInProof_2 (linearMapKer_2 δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, hvImpl, rfl⟩ := hy
        rw [PureShimura.TorCondition.matrixIdentity_12, ← PureShimura.TorCondition.matrixIdentity_113]
        exact PureShimura.TorCondition.toRMemSubmodule (hsub v hvImpl u hu)
      | zero => simp [PureShimura.L.valueEqZero]
      | add y z _ _ hy hz =>
        rw [PureShimura.L.addIdentity_2, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [PureShimura.L.matrixMapSmulEq, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (mvPolynomialInProof_425 D.L (Nat.find ex)).totalDegree ≤ rangeTotalDegree D :=
    Finset.single_le_sum (f := fun j => (mvPolynomialInProof_425 D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', hPowBound_161, hEvalGtElim, hbdImpl⟩ := hc (linearMapKer_2 δ) x B (rangeTotalDegree D) _ hNormalIdentity hIdealExistsLeMaximal hκ hMulLeAdd
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (submoduleIffAevalIff.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, submoduleMemTop δ x' (connectedComponentIn_subset _ _ hx) hxV _ hlowImpl t hPowBound_161 hEvalGtElim, hbdImpl⟩
end fullEqSingle

end PureShimura.SpecialClosureComplexity
