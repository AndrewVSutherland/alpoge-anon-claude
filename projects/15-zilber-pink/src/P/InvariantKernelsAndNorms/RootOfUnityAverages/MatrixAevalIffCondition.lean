import P.InvariantKernelsAndNorms.RootOfUnityAverages.Subalgebra
import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CentralizerPairTheory
open Matrix NormedSpace TraceFormEmbeddings PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory Module
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (instValuationSubringMax CardSubMembershipCondition)
open InvariantKernel.A
open sourceInProof (kroneckerMapEqTrace iffAndCongrLeftMulVecMulVec rankIdentity_2 isHomogeneousMemAlgebraMap mapDomainEqDegree normedSpaceMemS aevalMemS)

variable {D₀ : Dt} {m₀ : ℕ} (ρ₀ : Fin D₀.n → FlipCondition m₀ ℚ) (matrixInProof_953 a₀ : FlipCondition m₀ ℚ) (z₀ : FlipCondition m₀ ℝ) (y₀ : MatrixMvPolynomialCondition D₀.n ℝ) (t₀ : Fin 2 → FlipCondition D₀.n ℚ)
  (e₀ : Fin 2 → FlipCondition m₀ ℚ)
def MatrixAevalIffCondition (η : ℝ) : Prop := ∀ D ι X t m ρ ψ a z e q, PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → subsemiringMvPolynomial (m := m) ρ ψ a z (aevalIff_2 ι y₀) t e X q →
  SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e X → ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x,
    (∀ i, InvariantKernel.submonoidInProof_4 D B (α i) ∧ l i * α i = α i * t i ∧ subringInProof_7 ρ ψ a (matrixInProof_6 (α i)) (e i) (e' i)) →
      InvariantKernel.AevalIffSubgroupCondition D (aevalIff_2 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem posSubmoduleCompletionEq : MatrixAevalIffCondition_2 = ∀ D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀, CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, MatrixAevalIffCondition ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ η := rfl
theorem valuePos_146 (pos : MatrixPosDefCondition_3) {F : ℕ → ℕ} (grImpl : PureShimuraBounds.submoduleCompletion F) (eta : PureShimuraBounds.submoduleInProof_47.ValuationSubringPolynomialCondition F) {R : ℕ} (b : PureShimuraBounds.ContainsSpecialLinearImpl R) (sl : PureShimuraBounds.submoduleInProof_47.submoduleInProof_25 R D₀) (matrixInProof_60 : m₀ ≤ R)
    (ay : PureShimuraBounds.MvPolynomialMatrixCondition ℝ R y₀) (al : PureShimuraBounds.MvPolynomialMatrixCondition ℝ R (fun i => matrixInProof_6 (ρ₀ i), matrixInProof_6 matrixInProof_953, matrixInProof_6 a₀, fun i => matrixInProof_6 (t₀ i), fun i => matrixInProof_6 (e₀ i)))
    (d : CardSubMembershipCondition ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀) : 0 < F R ∧ MatrixAevalIffCondition ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ (F R : ℝ)⁻¹ := by
  have subfieldInProof_4 : 0 < F R := ((ack_pos 6 _).trans_eq (Function.iterate_succ_apply' (ack 6) 8 R).symm).trans_le (grImpl.le R)
  obtain ⟨p, mp, p0, pp, hη⟩ := eta D₀ m₀ ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ R b sl matrixInProof_60 ay al d
  have hcoordEach : (0 : ℝ) < F R := Nat.cast_pos.2 subfieldInProof_4
  simp only [← le_inv_mul_iff₀ hcoordEach] at hη
  have hValuePos_3 := inv_pos.2 hcoordEach
  refine ⟨subfieldInProof_4, ?_⟩
  generalize (F R : ℝ)⁻¹ = η at hη hValuePos_3
  clear eta grImpl b sl ay al
  rintro D ι X t m ρ ψ a z e q toAffinePoint ex r ⟨κ, prodEqZero, -⟩ B T α l e' x hα ⟨-, -, h, heightLeExp, topEquivFin⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => commuteMatrix_6 (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (prodEqZero b).1
  have on : ∀ x, Commute (matrixInProof_6 a₀) x → ∃ y, (x, y) ∈ submoduleCompletion κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (submoduleCompletion κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, matrixMemSubmoduleCompletion κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (aMemAdjoin_2 q₀ k₀ d.hcAnd c.symm)
    exact ⟨_, u⟩
  have optionEquivLeftEqPolynomial : ∀ c ∈ Algebra.adjoin ℝ {matrixInProof_6 a₀}, ∃ c' ∈ Algebra.adjoin ℝ {matrixInProof_6 a}, (c, c') ∈ submoduleCompletion κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (sourceInProof.mvPolynomialMemAdjoin ((prodEqZero ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), aevalMemS (matrixMemSubmoduleCompletion κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (matrixInProof_6 (e₀ i), matrixInProof_6 (e i)) ∈ submoduleCompletion κ := fun i => by
    obtain ⟨w, u⟩ := on _ (singleIdentity q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := replaceSubmoduleCompletionEq u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (prodEqZero b).2.2.2.1 i this ▸ matrixMemSubmoduleCompletion κ b
  have hElimCardIdentity : ∀ u, (elimCard_3 ρ₀ u, elimCard_3 ρ (matrixInProof_4 ι *ᵥ u)) ∈ submoduleCompletion κ := fun u => by
    rw [show elimCard_3 ρ (matrixInProof_4 ι *ᵥ u) = _ from sourceInProof.sumIdentity_126 ρ (matrixInProof_4 ι) u, elimCard_3, prod_mk_sum]
    exact sum_mem fun j _ => (submoduleCompletion κ).smul_mem (x := (_, _)) (by
      have := matrixMemSubmoduleCompletion κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(prodEqZero _).2.2.1 j rfl, matrixEqElimCard] at this) _
  obtain ⟨p', hEqZeroOfMulVecEqZeroIdentity, gp⟩ := optionEquivLeftEqPolynomial p mp
  have hMulEqSubEqZero : p' * p' = p' := sub_eq_zero.1 (yEqZero_24 (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, divisorsImageInr, hY, P0⟩ : ∃ ε Y, matrixInProof_40 D ε ∧ Y ∈ Algebra.adjoin ℝ {matrixInProof_6 a} ∧ (∀ u, elimCard_3 ρ (ε *ᵥ u) = Y * elimCard_3 ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := valueEqZero_81 D
    obtain ⟨-, -, -, ht⟩ := sourceInProof.hat (R := ℝ) q₁
    choose Y divisorsImageInr hY using fun j => ht (ε j) (E.TraceCompCommExtIffMulVecTheory.mvPolynomialIff_2.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := sourceInProof.natDegreeEqPolynomial q₁ r.pair.2.2 r.hcAnd r.cut.1.1
    obtain rfl : p' = 0 := sourceInProof.completeSpaceCoeMemConnected hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (sourceInProof.adjugateEqA (divisorsImageInr j)) (hY j), zero_mul]
    refine p0 (primrecGtEncode fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := replaceSubmoduleCompletionEq gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ detIdentity_2 q₀.cm.2.2.2.1 (sourceInProof.adjoinMembership_10 φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := bijectiveKer toAffinePoint pm
  have endInProof_4 := mul_mem hEqZeroOfMulVecEqZeroIdentity divisorsImageInr
  let 𝓡 := subalgebraInProof_8 κ (p' * Y) fun w u => (mulIdentity_34 (gc u).2.symm endInProof_4).symm
  have le : ∀ {w}, w ∈ submoduleCompletion κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← mulIdentity_34 (mulIdentity_34 rfl hEqZeroOfMulVecEqZeroIdentity).symm divisorsImageInr, ← mul_assoc, hMulEqSubEqZero]⟩
  have r2 : ∀ x, (elimCard_3 ρ₀ (s *ᵥ x), elimCard_3 ρ x) ∈ 𝓡 := fun x => ⟨_, hElimCardIdentity _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.psImpl]⟩
  have all := adjoinEqTop (D := D) (P := fun g => ∃ g₀ ∈ subgroupInProof_4 D₀, ∃ A₀ A, Lift ρ₀ matrixInProof_953 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * matrixInProof_4 ι)) = 1 - s * (ε * matrixInProof_4 ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, oneMemSubgroup, 1, 1, liftEqOne, liftEqOne, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, a4Impl⟩ => ⟨_, mulMemSubgroup (expMemSubgroup _) m₀, _, _, liftIdentity_2 (liftExp q₀ (s *ᵥ x)) u₀, liftIdentity_2 (liftExp q₁ x) u,
      mul_mem (normedSpaceMemS (S := mapDomainEqDegree s) (mulIdentity_421 pm S x)) (show (g₀, g) ∈ mapDomainEqDegree s from a1), by
      have := normedSpaceMemS (S := mapDomainEqDegree (1 - s * (ε * matrixInProof_4 ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, matrixIdentity_447 S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (normedSpaceMemS (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem a4Impl (normedSpaceMemS (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := isAlgebraicLeN q₁ h heightLeExp
  have lamBinEntropy := fun i => mulMemSubgroup (subgroupMembership heightLeExp) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 a4Impl using fun i => all _ (lamBinEntropy i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : Dt} {ω} {t : FlipCondition D.n ℚ}, subalgebraMatrix D ω → (∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) → matrixInProof_6 t * ω = ω * matrixInProof_6 t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {matrixInProof_6 _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm matrixInProof_82) (submoduleMembership_26 c) _ rfl
    rw [vanishingIdealIff S.psImpl S.starIdentity_2 (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((mulIdentity_4 (t i) ι).symm.trans ((congrArg matrixInProof_4 (ex i).1).trans (mulIdentity_4 ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (cardEqA (lamBinEntropy i)).1 (cardEqA (m₀ i)).2]
    refine signIdentity_2 pm S d.cut.existsMvPolynomialIdeal.2.2.2 r.cut.2.1 hValuePos_3.le (fun v => ?_) v
    rw [← subringMatrixIdentityEq_2 heightLeExp, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show matrixInProof_6 (l i) * matrixInProof_6 (α i) = matrixInProof_6 (α i) * matrixInProof_6 (t i) from
      (map_mul matrixInProof_82 _ _).symm.trans ((congrArg matrixInProof_82 (hα i).2.1).trans (map_mul matrixInProof_82 _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (connectedComponentInSubsetIsClosed heightLeExp).1.1]
    simpa only [← mul_assoc, (cardEqA heightLeExp).1, one_mul, mul_assoc _ (matrixInProof_6 (α i)), (cardEqA (hα i).1.2.1).1, mul_one] using topEquivFin i v⟩
  clear hη topEquivFin all ex toAffinePoint prodEqZero
  have subalgebraMatrixOfReal := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (singleIdentity q₀ i)).mul_left (mulEqOne_8 q₀ (m₀ i) (u₀ i)).2.1).symm
  have matrixZModEqEval := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (a4Impl i)
  have logInProof_5 : ∀ i, A i * matrixInProof_6 (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * matrixInProof_6 (e' i) := fun i => by
    obtain ⟨C, submoduleInProof_74, c⟩ := (hα i).2.2
    have v := liftIdentity_2 (mulEqOne_8 q₁ (lamBinEntropy i) (u i)) (liftIdentity_2 (mulEqOne_8 q₁ heightLeExp uH) submoduleInProof_74)
    rw [(cardEqA (lamBinEntropy i)).2] at v
    have := mulIdentity_34 (singleIdentity q₁ i) (aMemAdjoin r.hcAnd v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (mulEqDet q₁ submoduleInProof_74).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (mulEqDet q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := mulIdentity_235 (Q := matrixInProof_6 matrixInProof_953 * wyImpl ρ₀ z₀ y₀) (a := matrixInProof_6 a₀) k₀ (by
      rw [← mul_assoc, matrixIdentity_128 q₀, neg_mul, mul_assoc, (commuteInProof_3 q₀ (.refl _) (commuteElimCard q₀ y₀).symm).eq, mul_assoc])
    ((detIdentity_2 q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map matrixInProof_82) (subalgebraMatrixOfReal 1) ((subalgebraMatrixOfReal 0).mul_right (mulIdentity_34 rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← mulIdentity_34 (subalgebraMatrixOfReal 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, matrixIdentity_372 q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := filterIff_6 (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (matrixZModEqEval 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (matrixZModEqEval 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * matrixInProof_6 (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * matrixInProof_6 (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have hIntegrableOnIdentity := mulEqDet q₁ uH
  clear matrixZModEqEval subalgebraMatrixOfReal rk a1 a2 a3 a4Impl u₀ m₀ ge hElimCardIdentity hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm lamBinEntropy
  rw [rankIdentity_2 (e' 1) (e' 0)]
  refine Nat.add_le_add_left (totalDegreeEqAeval r endInProof_4 P0 (gc g₃).2 uH.2.1 hIntegrableOnIdentity.1 (fun b cbImpl => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (FlipCondition m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {matrixInProof_6 a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (matrixInProof_6 a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, mulIdentity_34 w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := aMemAdjoin_2 q₁ r.pair.2.2 r.hcAnd cbImpl.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {matrixInProof_6 a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, matrixInProof_8, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, commuteElimCard q₁ _, ((one_mul _).trans (elimCardEqMatrix j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := optionEquivLeftEqPolynomial c₀ m₀
    have := filterIff_6 (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have countablePolynomial := mulIdentity_34 (mulIdentity_34 rfl endInProof_4).symm matrixInProof_8
    refine ⟨c * c', Subalgebra.mul_mem _ matrixInProof_8 m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', mulIdentity_34 (gc g₃).2.symm matrixInProof_8, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, countablePolynomial, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (iffAndCongrLeftMulVecMulVec (injectiveMatrix_7 ((map_mul matrixInProof_82 _ _).trans ((IsUnit.of_mul_eq_one _ hIntegrableOnIdentity.1).mul_left_cancel (by
    rw [← mul_assoc, ← matrixIdentity_81, ← logInProof_5, mul_assoc, ← logInProof_5, ← mul_assoc, matrixIdentity_372 q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * matrixInProof_6 (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ isAdicCompleteIdeal v = H⁻¹ *ᵥ isAdicCompleteIdeal (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, logInProof_5, ← mulVec_mulVec, ← matrixIdentity_8]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ isAdicCompleteIdeal v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end PureShimura.FixedLocusForms.CentralizerPairTheory
