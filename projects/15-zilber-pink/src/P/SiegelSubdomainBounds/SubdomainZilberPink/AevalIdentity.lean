import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleCompletionCondition
import P.SiegelSubdomainBounds.SubdomainZilberPink.SubsetLieSpanSmulMemIff

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.B.LinearCombinationApplySingleCastTheory
open Matrix Finset SymplecticEmbeddingZilberPink SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.FiniteIndexOfFiniteQuotientZeroTheory
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 DerivationConstLinOrdCases existsSurjectiveMapRingHom pNeEval toR derivationInProof IntegralIdentityLogCondition coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition LieSubmoduleCondition LieSubmoduleSubmoduleCondition_3 SymplecticGroupSubDepCondition SubSubmoduleCondition CoreCondition MatrixSubmoduleCondition eNNRealIdentity MatrixIsSymmHermiteHermiteData)
open SubdomainZilberPink (matrixInProof_2 matrixInProof_65)
open SubdomainZilberPink.LieCoreConditionCondition (mulMemAdd_4 eqOrNeRoot coreCondition_12 coreCondition_10)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le polynomialIdentity_2 up cardLeMinpoly)
open PureShimura (LieLattice pts expSym)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}
theorem existsMatrixExpSym (expLeNorm : SubmoduleFinrankCondition) (lin : CardCondition_2) {L : LieLattice n} {J₀ : Fin n → ℝ} {c : UniformlyEncardCondition L J₀ g m} (h₀ : J₀ ∈ pts L) {R : ℕ} (b : ContainsSpecialLinearImpl R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, matrixInProof_38 R (c.ρ i a b)) (h2 : ∀ i a b, matrixInProof_38 R (c.z i a b)) {a : submoduleAddSubmonoid g}
    (z : a ∈ subgroupInProof_19 c.prodMemF) (h : CoreCondition (M * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, expSym M X 1 ∧ subalgebraInProof_9 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have avImpl : ∀ u p, (A *ᵥ u) p = (continuousLinearMapProj_2 ℚ c (u ∘ .inl) + lowOnePoint ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, castInProof_3, castInProof_10, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := xEqY_11 c h₀ (commuteInProof_5 c _) (commuteInProof_5 c _) (Matrix.ext fun i j => (avImpl (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (avImpl _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (avImpl (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := valuationEqAeval (f := fun p : Fin n × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := valuationEqAeval (f := fun p : Fin n × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := SiegelModularVarieties.hPowIdentity_8.matrixIff.1 h
  have r : ∀ j, c.ρ j = continuousLinearMapProj_2 ℚ c (Pi.single j 1) + lowOnePoint ℚ c 0 := fun j => by
    rw [map_zero, add_zero, continuousLinearMapProj_2, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), cjImpl ℝ a (toR (c.ρ j)) =
      continuousLinearMapProj_2 ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + M * s i : ℤ)) + lowOnePoint ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (addIff_7 c _).1 ((((expLeNorm g).2.2 c.prodMemF).2.1 (cjImpl ℚ a (c.ρ j))).1 (by
      rw [toRIdentity_10]
      exact nz z _ (Submodule.subset_span ⟨_, (addIff_7 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : matrixSymplecticGroup g ℤ →+* matrixSymplecticGroup g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, cjImpl ℚ a (c.ρ j) = c.ρ j + (M * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : idealEqTop ℚ a = 1 + (M * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have e3Impl : cjImpl ℚ a (c.ρ j) = c.ρ j + (idealEqTop ℚ a * c.ρ j - c.ρ j * idealEqTop ℚ a) * idealEqTop ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), mulEqOne_50, mul_one, add_sub_cancel, starRingEndIdentity_2]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [e3Impl, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = idealEqTop ℚ a⁻¹ from rfl]
      generalize idealEqTop ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← toRIdentity_10, e, toRIdentity_4, toRIdentity_6, toRIdentity_8]
    refine congrArg (continuousLinearMapProj_2 ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + M * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := existsMapZeroZeroAdd h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show continuousLinearMapProj_2 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]
theorem aevalIdentity_106 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (p : FamIsAlgClosedCondition) (o : ForAllDataFrameCondition_2) :
    CardCondition_2 → IsAlgClosedMvPolynomialCondition_2 → SiegelOptimalBounds.ContainsSpecialLinearCondition_5 → PureShimuraBounds.MatrixNatCastNatAbsTheory.CoreConditionArithmeticAction_2 := by
  rintro lin totalDegreeIffEval leCiSupBddAboveRangeLe D g m c R finrankEqProd sz ⟨t, t0, t1, red⟩ τ natDegreeEqQ
  obtain ⟨N, n1, n2Impl⟩ := totalDegreeIffEval D g m c R finrankEqProd sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := finrankEqProd
  obtain ⟨matrixGeneralLinearGroup_2, matrixInProof_60, h1, h2⟩ := sz
  have finsuppAntidiagIffDegree : ∀ {q}, matrixInProof_38 R q → matrixInProof_38 (E 1 R) q := fun h => ⟨cardLeMinpoly 1 h.1, cardLeMinpoly 1 h.2⟩
  have addBound := fun M a => existsMatrixExpSym (M := M) expLeNorm lin D.mem (b.E 1) (SiegelOptimalBounds.integralBoundEqMin b ((((Le.subInProof_2 matrixGeneralLinearGroup_2).add (.subInProof_2 matrixGeneralLinearGroup_2)).mul ((Le.subInProof_2 matrixGeneralLinearGroup_2).add (.subInProof_2 matrixGeneralLinearGroup_2)) :
    Le 2 R _).mono)) (SiegelOptimalBounds.integralBoundEqMin b (((Le.subInProof_2 nR).add (.subInProof_2 matrixInProof_60) : Le 1 R _).mono)) (fun _ _ _ => finsuppAntidiagIffDegree (h1 _ _ _))
    (fun _ _ _ => finsuppAntidiagIffDegree (h2 _ _ _)) (a := a)
  have dl := fun δ τ => matrixInProof_583 l2Impl addBound_3 dimInProof_5 mulVecLinArithmeticAction (leCiSupBddAboveRangeLe g t R b matrixGeneralLinearGroup_2 t0 t1) red (subIff_2 logLeMul (memMatrixMembership c l1)) n2Impl (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have primrecGtUnpair : E 1 (E 1 R) ≤ E 16 R := up (SiegelOptimalBounds.addIdentity_3 1 1 R).le
  have wittVector : E 12 R ≤ E 16 R := up le_rfl
  have u4 := cardLeMinpoly 16 matrixGeneralLinearGroup_2
  generalize E 1 (E 1 R) = x at addBound primrecGtUnpair
  generalize E 1 R = y, E 12 R = w at addBound dl u1 wittVector
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (polynomialIdentity_2 (k := 16) b (valuationLePow u1 primrecGtUnpair wittVector u4 n1)), fun M _ M3Impl δ h x₀ hx x' hx' e => ?_⟩
  have z : δ ∈ subgroupInProof_19 c.prodMemF := Subgroup.subset_closure (dl δ (τ x₀) (fun i j => (Int.natCast_dvd_natCast.2 ((dvd_mul_right _ _).mul_right _)).trans (h i j))
    (natDegreeEqQ x₀ hx).1 (e ▸ (natDegreeEqQ x' hx').1))
  replace h : CoreCondition (M * (x ! * y !)) δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((mul_comm M _).dvd.trans
    (Nat.mul_dvd_mul_right ((dvd_mul_left _ 3).mul_left _) M))).trans (h i j)
  obtain ⟨X, cg, hX⟩ := addBound M δ z h
  obtain ⟨X', -, hX'⟩ := addBound M δ⁻¹ (inv_mem z) (coreCondition_10 h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((jIdentity_2 D.mem (matEqMul_2 hX hX') (by rw [mul_inv_cancel]; exact subalgebraIffAlgebraicIndependent)).trans idealIdentityEqOne.symm))
  have auImpl := subalgebraElim D.mem l1 l2Impl p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨auImpl, cg⟩, Subgroup.subset_closure ⟨auImpl, fun i j => (Int.natCast_dvd_natCast.2 M3Impl).trans (cg i j)⟩, fun y hy => ?_⟩
  have v1 := natDegreeEqQ _ (auImpl.2.subset ⟨y, hy, rfl⟩)
  have v2 := arithmeticActionInProof_9 D.mem l1 l2Impl p hX (natDegreeEqQ y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)
end PureShimuraBounds.B.LinearCombinationApplySingleCastTheory
