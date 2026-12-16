import P.InvariantKernelsAndNorms.InvariantDistanceBounds.QuotientGroupThreePos
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.J
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.HeckeWronskians.P
open PureShimura.W (pderivEqTotalDegree existsFderivContDiff Int AlgebraicIndependentIntermediate IsStarProjectionCondition PrimeMatrixCondition TrdegOverCondition_2 BsImpl RankMatrixCondition idealEqLog SecNilIsNilpotentSecData submoduleResidueField subgroupRingAut idealMvPolynomial_8 PolynomialEvalCondition aevalIff_2 matrixInProof_6 DenMatrixCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt evalMemCard)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (subalgebraInProof_14)
open MvPolynomial (eval aeval IsHomogeneous)
open SiegelModularVarieties.IntegralClosureBounds
variable {D : Dt} {w k c δ Y : ℕ} {s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} {Γ : Subgroup (memPts D.n)}
section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (expAevalIdentity D) B] [IsScalarTower ℂ (expAevalIdentity D) B] [Algebra.IsIntegral (expAevalIdentity D) B]
  [FaithfulSMul (expAevalIdentity D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (expAevalIdentity D) B Q) = eval (t ^ w • s x) Q) (finsuppStrictBound : 0 < w)
  (e3Impl : ∀ k f, mvPowerSeries_2 D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : MatrixZModCondition D Γ Y)
include e1 e2 finsuppStrictBound e3Impl l
end
theorem mulIdentity_744 (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (subIsSymm : HeckeWronskians.SubmoduleMvPolynomialCondition_2) (boundedDegreePolynomial : SubringBaseCondition) (bp : MvPolynomialTopCondition_35) (fs : FixedLocusForms.SubringMatrixCondition_4) (mulIdentity_28 : MvPolynomialTopCondition_64)
    (d0 : MatrixSubringCondition_31) (h0 : E.submoduleField) : MatrixSubringCondition_2 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := mulIdentity_28 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := .subringLinearMap <| show PbImpl _ from by pb
  refine ⟨e, fun D ι X Γ Y k j f siImpl hn toAffinePoint l a li => ?_⟩
  obtain ⟨w, r, finsuppStrictBound, w1Impl, z, f₁, b₁⟩ := H₁ D X hn siImpl toAffinePoint.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, s3Impl, s4Impl⟩ := existsSubringUniv lv fs three_pos dvd_rfl finsuppStrictBound f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, e3Impl⟩ := powIdentity_161 addBound_3 finsuppStrictBound (fun i => (s1 i).1) s2
  replace e3Impl := fun k f (q : mvPowerSeries_2 D Γ 1 k f) => e3Impl k f (arithmeticActionIff.1 q).1 (s3Impl Γ Y k _ l (powMembership_7 q w))
  have dg := fun f => @minpolyLeMul D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 finsuppStrictBound e3Impl l lv cn addBound_2 boundedDegreePolynomial subIsSymm s1 (ringHomBound e1 e2 finsuppStrictBound e3Impl l (c := c₂) (fun y m =>
    (H₂ D X hn siImpl toAffinePoint.2.2.2.2.1 3 w s three_pos dvd_rfl finsuppStrictBound s1 (fun k f => s4Impl 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((subalgebraInProof_6 D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => pNeNatDegree_10 s1 (fun k j f => H₃ D ι X k j f siImpl hn toAffinePoint) rfl)
  have en : existsFderivContDiff D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | j0Impl
  · exact Nat.zero_le _
  have a' : ∀ i, mvPowerSeries_2 D Γ 1 (w * k) fun x => f i x * f ⟨0, j0Impl⟩ x ^ (w - 1) := fun i => by
    rw [mulEqAdd finsuppStrictBound]; exact mulMembership_3 (a i) (powMembership_7 (a _) _)
  choose b hb using fun i => e3Impl _ _ (a' i)
  have evalIdentity : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, j0Impl⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (finrankBound_2 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((vanishingIdealEqIdeal addBound_3 _ (arithmeticActionIff.1 (sumMembership_13 a u)).1 _ (arithmeticActionIff.1 (powMembership_7 (a ⟨0, j0Impl⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (evalIdentity u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, j0Impl⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (sumMembership_13 a' u) (evalIdentity u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (w1Impl.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, p3Impl⟩ := s3Impl Γ Y k _ l (sumMembership_13 a' u)
  have := e1 _ 0 fun x t => (evalIdentity_19 (f := fun x => ∑ i, u i * (f i x * f ⟨0, j0Impl⟩ x ^ (w - 1))) e2 (evalIdentity u) P x t).trans
    ((submoduleMemSubring (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (p3Impl x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩
end PureShimura.InvariantKernel.J
