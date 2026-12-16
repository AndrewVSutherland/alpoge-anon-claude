import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AddBoundMvPolynomial
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.MvPolynomialTop2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open NormedSpace (exp)
open W (IsStarProjectionCondition subgroupRingAut matrixInProof_6 aevalIff_2 DenMatrixCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open SiegelModularVarieties (matrixSymplecticGroup toR matrixInProof_33 SubringIsHomogeneousOneData)
variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : MatrixMvPolynomialCondition D.n ℝ} {l l' : FlipCondition D.n ℚ} {g : ℕ}
variable (s : MatrixRankEvalDistinctSpanData D l' H φ z)
include s
omit s
theorem addBoundMvPolynomial_3 (w : MvPolynomialTopCondition_8) (mvPolynomialInProof_15 : MatrixSubringCondition) (polynomialMvPolynomial : MvPolynomialTopCondition_13) : MvPolynomialSubringCondition_10 := fun q' n g q => by
  obtain ⟨c₁, polynomialMvPolynomial⟩ := polynomialMvPolynomial n
  obtain ⟨c₂, addBound_2⟩ := U.mvPolynomialTop_25 w mvPolynomialInProof_15 n
  refine ⟨n * 2 + 1 + (2 * c₁ + 2) * c₂ + ⌈q'⌉₊, fun D l r τ B totalDegreeIffEval s d C l' H φ z f i _ dl S ⟨o, starIdentitySubEqAddNeg, oneMemPow, polynomialDerivative_8⟩ k => ?_⟩
  have h := monoDepGt_3 S k
  have fx : ∀ y ∈ H.X, matrixInProof_4 φ *ᵥ y + z ∈ subgroupRingAut D (matrixInProof_6 l') := fun y m => S.evalDistinct.subset ⟨y, m, rfl⟩
  obtain ⟨⟨f1, f2⟩, f3Impl, f4⟩ := toSubringInProof_5 S f, toSubringInProof_5 S subset_rfl
  choose e e0 e1 e2 using C.inv.2.2.2.1
  choose R hR using fun i a b => ((e2 i a b).trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))
  have subalgebraInProof_4 : 0 < ∏ i, e i := Finset.prod_pos fun i _ => e0 i
  have E1Impl : ∏ i, e i ≤ (B + 2) ^ n := (Finset.prod_le_pow_card _ _ (B + 2) fun i _ => (e1 i).trans (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by simpa using totalDegreeIffEval))
  generalize ∏ i, e i = E at hR subalgebraInProof_4 E1Impl
  replace hR : ∀ i a b, (E : ℚ) * r i a b = (R i a b * (r i a b).num : ℤ) := fun i a b => by
    rw [hR i a b]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  have finrankEqSubmodule : ∀ {a b}, a ≤ b → (B + 2) ^ a ≤ (B + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have b1Impl : B ≤ (B + 2) ^ 1 := by simp
  obtain ⟨ζ, Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := C.cenImpl
  obtain ⟨y, y1Impl, y2, -⟩ := polynomialMvPolynomial D B totalDegreeIffEval s d B l' _ i dl (fx _ mvPolynomialEqSum)
  obtain ⟨v, a, a1, a2⟩ := addBound_2 D B totalDegreeIffEval s d ((B + B + 2) ^ c₁ + B) ![l, l'] y (by positivity) (Fin.forall_fin_two.2
    ⟨⟨C.inv.1, Bc.impDenIdentity C.inv.2.2.1 le_add_self, (f y1Impl).2⟩, i, Bc.impDenIdentity dl le_add_self, y1Impl.2⟩) (Bc.mulLeMulOfNonnegRightCastLe y2 le_self_add)
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at a1 a2
  let ρ : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
  have A1 : ∀ j, ∃ A : matrixSymplecticGroup g ℤ, matrixInProof_33 A = (E : ℝ) • ρ (cardIdentity_2 (a j)) := fun j => ⟨of fun b c => ∑ i, a j i * (R i b c * (r i b c).num),
    Matrix.ext fun b c => by
      simp only [ρ, matrixInProof_33, toR, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul,
        Finset.mul_sum, Int.cast_sum, Int.cast_mul (a j _)]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]; exact congrArg₂ _ (Rat.cast_intCast _).symm (by exact_mod_cast (hR i b c).symm)⟩
  choose A A1 using A1
  have cm : ∀ j u, matrixInProof_6 l *ᵥ u = u → matrixInProof_6 l' *ᵥ u = u → matrixInProof_33 (A j) * ρ u = ρ u * matrixInProof_33 (A j) := fun j u p p' => by
    have := (C.lie u _ p (a1 j).1.1.2).2
    rw [(a2 u ⟨p, p'⟩).1 j, show rangeInclusion D r 0 = 0 from ρ.map_zero, sub_eq_zero] at this
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this.symm
  have existsEqNegOfNatSmul : ∀ M N : matrixSymplecticGroup g ℤ, matrixInProof_33 M * matrixInProof_33 N = matrixInProof_33 N * matrixInProof_33 M → M * N = N * M := fun M N e => Matrix.map_injective
    (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans (e.trans (Matrix.map_mul (f := Int.castRingHom ℝ)).symm))
  have matrixInProof_62 : ∀ M ∈ Z, ∀ j, M * A j = A j * M := fun M m j => existsEqNegOfNatSmul _ _ (by
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ ((z2Impl M m).2.2.2 _ (a1 j).1.1.2))
  have nn : ∀ y v, instValuationSubringMax D (matrixInProof_4 φ *ᵥ y + z) (matrixInProof_4 φ *ᵥ v) = q' * instValuationSubringMax H y v := fun y v => by
    rw [instValuationSubringMax, ← vecMul_transpose _ v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec,
      show (matrixInProof_4 φ)ᵀ * D.summableGtExp (matrixInProof_4 φ *ᵥ y + z) * matrixInProof_4 φ = _ from h.matrixInProof_17 y, smul_mulVec, dotProduct_smul]; rfl
  refine ⟨⟨⟨by simp, rfl, by simp, fun y m => by simpa using m⟩, mul_one _, ⟨1, one_pos, finrankEqSubmodule (Nat.zero_le _), fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, fun k => ⟨E, subalgebraInProof_4, E1Impl.trans (finrankEqSubmodule (by omega)), fun b c => ?_⟩, mul_pos C.inv.2.2.2.2 (qPos S k)⟩,
    fun x x' _ _ => ?_, ⟨ζ + (2 : ℝ) • ρ z, Z ∪ Set.range A, add_mem (Submodule.span_mono (Set.image_mono Set.subset_union_left) z1Impl)
      (Submodule.smul_mem _ _ (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((a2 z ⟨f2, f4⟩).2 fun j => existsMemPtsSubMembership S i (a1 j).1.2.1)))), ?_,
      fun y m => ⟨(powMemAddSubmonoid _ (f (fx y m.1))).1, ?_⟩⟩, fun y m u _ => ⟨?_, fun t => ?_⟩⟩
  · obtain rfl : o = 1 := by omega
    rw [← Int.natCast_dvd_natCast, show (∑ i, φ i k • r i) b c = Rat.divInt (∑ i, (φ i k).num * (R i b c * (r i b c).num)) E by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast subalgebraInProof_4.ne'), Matrix.sum_apply, Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Int.cast_mul, ← hR, Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (polynomialDerivative_8 i k))]; simp; ring]
    exact Rat.den_dvd _ _
  · simp only [rangeInclusionIdentity_4, ← mulVecMulVecCharZeroEq (h.hom x)]
    exact C.lie _ _ (f1 x) (f1 x')
  · rintro _ ⟨j, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 subalgebraInProof_4.ne' : (E : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨_, .inr ⟨j, rfl⟩,
      (A1 j).trans (ρ.map_smul _ _).symm⟩)
  · rintro M (m | ⟨j, rfl⟩)
    · exact ⟨(z2Impl M m).1.trans (Nat.cast_le.2 (b1Impl.trans (finrankEqSubmodule (by omega)))), (z2Impl M m).2.1, by
        rintro N (t | ⟨j, rfl⟩); exacts [(z2Impl M m).2.2.1 N t, matrixInProof_62 M m j], fun x _ => rangeInclusionIdentity_4 r x ▸ (z2Impl M m).2.2.2 _ (f1 x)⟩
    obtain ⟨p1, p2⟩ := matrixIdentity_256 (A := A j) (by
      rw [A1, SubringIsHomogeneousOneData, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
      exact smul_eq_zero_of_right _ (C.lie _ _ (a1 j).1.1.2 f2).1)
    refine ⟨Int.cast_le (R := ℝ).1 ?_, p1, ?_, fun x _ => rangeInclusionIdentity_4 r x ▸ cm j _ (f1 x) (f3Impl x)⟩
    · have t := ((C.totalDegreeEqTrace y (f y1Impl) _ (a1 j).1.1.2).2 ((a2 y ⟨(f y1Impl).2, y1Impl.2⟩).1 j)).trans (mul_le_mul_of_nonneg_left (a1 j).2 B.cast_nonneg)
      rw [p2, A1, smul_pow, trace_smul, ← smul_neg, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans ?_
      have u : (B + B + 2) ^ c₁ ≤ (B + 2) ^ (2 * c₁) := (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul _ 2 _).symm
      have : E ^ 2 * (B * (B + ((B + B + 2) ^ c₁ + B) + 2) ^ c₂) ≤ _ := (Nat.mul_le_mul (Nat.pow_le_pow_left E1Impl 2) (Nat.mul_le_mul b1Impl
        (Nat.pow_le_pow_left (show _ ≤ (B + 2) ^ (2 * c₁ + 2) by
          rw [pow_add]; nlinarith [Nat.le_mul_of_pos_right B (show 0 < (B + 2) ^ (2 * c₁) by positivity), Nat.one_le_pow (2 * c₁) (B + 2)
            (by omega), Nat.zero_le (B * B * (B + 2) ^ (2 * c₁))]) _))).trans
        ((le_of_eq (by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc])).trans (finrankEqSubmodule (Nat.le_add_right _ ⌈q'⌉₊)))
      exact_mod_cast this
    · rintro N (t | ⟨j', rfl⟩)
      exacts [(matrixInProof_62 N t j).symm, existsEqNegOfNatSmul _ _ (by rw [A1 j', mul_smul_comm, smul_mul_assoc, cm j _ (a1 j').1.1.2 (a1 j').1.2.2])]
  · rw [rangeInclusionIdentity_4]
    exact (powMemAddSubmonoid _ (f (fx y m.1))).2.trans ((congrArg ((2 : ℝ) • · + ζ) (ρ.map_add _ _)).trans (by
      rw [smul_add, add_assoc, add_comm _ ζ]; rfl))
  · rintro ⟨u, rfl⟩
    rw [rangeInclusionIdentity_4, mulVecLin_apply, (C.totalDegreeEqTrace _ (f (fx y m.1)) _ (f1 _)).1 ⟨_, mulVecMulVecCharZeroEq (h.addEqMul_13 y) u⟩, nn, Rat.cast_mul, mul_assoc]
  · rw [rangeInclusionIdentity_4]
    refine ((C.totalDegreeEqTrace _ (f (fx y m.1)) _ (f1 _)).2 (by rw [mulVecMulVecCharZeroEq (h.addEqMul_13 y), t, mulVec_zero])).trans ?_
    rw [nn, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ (⌈q'⌉₊ : ℕ) by exact_mod_cast Nat.le_ceil q')
      B.cast_nonneg).trans ?_) (Bc.valueNonneg_24 m.1 u)
    exact_mod_cast (Nat.mul_le_mul b1Impl (Bc.bLePow_2 _ B)).trans ((pow_add _ _ _).ge.trans (finrankEqSubmodule (by omega)))
end PureShimura.FixedLocusForms.MatrixPosDefCondition
