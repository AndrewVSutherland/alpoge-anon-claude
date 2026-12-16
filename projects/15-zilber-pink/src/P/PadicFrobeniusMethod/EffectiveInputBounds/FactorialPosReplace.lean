import P.PadicFrobeniusMethod.FrobeniusLiftConnections.LagrangeIsNilpotent
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.DetMatrixCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.ExistsMaximalForSubEqSelfTheory
open Matrix Polynomial PureShimura.L PureShimura.ChevalleyGroups.Jm
open IsNilpotent (exp)
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {A X Y : FlipCondition n K} {x e h t : MatrixMvPolynomialCondition n K} {a : K}
variable {s : Finset ℤ} {O : Finset (MatrixMvPolynomialCondition n K)} {χ ψ : MatrixMvPolynomialCondition n K → ℤ}
theorem factorialPosReplace : DetMatrixCondition_3 := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (isKillingDistinct L K).det ≠ 0 := by
    rw [show isKillingDistinct L K = (Rat.castHom K).mapMatrix (isKillingDistinct L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : ValuationSubringValuationCondition L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [ValuationSubringValuationCondition, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → ValuationSubringValuationCondition L s t := by
    rintro _ ⟨w, w1Impl, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := mulMembership_15 w1Impl
    rw [ValuationSubringValuationCondition, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← mulBoundInProof (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨oneMemPow, powBoundInProof, oneBound⟩, valuationBound⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (MatrixMvPolynomialCondition n K) | h ∈ O ∧ (∀ t ∈ O, submoduleInProof_3 L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [submoduleInProof_3, valueEqZero_5], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (oneBound t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, oneMemPow⟩) (bound u i powBoundInProof oneBound)
  have D : ∀ (j : ℤ) χ x, submoduleInProof_3 L O χ x → ∀ t ∈ O, traceEqZero L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).traceEqZero (v t m) _
  have smImpl : ∀ χ x, submoduleInProof_3 L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, k1Impl, k2Impl, r2⟩ := reflImpl u i powBoundInProof v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := mulMembership_15 r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, powBoundInProof t m t' m', k1Impl t' m']
        simp
      have := valuationBound (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem oneMemPow, by
        simp only [submoduleInProof_3, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at powBoundInProof ⊢
        exact ⟨⟨valueEqZero_5 _, c⟩, fun t' m' => ⟨by rw [mulVecDotProductEq, c t' m', neg_zero], powBoundInProof t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(oneBound t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, oneBound⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), valueEqZero, zero_mulVec] at k2Impl
    exact smul_ne_zero two_ne_zero x0 k2Impl.symm
  have aut : MvPolynomialIsHomogeneousCondition L (traceEqZero L s (fun i => z ^ (q * i)) h) := isUnitGtElim i powBoundInProof (LinearMap.eqLocus (matrixInProof_89 _ (matrixInProof_14 L K)) (matrixInProof_60 _ (endInProof_4 _ (matrixInProof_14 L K))))
    fun χ x v => aEqB_2 i powBoundInProof fun ψ y v' => by
      rw [matrixEqMul_15, matrixEqMul_11, toLin'ApplyEndEq, ← matrixIdentity_13, ← matrixIdentity_13, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.colIdentity v') h oneMemPow, D _ _ _ v h oneMemPow,
        D _ _ _ v' h oneMemPow, matrixMapSmulEq, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := inlMemInr (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, w1Impl, rfl⟩ := oneBound t m
    obtain ⟨a, ⟨w', w2Impl, j⟩, c⟩ := mulMembership_15 w1Impl
    refine ⟨_, mul_mem (c _ (traceEqZero L s (fun i => z ^ (-q * i)) h) aut (aEqB_2 i powBoundInProof fun χ x v => ?_)) w2Impl, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h oneMemPow, mulVec_smul, D _ _ _ v h oneMemPow, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * traceEqZero L s _ h = traceEqZero L s _ (w *ᵥ h) * w from mulBoundInProof (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h oneMemPow, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = traceEqZero L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from aEqB_2 i powBoundInProof fun χ x v => ?_, hq]
  · exact hs.traceEqZero e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h oneMemPow, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, smImpl χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]
end PureShimura.PadicFrobenius.ExistsMaximalForSubEqSelfTheory
