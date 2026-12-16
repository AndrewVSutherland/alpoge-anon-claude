import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.DifferentiableAtEqEval
import P.SpecialClosureComplexity.AdicGaloisRepresentations.IntegralBasisEncardProd
import P.SpecialClosureComplexity.AdicGaloisRepresentations.IdealMvPowerSeries
import P.SpecialClosureComplexity.AdicGaloisRepresentations.IntermediateFieldFixedField
import P.SpecialClosureComplexity.AdicGaloisRepresentations.CorootWeight
import P.SpecialClosureComplexity.AdicGaloisRepresentations.AddBound

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.E
open Pointwise
theorem existsSubmodulePrime {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {c : ℕ} (_ : c ≤ submoduleInProof_30) : ∃ e ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_24 c e := ⟨2 * c + 2 * ((c + 1).factorial * 2 ^ c) * c, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun P X hX h0 h => by
  classical
  obtain ⟨y', p, b⟩ := h _ (Nat.find_spec h0)
  refine ⟨_, Nat.find_spec h0, ?_⟩
  replace b := (Nat.cast_le.2 (Nat.find_min' h0 p)).trans b
  generalize Nat.find h0 = y at b
  have hLNonneg := Real.log_natCast_nonneg y
  have injectiveNeSubmatrix : 1 ≤ X := by linarith
  rcases le_total (Real.log y) X with l | l
  · refine b.trans ((pow_le_pow_left₀ (by linarith) (show _ ≤ X ^ 2 by nlinarith) c).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ injectiveNeSubmatrix le_self_add
  have y0Impl : (0 : ℝ) < y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith))
  have e := Real.pow_div_factorial_le_exp _ hLNonneg (c + 1)
  rw [Real.exp_log y0Impl, div_le_iff₀ (by positivity)] at e
  have b2Impl : (y : ℝ) ≤ (2 * Real.log y) ^ c := b.trans (pow_le_pow_left₀ (by linarith) (by linarith) c)
  have k : Real.log y ≤ ((c + 1).factorial * 2 ^ c : ℕ) := le_of_mul_le_mul_left (a := Real.log y ^ c) (by
    rw [← pow_succ]
    refine e.trans ((mul_le_mul_of_nonneg_right b2Impl (by positivity)).trans_eq ?_)
    push_cast
    ring) (pow_pos (by linarith) c)
  generalize (c + 1).factorial * 2 ^ c = K at k ⊢
  have k2Impl : 2 * Real.log y ≤ X ^ (2 * K) :=
    calc _ ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self.le
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by norm_num) hX _
  refine b2Impl.trans ((pow_le_pow_left₀ (by linarith) k2Impl c).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ injectiveNeSubmatrix le_add_self⟩
end PureShimura.E
namespace PureShimura.AdicIndexBounds.expAevalIdentity
open NumberField Finset
open Module (finrank)
open E (snocLast)
open SpecialClosureComplexity.expAevalIdentity (existsCountableFinBasis)
theorem existsFactorial (d : ℕ) : ∃ c ≤ (d.factorial + d * d) * 2, PureShimuraBounds.ValInvImpTheory.primeInProof_10 d c := ⟨(d.factorial + d * d) * 2, le_rfl, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, k1Impl, k2Impl⟩ := intermediateFieldAlgebraicNumbers m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => k2Impl (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := existsCountableFinBasis (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (discrLeFinrank_2 (T := T d) (fun z _ => m (k1Impl.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩
end PureShimura.AdicIndexBounds.expAevalIdentity
namespace PureShimura.E.SquarefreeCondition
open Polynomial
open W (PowLePowRightOneLeTwoCondition)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
theorem existsDetNatAbs_2 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (S : EvenAevalIdentityValuationData) (D : Dt) (_ : (S.C D).r 3 ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_7 S D c := ⟨(S.C D).r 3 + 4, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun y k η ⟨hy, fd, _, _⟩ ⟨hValuePos_3, s, s0, hs⟩ => by
  choose N inlInr_2 b hN using fun i => ackMembership (hs i).1 (hs i).2 hValuePos_3
  have minpolyIdentity := ((S.C D).base 3 three_pos dvd_rfl).1.model
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => inlInr_2 i, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (inlInr_2 i).ne', pow_add]
    refine (Finset.sum_le_sum fun i _ => b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ zero_le_two (le_add_of_nonneg_left (by positivity)) _))
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  replace hN := fun i => hN i p v (fun z => d (z.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) (f _ (hs i).1)
  have n1 : ∀ i, (S.C D).θ 3 y i ≠ 0 → v.ν ((S.C D).θ 3 y i) = (v.ν s)⁻¹ := fun i z =>
    eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans ((hN i).1 (mul_ne_zero s0 z)))
  obtain ⟨i₀, z₀⟩ := Function.ne_iff.1 (minpolyIdentity.ne y hy)
  have n2Impl : SubgroupZModCondition.dNotMemAdjoin (S.C D) v y = (v.ν s)⁻¹ := le_antisymm (Real.iSup_le (fun i => by
      by_cases z : (S.C D).θ 3 y i = 0
      · rw [z, map_zero]; positivity
      · exact (n1 i z).le) (by positivity))
    ((n1 i₀ z₀).symm.trans_le (le_ciSup (f := fun i => v.ν ((S.C D).θ 3 y i)) (Set.finite_range _).bddAbove i₀))
  obtain ⟨T, addMembership, hT⟩ := minpolyIdentity.aevalIdentity_3 y hy
  refine ⟨hy, ⟨T, addMembership, ?_⟩, fun i j ε e => ?_⟩
  · rw [map_prod, n2Impl, Finset.prod_congr rfl fun i m => n1 i (Finset.prod_ne_zero_iff.1 hT i m), Finset.prod_const]
  by_cases z : (S.C D).θ 3 y j = 0
  · exact ⟨0, by simpa [z] using e⟩
  rw [← mul_div_mul_left _ _ s0]
  have u := (hN j).1 (mul_ne_zero s0 z)
  have le := natAbsIsNonarchimedean v (hs i).2.1
  obtain ⟨q, d⟩ := (hN i).2 ε e
  obtain ⟨q', d'⟩ := (hN j).2 _ (lt_min e one_pos)
  generalize s * (S.C D).θ 3 y i = a at d le
  generalize s * (S.C D).θ 3 y j = b at d' u
  have u' := topEqAlg v u (d'.trans_le (min_le_right _ _))
  have b0Impl := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have q0 := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
  refine ⟨q / q', ?_⟩
  rw [Rat.cast_div, div_sub_div _ _ b0Impl q0, map_div₀, map_mul, u, u', mul_one, div_one,
    show a * q' - b * q = b * (a - q) + -(a * (b - q')) by ring]
  refine (v.sumLeMul _ _).trans_lt (max_lt ?_ ?_)
  · rwa [map_mul, u, one_mul]
  · rw [v.ν.map_neg, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) le).trans_lt (d'.trans_le (min_le_left _ _))⟩
end PureShimura.E.SquarefreeCondition
namespace PureShimura.E.SquarefreeCondition
open Polynomial NumberField Module
open W (PowLePowRightOneLeTwoCondition)
theorem existsSubmodulePrime_2 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (S : EvenAevalIdentityValuationData) (D : Dt) (az : PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ((S.C D).ζ 3)) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D c := by
  obtain ⟨bs, al⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨m, c, cl, m0, hm⟩ := PureShimuraBounds.ValInvImpTheory.addNeMul az
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  replace cl : c ≤ PureShimuraBounds.A 2 submoduleInProof_30 := cl.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨c + 7, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun y k η ⟨hy, fd, aevalIdentity_14, rk⟩ ⟨hValuePos_3, s, s0, hs⟩ => ?_⟩
  obtain ⟨j, z⟩ := Function.ne_iff.1 (bs.model.ne y hy)
  obtain ⟨N, w, inlInr_2, e, hw, -⟩ := idealEqLog (hs j).1 (hs j).2 (mul_ne_zero s0 z)
  have finsuppStrictBound : w * s ≠ 0 := mul_ne_zero (by rintro rfl; exact Int.cast_ne_zero.2 inlInr_2 (e.symm.trans (mul_zero _))) s0
  have hb : ∀ i, PowLePowRightOneLeTwoCondition (finrank ℚ k * η) (w * s * (S.C D).θ 3 y i) := fun i =>
    (mul_assoc w s _).symm ▸ W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.mul hw (hs i).2) (le_of_eq (by ring))
  obtain ⟨G, hG⟩ : ∃ G : Set ℂ, G = insert (m * (S.C D).ζ 3) (Set.range fun i => w * s * (S.C D).θ 3 y i) := ⟨_, rfl⟩
  have le : IntermediateField.adjoin ℚ G ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact mul_mem (intCast_mem k m) aevalIdentity_14
    · have := mul_mem (intCast_mem k N) (rk i j)
      rw [← e] at this
      have z' : (S.C D).θ 3 y j ≠ 0 := z
      rwa [show s * (S.C D).θ 3 y j * w * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) = w * s * (S.C D).θ 3 y i by field_simp] at this)
  haveI := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI : NumberField (IntermediateField.adjoin ℚ G) := ⟨⟩
  have submoduleInProof_8 : ∀ i, w * s * (S.C D).θ 3 y i ∈ IntermediateField.adjoin ℚ G := fun i =>
    IntermediateField.subset_adjoin _ _ (hG ▸ Or.inr ⟨i, rfl⟩)
  have p0 : 0 ≤ finrank ℚ k * η := by positivity
  refine ⟨_, inferInstance, le, ⟨hy, inferInstance, ?_, fun i i' => mul_div_mul_left _ _ finsuppStrictBound ▸ div_mem (submoduleInProof_8 i) (submoduleInProof_8 i')⟩,
    ⟨p0, _, finsuppStrictBound, fun i => ⟨submoduleInProof_8 i, hb i⟩⟩, (discrLeFinrank_2 (submoduleEqTop_2 (B := finrank ℚ k * η + c) (by positivity) ?_)).trans ?_⟩
  · have := div_mem (IntermediateField.subset_adjoin ℚ G (hG.ge (Or.inl rfl))) (intCast_mem _ m)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)] at this
  · rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact W.ConsInjectiveIffLinearIndependentTheory.mono hm (le_add_of_nonneg_left p0)
    · exact W.ConsInjectiveIffLinearIndependentTheory.mono (hb i) (le_add_of_nonneg_right c.cast_nonneg)
  · have d1 : (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) ≤ finrank ℚ k := Nat.cast_le.2
      (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion_injective le))
    have d0 := (finrank ℚ (IntermediateField.adjoin ℚ G)).cast_nonneg (α := ℝ)
    generalize (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) = d₀ at d0 d1
    generalize (finrank ℚ k : ℝ) = d at d1
    obtain ⟨T, hT⟩ : ∃ T, T = d + η + 2 := ⟨_, rfl⟩
    rw [← hT]
    have T2Impl : 2 ≤ T := by linarith
    have a1 : d₀ ≤ T := by linarith
    have a2 : d ≤ T := by linarith
    have a3 : η ≤ T := by linarith
    have a4Impl : (c : ℝ) ≤ T ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two T2Impl c)
    have ackBound_2 : 1 ≤ T ^ c := one_le_pow₀ (by linarith)
    have ackBound_3 : 1 ≤ T * T := by nlinarith
    have a7 : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two T2Impl 3
    have ackBound_5 : 0 ≤ d := d0.trans d1
    rw [pow_add]
    generalize T ^ c = Y at a4Impl ackBound_2
    calc _ ≤ 2 * (T * (T * (T * T * 1 + 1 * Y) + T * 1 * 1)) := by simp only [mul_one, one_mul]; gcongr
      _ ≤ 2 * (T * (T * (T * T * Y + T * T * Y) + T * (T * T) * Y)) := by gcongr
      _ = 6 * (T ^ 4 * Y) := by ring
      _ ≤ T ^ 3 * (T ^ 4 * Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end PureShimura.E.SquarefreeCondition
namespace PureShimura.GaloisRepresentations
open NumberField Module
open E (snocLast EqvSymCondition)
open Cardinal
theorem powBoundInProof_1545 (c₁ e : ℕ) : ∃ C ≤ 4 ^ (2 * c₁ + e + 3), 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have memComplSingletonIff_2 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have hMDivisibility : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, ht ▸ le_rfl, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC
theorem existsSubmodule_6 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (hCLeH_2 : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.subgroupSubalgebraSubmonoid c) (fixedFieldInProof : ToMonoidHomUnderTheory.ValuationSubringComapCondition) (hD : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.addBoundEvalGt_2 c) (hR : _root_.SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeSizedMatrix c := by
  classical
  obtain ⟨c₁, _, hc₁⟩ := hCLeH_2
  obtain ⟨c₂, _, hc₂⟩ := hD
  obtain ⟨C, sizesInProof_6, submoduleMatrix_28, hCA⟩ := powBoundInProof_1545 c₁ ((c₂ + 2) * c₁)
  refine ⟨C, sizesInProof_6.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, hkN⟩ := hO
  have hknImpl : NumberField k := ⟨⟩
  obtain ⟨L, adjoinMembership_4⟩ := existsIntermediateFieldFixedField k N
  have hlocNoeth : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((adjoinMembership_4 y).1 hy).2 σ hσ
  have hlocMon : L ≤ intermediateFieldNormalClosure k := fun y hy => ((adjoinMembership_4 y).1 hy).1
  have frInProof_2 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion hlocMon).toLinearMap
      fun a b h => (IntermediateField.inclusion hlocMon).toRingHom.injective h
  have hOneLeLog_2 : NumberField L := ⟨⟩
  have hNlt : N ≤ matrixInProof_61 L := fun σ hσ => (mem_fixingSubgroup_iff valuationSubringArithmeticAction).2 fun y hy => hlocNoeth σ hσ y hy
  have inlInr : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le hkN
    rw [matrixEqFinrank_4 k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le hNlt
    rw [matrixEqFinrank_4 L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero inlInr) this
  have hFixedField : ∀ (σ : valuationSubringArithmeticAction) (x : ℂ), x ∈ intermediateFieldNormalClosure k → σ x ∈ intermediateFieldNormalClosure k := fun σ x hx =>
    (algEquivRestrictNormalHomApplyEq k σ ⟨x, hx⟩) ▸ (algEquivRestrictNormalHom_2 k σ ⟨x, hx⟩).2
  have hIntermediateFieldIdentity_4 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨hAevalEqRange, hfix⟩ := (adjoinMembership_4 x).1 hx
    refine (adjoinMembership_4 _).2 ⟨hFixedField _ _ hAevalEqRange, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let rangeIff : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, hIntermediateFieldIdentity_4 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : valuationSubringArithmeticAction))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : valuationSubringArithmeticAction) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : valuationSubringArithmeticAction))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : valuationSubringArithmeticAction) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := rangeIff.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have hValuationGt : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let FractionRingMvPolynomialCarrier := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have hNumberFieldIdentity_4 : NumberField FractionRingMvPolynomialCarrier := ⟨⟩
  have schemeInProof_20 : IsGalois FractionRingMvPolynomialCarrier L := isGaloisIntermediateField _
  let σ : L ≃ₐ[FractionRingMvPolynomialCarrier] L := intermediateFieldFixedField σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨tableInProof_18, hFilter_4⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have hMemFilterIff : ∀ b, b ∈ tableInProof_18 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [hFilter_4, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ tableInProof_18, b := ⟨_, rfl⟩
  have hd0Impl : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ tableInProof_18, b := Finset.prod_pos fun b hb => ((hMemFilterIff b).1 hb).2.1
  have hValueNonneg_55 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr hd0Impl) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, isIntegralInProof_184, hbdImpl⟩ := hc₁ FractionRingMvPolynomialCarrier L σ r' hValueNonneg_55
  have hDiscrEqHr : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ tableInProof_18, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans hDiscrEqHr)
  obtain ⟨v, hAddIdentity_11, hvImpl, -, -⟩ := fixedFieldInProof FractionRingMvPolynomialCarrier L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm isIntegralInProof_184
  have hρ : τ⁻¹ * v.σ ∈ N := nMembership_10 k N hkN _ fun x hAevalEqRange hfix => by
    have hxL : x ∈ L := (adjoinMembership_4 x).2 ⟨hAevalEqRange, hfix⟩
    have e' : v.σ x = τ x := (hvImpl ⟨x, hxL⟩).trans (hValuationGt ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have isDedekindDomainHeightOneSpectrum_8 : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨hPrimeFactorsEqMemPrimeFactors, hHasDerivAtIdentity, -⟩ := hℓ
    refine ⟨hPrimeFactorsEqMemPrimeFactors, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, hNeInProof⟩ := hR L ℓ hPrimeFactorsEqMemPrimeFactors (Int.natCast_dvd.2 hHasDerivAtIdentity)
    exact hNeInProof (hlocNoeth σ' (hU ℓ O σ' hPrimeFactorsEqMemPrimeFactors hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have hPrNePolynomial : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg isDedekindDomainHeightOneSpectrum_8 fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (hPrNePolynomial ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 hPrNePolynomial)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have hLogEqLogNatCastNonneg_6 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hidx0 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hLogIdentity_205 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have hLogEqLogNonneg_53 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hLogLeAdd_3 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLdNonneg : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans hLogIdentity_205) hS0 (by positivity)
  have hLogEqLogNonneg_31 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have hLogIdentity_188 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ tableInProof_18, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ tableInProof_18, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have n2Impl : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have toNNRealSubmodule : ∀ b ∈ tableInProof_18, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((hMemFilterIff b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 n2Impl) (Finset.prod_ne_zero_iff.2 toNNRealSubmodule), Real.log_mul n1 n2Impl,
      Real.log_prod toNNRealSubmodule]
  have hRangeEqInfinitePlace : ∑ b ∈ tableInProof_18, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ tableInProof_18, Real.log b ≤ ∑ b ∈ tableInProof_18, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((hMemFilterIff b).1 hb).2.1) ((hMemFilterIff b).1 hb).2.2
      _ = tableInProof_18.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFilter_4 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_53)
  have setInProof_2 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hPowEqPowLePowRight_92 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hPowEqPowLePowRight_24 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hLogLeAdd_3 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_53) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_24 (Nat.cast_nonneg _)
  have hbrImpl : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [hLogIdentity_188]
    push_cast
    nlinarith
  have hColIdentityNonneg : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := hbdImpl
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ hColIdentityNonneg hbrImpl _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, hAddIdentity_11, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ tableInProof_18, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((hMemFilterIff p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩
end PureShimura.GaloisRepresentations
namespace PureShimura.GaloisRepresentations
open Matrix LieModule LieAlgebra PureShimura.L
open AdicIndexBounds (subringInProof_5 MemLineSpanInclData)
open SpecialClosureComplexity (adjoinFiniteDimensional inlEqMvPolynomial)
open LieAlgebra.IsKilling
theorem existsLeRflFin (n : ℕ) : ∃ c ≤ n ^ n, PureShimuraBounds.ValInvImpTheory.logBoundFullCondition_3 n c := by
  exact ⟨n ^ n, le_rfl, fun L e 𝔰 _ hs hc => ⟨ArithmeticBoundConditionCondition.fin hs hc, ArithmeticBoundConditionCondition.vanishingIdealEqIdeal hs hc, ArithmeticBoundConditionCondition.isUnitGtElim hs hc⟩⟩
end PureShimura.GaloisRepresentations
namespace PureShimura.GaloisRepresentations
open Matrix
theorem mulEqZero_10 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (commuteRefl : ValuationConditionLieCondition) (D : Dt) (smImpl : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.submoduleMvPolynomial_6 D c) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtLogBound D c := by
  obtain ⟨c, _, hc⟩ := smImpl
  refine ⟨((c + 1) * c + 1) * c + 1, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun y U t B h hMLeR_2 => ?_⟩
  have r := aevalIdentityIdentity_83 addBound_3 dimInProof_2 commuteRefl y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, bMemAevalIdentity commuteRefl y U t B h hMLeR_2⟩, existsAevalIdentity_3 dimInProof_2 commuteRefl c hc y U t B h, r.2.1, r.2.2⟩
end PureShimura.GaloisRepresentations
