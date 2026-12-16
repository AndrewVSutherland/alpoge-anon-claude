import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialAeval
import P.SiegelModularVarieties.SiegelComplexStructures.ConjOfAssociativeAlgebra2
import P.SiegelThetaBounds.IntegralClosureBounds.IsIntegralElemSuccMul

set_option autoImplicit false
namespace SiegelOptimalBounds.Q
open MvPolynomial SiegelModularVarieties SiegelModularVarieties.IntegralClosureBounds

theorem pNeTotalDegree (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : submoduleInProof_10 P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ submoduleInProof_10 Q b (B * (b + 1) ^ b) ∧
      ∀ y : ι → ℂ, aeval y Q = aeval (fun o : Option ι => n * o.elim 1 y) P := by
  have e : ∀ (n : ℤ) (y : ι → ℂ), aeval y (aeval (fun o : Option ι => (C n * o.elim 1 X : MvPolynomial ι ℤ)) P) =
      aeval (fun o : Option ι => n * o.elim 1 y) P := fun n y => (comp_aeval_apply _ _ P).trans
    (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  by_contra! a
  refine p0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.Icc 1 (b + 1 : ℤ)) (fun i => by
    simpa using Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans (p1 _ P _ _ h).1)) fun x hx => ?_)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 (hx none)
  have a3 : (x none : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have a4Impl : |(x none : ℝ)| * 1 ≤ b + 1 := by
    rw [mul_one]
    exact_mod_cast abs_le.2 ⟨by omega, a2⟩
  have ackBound_2 := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((submoduleInProof_10.C _).mul submoduleInProof_10.ackMembership).mono (Nat.zero_le _) a4Impl) fun i => ((submoduleInProof_10.C _).mul (submoduleInProof_10.X i)).mono le_rfl a4Impl)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at ackBound_2
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) ackBound_2.symm))

theorem gen (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (a2' : submoduleMatrix_4) (p2 : F.BinaryPolynomialImpl) (finsuppAntidiagIffDegree : CharZeroCardCondition) (al : LieSubmoduleSubmoduleCondition_6) (existsSubalgebraIsAlgebraic : subalgebraPowerSeries) {g M : ℕ}
    {𝒯 : Finset (Finset (toLexInProof g M))} (lv : MatrixZModCondition g M 𝒯) (g1 : FromBlocksMetricCondition g M) {c₀ : toLexInProof g M}
    {τ : Pt g} (hτ : τ ∈ pNeEval g) (h0 : spanBound M τ c₀ ≠ 0) : ∃ p ∈ pNeEval g, spanBound M p c₀ ≠ 0 ∧
      (∃ j : SequenceOfBlowupsCondition.matrixInProof_34 g → toLexInProof g M, AlgebraicIndependent ℚ (matrixIdentity_3 M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (toLexInProof g M) F.AlgebraicNumbersImpl,
        aeval (matrixIdentity_3 M c₀ p) Q = 0 → ∀ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 → aeval (matrixIdentity_3 M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (existsSubalgebraIsAlgebraic g M _ lv g1).sub _ (existsSubalgebraIsAlgebraic g M _ lv g1).top
  obtain ⟨k1Impl, k2Impl⟩ := p2 _ _ _ _ _ (finsuppAntidiagIffDegree g M _ lv)
  obtain ⟨p, hp, ge⟩ := k1Impl _ F.AlgebraicNumbersImpl s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : spanBound M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (spanBound M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.AlgebraicNumbersImpl.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨q1Impl, q2Impl⟩ := (k2Impl s2 F.AlgebraicNumbersImpl (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at q1Impl q2Impl
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, IntegralIdentityLogCondition 𝔰 p ∧ existsSurjectiveMapRingHom 𝔰 = pNeEval g ∧ minpolyIdentity 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((dimInProof_5 g p).2.2.2 hp).2.2 | exact ((dimInProof_5 g p).2.2.2.2 hp).2.2
  obtain ⟨b1Impl, b2Impl, -⟩ := (dimInProof_5 g p).2.1 𝔰 a1
  have b3Impl := ((al g M _ lv).1 𝔰 p b1Impl).2
  rw [← b2Impl, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at b3Impl
  obtain ⟨j, hj⟩ := (q2Impl (Fintype.card (SequenceOfBlowupsCondition.matrixInProof_34 g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) b3Impl.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.AlgebraicNumbersImpl).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (q1Impl.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem cutSpanBound (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (a2' : submoduleMatrix_4) (p2 : F.BinaryPolynomialImpl) (finsuppAntidiagIffDegree : CharZeroCardCondition) (al : LieSubmoduleSubmoduleCondition_6) (existsSubalgebraIsAlgebraic : subalgebraPowerSeries) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) : mvPolynomialAeval_10 :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ submoduleInProof_10.ackMembership.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, a4Impl⟩ := gen dimInProof_5 a2' p2 finsuppAntidiagIffDegree al existsSubalgebraIsAlgebraic G.maxIdentity G.overSpec h1 h2
  obtain ⟨hA2InProof, b1Impl, b2Impl⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.aIdentity; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.subInProof_2 (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.mvPolynomialOfNat (j := j) (R := b) h
  have n1 := integralBoundEqMin G.factorialBound (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have n2Impl := integralBoundEqMin G.factorialBound (((l 2 8 (by norm_num)).mul ((Le.subInProof_2 G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have toNNRealSubmodule := (integralBoundEqMin G.factorialBound ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have powBoundInProof_3 : E 5 (E 1 b) ≤ E 8 b := (addIdentity_3 5 1 b).trans_le (monotoneNatOfLeSuccXBoundLe (by norm_num) b)
  have addLePow := G.factorialBound.E 1
  have mulLePow_4 := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (toLexInProof g M)) _ (fun o => o.elim ζ (matrixIdentity_3 M c₀ p)) (some ∘ j) R addLePow (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((submoduleInProof_10.X _).pow _).intermediateFieldGt (submoduleInProof_10.ackMembership.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.mvPolynomialDistinct_3 fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, e3Impl⟩ := pNeTotalDegree p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast toNNRealSubmodule), (e3Impl _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / spanBound M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [matrixIdentity_3, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, ez⟩ : ∃ z : F.AlgebraicNumbersImpl, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : toLexInProof g M → ℂ) (P : MvPolynomial (Option (toLexInProof g M)) ℤ), aeval (fun o : Option (toLexInProof g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (toLexInProof g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans ez).symm fun i => (aeval_X (R := F.AlgebraicNumbersImpl) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.AlgebraicNumbersImpl) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono powBoundInProof_3 (pow_le_pow_right₀ one_le_two powBoundInProof_3), fun τ a b P h => (e _ P).trans (a4Impl _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => b2Impl x fun P h' => c2 _ h P (b1Impl p a1 a2 P h')⟩

end SiegelOptimalBounds.Q
