import P.FunctionFieldValuations.IntegralClosures.RealDepData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateRatTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false
open scoped WithZero

theorem existsAlgebraicNumbersDim {w : ℤᵐ⁰} (h : w ≠ 0) : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < w := by
  refine ⟨(WithZero.log w).natAbs + 1, ?_⟩
  conv_rhs => rw [← WithZero.exp_log h]
  rw [WithZero.exp_lt_exp]
  omega

theorem subBound_57 (h : ExpSymSubmoduleValuationSubringData) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [submoduleInProof_4 k F]
    {t : F} (ht : Transcendental k t) {S : Set (valuationSubringInProof k F)} (hS : S.Finite) (α : valuationSubringInProof k F → F) (w : valuationSubringInProof k F → ℤᵐ⁰)
    (hα : ∀ P ∈ S, P.1 t ≤ 1 ∧ P.1 (α P) ≤ 1 ∧ w P ≠ 0) :
    ∃ y, (∀ P : valuationSubringInProof k F, P.1 t ≤ 1 → P.1 y ≤ 1) ∧ ∀ P ∈ S, P.1 (y - α P) < w P := by
  lift S to Finset (valuationSubringInProof k F) using hS
  choose! n hn using fun P (hP : P ∈ S) => existsAlgebraicNumbersDim (hα P hP).2.2
  set M : Dv k F := ∑ P ∈ S, Finsupp.single P (n P : ℤ) with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 (Int.natCast_nonneg _)
  have M1Impl (P) (hP : P ∈ S) : M P = n P := by
    simp [hM, Finsupp.finset_sum_apply, Finsupp.single_apply, hP]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * (genusImpl k F : ℤ) + M.degree ≤ r := ⟨_, Int.le_natAbs⟩
  have D0Impl (P : valuationSubringInProof k F) (hP : P.1 t ≤ 1) : (r • (natDegreeBound k t)⁻) P = 0 := by
    have : (natDegreeBound k t)⁻ P = 0 := by
      change (-natDegreeBound k t ⊔ 0) P = 0
      simpa [valuationIdentityIdentity_3] using (P.vAddIffValuation t).2 hP
    simp [this]
  have := finiteDimensionalInProof ht
  have p : (1 : ℤ) ≤ finrank k⟮t⟯ F := Int.ofNat_le.2 finrank_pos
  obtain ⟨y, h1, h2⟩ := (h k F).2 (r • (natDegreeBound k t)⁻) (r • (natDegreeBound k t)⁻ - M) (sub_le_self _ M0) (by
    rw [map_sub, map_nsmul, degreeEqFinrank ht, nsmul_eq_mul]; nlinarith) (fun P => if P ∈ S then α P else 0) (fun P => by
    by_cases hP : P ∈ S
    · simpa [hP, D0Impl P (hα P hP).1, -Finsupp.coe_nsmul] using (hα P hP).2.1
    · simp [hP])
  refine ⟨y, fun P hP => by simpa [D0Impl P hP, -Finsupp.coe_nsmul] using withZeroIff.1 h1 P, fun P hP => ?_⟩
  have hP' : P ∈ S := hP
  have := h2 P
  rw [Finsupp.sub_apply, D0Impl P (hα P hP).1, M1Impl P hP, zero_sub, Pi.sub_apply, if_pos hP', P.1.map_sub_swap] at this
  exact this.trans_lt (hn P hP)

theorem evalIdentity_5 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F] (P : valuationSubringInProof k F) {x y : F}
    (hy : P.1 y ≤ 1) (h : P.1 (x - y) < 1) : P.ev x = P.ev y := P.optionEquivLeftEqAeval (by
  simpa using P.1.map_add_lt h (P.specMapIdentity hy))

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} [H : RealDepData W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AnalyticOnNhdSubfieldCondition L W} {V : OrderEmbOfFinCondition L W}
  {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

theorem supportMemIdeal {S : Set (AnalyticOnNhdSubfieldCondition L W)} (hS : S.Finite) (α : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1.AlgebraicClosureMvPolynomialCarrier) (w : AnalyticOnNhdSubfieldCondition L W → ℤᵐ⁰)
    (hα : ∀ b, b.1 ∈ isReducedCompleteOrthogonal W f → f ∈ b.ring → b.2.1 (α b) ≤ 1 ∧ w b ≠ 0)
    (glue : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.detLog f = b'.detLog f → b.2.ev (α b) = b'.2.ev (α b')) :
    ∃ x ∈ subringInProof_23 W.toSubring f, ∀ b ∈ S, b.1 ∈ isReducedCompleteOrthogonal W f → f ∈ b.ring → b.2.1 (b.1.polynomialIdentity x - α b) < w b := by
  have key (V : OrderEmbOfFinCondition L W) : ∃ y : V.AlgebraicClosureMvPolynomialCarrier, V ∈ isReducedCompleteOrthogonal W f → (∀ P : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier, P.1 (V.polynomialIdentity f) ≤ 1 → P.1 y ≤ 1) ∧
      ∀ P, (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W) ∈ S ∪ ν.N → f ∈ AnalyticOnNhdSubfieldCondition.ring ⟨V, P⟩ → P.1 (y - α ⟨V, P⟩) < min (w ⟨V, P⟩) 1 := by
    by_cases hV : V ∈ isReducedCompleteOrthogonal W f
    · obtain ⟨y, h1, h2⟩ := subBound_57 H.h.matrixNeZero (transcendentalResidueField hV)
        (S := {P | (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W) ∈ S ∪ ν.N ∧ f ∈ AnalyticOnNhdSubfieldCondition.ring ⟨V, P⟩})
        (((hS.union ν.N.finite_toSet).preimage sigma_mk_injective.injOn).subset fun _ h => h.1) (fun P => α ⟨V, P⟩)
        (fun P => min (w ⟨V, P⟩) 1) fun P hP => ⟨(isIntegralIff_3.1 hP.2).2, (hα ⟨V, P⟩ hV hP.2).1,
          (lt_min (zero_lt_iff.2 (hα ⟨V, P⟩ hV hP.2).2) zero_lt_one).ne'⟩
      exact ⟨y, fun _ => ⟨h1, fun P a b => h2 P ⟨a, b⟩⟩⟩
    · exact ⟨0, fun c => (hV c).elim⟩
  choose y hy using key
  have ev (b) (hb : b ∈ ν.N) (h : f ∈ b.ring) : b.2.ev (y b.1) = b.2.ev (α b) := evalIdentity_5 _ (hα b (ν.on b hb) h).1
    (((hy b.1 (ν.on b hb)).2 b.2 (.inr hb) h).trans_le (min_le_right _ _))
  obtain ⟨x, hx, e⟩ := (H.h.gEqInl K L W H.rat f m Q ν).1 y (fun b hb h => (hy b.1 hb).1 _ (isIntegralIff_3.1 h).2)
    fun b hb b' hb' h e => by
      rw [ev b hb h, ev b' hb' (fMembership_11 ν.tr (basicRat b) (basicRat b') e h), glue b hb b' hb' h e]
  exact ⟨x, hx, fun b hb hc h => e _ hc ▸ ((hy b.1 hc).2 b.2 (.inl hb) h).trans_le (min_le_left _ _)⟩

theorem algebraMapMemSubring_5 (a : W) : f - algebraMap K L a ∈ subringInProof_23 W.toSubring f := sub_mem subringMembership_8 (algebraMapMemSubring_2 a.2)

theorem polynomialIdentityNeZero (hV : V ∈ isReducedCompleteOrthogonal W f) (a : W) : V.polynomialIdentity (f - algebraMap K L a) ≠ 0 :=
  V.polynomialIdentityIffValuation_2.2 ((valuationIffComap.2 (sub_mem hV.1 ((V.above _).2 a.2))).antisymm (hV.2 a))

theorem algebraMapMemV_2 {a : W} (h : b.ring.valuation (f - algebraMap K L a) < 1) : f ∈ b.ring := by
  simpa using add_mem (valuationIffComap.1 h.le) (((basicRat b) _).2 a.2)

theorem valuationStrictBound_8 (hf : Transcendental K f) (a : W) :
    {b : AnalyticOnNhdSubfieldCondition L W | b.1 ∈ isReducedCompleteOrthogonal W f ∧ b.ring.valuation (f - algebraMap K L a) < 1}.Finite := by
  refine ((closureRat (W := W) hf).biUnion fun V hV => (rangeStep_2 (k := ResidueField W) (polynomialIdentityNeZero hV a)).image
    (Sigma.mk V)).subset fun b hb => Set.mem_biUnion hb.1 ⟨b.2, (valuationIffPolynomialIdentity.1 hb.2).2.ne, rfl⟩

include ν in
theorem mvPolynomialEqTotalDegree (a : W) (hy : y ∈ subringInProof_23 W.toSubring f) (h : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f →
    b.ring.valuation (f - algebraMap K L a) < 1 → b.2.1 (b.1.polynomialIdentity y) < b.2.1 (b.1.polynomialIdentity (f - algebraMap K L a))) :
    ∃ u ∈ subringInProof_23 W.toSubring f, ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ subringInProof_23 W.toSubring f,
      y = (f - algebraMap K L a) * u + algebraMap K L μ * r := by
  have ht := algebraMapMemSubring_5 (f := f) a
  set t := f - algebraMap K L a
  have lt (b : AnalyticOnNhdSubfieldCondition L W) (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (c : b.ring.valuation t < 1) :
      b.2.1 (b.1.polynomialIdentity y / b.1.polynomialIdentity t) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt (h b hb c))]; exact h b hb c
  have eq (b : AnalyticOnNhdSubfieldCondition L W) (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (hr : f ∈ b.ring) (c : ¬ b.ring.valuation t < 1) :
      b.2.1 (b.1.polynomialIdentity t) = 1 := (polynomialIdentityLeOne ν.tr hr ht).antisymm (not_lt.1 fun e => c (valuationIffPolynomialIdentity.2 ⟨cardLePow_5 ν.tr hb ht, e⟩))
  obtain ⟨u, hu, e⟩ := (H.h.gEqInl K L W H.rat f m Q ν).1 (fun V => V.polynomialIdentity y / V.polynomialIdentity t) (fun b hb hr => by
    by_cases c : b.ring.valuation t < 1
    · exact (lt b hb c).le
    · rw [map_div₀, eq b hb hr c, div_one]; exact polynomialIdentityLeOne ν.tr hr hy) fun b hb b' hb' hr e => by
    by_cases c : b.ring.valuation t < 1
    · have h1 := lt b (ν.on b hb) c
      have h2 := lt b' (ν.on b' hb') (valuationLtOne_23 ν.tr (basicRat b) (basicRat b') e
        (subringLeDetLog ν.tr (basicRat b) hr ht) c)
      rw [(b.2.valuationIff_7 h1.le).2 h1, (b'.2.valuationIff_7 h2.le).2 h2]
    · exact valuationLeOneIffMapDivMem ν.tr hr e hy ht (eq b (ν.on b hb) hr c)
  obtain ⟨μ, hμ, r, hr, e'⟩ := valuationEqAlgebraMap_2 ν.tr (sub_mem hy (mul_mem ht hu)) fun V hV => by
    rw [V.redIdentity (cardLePow_5 ν.tr hV hy) (cardLePow_5 ν.tr hV (mul_mem ht hu)), V.polynomialIdentityIdentity (cardLePow_5 ν.tr hV ht) (cardLePow_5 ν.tr hV hu),
      e V hV, mul_div_cancel₀ _ (polynomialIdentityNeZero hV a), sub_self]
  exact ⟨u, hu, μ, hμ, r, hr, by rw [← e']; ring⟩

end Arithmetic.FunctionFieldValuations.BivariateRatTheory
