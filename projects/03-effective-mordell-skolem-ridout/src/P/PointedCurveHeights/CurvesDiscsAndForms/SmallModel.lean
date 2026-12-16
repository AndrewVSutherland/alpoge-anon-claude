import P.EffectiveLogDerivatives.AckermannBounds.JumpBaseBound
import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

namespace Arithmetic.SmoothCurve
open MilnorWood CurveReduction AlgebraicFunctionFields.V Module NumberField IsDedekindDomain IntermediateField Filter

def SmallModel (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.genus → C.PrimeIsDedekindDomainCondition S →
    HasPlaneModel F C.field (8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)

theorem submoduleInProof_370 {k L : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} (h : AlgebraMapRangeCondition k L g) : submoduleInProof_4 k L :=
  ⟨h.1.imp fun φ hφ => ⟨(h.2 φ hφ).1, (h.2 φ hφ).2.1⟩⟩

theorem genusEqG (hasFDerivAtIdentity : TranscendentalElimConditionCondition) {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {g : ℕ}
    (h : AlgebraMapRangeCondition k L g) : AlgebraicFunctionFields.V.genusImpl k L = g := by
  have := submoduleInProof_370 h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨tr, fin, ev⟩ := h.2 φ hφ
  obtain ⟨N, hN⟩ := genusGenus (k := k) (F := L)
  obtain ⟨m, hm, factorialBound⟩ := (ev.and (eventually_ge_atTop N.toNat)).exists
  have ne : φ ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have deg : (m • (natDegreeBound k φ)⁻).degree = (m * finrank k⟮φ⟯ L : ℕ) := by simp [degreeEqFinrank tr]
  have key (P : valuationSubringInProof k L) (f : L) : P.1.valuationSubring.valuation f ≤ max 1 (P.1.valuationSubring.valuation φ) ^ m ↔
      P.1 f ≤ WithZero.exp ((m • (natDegreeBound k φ)⁻) P) := by
    have e := Valuation.isEquiv_valuation_valuationSubring P.1
    have d : (natDegreeBound k φ)⁻ P = max (-P.valuationIdentity φ) 0 := by simp [negPart_def, valuationIdentityIdentity_3]
    rw [Finsupp.smul_apply, d]
    rcases le_total 0 (P.valuationIdentity φ) with o | o
    · rw [max_eq_left (e.le_one_iff_le_one.1 ((P.vAddIffValuation φ).1 o)), max_eq_right (neg_nonpos.2 o), one_pow,
        ← e.le_one_iff_le_one, smul_zero, WithZero.exp_zero]
    · have : 1 ≤ P.1 φ := by rw [P.subtypeIdentity ne, ← WithZero.exp_zero, WithZero.exp_le_exp]; exact neg_nonneg.2 o
      rw [max_eq_right (e.one_le_iff_one_le.1 this), max_eq_left (neg_nonneg.2 o), ← map_pow, ← e, map_pow, P.subtypeIdentity ne,
        WithZero.exp_nsmul]
  have eq : submoduleInProof_58 k φ m = pImpl (m • (natDegreeBound k φ)⁻) := by
    ext f
    rw [(hasFDerivAtIdentity k L ⟨φ, tr, fin⟩ φ tr).2.2.2.1, withZeroIff]
    refine ⟨fun a P => (key P f).1 (a _ fun c => (P.vAddIffValuation _).1 (P.algebraMapEqZero c).ge), fun a W hW => ?_⟩
    by_cases top : W = ⊤
    · exact ((W.valuation_le_one_iff f).2 (top ▸ trivial)).trans (one_le_pow₀ (le_max_left _ _))
    obtain ⟨P, hP⟩ := coeffIdentity_11 W top hW
    obtain rfl : W = P.1.valuationSubring := by ext; exact hP _
    exact (key P f).2 (a P)
  have pos : 0 < finrank k⟮φ⟯ L := finrank_pos
  have := hN (m • (natDegreeBound k φ)⁻) (by rw [deg]; have := Nat.le_mul_of_pos_right m pos; omega)
  rw [deg, canonicalHeights_2, ← eq] at this
  omega

theorem EffectiveCaseTorsionCondition.valuationLePow_3 (T : EffectiveCaseTorsionCondition) {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) : ∃ (L : Type) (_ : Field L)
    (_ : Algebra C.field L) (_ : Algebra (AlgebraicClosure F) L) (_ : Algebra F L) (_ : IsScalarTower F C.field L)
    (_ : IsScalarTower F (AlgebraicClosure F) L), Algebra.IsPushout F C.field (AlgebraicClosure F) L ∧
      submoduleInProof_4 (AlgebraicClosure F) L ∧ AlgebraicFunctionFields.V.genusImpl (AlgebraicClosure F) L = C.genus ∧ ∀ l : HeightOneSpectrum (𝓞 F),
        C.GrpOverCondition (l.valuation F).valuationSubring → SpaceDetIdentityCondition C.field (AlgebraicClosure F) L l := by
  obtain ⟨fn, -, gen, -⟩ := T.uniformMordellCountSharpEqRoot F C
  obtain ⟨L, _, _, _, _, _, _, top⟩ := T.intermediateFieldInProof_39 F C.field (AlgebraicClosure F)
  have up := T.dimensionInProof_131 F C.field _ L fn inferInstance top _ gen
  refine ⟨L, _, _, _, _, ‹_›, ‹_›, (T.fieldInProof F C.field _ L fn inferInstance top).1, submoduleInProof_370 up,
    genusEqG T.standard up, fun l good => ?_⟩
  obtain ⟨cardFactorial, FrameCondition, _, _, _, _, W, ρ, τ, x, gEqInl, coeffEqP, const, base, low, ⟨y, hy⟩, tr, deg, span⟩ :=
    T.dimensionInProof_132 F C.field _ L _ _ top gen ((T.szpiroCount_4 F C _ _ (T.valuationSubringInProof_16 F l)).1 good)
  let R : NumberFieldFinrankCondition (AlgebraicClosure F) L cardFactorial FrameCondition := ⟨W, ρ, τ, gEqInl, (T.valuationIff_26 L FrameCondition W ρ ⊤ gEqInl).1, coeffEqP, const⟩
  have res (f : W) : R.existsPresheafStalk f = ρ f := NumberFieldFinrankCondition.zModIdentity_43 (R := R) f
  refine ⟨cardFactorial, FrameCondition, _, _, _, ‹_›, submoduleInProof_370 low, R, fun a => (base a).trans (T.valuationSubringInProof_16 F l a).symm,
    ⟨y, hy ▸ ⟨x.2, (res x).symm ▸ tr, (res x).symm ▸ deg⟩⟩,
    (genusEqG T.standard up).trans (genusEqG T.standard low).symm, top_unique (span.ge.trans ?_)⟩
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  exact ⟨a, (congrArg R.existsPresheafStalk ha).trans (res f)⟩

theorem twoGood_2 (T : EffectiveCaseTorsionCondition) {A : ℕ → ℕ} (h : ∀ g d, 2 ≤ g → NumberFieldFinrankCondition_104 g d (A (g + d))) : SmallModel A := by
  intro F _ _ C S two good
  obtain ⟨L, _, _, _, _, _, _, push, fn, gen, red⟩ := T.valuationLePow_3 C
  exact h _ _ two F rfl _ L push fn gen S fun l hl => red l (good l hl)

theorem twoClasses (T : EffectiveCaseTorsionCondition) (h : NumberFieldHeightOneSpectrum_70) : NumberFieldHeightOneSpectrum_32 := by
  intro F _ _ S g two
  obtain ⟨B, hB⟩ := h F g S two
  obtain ⟨n, C, -, hC⟩ := T.classes F B fun G => FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G.1})
  refine ⟨n, C, fun C' gen good => ?_⟩
  obtain ⟨L, _, _, _, _, _, _, push, fn, vEqAdd, red⟩ := T.valuationLePow_3 C'
  obtain ⟨G, mem, -, e⟩ := hB _ L push fn (vEqAdd.trans gen) fun l hl => red l (good l hl)
  exact hC C' ⟨G, mem⟩ e

end Arithmetic.SmoothCurve
