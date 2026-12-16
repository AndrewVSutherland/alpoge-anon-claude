import P.EffectiveAbelianVarieties.ComplexUniformization.DepCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.ModelConditionCongr
import P.EffectiveAbelianVarieties.ComplexUniformization.NontrivialTensorProduct
import P.EffectiveAbelianVarieties.ComplexUniformization.IdealMvPolynomial2
import P.EffectiveAbelianVarieties.ComplexUniformization.AddBound
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.RangeIdentity

set_option linter.unusedSectionVars false
namespace ThetaConstants.lab_2

open AlgebraicNumberSetting AllData ChartsAndUniformization subgroupInProof_3 ThetaCharacteristics.K Matrix ThetaConstants.K
variable {g : ℕ} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {L : snocLast} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : ZmultiplesCarrier (Fin g) → AlgebraicNumbers} {Φ : ClosedAppSubAppData L (Fin g)}

noncomputable def addSubgroupInProof_6 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => mapsToIdentity Ω (weierstrassPIdentity l)) fun l l' => by rw [SpanBoundArithmeticActionCondition.addIdentity_8, addIdentity_23]).range

theorem inlIdentityEqMul (h : AlgebraicNumbersMatrixIntermediate e Ω c ε θ) (a : ZmultiplesCarrier (Fin g)) (b : toLexInProof (Fin g) 4) :
    ThetaCharacteristics.K.inlIdentity 4 Ω (existsEncArr a) b = c * e (subIffIdeal 4 ε θ a b) := by
  rw [← ComplexTori.T.RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity, subIffIdeal, subIffIdeal, map_mul, h.ex, h.polynomialMvPolynomial, mul_left_comm]

theorem mulAssocDotProductAddEq (h : AlgebraicNumbersMatrixIntermediate e Ω c ε θ) (a : ZmultiplesCarrier (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    periodPair 4 Ω (mapsToIdentity Ω (existsEncArr a)) = t • fun b => e (subIffIdeal 4 ε θ a b) := by
  have k := h.sg.inlIdentityEqPow 4 (existsEncArr a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (valueNeZero_7 _)) fun z : c = 0 => h.sg.valueNeZero_10 (m := 4) (by decide)
    four_ne_zero (existsEncArr a) (funext fun b => by rw [inlIdentityEqMul h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (valueNeZero_7 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_) (mul_smul _ _ _).symm)⟩
  exact funext (inlIdentityEqMul h a)

theorem zIdentity_77 (h : subringMvPolynomial Ω) (z : Fin g → ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ addSubgroupInProof_6 Ω) :
    ∃ a, mapsToIdentity Ω (existsEncArr a) = z := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem tor (h : AlgebraicNumbersMatrixIntermediate e Ω c ε θ) : DimFinrankCondition e (addSubgroupInProof_6 Ω) (periodPair 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.algebraMapEqAeval
  obtain ⟨Λ, m, k⟩ := ComplexTori.T.addSubgroupIff_3 h.sg
  obtain rfl : Λ = addSubgroupInProof_6 Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((addSubgroupInProof_6 Ω).comap (P : V (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.imm, k.existsValuationSubringAlgebraMap, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := zIdentity_77 h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := mulAssocDotProductAddEq h a
  exact ⟨t, _, ht⟩

theorem rangeIdentity_10 (h : AlgebraicNumbersMatrixIntermediate e Ω c ε θ) (co : LstSubgroupCondition ε θ Φ) :
    ∃ (A : OverSpecGrpGaloisData L) (d u : _) (π : ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g) →+ MatrixMvPolynomialMatrixZeroLocus A),
      DepCondition_6 e A d (addSubgroupInProof_6 Ω) (periodPair 4 Ω) u ∧ (∀ a : ZmultiplesCarrier (Fin g), Pt.map A e rfl (π a) = u (mapsToIdentity Ω (existsEncArr a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.algebraMapEqAeval
  refine rangeIdentity_27 (tor h) (.mk' (fun a => mapsToIdentity Ω (existsEncArr a)) fun a b => by
    rw [← addIdentity_23]
    refine congrArg (mapsToIdentity Ω) ?_
    ext <;> simp [ChartsAndUniformization.existsEncArr]) (fun a => ?_) (zIdentity_77 h.sg) PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap Φ fun τ σ s a a' q => ?_
  · refine (exists_congr fun l => ?_).trans PadicAlgClRingAutTheory.submoduleIff_7.symm
    change mapsToIdentity Ω _ = mapsToIdentity Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := mulAssocDotProductAddEq h a
    obtain ⟨t', t0, ht'⟩ := mulAssocDotProductAddEq h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (periodPair 4 Ω (mapsToIdentity Ω (existsEncArr a)) b) = _ * periodPair 4 Ω (mapsToIdentity Ω (existsEncArr a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end ThetaConstants.lab_2
