module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationCondition2
public import P.SmallPlaneModels.DifferentialsAndResidues.AevalAevalIdentity
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring4
public import P.SmallPlaneModels.DifferentialsAndResidues.TraceEqAeval

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial TruncatedWittVectorCarrier IntermediateField
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K]

variable {M : RedCoordAlgebraMapRedData p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
structure NumDenMapRingHomData.MonicEqnRangeNumData (D : NumDenMapRingHomData p k) (c c' : MonicMonicAevalEqZeroAevalAevalData M E) : Prop where
  singleIdentity_14 : D.G = c.G
  finsuppEqAdd : TranscendentalTranscendentalMonic (M.red c.x) (M.red c.y) (natDegreeMapLeArithmetic c.G)
  mul_den : c'.x * aevalAeval c.x c.y D.den = aevalAeval c.x c.y D.num
  monic : D.m.Monic
  ne_zero : D.n ≠ 0
  normIdentity_2 : D.m ∣ 1 - D.a * D.n
  good : ∀ P : valuationSubringInProof k K, P.1 (M.red c.x) ≤ 1 → P.1 (aeval (M.red c.x) D.n) = 1 → c.ValuationCondition P
  valuationSubringRed : ∀ P : valuationSubringInProof k K, ¬(P.1 (M.red c.x) ≤ 1 ∧ P.1 (aeval (M.red c.x) D.n) = 1) → c'.ValuationCondition P
  wronskian : aevalAeval (M.red c.x) (M.red c.y)
    (arithmeticGt (natDegreeMapLeArithmetic D.G) (natDegreeMapLeArithmetic D.den) (natDegreeMapLeArithmetic D.num) * D.U) = aeval (M.red c.x) (D.n * D.m)

theorem LiftValuationSubringLiftIsRegular.valuationSubringEqValue (F : LiftValuationSubringLiftIsRegular M E) (hx : CoeffSubfieldCondition k M.algebraMapIdentity) {D : NumDenMapRingHomData p k}
    {c c' : MonicMonicAevalEqZeroAevalAevalData M E} (hD : D.MonicEqnRangeNumData c c') {h : K} (hh : h ∈ submoduleInProof_62 k M.algebraMapIdentity (p + 1)) {B : k[X][Y]} {r : ℕ}
    (hr : r ≤ 2 * p) (hB : h / derivationRatFunc k M.algebraMapIdentity (M.red c.x) ^ (p + 1) * aeval (M.red c.x) D.n ^ r =
      aevalAeval (M.red c.x) (M.red c.y) B) : F.valuationSubringInProof_32 h = D.valueImpl B r := by
  classical
  set x := M.red c.x
  set y := M.red c.y
  have hxt : Transcendental k x := hD.finsuppEqAdd.transcendental
  have hNeInProof : ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 := fun q hq h0 => hq (transcendental_iff.mp hxt q h0)
  have hnx : aeval x D.n ≠ 0 := hNeInProof _ hD.ne_zero
  have hmxImpl : aeval x D.m ≠ 0 := hNeInProof _ hD.monic.ne_zero
  have hx0 : x ≠ 0 := fun h0 => hxt (h0 ▸ isAlgebraic_zero)
  obtain ⟨φ, hφ⟩ := c.valueEqZero_476
  obtain ⟨φ', hφ'⟩ := c'.valueEqZero_476
  let ψ : valuationSubringInProof k K → M.Lift := fun P => if P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1 then φ else φ'
  have hψ : ∀ P, M.RelIndexCondition E P (ψ P) := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · simp only [ψ, hP, and_self, ite_true]
      exact (hD.good P hP.1 hP.2).countSizeCoeff (by rw [hφ, map_zero]; exact zero_le)
    · simp only [ψ, hP, ite_false]
      exact (hD.valuationSubringRed P hP).countSizeCoeff (by rw [hφ', map_zero]; exact zero_le)
  have hc : ∀ P, M.SubalgebraRedCondition E P := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact (hD.good P hP.1 hP.2).aevalAevalCoord hx
    · exact (hD.valuationSubringRed P hP).aevalAevalCoord hx
  have hfin : {P | (ψ P).logHeightLeFinrank_3 c.x ≠ 0}.Finite := by
    refine ((rangeStep_2 (k := k) hx0).union (rangeStep_2 (k := k) hnx)).subset fun P hP => ?_
    by_cases h1 : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact absurd (by simp only [ψ, h1, and_self, ite_true, hφ]) hP
    · by_cases h2 : P.1 x = 1
      · exact Or.inr fun h3 => h1 ⟨h2.le, h3⟩
      · exact Or.inl h2
  rw [F.valuationSubringEqRed hx hc hh c.mvPolynomialInProof_17 hψ hfin]
  set g := h / derivationRatFunc k M.algebraMapIdentity x ^ (p + 1) * φ'.logHeightLeFinrank_3 c.x
  have hoff : ((h / derivationRatFunc k M.algebraMapIdentity x ^ (p + 1)) • fun P => (ψ P).logHeightLeFinrank_3 c.x) = valuationSubringInProof_69 x (aeval x D.n) g := by
    funext P
    simp only [Pi.smul_apply, smul_eq_mul, valuationSubringInProof_69, ψ]
    split_ifs <;> first | rfl | simp [hφ]
  rw [hoff]
  obtain ⟨q, hq⟩ := hD.normIdentity_2
  have hab : D.a * D.n + q * D.m = 1 := by linear_combination (-1 : k[X]) * hq
  have hupImpl := aevalAevalIdentity_17 (M := M) (oneIdentity_3 hx) ((iffMulIdentityOneIdentity hx).1 c.mvPolynomialInProof_17)
    c.aeval_eq_zero hD.mul_den hφ'
  rw [← hD.singleIdentity_14] at hupImpl
  have hw := hD.wronskian
  simp only [map_mul] at hw
  have hW : (aevalAeval x y (arithmeticGt (natDegreeMapLeArithmetic D.G) (natDegreeMapLeArithmetic D.den) (natDegreeMapLeArithmetic D.num)) *
      aevalAeval x y D.U) ^ p = (aeval x D.n * aeval x D.m) ^ p := by rw [hw]
  have hkeyImpl : g * aeval x D.n ^ (r + p) * aeval x D.m ^ p =
      -aevalAeval x y (B * numDen_4 D.G D.num D.den * D.U ^ p) := by
    simp only [map_mul, map_pow]
    linear_combination (φ'.logHeightLeFinrank_3 c.x * (aeval x D.n * aeval x D.m) ^ p) * hB -
      (aevalAeval x y B * φ'.logHeightLeFinrank_3 c.x) * hW + (aevalAeval x y B * aevalAeval x y D.U ^ p) * hupImpl
  have hg : ∀ P : valuationSubringInProof k K, P.1 x ≤ 1 → P.1 (g * aeval x D.n ^ (r + p) * aeval x D.m ^ p) ≤ 1 := fun P hP => by
    rw [hkeyImpl, Valuation.map_neg]
    exact aevalAevalLeOne P hP (oneBound_18 P (monicInProof_7 c.monic) c.aevalAevalEqZero hP) _
  rw [valuationSubringIdentity_21 c.mvPolynomialInProof_17 hab (by omega) hg]
  have e3Impl : aeval x D.n ^ (3 * p) = aeval x D.n ^ (2 * p - r) * aeval x D.n ^ (r + p) := by
    rw [← pow_add]; congr 1; omega
  have hfm : aeval x (D.a * D.n) ^ (3 * p) * g * aeval x D.m ^ p = -aevalAeval x y (D.aevalDistinct_3 B r) := by
    simp only [NumDenMapRingHomData.aevalDistinct_3, map_mul, map_pow, aevalAeval_C] at hkeyImpl ⊢
    linear_combination (aeval x D.a ^ (3 * p) * aeval x D.n ^ (2 * p - r)) * hkeyImpl +
      (aeval x D.a ^ (3 * p) * g * aeval x D.m ^ p) * e3Impl
  have onePoint_33 : TranscendentalTranscendentalMonic x y (natDegreeMapLeArithmetic D.G) := hD.singleIdentity_14 ▸ hD.finsuppEqAdd
  set ξ := IntermediateField.AdjoinSimple.gen k x
  have hξ : ∀ q : k[X], algebraMap k⟮x⟯ K (aeval ξ q) = aeval x q := fun q => by
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hAevalNeMapZero_2 : aeval ξ D.m ≠ 0 := fun h0 => hmxImpl (by rw [← hξ, h0, map_zero])
  have hf : aeval x (D.a * D.n) ^ (3 * p) * g = algebraMap k⟮x⟯ K ((aeval ξ D.m ^ p)⁻¹) *
      aevalAeval x y (-D.aevalDistinct_3 B r) := by
    rw [map_inv₀, map_pow, hξ, map_neg, ← hfm]
    field_simp
  have htrImpl : Algebra.trace k⟮x⟯ K (aeval x (D.a * D.n) ^ (3 * p) * g) =
      aeval ξ (-((D.aevalDistinct_3 B r * derivative (natDegreeMapLeArithmetic D.G)) %ₘ natDegreeMapLeArithmetic D.G).coeff
        ((natDegreeMapLeArithmetic D.G).natDegree - 1)) / aeval ξ (D.m ^ p) := by
    rw [hf, ← Algebra.smul_def, LinearMap.map_smul, onePoint_33.traceEqAeval_8 c.mvPolynomialInProof_17, smul_eq_mul, neg_mul,
      neg_modByMonic, coeff_neg, map_pow, div_eq_inv_mul]
  rw [valuationSubringEqCoeff_3 c.mvPolynomialInProof_17 (hD.monic.pow p) htrImpl, neg_modByMonic, coeff_neg, neg_neg]
  rfl

end Arithmetic.CurveReduction
