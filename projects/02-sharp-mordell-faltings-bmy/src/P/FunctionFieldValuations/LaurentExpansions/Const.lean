import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.LaurentExpansions.FiniteDimensionalFieldRange

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V NumberField Module Height SmoothCurve SmoothCurve.NodalFamilyLemmas SubringMapsCondition FinBasisInvEqOneTheory WithZero MilnorWood
namespace MulInvLtIffLogHeightOneTheory
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [submoduleInProof_4 K L]

theorem const (x : valuationSubringInProof K L) {w : L} (h : ∀ P : valuationSubringInProof K L, P.1 w ≤ 1) : w = algebraMap K L (x.ev w) := by
  classical
  have : w - algebraMap K L (x.ev w) ∈ pImpl (-mvPolynomialEqAeval x) := withZeroIff.2 fun P => by
    by_cases e : P = x
    · subst e
      simpa using withZeroBound_2 (n := 0) (P.specMapIdentity (h P))
    · simpa [Finsupp.single_apply, e, Ne.symm e] using P.1.map_sub_le (h P) (algebraMapLeOne P _)
  rwa [botIdentity_4 (by simp), Submodule.mem_bot, sub_eq_zero] at this

omit [IsAlgClosed K] [submoduleInProof_4 K L] in
theorem existsMvPolynomialAeval {x P : valuationSubringInProof K L} {t : L} (h : t ∈ pImpl (mvPolynomialEqAeval x)) (e : P ≠ x) : P.1 t ≤ 1 := by
  classical
  simpa [Finsupp.single_apply, e, Ne.symm e] using withZeroIff.1 h P

omit [IsAlgClosed K] [submoduleInProof_4 K L] in
theorem constEqC (P : valuationSubringInProof K L) (a : K) : P.ev (algebraMap K L a) = a := P.optionEquivLeftEqAeval (by simp)

theorem natDegreeLtDerivative {x : valuationSubringInProof K L} {t z u : L} (ht : t ∈ pImpl (mvPolynomialEqAeval x)) (addBoundMinpolyIdentity : x.valuationIdentity t = -1) (hz : z ∈ pImpl (mvPolynomialEqAeval x))
    (ou : x.valuationIdentity u = 1) (e : x.ev (z * u) = 1) : x.ev (t⁻¹ / u) ≠ 0 ∧
      ∃ c, ∀ P ≠ x, P.ev z = x.ev (t⁻¹ / u) * P.ev t + c := by
  have t0 : t ≠ 0 := fun h => by simp [h, valuationSubringInProof.valuationIdentity] at addBoundMinpolyIdentity
  have u0 : u ≠ 0 := fun h => by simp [h, valuationSubringInProof.valuationIdentity] at ou
  have wittVector_6 := x.subtypeIdentity t0
  have valuationIff_5 := x.subtypeIdentity u0
  rw [addBoundMinpolyIdentity, neg_neg] at wittVector_6
  rw [ou] at valuationIff_5
  have evalIff_4 : x.1 z ≤ exp 1 := by simpa using withZeroIff.1 hz x
  have submoduleInProof_36 : x.1 (t * u) = 1 := by rw [map_mul, wittVector_6, valuationIff_5, ← exp_add]; simp
  have elimMvPolynomial : x.1 (z * u) ≤ 1 := le_of_le_of_eq (by rw [map_mul, map_mul, wittVector_6]; gcongr) submoduleInProof_36
  have inv : t⁻¹ / u = (t * u)⁻¹ := by rw [mul_inv, div_eq_mul_inv]
  have one : x.ev (t⁻¹ / u) * x.ev (t * u) = 1 := by
    rw [← x.searchProcedureMvPolynomial (by rw [inv, map_inv₀, submoduleInProof_36, inv_one]) submoduleInProof_36.le, inv, inv_mul_cancel₀ (mul_ne_zero t0 u0),
      ← map_one (algebraMap K L), constEqC]
  generalize x.ev (t⁻¹ / u) = μ at one ⊢
  have reg : ∀ (P : valuationSubringInProof K L) a f, P.1 f ≤ 1 → P.1 (algebraMap K L a * f) ≤ 1 := fun P a f h =>
    (map_mul P.1 _ _).trans_le (mul_le_one' (algebraMapLeOne P a) h)
  have all : ∀ P : valuationSubringInProof K L, P.1 (z + algebraMap K L (-μ) * t) ≤ 1 := fun P => by
    by_cases p : P = x
    · subst p
      have : P.1 (z * u + algebraMap K L (-μ) * (t * u)) < 1 := by
        rw [← P.valuationIff_7 (P.1.map_add_le elimMvPolynomial (reg _ _ _ submoduleInProof_36.le)), P.addIdentity_16 elimMvPolynomial (reg _ _ _ submoduleInProof_36.le),
          P.searchProcedureMvPolynomial (algebraMapLeOne _ _) submoduleInProof_36.le, constEqC, e, neg_mul, one, add_neg_cancel]
      rw [← mul_assoc, ← add_mul, map_mul, valuationIff_5, exp_neg, mul_inv_lt_iff₀ exp_pos, one_mul] at this
      simpa using withZeroBound_2 this
    · exact P.1.map_add_le (existsMvPolynomialAeval hz p) (reg _ _ _ (existsMvPolynomialAeval ht p))
  refine ⟨left_ne_zero_of_mul_eq_one one, x.ev (z + algebraMap K L (-μ) * t), fun P p => ?_⟩
  have := congrArg P.ev (const x all)
  rw [constEqC, P.addIdentity_16 (existsMvPolynomialAeval hz p) (reg _ _ _ (existsMvPolynomialAeval ht p)), P.searchProcedureMvPolynomial (algebraMapLeOne _ _) (existsMvPolynomialAeval ht p), constEqC] at this
  rw [← this]
  ring

theorem differentiableGtEval {m : ℕ} {x : valuationSubringInProof K L} {y : Fin m → valuationSubringInProof K L} {t : L} {Δ : ValuationAlgebraMapNatTraceDualData K L} {b : Set K} (ht : t ∈ pImpl (mvPolynomialEqAeval x))
    (addBoundMinpolyIdentity : x.valuationIdentity t = -1) (ap : OrderDualCondition x y) (G : Δ.ValuationCondition 0 x) (w : Δ.LowStepFtopData 0 x y b) : x.ev (t⁻¹ / Δ.u) ≠ 0 ∧
      ∀ j j', ∃ p ∈ b, ∃ q ∈ b, x.ev (t⁻¹ / Δ.u) * ((y j).ev t - (y j').ev t) = p - q := by
  obtain ⟨hz, -, e⟩ := G.pole 1 (by simp)
  rw [one_smul] at hz
  rw [pow_one] at e
  obtain ⟨n, c, hc⟩ := natDegreeLtDerivative ht addBoundMinpolyIdentity hz G.ord e
  refine ⟨n, fun j j' => ⟨_, w.2.2 1 (by simp) j, _, w.2.2 1 (by simp) j', ?_⟩⟩
  rw [hc _ fun h => ap.1 ⟨j, h⟩, hc _ fun h => ap.1 ⟨j', h⟩]
  ring

end MulInvLtIffLogHeightOneTheory

theorem logInProof_88 (_h : ValuationSubringData_26) : LaurentExpansions.PrimeNeZeroCondition := by
  intro N hN
  refine ⟨2 * Real.log (2 * N : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ m n x y t T h α ht addBoundMinpolyIdentity ap ⟨i₀, i₁, ne⟩ hα hT ⟨s, hs⟩
  obtain ⟨E, _, _, _, σ, sub⟩ := algebraMapEqZero_2 F s
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub
  choose j hj using hα
  let a : Fin (n * n) → F := (fun p : Fin n × Fin n => α p.1 - α p.2) ∘ finProdFinEquiv.symm
  have ha : a ≠ 0 := Function.ne_iff.2 ⟨finProdFinEquiv (i₀, i₁), by simpa [a, sub_eq_zero] using ne⟩
  have key : ∀ (ν : E) (b : Set K), ∀ Δ ∈ T, σ ν = x.ev (t⁻¹ / Δ.u) → Δ.LowStepFtopData 0 x y b → ν⁻¹ ≠ 0 ∧ ∀ i, ∃ G : E,
      (∃ p ∈ b, ∃ q ∈ b, σ G = p - q) ∧ 1 * (algebraMap F E ∘ a) i ^ 1 = G * 1 ^ 1 * ν⁻¹ ^ 1 := fun ν b Δ addMembership e w => by
    obtain ⟨n0, d⟩ := MulInvLtIffLogHeightOneTheory.differentiableGtEval ht addBoundMinpolyIdentity ap (hT Δ addMembership) w
    rw [← e] at n0 d
    have n1 : ν ≠ 0 := (map_ne_zero σ).1 n0
    refine ⟨inv_ne_zero n1, fun i => ⟨ν * algebraMap F E (a i), ?_, by simp only [Function.comp_apply]; field_simp⟩⟩
    rw [map_mul, σ.commutes]
    simp only [a, Function.comp_apply, map_sub, hj]
    exact d _ _
  have := locInProof_2.restrictInProof_12 E _ 1 1 1 (2 * N) (algebraMap F E ∘ a) 1 1 (fun v => (μ v)⁻¹) (fun v => (μ' v)⁻¹) one_pos
    (by omega) (FiniteDimensionalRangeFiniteRangeTheory.valueNeZero_194 _ ha) one_ne_zero one_ne_zero (finiteDimensionalFieldRange (σ : E →+* K) T
      (fun Δ => (x.ev (t⁻¹ / Δ.u))⁻¹) fun v => (hμ' v).imp fun _ h => ⟨h.1, by rw [map_inv₀, h.2.1]⟩)
    (fun v => ?_) fun v => ?_
  · simp only [FiniteDimensionalRangeFiniteRangeTheory.subEqSubmoduleSystem, Nat.cast_one, one_mul, logHeight_one, sub_zero, map_inv₀, Real.log_inv, mul_neg,
      Finset.sum_neg_distrib, finsum_neg_distrib, a, logHeight_comp_equiv] at this
    have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
    have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
    rw [← div_le_iff₀' p']
    refine le_of_mul_le_mul_left ?_ p
    unfold diffHeight
    linarith
  · obtain ⟨Δ, addMembership, e, χ, hχ, w⟩ := hμ v
    obtain ⟨n0, d⟩ := key _ _ Δ addMembership e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hχ, RingHom.coe_coe, e, map_sub, Nat.cast_mul, Nat.cast_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  · obtain ⟨Δ, addMembership, e, W, hW, w⟩ := hμ' v
    obtain ⟨n0, d⟩ := key _ _ Δ addMembership e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hW, RingHom.coe_coe, map_mul, map_natCast, e, Nat.cast_mul, mul_assoc, mul_sub]
    exact mul_mem (natCast_mem W 2) (sub_mem hp hq)

end Arithmetic.FunctionFieldValuations.LaurentExpansions
