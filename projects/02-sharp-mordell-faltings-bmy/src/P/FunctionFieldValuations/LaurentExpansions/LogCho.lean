import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.LaurentExpansions.FiniteDimensionalFieldRange

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V NumberField Module SmoothCurve SmoothCurve.NodalFamilyLemmas.numberFieldArithmetic FinBasisInvEqOneTheory WithZero MilnorWood
namespace FiniteRangeConstLogNeZeroOfPosOfNeTheory

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [submoduleInProof_4 K L] {x : valuationSubringInProof K L} {τ u : L} {ρ : K}

omit [IsAlgClosed K] [submoduleInProof_4 K L] in
theorem valuationIdentityIdentity_51 (hρ : ρ ≠ 0) (ou : x.valuationIdentity u = 1) : x.valuationIdentity (ρ⁻¹ • u) = 1 := by
  have u0 : u ≠ 0 := fun h => by simp [h, valuationSubringInProof.valuationIdentity] at ou
  rw [Algebra.smul_def, x.orderIdentity_2 ((map_ne_zero _).2 (inv_ne_zero hρ)) u0, x.algebraMapEqZero, ou, zero_add]

theorem mvPolynomialIdentity_11 (isBigOInProof_2 : x.valuationIdentity τ = 1) (ou : x.valuationIdentity u = 1) : x.ev (τ / ρ⁻¹ • u) = x.ev (τ / u) * ρ := by
  have u0 : u ≠ 0 := fun h => by simp [h, valuationSubringInProof.valuationIdentity] at ou
  have mvPowerSeriesConstantCoeff_5 : τ ≠ 0 := fun h => by simp [h, valuationSubringInProof.valuationIdentity] at isBigOInProof_2
  rw [Algebra.smul_def, map_inv₀, mul_comm, ← div_div, div_inv_eq_mul, x.searchProcedureMvPolynomial _ (algebraMapLeOne x ρ),
    x.optionEquivLeftEqAeval (f := algebraMap K L ρ) (a := ρ) (by simp)]
  rw [map_div₀, x.subtypeIdentity u0, x.subtypeIdentity mvPowerSeriesConstantCoeff_5, isBigOInProof_2, ou, div_self exp_ne_zero]

end

variable {E : Type} [Field E] [NumberField E]

theorem infinitePlaceEqFinrank_6 (M : ℕ) : ∑ v : InfinitePlace E, v.mult * Real.log (v (M : E)) = finrank ℚ E * Real.log M := by
  simp only [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem infinitePlaceIdentity_3 {M M' : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) {μ : InfinitePlace E → E} {μ' : FinitePlace E → E}
    (h : ∀ v, μ v ≠ 0) (h' : ∀ v, μ' v ≠ 0) (fin : (Set.range μ').Finite) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v * (M : E)⁻¹)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v * M')) =
      ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v)) -
        finrank ℚ E * (Real.log M + Real.log M') := by
  have n : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have n' : (M' : E) ≠ 0 := Nat.cast_ne_zero.2 hM'
  have e : ∀ v : InfinitePlace E, Real.log (v (μ v * (M : E)⁻¹)) = Real.log (v (μ v)) - Real.log (v M) := fun v => by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv,
      Real.log_div (InfinitePlace.pos_iff.2 (h v)).ne' (InfinitePlace.pos_iff.2 n).ne']
  have e' : ∀ v : FinitePlace E, Real.log (v (μ' v * M')) = Real.log (v (μ' v)) + Real.log (v M') := fun v => by
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.2 (h' v)).ne' (FinitePlace.pos_iff.2 n').ne']
  have := infinitePlaceEqZero_11 n'
  simp only [e, e', mul_sub, Finset.sum_sub_distrib]
  rw [finsum_add_distrib (finitePlaceGtLog_2 fin h') (finitePlaceGtLog_2 Set.finite_range_const fun _ => n')]
  rw [infinitePlaceEqFinrank_6] at this ⊢
  linarith

theorem finitePlaceDistinct_3 {ν : FinitePlace E → E} (fin : (Set.range ν).Finite) (h : ∀ v, ν v ≠ 0) :
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite :=
  (finitePlaceGtLog_2 fin h).subset fun v hvImpl => Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.2 (h v)) hvImpl

end FiniteRangeConstLogNeZeroOfPosOfNeTheory
open FiniteRangeConstLogNeZeroOfPosOfNeTheory

theorem logCho (h : ValuationSubringData_22) : LaurentExpansions.SubalgebraIdealCondition_2 := by
  classical
  intro N hN
  refine ⟨Real.log (8 * N ^ 5 : ℕ) + Real.log (N ^ 3 : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ A I ψ g m x y τ T H hg hm hA ap hI hT ⟨s, hs⟩
  subst hm
  have M0 : 8 * N ^ 5 ≠ 0 := by positivity
  have M1Impl : N ^ 3 ≠ 0 := by positivity
  obtain ⟨s₁, h₁⟩ := h.pointsInProof_7 K L F A ψ _ x y τ hA ap
  choose! s₂ h₂ using fun (ρ : K) (hρ : ρ ≠ 0) (Δ : ValuationAlgebraMapNatTraceDualData K L) (addMembership : Δ ∈ T) => h.valuationSubringInProof_86 K L F A ψ g _ x y τ
    (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) hA ap (valuationIdentityIdentity_51 hρ (hT Δ addMembership).1.ord)
  obtain ⟨E, _, _, _, σ, sub⟩ := algebraMapEqZero_2 F
    ((s ∪ s₁) ∪ (T.biUnion (s₂ ((8 * N ^ 5 : ℕ) : K)⁻¹) ∪ T.biUnion (s₂ (N ^ 3 : ℕ))))
  simp only [Finset.coe_union, Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion₂_subset_iff] at sub
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub.1.1
  obtain ⟨χ, inj, hχ⟩ := h₁ E σ sub.1.2
  have fin := finiteDimensionalFieldRange (σ : E →+* K) T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩
  have d : ∀ v : InfinitePlace E, ∃ ι, IsDivisorDisc g χ v.1 ι (μ v * ((8 * N ^ 5 : ℕ) : E)⁻¹) := fun v => by
    obtain ⟨Δ, addMembership, e, φ, hφ, w⟩ := hμ v
    refine h₂ _ (inv_ne_zero (Nat.cast_ne_zero.2 M0)) Δ addMembership E σ χ _ _ {a | ‖φ a‖ ≤ 1} (sub.2.1 Δ addMembership) hχ ?_
      (fun a m => (hφ a).ge.trans m)
      ((h.valuationSubringInProof_80 K L g _ N x y Δ _ hg hN ap (hT Δ addMembership).1).2 φ (by push_cast; rfl) (hT Δ addMembership).2 w)
    rw [mvPolynomialIdentity_11 hA.param (hT Δ addMembership).1.ord, map_mul, map_inv₀, map_natCast, ← e, RingHom.coe_coe]
  have d' : ∀ v : FinitePlace E, ∃ ι, IsDivisorDisc g χ v.1 ι (μ' v * (N ^ 3 : ℕ)) := fun v => by
    obtain ⟨Δ, addMembership, e, W, hW, w⟩ := hμ' v
    refine h₂ _ (Nat.cast_ne_zero.2 M1Impl) Δ addMembership E σ χ _ _ W.toSubring (sub.2.2 Δ addMembership) hχ ?_ (fun a m => (hW a).1 m)
      ((h.valuationSubringInProof_80 K L g _ N x y Δ _ hg hN ap (hT Δ addMembership).1).1 W.toSubring (by push_cast; rfl) w)
    rw [mvPolynomialIdentity_11 hA.param (hT Δ addMembership).1.ord, map_mul, map_natCast, ← e, RingHom.coe_coe]
  refine ⟨E, _, inferInstance, _, χ, _, _, inj, fun i f m => σ.injective ?_, d, d', finitePlaceDistinct_3
    ((fin.image (· * ((N ^ 3 : ℕ) : E))).subset ?_) fun v => (d' v).elim fun _ e => e.1, ?_⟩
  · exact ((hχ i f).trans (((y i).valuationIff_7 (hI f m i).le).2 (hI f m i))).trans (map_zero σ).symm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [infinitePlaceIdentity_3 M0 M1Impl (fun v => (d v).elim fun _ e => left_ne_zero_of_mul e.1)
    (fun v => (d' v).elim fun _ e => left_ne_zero_of_mul e.1) fin, ← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E),
    finrank_mul_finrank]
  linarith

end Arithmetic.FunctionFieldValuations.LaurentExpansions
