module
public import P.SmallPlaneModels.FunctionFieldReduction.Subalgebra
public import P.SmallPlaneModels.FunctionFieldReduction.PowIff

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [submoduleInProof_4 k L] {z t : L}

theorem withZeroBound_8 (hz : CoeffSubfieldCondition k z) {P : valuationSubringInProof k L} {f : L} (hf : P.1 f ≤ 1) :
    P.1 (derivationRatFunc k z f) ≤ WithZero.exp (supportValuationSubring k z P) := by
  rw [mulIdentity_36 hz (transcendentalIsSeparable P) f, map_mul, withZeroIdentity_8 hz P]
  exact mul_le_of_le_one_right' (oneBound_10 P hf)

private theorem powerSeriesEqMvPolynomial (hz : CoeffSubfieldCondition k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ pImpl (supportValuationSubring k z)) {P : valuationSubringInProof k L} (hP : P.1 t ≤ 1) :
    ∃ a ∈ subalgebraInProof_27 k t, P.1 a = 1 ∧ ∃ c ∈ subalgebraInProof_27 k t, ∃ b ∈ subalgebraInProof_27 k t,
      a * h = c * derivationRatFunc k z b := by
  classical
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨1, one_mem _, map_one _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  obtain ⟨m₀, hm₀⟩ := valuationIdentityIdentity_16 ht hP
  obtain ⟨b, hbL, -, hb1, -⟩ := hm₀ m₀ le_rfl ∅
  have hMem_21 : b ∈ subalgebraInProof_27 k t := ((subalgebraIff_2 t0 m₀).1 hbL).1
  obtain ⟨hDegree_7, -⟩ := valuationIdentityDistinct_6 hz hb1
  have hdb := (valuationIdentityDistinct_6 hz hb1).2
  obtain ⟨w, derivationInProof_133⟩ : ∃ w, w * derivationRatFunc k z b = h := ⟨_, div_mul_cancel₀ h hDegree_7⟩
  have finsuppStrictBound : w ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← derivationInProof_133, zero_mul])
  have hwP : 0 ≤ P.valuationIdentity w := by
    have h1 := (valuationIdentityIff_3 h0).1 hh P
    rw [← derivationInProof_133, P.orderIdentity_2 finsuppStrictBound hDegree_7, hdb] at h1
    omega
  have hH : 0 < ((natDegreeBound k t)⁻).degree := degreePos ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (genusImpl k L : ℤ) + ((natDegreeBound k w)⁻).degree ≤ m :=
    ⟨2 * genusImpl k L + ((natDegreeBound k w)⁻).degree.toNat, by
      have := Int.self_le_toNat ((natDegreeBound k w)⁻).degree
      push_cast
      linarith⟩
  have hdegImpl : 2 * (genusImpl k L : ℤ) ≤ (m • (natDegreeBound k t)⁻ - (natDegreeBound k w)⁻).degree := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have h1 : (m : ℤ) * 1 ≤ m * ((natDegreeBound k t)⁻).degree :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg m)
    linarith
  obtain ⟨a, hALeL, a0, hAsIdealIffValuation⟩ := fNeValuationIdentity hdegImpl {P}
  have hMemSingletonSelfIdentity := hAsIdealIffValuation P (Finset.mem_singleton_self P)
  have numInProof_6 : (natDegreeBound k w)⁻ P = 0 := by rw [maxIdentity_58, max_eq_right (by omega)]
  rw [Finsupp.sub_apply, Finsupp.smul_apply, iffMaxIdentityMaxEqRightIff.2 hP, numInProof_6, smul_zero,
    sub_zero, neg_zero] at hMemSingletonSelfIdentity
  have hSubLeSelfIdentity_2 : a ∈ pImpl (m • (natDegreeBound k t)⁻) := withZeroExpLeExpLe (sub_le_self _ (negPart_nonneg _)) hALeL
  have hMulEqBy_158 : a * w ∈ pImpl (m • (natDegreeBound k t)⁻) := by
    refine (valuationIdentityIff_3 (mul_ne_zero a0 finsuppStrictBound)).2 fun Q => ?_
    have h1 := (valuationIdentityIff_3 a0).1 hALeL Q
    rw [Finsupp.sub_apply, maxIdentity_58] at h1
    rw [Q.orderIdentity_2 a0 finsuppStrictBound]
    have h2 := le_max_left (-Q.valuationIdentity w) 0
    omega
  refine ⟨a, ((subalgebraIff_2 t0 m).1 hSubLeSelfIdentity_2).1, by rw [P.subtypeIdentity a0, hMemSingletonSelfIdentity, neg_zero,
    WithZero.exp_zero], a * w, ((subalgebraIff_2 t0 m).1 hMulEqBy_158).1, b, hMem_21, ?_⟩
  rw [mul_assoc, derivationInProof_133]
theorem sumIdentity_318 (hz : CoeffSubfieldCondition k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ pImpl (supportValuationSubring k z)) : ∃ (n : ℕ) (a b : Fin n → L), (∀ i, a i ∈ subalgebraInProof_27 k t) ∧
      (∀ i, b i ∈ subalgebraInProof_27 k t) ∧ h = ∑ i, a i * derivationRatFunc k z (b i) := by
  classical
  let A := subalgebraInProof_27 k t
  let N : Submodule A L := Submodule.span A (derivationRatFunc k z '' (A : Set L))
  let I : Ideal A := N.comap (LinearMap.toSpanSingleton A L h)
  have key (P : valuationSubringInProof k L) (hP : P.1 t ≤ 1) : ∃ a ∈ I, P.1 (a : L) = 1 := by
    obtain ⟨a, ha, ha1Impl, c, hc, b, hb, e⟩ := powerSeriesEqMvPolynomial hz ht hh hP
    refine ⟨⟨a, ha⟩, ?_, ha1Impl⟩
    change (⟨a, ha⟩ : A) • h ∈ N
    have e' : (⟨a, ha⟩ : A) • h = (⟨c, hc⟩ : A) • derivationRatFunc k z b := e
    rw [e']
    exact N.smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have htA : t ∈ A := fun _ hP => hP
  have hI : I = ⊤ := by
    by_contra hNeInProof
    obtain ⟨P₀, hP₀⟩ := existsHeightOneSpectrumAsIdeal ht (0 : k)
    obtain ⟨a₀, ha₀, hSqrtLeSelf⟩ := key P₀ (by simpa using hP₀.le)
    have hbot : I ≠ ⊥ := fun e => by
      rw [e, Submodule.mem_bot] at ha₀
      rw [ha₀] at hSqrtLeSelf
      simp at hSqrtLeSelf
    obtain ⟨P, absoluteValueInProof_13, qParamInProof_5⟩ := oneStrictBound_15 A I hbot hNeInProof
    obtain ⟨a, ha, ha1Impl⟩ := key P (absoluteValueInProof_13 t htA)
    exact (qParamInProof_5 a ha).ne ha1Impl
  have h1 : h ∈ N := by
    have h2 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h2
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 h1
  choose b hb hbg using fun i => (g i).2
  refine ⟨n, fun i => f i, b, fun i => (f i).2, hb, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbg i]
  rfl

end Arithmetic.CurveReduction
