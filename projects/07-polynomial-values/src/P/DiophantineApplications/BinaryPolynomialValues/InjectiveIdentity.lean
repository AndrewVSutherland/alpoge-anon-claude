module

public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.BinaryValues

open MvPolynomial

namespace DvdDivOfMulDvdHindepTheory

theorem depIdentity_2 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (f : BinaryPolynomial) (z : ℚ × ℚ) : ev (σ f) z = ev f (finsuppEqAdd σ z) := by
  have h : (aeval ![z.1, z.2]).comp (σ : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial) =
      aeval ![ev (σ (X 0)) z, ev (σ (X 1)) z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ev]
  have := congrArg (fun φ : BinaryPolynomial →ₐ[ℚ] ℚ => φ f) h
  simpa [ev, finsuppEqAdd] using this

theorem depIdentityEq_3 (σ τ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (z : ℚ × ℚ) :
    finsuppEqAdd (σ.trans τ) z = finsuppEqAdd σ (finsuppEqAdd τ z) := by
  change (ev (τ (σ (X 0))) z, ev (τ (σ (X 1))) z) =
    (ev (σ (X 0)) (finsuppEqAdd τ z), ev (σ (X 1)) (finsuppEqAdd τ z))
  rw [depIdentity_2 τ (σ (X 0)) z, depIdentity_2 τ (σ (X 1)) z]

theorem zIdentity_80 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (z : ℚ × ℚ) : finsuppEqAdd σ.symm (finsuppEqAdd σ z) = z := by
  change (ev (σ.symm (X 0)) (finsuppEqAdd σ z), ev (σ.symm (X 1)) (finsuppEqAdd σ z)) = z
  rw [← depIdentity_2, ← depIdentity_2]
  simp [ev]

theorem zIdentity_71 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (z : ℚ × ℚ) : finsuppEqAdd σ (finsuppEqAdd σ.symm z) = z := by
  simpa using zIdentity_80 σ.symm z

theorem algebraMapIdentity_31 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (c : ℚ) : σ (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact σ.commutes c

theorem constantCoeffEqZero_10 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : finsuppEqAdd σ 0 = 0) (i : Fin 2) :
    constantCoeff (σ (X i)) = 0 := by
  have hz : (![(0 : ℚ), 0] : Fin 2 → ℚ) = 0 := by
    funext j
    fin_cases j <;> rfl
  fin_cases i
  · have := congrArg Prod.fst h0
    simpa [finsuppEqAdd, ev, hz, eval_zero] using this
  · have := congrArg Prod.snd h0
    simpa [finsuppEqAdd, ev, hz, eval_zero] using this

theorem wIdentity_41 (p : BinaryPolynomial) (hp : constantCoeff p = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 →
      ∃ w : ℤ, M ∣ w ∧ ev p ((z.1 : ℚ), (z.2 : ℚ)) = w := by
  set D : ℤ := ∏ m ∈ p.support, ((p.coeff m).den : ℤ)
  have hD0 : 0 < D := Finset.prod_pos fun m _ => by exact_mod_cast (p.coeff m).pos
  refine ⟨M * D, mul_pos hM hD0, fun z h1 h2 => ?_⟩
  set toSubmoduleInProof : Fin 2 → ℤ := ![z.1, z.2]
  have hzvImpl : ∀ i, M * D ∣ toSubmoduleInProof i := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  set Z : (Fin 2 →₀ ℕ) → ℤ := fun m => ∏ i, toSubmoduleInProof i ^ m i
  have hc0 : p.coeff 0 = 0 := by
    rw [← hp, constantCoeff_eq]
  have hZImpl : ∀ m ∈ p.support, ((p.coeff m).den : ℤ) * M ∣ Z m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hm) hc0
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa using Finsupp.ne_iff.mp hm0
    have hden : ((p.coeff m).den : ℤ) * M ∣ M * D := by
      rw [mul_comm]
      exact mul_dvd_mul_left M (Finset.dvd_prod_of_mem _ hm)
    exact hden.trans ((hzvImpl i).trans ((dvd_pow_self (toSubmoduleInProof i) hi).trans
      (Finset.dvd_prod_of_mem (fun j => toSubmoduleInProof j ^ m j) (Finset.mem_univ i))))
  refine ⟨∑ m ∈ p.support, (p.coeff m).num * (Z m / (p.coeff m).den),
    Finset.dvd_sum fun m hm => ?_, ?_⟩
  · exact Dvd.dvd.mul_left (Int.dvd_div_of_mul_dvd (hZImpl m hm)) _
  · have hcast : ![(z.1 : ℚ), (z.2 : ℚ)] = fun i => (toSubmoduleInProof i : ℚ) := by
      funext i
      fin_cases i <;> simp [toSubmoduleInProof]
    rw [ev, hcast, eval_eq', Int.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Int.cast_mul, Int.cast_div ((dvd_mul_right _ _).trans (hZImpl m hm))
      (by exact_mod_cast (p.coeff m).den_nz)]
    simp only [Z, Int.cast_prod, Int.cast_pow]
    conv_lhs => rw [← Rat.num_div_den (p.coeff m)]
    push_cast
    ring

theorem iffLinearIndependentSubmodule (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : finsuppEqAdd σ 0 = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
      finsuppEqAdd σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ)) := by
  obtain ⟨A, hA, hA'⟩ := wIdentity_41 (σ (X 0)) (constantCoeffEqZero_10 σ h0 0) M hM
  obtain ⟨B, hB, hB'⟩ := wIdentity_41 (σ (X 1)) (constantCoeffEqZero_10 σ h0 1) M hM
  refine ⟨A * B, mul_pos hA hB, fun z h1 h2 => ?_⟩
  obtain ⟨a, ha, singleIdentity⟩ := hA' z ((dvd_mul_right A B).trans h1) ((dvd_mul_right A B).trans h2)
  obtain ⟨b, hb, evalIdentity⟩ := hB' z ((dvd_mul_left B A).trans h1) ((dvd_mul_left B A).trans h2)
  exact ⟨(a, b), ha, hb, Prod.ext singleIdentity evalIdentity⟩

theorem belowInProof_31 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : finsuppEqAdd σ 0 = 0) (f : BinaryPolynomial) (S : Set (ℚ × ℚ))
    (h : BelowInProof f S) : BelowInProof (σ f) (finsuppEqAdd σ ⁻¹' S) := by
  obtain ⟨M, b, hM, hb⟩ := h
  obtain ⟨M', hM', hL⟩ := iffLinearIndependentSubmodule σ h0 M hM
  refine ⟨M', b, hM', fun z hz h1 h2 => ?_⟩
  obtain ⟨w, hw1, hw2Impl, hw⟩ := hL z h1 h2
  have hwS : ((w.1 : ℚ), (w.2 : ℚ)) ∈ S := by
    rw [← hw]
    exact hz
  calc b ≤ val f w := hb w hwS hw1 hw2Impl
    _ = val (σ f) z := by rw [val, val, depIdentity_2, hw]

theorem symmApplyApplyInl (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (f : BinaryPolynomial) (h : ValFrameCondition (σ f)) : ValFrameCondition f := by
  have hf : f = σ.symm (σ f) := (σ.symm_apply_apply f).symm
  rcases h with ⟨P, Q, hP, h⟩ | ⟨u, v, Δ, c, e, hΔ, h⟩
  · refine Or.inl ⟨P, σ.symm Q, hP, ?_⟩
    conv_lhs => rw [hf]
    rw [h, Polynomial.aeval_algHom_apply]
  · refine Or.inr ⟨σ.symm u, σ.symm v, Δ, c, e, hΔ, ?_⟩
    conv_lhs => rw [hf]
    rw [h]
    simp [algebraMapIdentity_31]

theorem algEquivTransApply_2 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : finsuppEqAdd σ 0 = 0) (f : BinaryPolynomial) (h : BinaryPolynomialPolynomialCondition (σ f)) :
    BinaryPolynomialPolynomialCondition f := by
  obtain ⟨τ, c, b, g, hτ, h⟩ := h
  refine ⟨σ.trans τ, c, b, g, ?_, ?_⟩
  · rw [depIdentityEq_3, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact h

theorem logInProof_88 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : finsuppEqAdd σ 0 = 0) (f : BinaryPolynomial) (S : Set (ℚ × ℚ))
    (h : PrimeNeZeroCondition (σ f) (finsuppEqAdd σ ⁻¹' S)) : PrimeNeZeroCondition f S := by
  obtain ⟨τ, c₀, hτ, hdegImpl, hS⟩ := h
  refine ⟨σ.trans τ, c₀, ?_, ?_, fun c hc => ?_⟩
  · rw [depIdentityEq_3, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact hdegImpl
  · obtain ⟨t₀, ht⟩ := hS c hc
    exact ⟨t₀, fun t httImpl => by
      rw [depIdentityEq_3]
      exact ht t httImpl⟩

theorem inlLog_4 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (h0 : finsuppEqAdd σ 0 = 0) (f : BinaryPolynomial) (S : Set (ℚ × ℚ))
    (h : ArithmeticActionCondition (σ f) (finsuppEqAdd σ ⁻¹' S)) : ArithmeticActionCondition f S := by
  rcases h with h | h | ⟨hq, hb⟩
  · exact Or.inl (logInProof_88 σ h0 f S h)
  · exact Or.inr (Or.inl (symmApplyApplyInl σ f h))
  · exact Or.inr (Or.inr ⟨algEquivTransApply_2 σ h0 f hq, fun hB => hb (belowInProof_31 σ h0 f S hB)⟩)

theorem zIdentityInjective (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (f : BinaryPolynomial) (S : Set (ℚ × ℚ))
    (hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, finsuppEqAdd σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (h : IsHomogeneousEvalCondition_2 (σ f) S) : IsHomogeneousEvalCondition_2 f (finsuppEqAdd σ '' S) := by
  obtain ⟨H, δ, C, hH, hδ, hC⟩ := h
  choose g hg using hint
  have hinv : ∀ z : ℤ × ℤ,
      (((g z).1 : ℚ), ((g z).2 : ℚ)) = finsuppEqAdd σ.symm ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    rw [← hg z, zIdentity_80]
  have hinj : Function.Injective g := by
    intro z z' e
    have := hg z
    rw [e, hg z'] at this
    exact Prod.ext (by simpa using (congrArg Prod.fst this).symm)
      (by simpa using (congrArg Prod.snd this).symm)
  have hHImpl : σ.symm H ≠ 0 := fun e => hH (by simpa using congrArg σ e)
  refine ⟨σ.symm H, δ, C, hHImpl, hδ, fun N hN T hT => ?_⟩
  rw [← Finset.card_image_of_injective T hinj]
  refine hC N hN _ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨s, hs, hs'⟩, hHsizeIdentity_2, integerInProof_16⟩ := hT z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, ← hs', zIdentity_80]
    exact hs
  · rw [val, hinv, ← depIdentity_2]
    exact hHsizeIdentity_2
  · rw [val, depIdentity_2, hg z]
    exact integerInProof_16

end DvdDivOfMulDvdHindepTheory

theorem injectiveIdentity_2 : MatrixCondition_5 := by
  intro σ f S h0
  exact ⟨DvdDivOfMulDvdHindepTheory.depIdentity_2 σ f,
    Function.bijective_iff_has_inverse.mpr
      ⟨finsuppEqAdd σ.symm, DvdDivOfMulDvdHindepTheory.zIdentity_80 σ, DvdDivOfMulDvdHindepTheory.zIdentity_71 σ⟩,
    DvdDivOfMulDvdHindepTheory.iffLinearIndependentSubmodule σ h0, DvdDivOfMulDvdHindepTheory.symmApplyApplyInl σ f, DvdDivOfMulDvdHindepTheory.algEquivTransApply_2 σ h0 f,
    DvdDivOfMulDvdHindepTheory.inlLog_4 σ h0 f S, DvdDivOfMulDvdHindepTheory.zIdentityInjective σ f S⟩

end Arithmetic.Deduction.BinaryValues
