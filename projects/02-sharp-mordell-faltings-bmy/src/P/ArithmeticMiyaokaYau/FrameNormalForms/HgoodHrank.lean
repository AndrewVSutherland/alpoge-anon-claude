import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights.OneLeMulMemMulTheory

open FunctionFieldCurves IntermediateField
open scoped NNReal Pointwise Classical

variable {K : Type} [Field K]

theorem supIdentity_4 (w : K → ℝ≥0) (hmul : ∀ x y, w (x * y) = w x * w y) (A B : Finset K) :
    (A * B).sup w = A.sup w * B.sup w := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    rw [hmul]
    exact mul_le_mul' (Finset.le_sup ha) (Finset.le_sup hb)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨a, ha, singleIdentity⟩ := Finset.exists_mem_eq_sup A hA w
    obtain ⟨b, hb, evalIdentity⟩ := Finset.exists_mem_eq_sup B hB w
    rw [singleIdentity, evalIdentity, ← hmul]
    exact Finset.le_sup (Finset.mul_mem_mul ha hb)

theorem limIdentity_3 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) (A : Finset K) :
    ∀ n : ℕ, (A ^ n).sup w = A.sup w ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, supIdentity_4 w hmul, limIdentity_3 w h1 hmul A n, pow_succ]

omit [Field K] in
theorem sizeEqCoeff (w : K → ℝ≥0) (A : Finset K) (h : 1 ≤ A.sup w) : ModuliHeights.size w A = A.sup w :=
  sup_eq_right.mpr h

theorem matrixGtMvPolynomial (w : K → ℝ≥0) (h1 : w 1 = 1) {A : Finset K} (h : (1 : K) ∈ A) : 1 ≤ A.sup w :=
  h1 ▸ Finset.le_sup h

theorem mulMembership_49 {S : Finset K} {s : K} (hs : s ∈ S) (h0 : s ≠ 0) : (1 : K) ∈ {s⁻¹} * S := by
  simpa [inv_mul_cancel₀ h0] using Finset.mul_mem_mul (Finset.mem_singleton_self s⁻¹) hs

theorem supIdentity_29 {Ω : Type} [Field Ω] (i : K →+* Ω) (b : Valuation Ω ℝ≥0) (A : Finset K)
    (hA : A.Nonempty) : IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b⟩ A = ((A.sup fun a => b (i a) : ℝ≥0) : ℝ) := by
  obtain ⟨y, hy, eyImpl⟩ := Finset.exists_mem_eq_sup A hA fun a => b (i a)
  have : Nonempty A := ⟨⟨y, hy⟩⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    show ((b (i a) : ℝ≥0) : ℝ) ≤ _
    exact_mod_cast Finset.le_sup (f := fun a => b (i a)) a.2
  · rw [eyImpl]
    exact le_ciSup (f := fun a : A => (avImpl b) (i a)) (Set.finite_range _).bddAbove ⟨y, hy⟩

theorem algebraMapEqOne_15 [CharZero K] {β : Valuation K ℝ≥0} (hβ : SourceContDiffAtCondition β) (c : ℚ) (hc : c ≠ 0) :
    β (algebraMap ℚ K c) = 1 := by
  have hint : ∀ z : ℤ, z ≠ 0 → β (z : K) = 1 := by
    intro z hz
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [Int.cast_natCast]
      exact hβ k (by exact_mod_cast hz)
    · rw [Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
      exact hβ k (by rintro rfl; simp at hz)
  rw [eq_ratCast, Rat.cast_def, map_div₀, hint _ (Rat.num_ne_zero.mpr hc), hβ _ c.den_nz, div_one]

theorem sizeBound_7 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) {A : Finset K}
    (hA : (1 : K) ∈ A) (m : ℕ) : ModuliHeights.size w (A ^ m) = ModuliHeights.size w A ^ m := by
  have a1 := matrixGtMvPolynomial w h1 hA
  have hP : 1 ≤ (A ^ m).sup w := by
    rw [limIdentity_3 w h1 hmul]
    exact one_le_pow₀ a1
  rw [sizeEqCoeff w _ hP, sizeEqCoeff w A a1, limIdentity_3 w h1 hmul]

theorem sizeIdentity_12 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    ModuliHeights.size w (A ^ m * B) = ModuliHeights.size w A ^ m * ModuliHeights.size w B := by
  have a1 := matrixGtMvPolynomial w h1 hA
  have b1Impl := matrixGtMvPolynomial w h1 hB
  have hP : 1 ≤ (A ^ m * B).sup w := by
    rw [supIdentity_4 w hmul, limIdentity_3 w h1 hmul]
    exact one_le_mul (one_le_pow₀ a1) b1Impl
  rw [sizeEqCoeff w _ hP, sizeEqCoeff w A a1, sizeEqCoeff w B b1Impl, supIdentity_4 w hmul, limIdentity_3 w h1 hmul]

omit [Field K] in
theorem sizePos (w : K → ℝ≥0) (A : Finset K) : 0 < (ModuliHeights.size w A : ℝ) := by
  have : (1 : ℝ≥0) ≤ ModuliHeights.size w A := le_sup_left
  exact_mod_cast zero_lt_one.trans_le this

theorem logIdentity_222 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A : Finset K} (hA : (1 : K) ∈ A) (m : ℕ) :
    Real.log (ModuliHeights.size w (A ^ m)) = m * Real.log (ModuliHeights.size w A) := by
  rw [sizeBound_7 w h1 hmul hA m, NNReal.coe_pow, Real.log_pow]

theorem logIdentity_244 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    Real.log (ModuliHeights.size w (A ^ m * B)) =
      m * Real.log (ModuliHeights.size w A) + Real.log (ModuliHeights.size w B) := by
  rw [sizeIdentity_12 w h1 hmul hA hB m, NNReal.coe_mul, NNReal.coe_pow,
    Real.log_mul (pow_ne_zero _ (sizePos w A).ne') (sizePos w B).ne', Real.log_pow]

section Base

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem logGt_17 (hM : ArithmeticLocCondition) (hB : ElimInrCondition L τ) (i : K →+* Ω) {A : Finset K} (hA : (1 : K) ∈ A) :
    SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (ModuliHeights.size (fun a => b.1 (i a)) A) := by
  have hs := ((hM K L Ω τ hB i).2 A 1 hA one_ne_zero).1
  have e : (fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (ModuliHeights.size (fun a => b.1 (i a)) A)) =
      fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ A) := by
    funext b
    rw [supIdentity_29 i b.1 A ⟨1, hA⟩, sizeEqCoeff _ A (matrixGtMvPolynomial _ (by simp) hA)]
  rw [e]
  exact hs

theorem addIdentity_888 (hA : NormValuationMeanVData) (hB : ElimInrCondition L τ) (c : ℝ) {φ ψ : FieldPointAbsoluteValueStrictData L τ → ℝ} (hφ : SubmoduleColIdentityCondition φ)
    (hψ : SubmoduleColIdentityCondition ψ) : eNNRealLeBall (fun b => c * φ b + ψ b) = c * eNNRealLeBall φ + eNNRealLeBall ψ := by
  have ExpSpanBoundCondition := hA.mean L Ω τ hB
  have hs : SubmoduleColIdentityCondition (c • φ) := ExpSpanBoundCondition.map₂ (fun x _ => c * x) φ φ (by simp) hφ hφ
  have e : (fun b => c * φ b + ψ b) = c • φ + ψ := rfl
  rw [e, ExpSpanBoundCondition.vInProof.add _ _ hs hψ, ExpSpanBoundCondition.vInProof.smul c φ hφ]

theorem mulIdentity_2 (hA : NormValuationMeanVData) (hB : ElimInrCondition L τ) (c : ℝ) {φ : FieldPointAbsoluteValueStrictData L τ → ℝ} (hφ : SubmoduleColIdentityCondition φ) :
    eNNRealLeBall (fun b => c * φ b) = c * eNNRealLeBall φ :=
  (hA.mean L Ω τ hB).vInProof.smul c φ hφ

end Base

end Arithmetic.Parshin.SpecialisationHeights.OneLeMulMemMulTheory

namespace Arithmetic.Parshin.SpecialisationHeights

open FunctionFieldCurves IntermediateField OneLeMulMemMulTheory
open scoped NNReal Pointwise Classical

theorem hgoodHrank : LiftConeConditionCondition_2 := by
  rintro hA hD - hM K _ _ _ S T H m hMemFilterIdentity ⟨s, hs, hs0⟩ ⟨t, ht, ht0Impl⟩ halg spanUniv_33
  refine (fun hex => ?_) (hD ℚ K ((({s⁻¹} : Finset K) * S) ^ m * H) ((({t⁻¹} : Finset K) * T) ^ m) H
    ({t⁻¹} * T) 1 one_pos halg ?_)
  · obtain ⟨n, f, hf, hdom⟩ := hex
    refine ⟨f * s ^ (m * n) / t ^ (m * n + 1), n,
      div_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs0)) (pow_ne_zero _ ht0Impl), ?_⟩
    intro β hβ x hx
    have key := hdom β (algebraMapEqOne_15 hβ)
    have w1Impl : β 1 = 1 := map_one β
    have weightInProof : ∀ x y, β (x * y) = β x * β y := map_mul β
    have ha : β s ≠ 0 := (Valuation.ne_zero_iff β).mpr hs0
    have eSImpl : (({s⁻¹} : Finset K) * S).sup β = (β s)⁻¹ * S.sup β := by
      rw [supIdentity_4 _ weightInProof, Finset.sup_singleton, map_inv₀]
    have eT : (({t⁻¹} : Finset K) * T).sup β = (β t)⁻¹ * T.sup β := by
      rw [supIdentity_4 _ weightInProof, Finset.sup_singleton, map_inv₀]
    have hS1 : 1 ≤ (({s⁻¹} : Finset K) * S).sup β := matrixGtMvPolynomial _ w1Impl (mulMembership_49 hs hs0)
    have expInProof_149 : 1 ≤ H.sup β := matrixGtMvPolynomial _ w1Impl hMemFilterIdentity
    have keyImpl : β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β) ≤
        (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by
      have ePImpl : ModuliHeights.size β ((({s⁻¹} : Finset K) * S) ^ m * H) =
          ((β s)⁻¹ * S.sup β) ^ m * H.sup β := by
        rw [sizeEqCoeff _ _ (by rw [supIdentity_4 _ weightInProof, limIdentity_3 _ w1Impl weightInProof]; exact one_le_mul (one_le_pow₀ hS1) expInProof_149),
          supIdentity_4 _ weightInProof, limIdentity_3 _ w1Impl weightInProof, eSImpl]
      have lamIdentity : ((β t)⁻¹ * T.sup β) ^ m ≤ ModuliHeights.size β ((({t⁻¹} : Finset K) * T) ^ m) := by
        rw [← eT, ← limIdentity_3 _ w1Impl weightInProof]
        exact le_sup_right
      have locInProof_68 : (β t)⁻¹ * T.sup β ≤ ModuliHeights.size β (({t⁻¹} : Finset K) * T) := by
        rw [← eT]
        exact le_sup_right
      rw [← ePImpl]
      refine le_trans ?_ key
      gcongr
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    rw [Finset.mem_singleton.mp hu]
    have hNeInProof : (S ^ (m * n) * H ^ n).Nonempty :=
      (Finset.Nonempty.pow ⟨s, hs⟩).mul (Finset.Nonempty.pow ⟨1, hMemFilterIdentity⟩)
    obtain ⟨z, hz, ez⟩ := Finset.exists_mem_eq_sup _ hNeInProof β
    refine ⟨z, hz, ?_⟩
    rw [← ez, supIdentity_4 _ weightInProof, limIdentity_3 _ w1Impl weightInProof, limIdentity_3 _ w1Impl weightInProof]
    have hy' : β y ≤ T.sup β ^ (m * n + 1) := by
      rw [← limIdentity_3 _ w1Impl weightInProof]
      exact Finset.le_sup hy
    rw [map_mul, map_div₀, map_mul, map_pow, map_pow]
    calc β f * β s ^ (m * n) / β t ^ (m * n + 1) * β y
        ≤ β f * β s ^ (m * n) / β t ^ (m * n + 1) * T.sup β ^ (m * n + 1) := by gcongr
      _ = β s ^ (m * n) * (β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β)) := by
          rw [← pow_mul, div_eq_mul_inv, ← inv_pow]
          ring
      _ ≤ β s ^ (m * n) * (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by gcongr
      _ = S.sup β ^ (m * n) * H.sup β ^ n := by
          rw [mul_pow, ← pow_mul, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha,
            one_pow, one_mul]
  · intro L Ω _ _ _ τ hB i _
    have w1Impl : ∀ b : FieldPointAbsoluteValueStrictData L τ, b.1 (i 1) = 1 := fun b => by simp
    have weightInProof : ∀ (b : FieldPointAbsoluteValueStrictData L τ) x y, b.1 (i (x * y)) = b.1 (i x) * b.1 (i y) := fun b x y => by simp
    have hS' := mulMembership_49 hs hs0
    have hT' := mulMembership_49 ht ht0Impl
    have eSImpl := ((hM K L Ω τ hB i).2 S s hs hs0).2
    have eT := ((hM K L Ω τ hB i).2 T t ht ht0Impl).2
    have hcmp := spanUniv_33 L Ω τ hB i
    rw [eSImpl, eT] at hcmp
    have ePImpl : ModuliHeights.ht L τ i ((({s⁻¹} : Finset K) * S) ^ m * H) =
        m * ModuliHeights.ht L τ i ({s⁻¹} * S) + ModuliHeights.ht L τ i H := by
      unfold ModuliHeights.ht
      rw [← addIdentity_888 hA hB _ (logGt_17 hM hB i hS') (logGt_17 hM hB i hMemFilterIdentity)]
      congr 1
      funext b
      exact logIdentity_244 _ (w1Impl b) (weightInProof b) hS' hMemFilterIdentity m
    have matrixInProof_52 : ModuliHeights.ht L τ i ((({t⁻¹} : Finset K) * T) ^ m) = m * ModuliHeights.ht L τ i ({t⁻¹} * T) := by
      unfold ModuliHeights.ht
      rw [← mulIdentity_2 hA hB _ (logGt_17 hM hB i hT')]
      congr 1
      funext b
      exact logIdentity_222 _ (w1Impl b) (weightInProof b) hT' m
    rw [ePImpl, matrixInProof_52]
    nlinarith [mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg (α := ℝ) m)]

end Arithmetic.Parshin.SpecialisationHeights
