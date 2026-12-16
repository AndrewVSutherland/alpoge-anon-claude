import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open Filter Module FunctionFieldCurves IntermediateField DynamicalSetting
open scoped Classical Pointwise

namespace SingletonOneMeanTheory

theorem centerInvariant {m n : ℕ} {ε x y h c : ℝ} (hε : 0 < ε) (hm : 1 < ε * m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (hinImpl : ((m * n + 1 : ℕ) : ℝ) * x ≤ ((m * n : ℕ) : ℝ) * y + n * h + c) :
    x - y ≤ ε * h + |c| := by
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have hMatrixIdentity_4 := mul_nonneg hε.le hh
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hinImpl
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hm
        linarith
      · exact_mod_cast h0
    push_cast at hinImpl
    have hN : (1 : ℝ) ≤ m * n := by nlinarith
    have h1 : 0 ≤ n * h * (ε * m - 1) := mul_nonneg (mul_nonneg (by linarith) hh) (by linarith)
    have h2 : 0 ≤ (m * n - 1) * |c| := mul_nonneg (by linarith) hc0
    have h3 : (m * n : ℝ) * (x - y) ≤ (m * n) * (ε * h + |c|) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)

variable {I : Type} {U : Filter I} {K : Type} [Field K] {φ : I → K → AlgebraicClosureCarrier}

theorem powEqMul_46 (hH : ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
      (∀ᶠ i in U, 0 ≤ mvPowerSeriesDvdDiagonal (φ i) S ∧ mvPowerSeriesDvdDiagonal (φ i) (S * T) = mvPowerSeriesDvdDiagonal (φ i) S + mvPowerSeriesDvdDiagonal (φ i) T) ∧
      (SubmoduleMvPolynomialCondition S T → ∃ C, ∀ᶠ i in U, mvPowerSeriesDvdDiagonal (φ i) S ≤ mvPowerSeriesDvdDiagonal (φ i) T + C))
    (h1 : ∀ f i, mvPowerSeriesDvdDiagonal (φ i) {f} = 0) (R : Finset K) {r : K} (hr : r ∈ R) (hr0 : r ≠ 0) :
    ∀ k : ℕ, ∀ᶠ i in U, mvPowerSeriesDvdDiagonal (φ i) (R ^ k) = k * mvPowerSeriesDvdDiagonal (φ i) R := by
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h1]; simp
  | succ k ih =>
    filter_upwards [ih, (hH (R ^ k) R ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩ ⟨r, hr, hr0⟩).1]
      with i hi hi'
    rw [pow_succ, hi'.2, hi]
    push_cast
    ring

end SingletonOneMeanTheory

open SingletonOneMeanTheory in
theorem oneBoundBoundedDegree : HeightTransferCondition := by
  intro hA hH hM midInProof_2 hBelowMemRange I U K _ _ _ φ κ _ a hφ halg A f hf spanUniv_33 ε hε
  obtain ⟨S, T, hSA, sumCondition_5, ⟨s0, hByIdentity_86, hs0⟩, ⟨t0, hPowMemPow_3, ht0Impl⟩, hfe⟩ := hf
  have hSn : ∃ s ∈ S, s ≠ 0 := ⟨s0, hByIdentity_86, hs0⟩
  have hTn : ∃ s ∈ T, s ≠ 0 := ⟨t0, hPowMemPow_3, ht0Impl⟩
  have hPowMemPow_2 : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
      ∀ i : K →+* Ω, eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ T)) ≤
        eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) := by
    intro L Ω _ _ _ t ht i
    have h0 := spanUniv_33 L Ω t ht i
    have heq : (fun b : FieldPointAbsoluteValueStrictData L t => f ⟨Ω, i, avImpl b.1⟩) = fun b =>
        Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) - Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ T) :=
      funext fun b => appIdentity_18 i hfe (avImpl b.1)
    rw [heq] at h0
    have hSMembership_2 := ((hM K L Ω t ht i).2 S s0 hByIdentity_86 hs0).1
    have hTs := ((hM K L Ω t ht i).2 T t0 hPowMemPow_3 ht0Impl).1
    have matrixIdentity_5 := hA.mean L Ω t ht
    have hsub := matrixIdentity_5.map₂ (fun x y => x - y) _ _ (by simp) hSMembership_2 hTs
    have haddImpl := matrixIdentity_5.vInProof.add _ _ hsub hTs
    have e2 : ((fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) -
        Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ T)) + fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ T)) =
        fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) := by
      funext b
      simp
    rw [e2] at haddImpl
    linarith
  have : Fintype κ := Fintype.ofFinite κ
  set H : Finset K := insert 1 (Finset.univ.image a) with hPInProof_3
  have hMemFilterIdentity : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hadj : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      rw [hPInProof_3, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact one_mem _
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        exact subset_adjoin _ _ hx
    · rw [adjoin_le_iff]
      rintro x ⟨j, rfl⟩
      exact subset_adjoin _ _ (by simp [hPInProof_3])
  have hIsAlgebraicEqBy_22 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := by
    rw [hadj]
    exact halg
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hPowEqPowPos_5 : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨g, n, hg, hdom⟩ := midInProof_2 K S T H m hMemFilterIdentity hSn hTn hIsAlgebraicEqBy_22 hPowMemPow_2
  obtain ⟨expInProof_149, hH2, hAevalIdentity_15⟩ := hH I U K φ κ a hφ halg
  have hValuePos_32 : ∃ s ∈ {g} * T ^ (m * n + 1), s ≠ 0 :=
    ⟨g * t0 ^ (m * n + 1), Finset.mul_mem_mul (Finset.mem_singleton_self g) (Finset.pow_mem_pow hPowMemPow_3),
      mul_ne_zero hg (pow_ne_zero _ ht0Impl)⟩
  have hSqrtBound_2 : ∃ s ∈ S ^ (m * n) * H ^ n, s ≠ 0 :=
    ⟨s0 ^ (m * n) * 1 ^ n, Finset.mul_mem_mul (Finset.pow_mem_pow hByIdentity_86) (Finset.pow_mem_pow hMemFilterIdentity),
      by simp [hs0]⟩
  have hHn : ∃ s ∈ H, s ≠ 0 := ⟨1, hMemFilterIdentity, one_ne_zero⟩
  have hgn : ∃ s ∈ ({g} : Finset K), s ≠ 0 := ⟨g, Finset.mem_singleton_self g, hg⟩
  have hSumMemRange : ∀ (R : Finset K) (r : K), r ∈ R → r ≠ 0 → ∀ k : ℕ, ∃ s ∈ R ^ k, s ≠ 0 :=
    fun R r hr hr0 k => ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩
  obtain ⟨C', hC'⟩ := (expInProof_149 _ _ hValuePos_32 hSqrtBound_2).2 hdom
  have eXImpl := (expInProof_149 {g} (T ^ (m * n + 1)) hgn (hSumMemRange T t0 hPowMemPow_3 ht0Impl _)).1
  have mvPolynomialInProof_12 := (expInProof_149 (S ^ (m * n)) (H ^ n) (hSumMemRange S s0 hByIdentity_86 hs0 _) (hSumMemRange H 1 hMemFilterIdentity one_ne_zero _)).1
  have idealMvPolynomial_4 := powEqMul_46 expInProof_149 hH2 T hPowMemPow_3 ht0Impl (m * n + 1)
  have pS := powEqMul_46 expInProof_149 hH2 S hByIdentity_86 hs0 (m * n)
  have powerSeriesCoeff_14 := powEqMul_46 expInProof_149 hH2 H hMemFilterIdentity one_ne_zero n
  have boxSubmoduleZMod := (expInProof_149 S T hSn hTn).1
  have tNotMem := (expInProof_149 T S hTn hSn).1
  have oneLeMulOfOneLeOfOneLe_3 := (expInProof_149 H S hHn hSn).1
  have logInProof_5 := hAevalIdentity_15 κ a
  have tot := hBelowMemRange I U K φ κ a hφ halg S T hSn hTn f hfe
  refine ⟨|C'|, S ∪ T, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hSA sumCondition_5
  filter_upwards [hC', eXImpl, mvPolynomialInProof_12, idealMvPolynomial_4, pS, powerSeriesCoeff_14, boxSubmoduleZMod, tNotMem, oneLeMulOfOneLeOfOneLe_3, logInProof_5, tot] with
    i hC powMemPow_4 powMemPow_5 powMemPow powMemPow_2 powMemPow_8 powMemPow_3 powMemPow_7 powMemPow_6 powMemPow_10 powMemPow_9
  intro E _ _ _ T' hinImpl
  obtain ⟨hsupp, coeffInProof_52⟩ := powMemPow_9 E T' hinImpl
  refine ⟨hsupp, ?_⟩
  rw [coeffInProof_52]
  have hin' : ((m * n + 1 : ℕ) : ℝ) * mvPowerSeriesDvdDiagonal (φ i) T ≤ ((m * n : ℕ) : ℝ) * mvPowerSeriesDvdDiagonal (φ i) S +
      n * mvPowerSeriesDvdDiagonal (φ i) H + C' := by
    rw [powMemPow_4.2, powMemPow_5.2, powMemPow, powMemPow_2, powMemPow_8, hH2] at hC
    linarith
  have hk := centerInvariant hε hPowEqPowPos_5 powMemPow_7.1 powMemPow_3.1 powMemPow_6.1 hin'
  have hPowMemPow : mvPowerSeriesDvdDiagonal (φ i) H = ht fun j => φ i (a j) := powMemPow_10
  rw [hPowMemPow] at hk
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hk hd
  linarith

end Arithmetic.Parshin.SpecialisationHeights
