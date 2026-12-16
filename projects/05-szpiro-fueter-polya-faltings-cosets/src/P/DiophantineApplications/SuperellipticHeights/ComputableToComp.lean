module
public import P.DiophantineApplications.SuperellipticHeights.MaxCondition
public import P.DiophantineApplications.SuperellipticHeights.ValueNonnegSucc
import P.DiophantineApplications.SuperellipticHeights.HnormFinrank
import P.DiophantineApplications.SuperellipticHeights.NumberFieldExistsNatLeMulHeight

@[expose] public section

namespace NatMulToCompTheory

open AbcStatement Corollaries Polynomial
open NumberField IsDedekindDomain Module

def stepInProof_11 (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  let step : (ℕ → ℕ) → ℕ → ℕ := fun b n => (b n + b (2 * n)) * (3 + 16 * n * (n + 1))
  37 * step (step (step c)) d + 1

private def computableInProof_139 (b : ℕ → ℕ) (n : ℕ) : ℕ := (b n + b (2 * n)) * (3 + 16 * n * (n + 1))

private lemma stepEqAdd_3 (c : ℕ → ℕ) (d : ℕ) :
    stepInProof_11 c d = 37 * computableInProof_139 (computableInProof_139 (computableInProof_139 c)) d + 1 := rfl

private lemma mulLeMulRightAddLeAddLe {b b' : ℕ → ℕ} (h : ∀ n, b n ≤ b' n) (n : ℕ) :
    computableInProof_139 b n ≤ computableInProof_139 b' n :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (h n) (h (2 * n)))

theorem stepBoundInProof_65 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    stepInProof_11 c d ≤ stepInProof_11 c' d := by
  rw [stepEqAdd_3, stepEqAdd_3]
  have h3 := mulLeMulRightAddLeAddLe (mulLeMulRightAddLeAddLe (mulLeMulRightAddLeAddLe h)) d
  omega

private lemma computableInProof_131 {b : ℕ → ℕ} (hb : Computable b) :
    Computable (computableInProof_139 b) := by
  have haddImpl : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have h2 : Computable fun n : ℕ => 2 * n := hmul.comp (Computable.const 2) Computable.id
  exact hmul.comp (haddImpl.comp hb (hb.comp h2))
    (haddImpl.comp (Computable.const 3)
      (hmul.comp (hmul.comp (Computable.const 16) Computable.id)
        (haddImpl.comp Computable.id (Computable.const 1))))

theorem computableStep {c : ℕ → ℕ} (hc : Computable c) :
    Computable (stepInProof_11 c) := by
  have h := computableInProof_131 (computableInProof_131 (computableInProof_131 hc))
  have e : stepInProof_11 c = fun d => 37 * computableInProof_139 (computableInProof_139 (computableInProof_139 c)) d + 1 :=
    funext (stepEqAdd_3 c)
  rw [e]
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 37) h) (Computable.const 1)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private lemma valuationLeOne_4 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private lemma valuationCondition_25 {S : Finset (HeightOneSpectrum (𝓞 F))} {x e : F}
    (hx : ValuationCondition_5 S x) (he : IsIntegral ℤ e) : ValuationCondition_5 S (x - e) := fun v hvImpl =>
  ((v.valuation F).map_sub x e).trans (max_le (hx v hvImpl) (valuationLeOne_4 v he))

private lemma logNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private lemma oneLeValuation_6 {v : HeightOneSpectrum (𝓞 F)} {x e e' : F}
    (h : v.valuation F (e - e') = 1) (h1 : v.valuation F (x - e) < 1) :
    1 ≤ v.valuation F (x - e') := by
  by_contra h2
  have hle := (v.valuation F).map_sub (x - e') (x - e)
  rw [show x - e' - (x - e) = e - e' by ring, h] at hle
  exact absurd hle (not_le.mpr (max_lt (not_le.mp h2) h1))

private lemma valuationCondition_37 {T : Finset (HeightOneSpectrum (𝓞 F))}
    {a y z₁ z₂ z₃ : F} (hy : y ≠ 0) (heq : y ^ 2 = a * (z₁ * z₂ * z₃))
    (h : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F z₁ ≤ 1 ∧ v.valuation F z₂ ≤ 1 ∧
      v.valuation F z₃ ≤ 1 ∧
        (v.valuation F z₁ < 1 → 1 ≤ v.valuation F z₂ ∧ 1 ≤ v.valuation F z₃)) :
    ValuationCondition_10 T 2 z₁ := by
  intro v hvImpl
  obtain ⟨ha, h1, h2, h3, hc⟩ := h v hvImpl
  by_cases hz : v.valuation F z₁ < 1
  · obtain ⟨h2', h3Impl⟩ := hc hz
    refine ⟨y, hy, ?_⟩
    have hyv : v.valuation F (y ^ 2) = v.valuation F z₁ := by
      rw [heq, map_mul, map_mul, map_mul, ha, le_antisymm h2 h2', le_antisymm h3 h3Impl]
      simp
    have hy0 : v.valuation F (y ^ 2) ≠ 0 := by simp [hy]
    rw [map_div₀, ← hyv, div_self hy0]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_pow, div_one]
    exact le_antisymm h1 (not_lt.mp hz)

end Helpers

private def NumberFieldFinrankCondition_215 (j n : ℕ) (c : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) (e k β : Fin 3 → K),
      (∀ i, IsIntegral ℤ (e i)) → Function.Injective e → ValuationCondition_5 T x →
      (∀ i, x - e i = k i * β i ^ 2) → {i | k i ≠ 1}.ncard ≤ j →
      ht x ≤ c * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + logIdeal_2 T + ∑ i, ht (k i))

private lemma valueNonneg_290 {c : ℕ → ℕ} (hS : MaxCondition_27 c) (n : ℕ) :
    NumberFieldFinrankCondition_215 0 n (c n) := by
  intro K _ _ hn T x e k β he hinj hx hk hj
  have hk1Impl : ∀ i, k i = 1 := by
    intro i
    by_contra h
    have h0 : {i | k i ≠ 1}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 i) h
  have hβ : ∀ i, β i ^ 2 = x - e i := fun i => by rw [hk i, hk1Impl i, one_mul]
  have logInProof_149 : ∀ i, ValuationCondition_5 T (β i) := fun i =>
    ValuationCondition_5.placeSucc two_pos (by rw [hβ i]; exact valuationCondition_25 hx (he i))
  have h := hS n K hn T (e 0) (e 1) (e 2) x (β 0) (β 1) (β 2) (he 0) (he 1) (he 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (logInProof_149 0) (logInProof_149 1) (logInProof_149 2)
    (hβ 0) (hβ 1) (hβ 2)
  have hD := logNonneg K
  have hT := logIdealNonneg T
  have heImpl : ∀ i, 0 ≤ ht (e i) := fun i => valueNonneg_2 _
  have hk' : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => valueNonneg_2 _
  simp only [Fin.sum_univ_three] at hk' ⊢
  calc ht x ≤ c n * (1 + ht (e 0) + ht (e 1) + ht (e 2) + Real.log |(discr K : ℝ)| +
        logIdeal_2 T) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma addNonneg_5 {j : ℕ} {b : ℕ → ℕ} (hj : ∀ n, NumberFieldFinrankCondition_215 j n (b n)) (n : ℕ) :
    NumberFieldFinrankCondition_215 (j + 1) n (computableInProof_139 b n) := by
  have hD := numberFieldExistsNatLeMulHeight
  have hcast : (computableInProof_139 b n : ℝ) = ((b n : ℝ) + b (2 * n)) * (3 + 16 * n * (n + 1)) := by
    simp only [computableInProof_139]
    push_cast
    ring
  rw [hcast]
  have h₁ := hj n
  have h₂ := hj (2 * n)
  have hc₁ : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
  have hc₂ : (0 : ℝ) ≤ b (2 * n) := Nat.cast_nonneg _
  set c₁ : ℝ := (b n : ℝ)
  set c₂ : ℝ := (b (2 * n) : ℝ)
  have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (1 : ℝ) ≤ 3 + 16 * n * (n + 1) := by nlinarith
  intro K _ _ hn T x e k β he hinj hx hk hcard
  have algebraMapInProof_152 := logNonneg K
  have hT := logIdealNonneg T
  have hE : 0 ≤ ∑ i, ht (e i) := Finset.sum_nonneg fun i _ => valueNonneg_2 _
  have hKs : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => valueNonneg_2 _
  by_cases hallImpl : ∀ i, k i = 1
  · have hc0 : {i | k i ≠ 1}.ncard ≤ j := by
      have h0 : {i | k i ≠ 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => hi (hallImpl i)
      simp [h0]
    calc ht x ≤ c₁ * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + logIdeal_2 T +
          ∑ i, ht (k i)) := h₁ K hn T x e k β he hinj hx hk hc0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
  push Not at hallImpl
  obtain ⟨i₀, hi₀⟩ := hallImpl
  obtain ⟨L, _, _, _, ρ, hρ, hadj, hdegImpl⟩ :=
    aevalEqIntermediateField (f := X ^ 2 - C (k i₀)) (by rw [natDegree_X_pow_sub_C]; norm_num)
  rw [natDegree_X_pow_sub_C] at hdegImpl
  have algebraMapInProof_151 : ρ ^ 2 = algebraMap K L (k i₀) := by
    simpa [sub_eq_zero] using hρ
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hm1 : 1 ≤ finrank K L := Module.finrank_pos
  have hltImpl : finrank ℚ L = n * finrank K L := by rw [← Module.finrank_mul_finrank ℚ K L, hn]
  let k' : Fin 3 → L := Function.update (fun i => algebraMap K L (k i)) i₀ 1
  let β' : Fin 3 → L :=
    Function.update (fun i => algebraMap K L (β i)) i₀ (ρ * algebraMap K L (β i₀))
  have hk' : ∀ i, algebraMap K L x - algebraMap K L (e i) = k' i * β' i ^ 2 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', β', Function.update_self]
      rw [← map_sub, hk i₀, map_mul, map_pow, mul_pow, algebraMapInProof_151]
      ring
    · simp only [k', β', Function.update_of_ne hi]
      rw [← map_sub, hk i, map_mul, map_pow]
  have hcardImpl : {i | k' i ≠ 1}.ncard ≤ j := by
    have hsub : {i | k' i ≠ 1} ⊆ {i | k i ≠ 1} \ {i₀} := by
      intro i hi
      by_cases h : i = i₀
      · rw [h] at hi
        simp [k'] at hi
      · simp only [k', Function.update_of_ne h, ne_eq, Set.mem_ofPred_eq] at hi
        refine ⟨fun h' => hi (by rw [h', map_one]), h⟩
    calc _ ≤ ({i | k i ≠ 1} \ {i₀}).ncard := Set.ncard_le_ncard hsub
      _ = _ := Set.ncard_sdiff_singleton_of_mem hi₀
      _ ≤ j := by omega
  have hfe : ∀ i, IsIntegral ℤ (algebraMap K L (e i)) := fun i =>
    (he i).map (algebraMap K L).toIntAlgHom
  have hinjImpl : Function.Injective (fun i => algebraMap K L (e i)) :=
    (algebraMap K L).injective.comp hinj
  have hx' : ValuationCondition_5 (heightOneSpectrum_11 L T) (algebraMap K L x) := hx.valuationConditionAlgebraMap_2
  have hAddOrderOfEqN := logIdealNonneg (heightOneSpectrum_11 L T)
  have hDL := logNonneg L
  have hEImpl : ∑ i, ht (algebraMap K L (e i)) = ∑ i, ht (e i) := by simp only [algebraMapIdentity_10]
  have hSumEqBy_5 : ∑ i, ht (k' i) ≤ ∑ i, ht (k i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', Function.update_self, singleIdentity_7]
      exact valueNonneg_2 _
    · simp only [k', Function.update_of_ne hi, algebraMapIdentity_10, le_refl]
  have hSumEqSumNonneg_2 : 0 ≤ ∑ i, ht (k' i) := Finset.sum_nonneg fun i _ => valueNonneg_2 _
  have hL : ht (algebraMap K L x) ≤ (c₁ + c₂) * (1 + ∑ i, ht (algebraMap K L (e i)) +
      Real.log |(discr L : ℝ)| + logIdeal_2 (heightOneSpectrum_11 L T) + ∑ i, ht (k' i)) := by
    have hAlgebraMapIdentity_8 : 0 ≤ 1 + ∑ i, ht (algebraMap K L (e i)) + Real.log |(discr L : ℝ)| +
        logIdeal_2 (heightOneSpectrum_11 L T) + ∑ i, ht (k' i) := by linarith
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · refine (h₁ L (by rw [hltImpl, hm, mul_one]) (heightOneSpectrum_11 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe hinjImpl hx' hk' hcardImpl).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hAlgebraMapIdentity_8
    · refine (h₂ L (by rw [hltImpl, hm, mul_comm]) (heightOneSpectrum_11 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe hinjImpl hx' hk' hcardImpl).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hAlgebraMapIdentity_8
  have relsInProof : ht ρ ≤ ∑ i, ht (k i) := by
    have h2 := powEqMul_3 ρ 2
    rw [algebraMapInProof_151, algebraMapIdentity_10] at h2
    have := valueNonneg_2 ρ
    have := Finset.single_le_sum (f := fun i => ht (k i)) (fun i _ => valueNonneg_2 _)
      (Finset.mem_univ i₀)
    push_cast at h2
    linarith
  have kInProof := valueNonneg_2 ρ
  have hdisc : Real.log |(discr L : ℝ)| ≤
      2 * Real.log |(discr K : ℝ)| + 8 * n * ((2 * n + 1) * ht ρ + 1) := by
    have h := hD K L ρ hadj
    rw [hn] at h
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · rw [hm] at h
      push_cast at h
      nlinarith [mul_nonneg hn0Impl kInProof, mul_nonneg (mul_nonneg hn0Impl hn0Impl) kInProof]
    · rw [hm] at h
      push_cast at h
      nlinarith
  rw [algebraMapIdentity_10, hEImpl] at hL
  have hDiscr_2 := logIdealBound_2 (L := L) T
  set B := 1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + logIdeal_2 T + ∑ i, ht (k i) with hB
  have hB1 : 1 ≤ B := by linarith
  have h8Impl : 8 * n * ((2 * n + 1) * ht ρ) ≤ 8 * n * ((2 * n + 1) * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have hPowEqOnePow : 8 * (n : ℝ) ≤ 8 * n * B := by nlinarith
  have hAlgebraMapIdentity_8 : 1 + ∑ i, ht (e i) + Real.log |(discr L : ℝ)| + logIdeal_2 (heightOneSpectrum_11 L T) +
      ∑ i, ht (k' i) ≤ (3 + 16 * n * (n + 1)) * B := by nlinarith
  calc ht x ≤ _ := hL
    _ ≤ (c₁ + c₂) * ((3 + 16 * n * (n + 1)) * B) :=
      mul_le_mul_of_nonneg_left hAlgebraMapIdentity_8 (by linarith)
    _ = _ := by ring


theorem stepInProof_14 {c : ℕ → ℕ} (hc : MaxCondition_27 c) :
    MaxCondition_29 (stepInProof_11 c) := by
  intro d
  have hR := hnormFinrank
  have hPowBound_80 : NumberFieldFinrankCondition_215 3 d (computableInProof_139 (computableInProof_139 (computableInProof_139 c)) d) :=
    addNonneg_5 (addNonneg_5 (addNonneg_5 (valueNonneg_290 hc))) d
  obtain ⟨c, hc, hQ, hcs⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ NumberFieldFinrankCondition_215 3 d c' ∧
      ((stepInProof_11 c d : ℕ) : ℝ) = 37 * c' + 1 :=
    ⟨_, Nat.cast_nonneg _, hPowBound_80, by rw [stepEqAdd_3]; push_cast; ring⟩
  rw [hcs]
  intro F _ _ hd S a e₁ e₂ e₃ x y ha he₁ he₂ hOneBound_34 h12 h13 h23 hx hy heq
  have hD0 := logNonneg F
  have hS0 := logIdealNonneg S
  have ha0 := valueNonneg_2 a
  have hLeTransIdentity_2 := valueNonneg_2 e₁
  have hMulPosIdentity := valueNonneg_2 e₂
  have hValueNonnegIdentity_11 := valueNonneg_2 e₃
  set B := 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + logIdeal_2 S with hB
  have hB1 : 1 ≤ B := by linarith
  have hCBound_2 : 0 ≤ c * B := mul_nonneg hc (by linarith)
  by_cases hx1 : x = e₁
  · rw [hx1]; nlinarith
  by_cases hx2 : x = e₂
  · rw [hx2]; nlinarith
  by_cases hx3 : x = e₃
  · rw [hx3]; nlinarith
  classical
  set T := S ∪ heightOneSpectrum a ∪ heightOneSpectrum (e₁ - e₂) ∪ heightOneSpectrum (e₁ - e₃) ∪
    heightOneSpectrum (e₂ - e₃) with hTdef
  have hy0 : y ≠ 0 := by
    have hNeInProof : a * ((x - e₁) * (x - e₂) * (x - e₃)) ≠ 0 := by
      simp [ha, sub_ne_zero, hx1, hx2, hx3]
    rintro rfl
    exact hNeInProof (by rw [← heq]; ring)
  have hloc : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F (x - e₁) ≤ 1 ∧
      v.valuation F (x - e₂) ≤ 1 ∧ v.valuation F (x - e₃) ≤ 1 ∧
      v.valuation F (e₁ - e₂) = 1 ∧ v.valuation F (e₁ - e₃) = 1 ∧
      v.valuation F (e₂ - e₃) = 1 := by
    intro v hvImpl
    simp only [hTdef, Finset.mem_union, not_or] at hvImpl
    obtain ⟨⟨⟨⟨hvSImpl, hva⟩, hEquivIdentity_7⟩, hBne⟩, hAddEqLinearCombination⟩ := hvImpl
    exact ⟨not_not.mp ((valuationIff_6 ha).not.mp hva), valuationCondition_25 hx he₁ v hvSImpl,
      valuationCondition_25 hx he₂ v hvSImpl, valuationCondition_25 hx hOneBound_34 v hvSImpl,
      not_not.mp ((valuationIff_6 (sub_ne_zero.mpr h12)).not.mp hEquivIdentity_7),
      not_not.mp ((valuationIff_6 (sub_ne_zero.mpr h13)).not.mp hBne),
      not_not.mp ((valuationIff_6 (sub_ne_zero.mpr h23)).not.mp hAddEqLinearCombination)⟩
  have hValuationConditionIdentity_2 : ValuationCondition_10 T 2 (x - e₁) := valuationCondition_37 hy0 heq fun v hvImpl => by
    obtain ⟨hva, h1, h2, h3, derivationMatrixGt, hWittVectorEqBy, -⟩ := hloc v hvImpl
    exact ⟨hva, h1, h2, h3, fun hl => ⟨oneLeValuation_6 derivationMatrixGt hl, oneLeValuation_6 hWittVectorEqBy hl⟩⟩
  have hValuationConditionIdentity_4 : ValuationCondition_10 T 2 (x - e₂) :=
    valuationCondition_37 (z₂ := x - e₁) (z₃ := x - e₃) hy0 (by rw [heq]; ring)
      fun v hvImpl => by
        obtain ⟨hva, h1, h2, h3, derivationMatrixGt, -, hWittVectorEqBy_2⟩ := hloc v hvImpl
        rw [Valuation.map_sub_swap] at derivationMatrixGt
        exact ⟨hva, h2, h1, h3, fun hl =>
          ⟨oneLeValuation_6 derivationMatrixGt hl, oneLeValuation_6 hWittVectorEqBy_2 hl⟩⟩
  have hValuationConditionIdentity_6 : ValuationCondition_10 T 2 (x - e₃) :=
    valuationCondition_37 (z₂ := x - e₁) (z₃ := x - e₂) hy0 (by rw [heq]; ring)
      fun v hvImpl => by
        obtain ⟨hva, h1, h2, h3, -, hWittVectorEqBy, hWittVectorEqBy_2⟩ := hloc v hvImpl
        rw [Valuation.map_sub_swap] at hWittVectorEqBy hWittVectorEqBy_2
        exact ⟨hva, h3, h1, h2, fun hl =>
          ⟨oneLeValuation_6 hWittVectorEqBy hl, oneLeValuation_6 hWittVectorEqBy_2 hl⟩⟩
  obtain ⟨k₁, β₁, -, hk₁, -, hSubNeZero_3⟩ := hR F T 2 (x - e₁) (by norm_num) (sub_ne_zero.mpr hx1) hValuationConditionIdentity_2
  obtain ⟨k₂, β₂, -, hk₂, -, hSubNeZero_2⟩ := hR F T 2 (x - e₂) (by norm_num) (sub_ne_zero.mpr hx2) hValuationConditionIdentity_4
  obtain ⟨k₃, β₃, -, hk₃, -, hSubNeZero⟩ := hR F T 2 (x - e₃) (by norm_num) (sub_ne_zero.mpr hx3) hValuationConditionIdentity_6
  norm_num at hSubNeZero_3 hSubNeZero_2 hSubNeZero
  have hxTImpl : ValuationCondition_5 T x := fun v hvImpl => hx v fun h => hvImpl (by simp [hTdef, h])
  have hinj : Function.Injective ![e₁, e₂, e₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact h12 hij | exact h13 hij | exact h23 hij
      | exact h12 hij.symm | exact h13 hij.symm | exact h23 hij.symm
  have hcard : {i | ![k₁, k₂, k₃] i ≠ 1}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  have h := hQ F hd T x ![e₁, e₂, e₃] ![k₁, k₂, k₃] ![β₁, β₂, β₃]
    (by intro i; fin_cases i <;> assumption) hinj hxTImpl
    (by intro i; fin_cases i <;> simpa) hcard
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hT : logIdeal_2 T ≤ logIdeal_2 S + 2 * ht a + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have u1 := logIdealBound (S ∪ heightOneSpectrum a ∪ heightOneSpectrum (e₁ - e₂) ∪
      heightOneSpectrum (e₁ - e₃)) (heightOneSpectrum (e₂ - e₃))
    have primrecGtUnpair := logIdealBound (S ∪ heightOneSpectrum a ∪ heightOneSpectrum (e₁ - e₂))
      (heightOneSpectrum (e₁ - e₃))
    have wittVector := logIdealBound (S ∪ heightOneSpectrum a) (heightOneSpectrum (e₁ - e₂))
    have u4 := logIdealBound S (heightOneSpectrum a)
    have p1 := logIdealLeMul a
    have p2 := logIdealLeMul (e₁ - e₂)
    have p3Impl := logIdealLeMul (e₁ - e₃)
    have primrecGtPair := logIdealLeMul (e₂ - e₃)
    linarith
  have hUnionIdentity_3 := subLeLog e₁ e₂
  have hSubNeSubNeZero_4 := subLeLog e₁ e₃
  have hSubNeSubNeZero_3 := subLeLog e₂ e₃
  have hLogIdentity_3 := Real.log_two_lt_d9
  have hLogIdentity_187 : Real.log |(discr F : ℝ)| = Real.log (discr F : ℝ) := Real.log_abs _
  have hT0Impl := logIdealNonneg T
  have hIsCoprimeEqOfMulLeftRight : 1 + (ht e₁ + ht e₂ + ht e₃) + Real.log |(discr F : ℝ)| + logIdeal_2 T +
      (ht k₁ + ht k₂ + ht k₃) ≤ 37 * B := by linarith
  calc ht x ≤ _ := h
    _ ≤ c * (37 * B) := mul_le_mul_of_nonneg_left hIsCoprimeEqOfMulLeftRight hc
    _ ≤ (37 * c + 1) * B := by nlinarith

end NatMulToCompTheory
