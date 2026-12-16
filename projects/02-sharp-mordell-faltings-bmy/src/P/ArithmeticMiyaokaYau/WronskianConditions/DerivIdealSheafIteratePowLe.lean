import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

namespace ArithmeticLocCondition_2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem toFunMapAddMem {A B : Set F} (f : F → F) (haddImpl : ∀ a a', f (a + a') = f a + f a')
    (hsmulImpl : ∀ (c : Ω) a, f (c • a) = c • f a) (hf : ∀ a ∈ A, f a ∈ gramEqDet (logHeightLeFinrank_2 b) B) {a : F}
    (h : a ∈ gramEqDet (logHeightLeFinrank_2 b) A) : f a ∈ gramEqDet (logHeightLeFinrank_2 b) B :=
  affinePoint (b := b) { toFun := f, map_add' := haddImpl, map_smul' := hsmulImpl } hf h

theorem pderivDivisibilityMembership (D : Derivation Ω F F) {ι ι' : Type} (e : ι → F) (e' : ι' → F) (T : Set F)
    (hT : ∀ i i' l, (e i * D (e i') - e i' * D (e i)) * e' l ∈ T) {x y z : F}
    (hx : x ∈ gramEqDet (logHeightLeFinrank_2 b) (.range e)) (hy : y ∈ gramEqDet (logHeightLeFinrank_2 b) (.range e))
    (hz : z ∈ gramEqDet (logHeightLeFinrank_2 b) (.range e')) : (x * D y - y * D x) * z ∈ gramEqDet (logHeightLeFinrank_2 b) T := by
  refine toFunMapAddMem (fun x => (x * D y - y * D x) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hx
  rintro _ ⟨i, rfl⟩
  refine toFunMapAddMem (fun y => (e i * D y - y * D (e i)) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hy
  rintro _ ⟨i', rfl⟩
  refine toFunMapAddMem (fun z => (e i * D (e i') - e i' * D (e i)) * z)
    (fun a a' => mul_add _ a a') (fun c a => mul_smul_comm c _ a) ?_ hz
  rintro _ ⟨l, rfl⟩
  exact aMembership_8 (hT i i' l)

theorem mulMemIteratedPreimage {ι : Type} (c : F) (e : ι → F) (T : Set F) (hT : ∀ l, c * e l ∈ T) {y : F}
    (hy : y ∈ gramEqDet (logHeightLeFinrank_2 b) (.range e)) : c * y ∈ gramEqDet (logHeightLeFinrank_2 b) T := by
  refine toFunMapAddMem (fun y => c * y) (fun a a' => mul_add c a a')
    (fun t a => mul_smul_comm t c a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact aMembership_8 (hT l)

theorem cardEqPow {ι : Type} (q : Ω) (e : ι → F) (T : Set F) (hT : ∀ l, q • e l ∈ T) {y : F}
    (hy : y ∈ gramEqDet (logHeightLeFinrank_2 b) (.range e)) : q • y ∈ gramEqDet (logHeightLeFinrank_2 b) T := by
  refine toFunMapAddMem (fun y => q • y) (fun a a' => smul_add q a a')
    (fun t a => smul_comm q t a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact aMembership_8 (hT l)

theorem finitePlaceLeOne {x y : Ω} (hx : b x ≤ 1) (hy : b y ≤ 1) : b (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem derivIdealSheafIterate_pow_le {x : Ω} (hx : b x ≤ 1) (n : ℕ) : b (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' hx n

end ArithmeticLocCondition_2

open ArithmeticLocCondition_2 in
theorem hprodDerivIdealSheafIteratePowLe : ArithmeticLocCondition_2 := by
  intro Ω F _ _ _ X b g ν G q q' κ μ φ hκ hμ hq hG hprodImpl hφ hMapRingHom_2
  have h2 := hG 2 (by simp)
  have h7 := hG 7 (by simp)
  have depInProof_132 := hG 17 (by simp)
  have hPowBound_74 := hG 30 (by simp)
  have h32 := hG 32 (by simp)
  have leMulOfPosLeft_2 : b (κ ^ 3) ≤ 1 := derivIdealSheafIterate_pow_le hκ 3
  unfold mulEqCol
  refine ⟨?_, fun j => ?_⟩
  · have e : (μ * κ ^ 4) • φ = (μ * κ ^ 3) • (κ • φ) := by rw [smul_smul]; ring_nf
    rw [e]
    exact spanIdentityEq (finitePlaceLeOne hμ leMulOfPosLeft_2) (h2.2 φ hφ)
  · have e : (μ * κ ^ 4) • φ * G 30 j = κ ^ 3 • (μ • (φ * (κ • G 30 j))) := by
      simp only [Algebra.smul_def, map_mul, map_pow]; ring
    have H := hMapRingHom_2 _ (hPowBound_74.1 j)
    change (μ * κ ^ 4) • φ * G 30 j ∈ _
    rw [e]
    refine toFunMapAddMem (fun x => κ ^ 3 • x) (fun a a' => smul_add _ a a') (fun t a => smul_comm _ t a) ?_ H
    rintro _ (⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, h, hh, rfl⟩ | ⟨_, ⟨i, rfl⟩, h, hh, rfl⟩)
    · have e' : κ ^ 3 • ((a₁ * X.D a₂ - a₂ * X.D a₁) * h) =
          ((κ • a₁) * X.D (κ • a₂) - (κ • a₂) * X.D (κ • a₁)) * (κ • h) := by
        simp only [Derivation.map_smul]; simp only [Algebra.smul_def, map_pow]; ring
      simp only [e']
      exact pderivDivisibilityMembership X.D (G 7) (G 17) _ (fun i i' l => Or.inl (Or.inl ⟨i, i', l, rfl⟩))
        (h7.2 _ ha₁) (h7.2 _ ha₂) (depInProof_132.2 _ hh)
    · by_cases hi : ν ≤ (i : ℕ)
      · have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else q' * κ) • G 2 i * h) =
            κ ^ 3 • (G 2 i * (κ • h)) := by
          simp only [hi, ↓reduceIte, Algebra.smul_def]; ring
        simp only [e']
        exact spanIdentityEq leMulOfPosLeft_2 (mulMemIteratedPreimage (G 2 i) (G 30) _
          (fun l => Or.inl (Or.inr ⟨i, l, hi, rfl⟩)) (hPowBound_74.2 _ hh))
      · by_cases hq0Impl : q = 0
        · have hq' : q' = 0 := by
            rw [hq0Impl, map_zero] at hq
            exact (Valuation.zero_iff b).mp (le_antisymm hq zero_le)
          simp only [hi, ↓reduceIte, hq', zero_mul, zero_smul, smul_zero]
          exact combEqZero
        · obtain ⟨t, ht, rfl⟩ : ∃ t, b t ≤ 1 ∧ q' = t * q := by
            refine ⟨q' / q, ?_, (div_mul_cancel₀ q' hq0Impl).symm⟩
            rw [map_div₀]
            exact div_le_one_of_le₀ hq zero_le
          have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else t * q * κ) • G 2 i * h) =
              (t * κ ^ 2) • (q • (κ • ((κ • G 2 i) * h))) := by
            simp only [hi, ↓reduceIte, Algebra.smul_def, map_mul, map_pow]; ring
          simp only [e']
          have hp : (κ • G 2 i) * h ∈ tailGt X b 32 := hprodImpl ⟨_, h2.1 i, h, hh, rfl⟩
          exact spanIdentityEq (finitePlaceLeOne ht (derivIdealSheafIterate_pow_le hκ 2)) (cardEqPow q (G 32) _
            (fun l => Or.inr ⟨l, rfl⟩) (h32.2 _ hp))

end Arithmetic.Parshin.Loc
