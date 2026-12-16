import P.SiegelModularVarieties.ProductLieSubalgebras.CoeffSupportCondition
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem cEqPow (C k : ℕ) : ∃ c : ℕ, ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
theorem valuationLePow_6 {m n : Type} {x : Matrix m n ℤ} {N : ℕ} : Bd (N : ℝ) x ↔ ∀ i j, |x i j| ≤ N := by
  simp only [Bd, Int.norm_eq_abs]; norm_cast
theorem row {R : Type} [CommRing R] (A : matrixSymplecticGroup g ℤ) (x : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → R) (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) :
    ∑ k, ((kroneckerMapCast A p k : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * GaloisOrbitLemmas.G.detNeAlgebraMap x - GaloisOrbitLemmas.G.detNeAlgebraMap x * A.map (Int.cast : ℤ → R)) p.1 p.2 := by
  rw [← mulIdentity_125, ← show (kroneckerMapCast A).map (Int.cast : ℤ → R) = kroneckerMapCast (A.map (Int.cast : ℤ → R)) from kroneckerMapApplyOneApplyEq_2 (Int.castRingHom R) A]; rfl
theorem castTrace {R : Type} [CommRing R] (A : matrixSymplecticGroup g ℤ) (x : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → R) :
    ∑ k : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, ((A k.2 k.1 : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * GaloisOrbitLemmas.G.detNeAlgebraMap x).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
theorem traceLeCard_5 (l1 : coefficientNormImpl) {τ : Pt g} (hτ : τ ∈ pNeEval g) {ε φ : matrixSymplecticGroup g ℝ} {b : ℝ} (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε) (c1 : ε * ofRealIdentity τ = ofRealIdentity τ * ε) (c2 : φ * ofRealIdentity τ = ofRealIdentity τ * φ) (hb : Bd b φ) :
    2 * |(φ * ε).trace| ≤ Fintype.card (idealMvPowerSeries_2 g) + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * (b * b)) := by
  have t1 : ∀ y, (εᵀ * J (Fin g) ℝ * y * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [e2, mul_assoc (J (Fin g) ℝ) ε y, traceIdentity_37, trace_mul_comm]
  have t2 : ∀ y, (yᵀ * J (Fin g) ℝ * ε * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [mul_assoc yᵀ, ← e2, ← mul_assoc, mul_assoc, J_squared, ← transpose_mul, mul_neg, mul_one, trace_neg,
      trace_transpose, trace_mul_comm]
  have a := (zIdentity_24 l1 hτ (z := ε + φ) (by rw [add_mul, mul_add, c1, c2])).1
  have b' := (zIdentity_24 l1 hτ (z := ε - φ) (by rw [sub_mul, mul_sub, c1, c2])).1
  have c := (zIdentity_24 l1 hτ (z := ε - 1) (by rw [sub_mul, mul_sub, c1, one_mul, mul_one])).1
  simp only [transpose_add, transpose_sub, add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub, t1, t2, e1] at a b' c
  simp only [transpose_one, one_mul, mul_one, J_squared, trace_neg, trace_one] at c
  have d := abs_le.1 (traceLeCard_2 (cardInProof_3 (matrixMulApply_6 (normOneClassMatrix hb)) (matrixMulApply_6 hb)))
  rw [← mul_assoc _ φ] at d
  cases abs_cases (φ * ε).trace <;> linarith [d.1]

theorem derivationIdentity_67 (l1 : coefficientNormImpl) (cardFactorial_4 : SubmoduleSpanCondition_6) (g : ℕ) : ∃ c : ℕ, ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : matrixSymplecticGroup g ℚ), SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ →
    SubmoduleSpanCondition 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : matrixSymplecticGroup g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      Bd ((N + 2) ^ c : ℕ) e ∧ derivationInProof e = (q : ℚ) • ε := by
  obtain ⟨c₁, cardFactorial_4⟩ := cardFactorial_4 (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)
  set n := Fintype.card (idealMvPowerSeries_2 g)
  obtain ⟨c₂, h2⟩ := cEqPow (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, fun 𝔥 τ N ε ad sp e1 e2 e3Impl e4 => ?_⟩
  let ι := {A : matrixSymplecticGroup g ℤ // Bd N A ∧ derivationInProof A ∈ 𝔥} × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)
  have cm : ∀ X : matrixSymplecticGroup g ℚ, (∀ i : ι, (derivationInProof i.1.1 * X - X * derivationInProof i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, valuationLePow_6.2 b, a⟩, (i, j))) (sp hA))
  have subringInProof_20 : ∀ X : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → matrixInProof_23 ℝ X * ofRealIdentity τ = ofRealIdentity τ * matrixInProof_23 ℝ X := fun X h =>
    sub_eq_zero.1 (submoduleMembership_17 (U := ⊥) (fun A hA => by
      change matrixInProof_23 ℝ X * matrixInProof_23 ℝ A - matrixInProof_23 ℝ A * matrixInProof_23 ℝ X = 0
      rw [← matrixIdentity_79, ← matrixIdentity_79, h A hA, sub_self]) _ ad.2.2)
  have b1Impl : ∀ (i : ι) k, |kroneckerMapCast i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    valuationLePow_6.1 (by push_cast; exact matrixPowBound i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have p3Impl : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have primrecGtPair : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have primrecGt : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : matrixSymplecticGroup g ℤ // Bd P φ ∧ ∀ A ∈ 𝔥, A * derivationInProof φ = derivationInProof φ * A}
  have E1Impl : matrixInProof_23 ℝ ε * matrixInProof_23 ℝ ε = matrixInProof_23 ℝ ε := by rw [← matrixIdentity_79, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * matrixInProof_23 ℝ ε).trace := fun φ =>
    MapTraceTraceTheory.isIntegralAlgebraMap φ.1 (matrixInProof_23 ℝ ε) (derivationInProof φ.1 * ε).trace (by
      rw [← toRDerivation]; change _ * (matrixInProof_23 ℝ _ * _) = matrixInProof_23 ℝ _ * _
      rw [← matrixIdentity_79, ← matrixIdentity_79, ← mul_assoc, ← e4 _ φ.2.2, mul_assoc, e1]) (by rw [← matrixEqTrace_5, matrixIdentity_79, ← toRDerivation]; rfl)
  choose y hy using ex
  obtain ⟨q, z, q1Impl, q2Impl, q3Impl, q4Impl⟩ := (cardFactorial_4 (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => kroneckerMapCast i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (b1Impl i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (valuationLePow_6.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := traceLeCard_5 l1 ad.1 E1Impl (by rw [← matrixIdentity_96, ← matrixIdentity_79, ← e2, matrixIdentity_79]; rfl) (subringInProof_20 ε e3Impl)
          (toRDerivation φ.1 ▸ subringInProof_20 _ φ.2.2) (iffCast.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨comapIffValuation_3 (matrixInProof_23 ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← toRDerivation]; change (matrixInProof_23 ℝ (derivationInProof i.1.1) * matrixInProof_23 ℝ ε - matrixInProof_23 ℝ ε * matrixInProof_23 ℝ (derivationInProof i.1.1)) _ _ = _
        rw [← matrixIdentity_79, ← matrixIdentity_79, e3Impl _ i.1.2.2]; simp
      · exact (castTrace φ.1 _).trans (hy φ).symm⟩
  have zeroLocusGt : ∀ z : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℤ, (∀ i : ι, ∑ k, kroneckerMapCast i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) = derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left primrecGtPair _
  refine ⟨q, GaloisOrbitLemmas.G.detNeAlgebraMap z, q1Impl, q2Impl.trans le, valuationLePow_6.2 fun i j => (q3Impl (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) - (q : ℚ) • ε) = (derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e3Impl A hA, zeroLocusGt z (fun i => by simpa using q4Impl (.inl i)) A hA]
  have d2 : ∀ φ : ι', (derivationInProof φ.1 * (derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have k1Impl : (derivationInProof φ.1 * derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z)).trace = q * y φ :=
      (castTrace φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast q4Impl (.inr φ))
    have k2Impl : (derivationInProof φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← matrixEqTrace_5, matrixIdentity_79, Rat.cast_intCast, hy, ← toRDerivation]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, k1Impl, k2Impl, smul_eq_mul, sub_self]
  generalize derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) - (q : ℚ) • ε = δ at *
  let f : (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨GaloisOrbitLemmas.G.detNeAlgebraMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, w1Impl, w2Impl, rfl⟩
        exact d2 ⟨GaloisOrbitLemmas.G.detNeAlgebraMap w, valuationLePow_6.2 fun i j => (w1Impl (i, j)).trans (by exact_mod_cast p2), zeroLocusGt w w2Impl⟩)
    ((cardFactorial_4 ι (2 * N) (fun i => kroneckerMapCast i.1.1 i.2) 0 fun i => ⟨by simp, b1Impl i⟩).1 (comapIffValuation_3 (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have hJImpl := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold SubringIsHomogeneousOneData at s
      change (derivationInProof i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * derivationInProof i.1.1) _ _ = 0
      generalize derivationInProof i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + hJImpl * A * j * δᵀ * j
          + j * Aᵀ * hJImpl * δᵀ * j]
      rfl)
  refine injectiveMatrix_2 (K := ℝ) (((zIdentity_24 l1 ad.1 (subringInProof_20 δ d1)).2 ?_).trans matrixEqZero_18.symm)
  have := matrixEqTrace_5 (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, matrixIdentity_79, matrixIdentity_79, matrixIdentity_79, matrixIdentity_96, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this

end OptimalSubvarieties.ThetaGaloisOrbits.G
