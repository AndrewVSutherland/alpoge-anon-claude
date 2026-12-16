module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.ExplicitConeBounds.ArithmeticAbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Height Module depthInProof
  MemVarsIffMemSupportAbsProdTheory

private theorem evalInProof_20 {𝒞 : Cone} {d₀ d' g e b a a' k p₁ p₂ : ℕ} {a₀ : 𝒞.θ}
    {α : 𝒞.A} {rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (hspanImpl : Ideal.span (rangeEqTop : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I)
    (hgp : ConeMvPolynomialCondition_3) (hsplit : ConePrimeCondition) (hpts : ConePrimeCondition_2)
    (hidImpl : ConePrimeCondition_5) (hnz : ConePrimeCondition_3)
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → Pt p (𝒞.θ ⊕ 𝒞.η) (ResidueGeometry.PrimeFieldClosure p), (∀ j, 𝒞.IsPointInProof (x j)) →
        ∃ P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsWeightedHomogeneousExpBound p g e b P ∧
          ∀ j, ∃ f, ev (ResidueGeometry.PrimeFieldClosure p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsWeightedHomogeneousExpBound p g e b P →
        ∀ c : Bool, ∃ R, SubmoduleDepVarsCondition (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (ζ : depthInProof 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : depthInProof 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, inlInProof_9 true l → τ l = τ₀) (isSymmInProof_32 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hab : a * b ≤ k) (hka : a' + 2 ≤ k)
    (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : depthInProof 𝒞 d₀ d' => 2),
      P ∈ submoduleDep p _ _ 1 k ∧ R ∈ submoduleDep p _ _ 1 k ∧ P ∈ submoduleDep p _ _ τ (a' * τ₀) ∧
      ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S),
        (∀ j, aeval x (inlInlInr (d₀ := d₀) (d' := d') rangeEqTop g e a a' j) = 0) →
        IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x P = ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 2)) * R) := by
  classical
  set x : Pt p (depthInProof 𝒞 d₀ d') (ResidueGeometry.PrimeFieldClosure p) := wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ζ with hx
  have hAevalIdentity_6 : ∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, aevalEqEval_6, hζ i, Int.cast_zero]
  have hunit : IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, aevalEqEval_6, wittVectorEqSubfield_2, isUnit_iff_ne_zero]
    intro h
    exact hM ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p _).mp h)
  have hDenDivisibility : (X (den true) : mvPolynomialInProof_47 𝒞 d₀ d') ∣
      mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold mvPolynomialInProof_94
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have hMatrixDetIdentity_3 : mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frameInProof_15 true) (𝒞.Δ α))) ∣ mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold mvPolynomialInProof_94
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := isUnitAeval hDenDivisibility x hunit
    rwa [aeval_X] at this
  have hΔ := isUnitAeval hMatrixDetIdentity_3 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (ResidueGeometry.PrimeFieldClosure p) x hunit
  have oneLeExpExp : ∀ σ, ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.IsPointInProof (frameEval true x (ρ σ)) := fun σ =>
    hpts 𝒞 d₀ d' g α p (ResidueGeometry.PrimeFieldClosure p) x (ρ σ) (fun i => hAevalIdentity_6 (Sum.inl (true, i))) hden hΔ
      (oneLeExpExp σ)
  obtain ⟨P, hFrameEval, hPdegInProof_2⟩ := hp₁ p (by omega) (fun σ => frameEval true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P hFrameEval true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P hFrameEval false
  have hKaEqNegMem : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, grpOver p _ _ (X (surjectiveIffValuation 4)) * grpOver p _ _ (X (surjectiveIffValuation 3)) * R' +
    grpOver p _ _ (X (surjectiveIffValuation 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact depBound (by linarith) hR.1
  · have h4 := depMembership_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (surjectiveIffValuation 4 : depthInProof 𝒞 d₀ d')
    have h3 := depMembership_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (surjectiveIffValuation 3 : depthInProof 𝒞 d₀ d')
    have h5 := depMembership_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (surjectiveIffValuation 5 : depthInProof 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact depBound (by linarith)
        (MemVarsIffMemSupportAbsProdTheory.mulMemDep (MemVarsIffMemSupportAbsProdTheory.mulMemDep h4 h3) hR'.1)
    · exact depBound (by linarith) (MemVarsIffMemSupportAbsProdTheory.mulMemDep h5 hR.1)
  · rw [mul_comm]
    exact fMemSubmoduleDep_2 hR.1 hR.2.1 hτ isSymmInProof_32
  · exact hnz 𝒞 d₀ d' g e b a a' a₀ α p hab' P hFrameEval R hR x ρ hAevalIdentity_6 hunit hρ hPdegInProof_2
  · intro S _ _ y hy' hUy
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    have hSysIdentity : ∀ j, aeval y (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
      ((hgp 𝒞 d₀ d' g e a a' a₀ α rangeEqTop hspanImpl).2 p S y hUy).mpr hy'
    have hidImpl_2 := hidImpl 𝒞 d₀ d' g e b a a' a₀ α p hab' P hFrameEval R R' hR hR' S y hSysIdentity hUy
    have h1 := hSysIdentity (Sum.inr (Sum.inr 1))
    have h2 := hSysIdentity (Sum.inr (Sum.inr 2))
    simp only [mvPolynomialInProof_146, mvPolynomialInProof_149, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h1Impl : (y (surjectiveIffValuation 0)).coeff 0 = (y (surjectiveIffValuation 2)).coeff 0 * (y (surjectiveIffValuation 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (surjectiveIffValuation 4)).coeff 0 * (y (surjectiveIffValuation 1)).coeff 0 +
        (y (surjectiveIffValuation 5)).coeff 0 * (y (surjectiveIffValuation 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have isIntegralInProof_184 : ((y (surjectiveIffValuation 4)).coeff 0) ^ p * ((y (surjectiveIffValuation 1)).coeff 0) ^ p +
        ((y (surjectiveIffValuation 5)).coeff 0) ^ p * ((y (surjectiveIffValuation 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (surjectiveIffValuation 0)).coeff 0) ^ p =
        ((y (surjectiveIffValuation 2)).coeff 0) ^ p * ((y (surjectiveIffValuation 3)).coeff 0) ^ p := by
      rw [h1Impl, mul_pow]
    simp only [map_mul, map_add, coeffIdentity_8] at hidImpl_2 ⊢
    linear_combination (-(ev (ResidueGeometry.PrimeFieldClosure p) _ y R)) * isIntegralInProof_184 +
      ((y (surjectiveIffValuation 4)).coeff 0) ^ p * hidImpl_2 +
      ((y (surjectiveIffValuation 4)).coeff 0) ^ p * (ev (ResidueGeometry.PrimeFieldClosure p) _ y R') * h0p

private structure BoundedDegreeMulRightData where
  naturalInProof_28 : ℕ → ℕ
  systemInProof_4 : ℕ → ℕ → ℕ → ℕ → ℕ
  naturalInProof_27 : ℕ → ℕ → ℕ
  naturalInProof_24 : ℕ → ℕ → ℕ
  boundedDegree_38 : ℕ → ℕ → ℕ → ℕ
  arithmeticAbelianHeights_119 : ℕ → ℕ → ℕ
  naturalInProof_23 : ℕ → ℕ


private def BoundedDegreeMulRightData.existsSubalgebraAlgebraicIndependent (K : BoundedDegreeMulRightData) (n : ℕ) : ℕ := K.naturalInProof_28 n + 1

private def BoundedDegreeMulRightData.mvPolynomialInProof_80 (K : BoundedDegreeMulRightData) (N d n : ℕ) : ℕ :=
  K.naturalInProof_27 (N + d) (K.existsSubalgebraAlgebraicIndependent n)

private def BoundedDegreeMulRightData.mvPolynomialInProof_320 (K : BoundedDegreeMulRightData) (N d n : ℕ) : ℕ :=
  K.systemInProof_4 (N + d) n (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n) + 1

private def BoundedDegreeMulRightData.size (K : BoundedDegreeMulRightData) (N d n : ℕ) : ℕ :=
  K.boundedDegree_38 (N + d) (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n)

private def BoundedDegreeMulRightData.transcendentalEqFinrank (K : BoundedDegreeMulRightData) (N d n : ℕ) : ℕ :=
  1 + K.existsSubalgebraAlgebraicIndependent n * N + K.mvPolynomialInProof_80 N d n + 2 + N + K.naturalInProof_24 (N + d) (K.existsSubalgebraAlgebraicIndependent n) + K.size N d n +
    K.size N d n * (K.size N d n + 1)

private def BoundedDegreeMulRightData.sizeInProof_12 (K : BoundedDegreeMulRightData) (N d n : ℕ) : ℕ :=
  K.transcendentalEqFinrank N d n + K.size N d n

private def BoundedDegreeMulRightData.mvPolynomialInProof_504 (K : BoundedDegreeMulRightData) (N d n : ℕ) : ℕ :=
  64 * K.mvPolynomialInProof_320 N d n * (n + 1) - 1

private def BoundedDegreeMulRightData.sizeMvPolynomial (K : BoundedDegreeMulRightData) (N d n : ℕ) : ℕ :=
  K.arithmeticAbelianHeights_119 (K.sizeInProof_12 N d n) (K.mvPolynomialInProof_504 N d n) +
    4 * (n + 1) * K.mvPolynomialInProof_80 N d n * K.mvPolynomialInProof_320 N d n + 1

private def BoundedDegreeMulRightData.bound (K : BoundedDegreeMulRightData) (N d n : ℕ) : ℕ :=
  K.systemInProof_4 (N + d) n (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n) +
    N * (N * K.sizeMvPolynomial N d n + K.naturalInProof_23 N)

private theorem BoundedDegreeMulRightData.computableGtBound (K : BoundedDegreeMulRightData)
    (h₁ : Computable K.naturalInProof_28)
    (hC : Computable (fun x : ℕ × ℕ × ℕ × ℕ => K.systemInProof_4 x.1 x.2.1 x.2.2.1 x.2.2.2))
    (ha : Computable₂ K.naturalInProof_27) (hp : Computable₂ K.naturalInProof_24)
    (hF : Computable (fun x : ℕ × ℕ × ℕ => K.boundedDegree_38 x.1 x.2.1 x.2.2))
    (hJImpl : Computable₂ K.arithmeticAbelianHeights_119) (hc : Computable K.naturalInProof_23) :
    Computable (fun x : ℕ × ℕ × ℕ => K.bound x.1 x.2.1 x.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have cN : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have cd : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have cn : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have cc : ∀ c : ℕ, Computable (fun _ : ℕ × ℕ × ℕ => c) := fun c => Computable.const c
  have hCoprimeEqCoprimeIffNotDvd : Computable (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1) := add.comp cN cd
  have cpow : Computable (fun x : ℕ × ℕ × ℕ => K.existsSubalgebraAlgebraicIndependent x.2.2) := add.comp (h₁.comp cn) (cc 1)
  have countableSubfield_2 : Computable (fun x : ℕ × ℕ × ℕ => K.mvPolynomialInProof_80 x.1 x.2.1 x.2.2) := ha.comp hCoprimeEqCoprimeIffNotDvd cpow
  have mvPolynomialBound : Computable (fun x : ℕ × ℕ × ℕ =>
      K.systemInProof_4 (x.1 + x.2.1) x.2.2 (K.existsSubalgebraAlgebraicIndependent x.2.2) (K.mvPolynomialInProof_80 x.1 x.2.1 x.2.2)) :=
    hC.comp (hCoprimeEqCoprimeIffNotDvd.pair (cn.pair (cpow.pair countableSubfield_2)))
  have hComputableIdentity_9 : Computable (fun x : ℕ × ℕ × ℕ => K.mvPolynomialInProof_320 x.1 x.2.1 x.2.2) := add.comp mvPolynomialBound (cc 1)
  have comapDistinctCardCarrier : Computable (fun x : ℕ × ℕ × ℕ => K.size x.1 x.2.1 x.2.2) :=
    hF.comp (hCoprimeEqCoprimeIffNotDvd.pair (cpow.pair countableSubfield_2))
  have cp : Computable (fun x : ℕ × ℕ × ℕ => K.naturalInProof_24 (x.1 + x.2.1) (K.existsSubalgebraAlgebraicIndependent x.2.2)) :=
    hp.comp hCoprimeEqCoprimeIffNotDvd cpow
  have hComputableIdentity_8 : Computable (fun x : ℕ × ℕ × ℕ => K.transcendentalEqFinrank x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (cc 1)
      (mul.comp cpow cN)) countableSubfield_2) (cc 2)) cN) cp) comapDistinctCardCarrier) (mul.comp comapDistinctCardCarrier (add.comp comapDistinctCardCarrier (cc 1)))
  have cls : Computable (fun x : ℕ × ℕ × ℕ => K.sizeInProof_12 x.1 x.2.1 x.2.2) :=
    add.comp hComputableIdentity_8 comapDistinctCardCarrier
  have hComputableIdentity_5 : Computable (fun x : ℕ × ℕ × ℕ => K.mvPolynomialInProof_504 x.1 x.2.1 x.2.2) :=
    sub.comp (mul.comp (mul.comp (cc 64) hComputableIdentity_9) (add.comp cn (cc 1))) (cc 1)
  have continuousMatrix : Computable (fun x : ℕ × ℕ × ℕ => K.sizeMvPolynomial x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (hJImpl.comp cls hComputableIdentity_5)
      (mul.comp (mul.comp (mul.comp (cc 4) (add.comp cn (cc 1))) countableSubfield_2) hComputableIdentity_9)) (cc 1)
  exact add.comp mvPolynomialBound (mul.comp cN (add.comp (mul.comp cN continuousMatrix) (hc.comp cN)))


private theorem fieldSimpInProof {c C' J n a J₀ l v : ℝ} (hC' : 0 < C')
    (hJ0Impl : 0 ≤ J) (hn : 0 ≤ n) (ha : 1 ≤ a) (hJ₀ : 0 ≤ J₀)
    (hkeyImpl : v ≤ (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)))
    (hSphereMembership : c * l + a * J / (2 * (n + 1)) ≤ v)
    (hJImpl : J₀ + 4 * (n + 1) * c * C' + 1 < J) : False := by
  have hq : 0 < n + 1 := by linarith
  have hJ1 : 0 < J + 1 := by linarith
  have e1 : (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)) = c * (l + C') + (J + 1) / (4 * (n + 1)) := by
    field_simp; ring
  rw [e1] at hkeyImpl
  set w := J / (4 * (n + 1)) with hw
  have hA : a * J / (2 * (n + 1)) = 2 * a * w := by rw [hw]; field_simp; ring
  have hB : (J + 1) / (4 * (n + 1)) = w + 1 / (4 * (n + 1)) := by rw [hw]; ring
  rw [hA] at hSphereMembership
  rw [hB] at hkeyImpl
  have hw0 : 0 ≤ w := div_nonneg hJ0Impl (by positivity)
  have hOneStrictBound_8 : 2 * w ≤ 2 * a * w := by
    have := mul_le_mul_of_nonneg_right ha hw0
    linarith
  have h1 : w ≤ c * C' + 1 / (4 * (n + 1)) := by linarith
  have hValuePos_35 : J = 4 * (n + 1) * w := by rw [hw]; field_simp
  have hu : 4 * (n + 1) * (1 / (4 * (n + 1))) = 1 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (n + 1) by positivity)
  have h2 : J ≤ 4 * (n + 1) * (c * C') + 1 := by linarith
  linarith

private theorem finrankFinrankPos_26 (K : BoundedDegreeMulRightData)
    (hJ₀ : MvPolynomialTotalDegreeCondition_28 K.arithmeticAbelianHeights_119)
    (hgp : ConeMvPolynomialCondition_3) (hF : ConeMvPolynomialCondition_2 K.boundedDegree_38)
    (hsplit : ConePrimeCondition) (hnfImpl : ConePrimeCondition_4 K.naturalInProof_27 K.naturalInProof_24)
    (hidImpl : ConePrimeCondition_5) (hnz : ConePrimeCondition_3)
    (hpts : ConePrimeCondition_2) (eqnCutSubIff : ConeNumberFieldCondition_4 K.naturalInProof_28 K.systemInProof_4)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.CardEqnCondition N) (hg : 0 < g) (hCoeffLeN : g ≤ N)
    (heN : e ≤ N) (isIntegralAdjoin_72 : b ≤ N) (hsecImpl : 𝒞.PrimeSubfieldCondition_5 g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.elimAlgebraMap t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.elimAlgebraMap t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0)
    (hJImpl : (K.sizeMvPolynomial N d n : ℝ) < logHeight t / finrank ℚ L)
    (hvImpl : (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) +
             g * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
             (K.systemInProof_4 (N + d) n (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n) : ℝ) <
      g * (logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L')) : False := by
  classical
  have hFinrankEqFinrankPos_4 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hFinrankEqFinrankPos_10 : 0 < finrank ℚ L' := Module.finrank_pos
  have hFinrankIdentity_39 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have hJ0Impl : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) hFinrankEqFinrankPos_4.le
  obtain ⟨rangeEqTop, q, hspanImpl, hcard, submoduleSpanInProof_54, -, hθ, hη, hΦ, -, hwt, hk₁, hW, hΔ, -⟩ := id hN
  have hN' : 𝒞.CardEqnCondition (N + d) := arithmeticAbelianHeights_116 hN (Nat.le_add_right _ _)
  obtain ⟨ζ, hMulRight_5, hMulRight_2, algebraMapAlgebraicNumbers_6, hMulRight_3, hMulRight_6, hMulRight_4⟩ :=
    eqnCutSubIff 𝒞 (N + d) g e d n hN' hg (by omega) (by omega) (by omega) (K.existsSubalgebraAlgebraicIndependent n)
      (by unfold BoundedDegreeMulRightData.existsSubalgebraAlgebraicIndependent; omega) (finrank ℚ L) (finrank ℚ L') (K.mvPolynomialInProof_80 N d n)
      a₀ α L L' rfl rfl hd t y hadj hrel hα ha₀ hvImpl
  have heightLeFinrank : CardTotalDegreeCondition (inlInlInr (d₀ := finrank ℚ L) (d' := finrank ℚ L') rangeEqTop g e
        (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n)) (K.size N d n) ∧
      (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree ≤
        K.size N d n ∧
      ∀ m, |(mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).coeff m| ≤
        K.size N d n :=
    hF 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n) a₀ α rangeEqTop
      (by omega) (fun G hG => ⟨(submoduleSpanInProof_54 G hG).1.trans (by omega),
        fun m => ((submoduleSpanInProof_54 G hG).2 m).trans (by omega)⟩) (by omega) (by omega) (by omega)
      (by omega) (fun y => (hwt y).trans (by omega))
      (fun f => ⟨(hW f).1.trans (by omega), fun m => ((hW f).2 m).trans (by omega)⟩)
      ((hΔ α).1.trans (by omega)) (fun m => ((hΔ α).2 m).trans (by omega)) (by omega) (by omega)
      (by omega) (by omega)
  have hNeInProof : ∀ l, (X l : mvPolynomialInProof_47 𝒞 (finrank ℚ L) (finrank ℚ L')) ∣
      mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α → ζ l ≠ 0 := by
    rintro l ⟨c, hc⟩ h0
    apply hMulRight_2
    rw [hc, eval_mul, eval_X, h0, zero_mul]
  have hρ := ((hgp 𝒞 (finrank ℚ L) (finrank ℚ L') g e (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n) a₀ α rangeEqTop
    hspanImpl).1 ζ
    (hNeInProof _ (by unfold mvPolynomialInProof_94; exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (hNeInProof _ (by unfold mvPolynomialInProof_94; exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (hNeInProof _ (by unfold mvPolynomialInProof_94; exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _)))).mp hMulRight_5
  set J := logHeight t / finrank ℚ L with hJdef
  set Cc : ℝ := (K.systemInProof_4 (N + d) n (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n) : ℝ) with systemMvPolynomial
  set C' : ℝ := (K.mvPolynomialInProof_320 N d n : ℝ) with natDenominatorInProof_4
  have hC' : C' = Cc + 1 := by
    rw [natDenominatorInProof_4, systemMvPolynomial]; simp only [BoundedDegreeMulRightData.mvPolynomialInProof_320]; push_cast; ring
  have hSumNonnegIdentity_4 : 0 ≤ Cc := Nat.cast_nonneg _
  have hHCIdentity_2 : 0 < C' := by linarith
  have hSizeSumEqHsize : ∀ l, Arithmetic.intLogHeight (ζ l) ≤ C' * (J + 1) := fun l =>
    (hMulRight_3 l).trans (by rw [hC']; nlinarith)
  set J' : ℝ := 16 * C' * (J + 1) with mulRightInProof_9
  have hJ1 : 0 < J + 1 := by linarith
  have hMulRight : 0 < J' := by positivity
  set τ₀ : ℝ := (Arithmetic.intLogHeight (ζ (den true)) + C') / J' with matrixDiagonal_4
  have hMulEqArithmetic : τ₀ * J' = Arithmetic.intLogHeight (ζ (den true)) + C' := div_mul_cancel₀ _ hMulRight.ne'
  have hArithmeticEqLog := valueNonneg_15 (ζ (den true))
  have hValueNonneg_50 : 0 ≤ τ₀ := div_nonneg (by linarith) hMulRight.le
  set τ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℝ :=
    fun l => if inlInProof_9 true l then τ₀ else 1 / 8 with matrixInProof_982
  have hab : K.existsSubalgebraAlgebraicIndependent n * b ≤ K.existsSubalgebraAlgebraicIndependent n * N := Nat.mul_le_mul_left _ isIntegralAdjoin_72
  have hMulEqMulLeMulOfNonnegRight : 0 ≤ C' * J := mul_nonneg hHCIdentity_2.le hJ0Impl
  have hkeyImpl := hJ₀ (depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L'))
    (arithmeticAbelianHeights_97 𝒞 (finrank ℚ L') rangeEqTop)
    (inlInlInr (d₀ := finrank ℚ L) (d' := finrank ℚ L') rangeEqTop g e (K.existsSubalgebraAlgebraicIndependent n)
      (K.mvPolynomialInProof_80 N d n)) (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)
    (K.sizeInProof_12 N d n) (K.transcendentalEqFinrank N d n) (K.mvPolynomialInProof_504 N d n)
    (arithmeticAbelianHeights_121 heightLeFinrank.1 (Nat.le_add_left _ _)) (heightLeFinrank.2.1.trans (Nat.le_add_left _ _))
    (fun m => (heightLeFinrank.2.2 m).trans (by unfold BoundedDegreeMulRightData.sizeInProof_12; omega))
    (by unfold BoundedDegreeMulRightData.transcendentalEqFinrank; omega) (Nat.le_add_right _ _)
    J' ζ τ (surjectiveIffValuation 2) (K.mvPolynomialInProof_80 N d n * τ₀)
    (eval ζ (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)) ?_ ?_ hρ algebraMapAlgebraicNumbers_6
    (mul_nonneg (Nat.cast_nonneg _) hValueNonneg_50) hMulRight_2 dvd_rfl ?_ ?_
  rotate_left
  · have h1 : K.arithmeticAbelianHeights_119 (K.sizeInProof_12 N d n) (K.mvPolynomialInProof_504 N d n) ≤
        K.sizeMvPolynomial N d n := by unfold BoundedDegreeMulRightData.sizeMvPolynomial; omega
    have h1Impl : (K.arithmeticAbelianHeights_119 (K.sizeInProof_12 N d n) (K.mvPolynomialInProof_504 N d n) : ℝ) ≤
        K.sizeMvPolynomial N d n := by exact_mod_cast h1
    have h2 : J + 1 ≤ J' := by rw [mulRightInProof_9]; nlinarith
    linarith
  · intro l
    by_cases hl : inlInProof_9 true l
    · simp only [matrixInProof_982, hl, ↓reduceIte]
      refine ⟨?_, hValueNonneg_50, ?_⟩
      · rw [hMulEqArithmetic]; linarith [hMulRight_6 l hl]
      · rw [div_le_iff₀ hMulRight, mulRightInProof_9]; linarith [hSizeSumEqHsize (den true)]
    · simp only [matrixInProof_982, hl, ↓reduceIte]
      refine ⟨?_, by norm_num, le_rfl⟩
      rw [mulRightInProof_9]; linarith [hSizeSumEqHsize l]
  · have hB : 0 ≤ C' * (J + 1) := by positivity
    have hlpImpl := arithmeticLeTotalDegree (mvPolynomialInProof_94  (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ζ
      _ hB hSizeSumEqHsize
    have differentiableOnEqExp := logLeAdd_2
      (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) (K.size N d n)
      heightLeFinrank.1.1 heightLeFinrank.2.1 heightLeFinrank.2.2
    have hdegImpl : ((mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree
        : ℝ) ≤ K.size N d n := by exact_mod_cast heightLeFinrank.2.1
    have hk0Impl : K.size N d n + K.size N d n * (K.size N d n + 1) ≤ K.transcendentalEqFinrank N d n := by
      unfold BoundedDegreeMulRightData.transcendentalEqFinrank; omega
    have hk : (K.size N d n : ℝ) + K.size N d n * (K.size N d n + 1) ≤ K.transcendentalEqFinrank N d n := by
      exact_mod_cast hk0Impl
    have hBLeSubmoduleSystem : C' * (J + 1) ≤ J' := by rw [mulRightInProof_9]; nlinarith
    have hInlIdentity_19 : 1 ≤ J' := by rw [mulRightInProof_9]; nlinarith
    have hs0 : (0 : ℝ) ≤ K.size N d n := Nat.cast_nonneg _
    have e1 := mul_le_mul hdegImpl hBLeSubmoduleSystem hB hs0
    have e2 : (K.size N d n : ℝ) * (K.size N d n + 1) ≤
        K.size N d n * (K.size N d n + 1) * J' := le_mul_of_one_le_right (by positivity) hInlIdentity_19
    have e3Impl := mul_le_mul_of_nonneg_right hk hMulRight.le
    linarith
  · intro p _ hkp hPDvdM
    exact evalInProof_20 (a' := K.mvPolynomialInProof_80 N d n) hspanImpl hgp hsplit hpts hidImpl hnz
      (subfieldNeZero_4 hsecImpl hd hFinrankEqFinrankPos_10)
      (hnfImpl 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e b (K.existsSubalgebraAlgebraicIndependent n) a₀ (by omega) (by omega)
        (by omega) (by omega) (by omega))
      ζ hMulRight_5 τ τ₀ (fun l hl => by simp only [matrixInProof_982, hl, ↓reduceIte]) hValueNonneg_50
      (k := K.transcendentalEqFinrank N d n) (by unfold BoundedDegreeMulRightData.transcendentalEqFinrank; omega)
      (by unfold BoundedDegreeMulRightData.transcendentalEqFinrank; omega)
      (le_trans hab (by unfold BoundedDegreeMulRightData.transcendentalEqFinrank; omega))
      (by unfold BoundedDegreeMulRightData.transcendentalEqFinrank; omega) p hkp hPDvdM
  have hn' : ((K.mvPolynomialInProof_504 N d n : ℕ) : ℝ) + 1 = 64 * C' * (n + 1) := by
    have hpos : 1 ≤ 64 * K.mvPolynomialInProof_320 N d n * (n + 1) := by
      unfold BoundedDegreeMulRightData.mvPolynomialInProof_320; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : K.mvPolynomialInProof_504 N d n + 1 = 64 * K.mvPolynomialInProof_320 N d n * (n + 1) := by
      unfold BoundedDegreeMulRightData.mvPolynomialInProof_504; omega
    rw [natDenominatorInProof_4]; exact_mod_cast h
  rw [hn', arithmeticEqLog_4 algebraMapAlgebraicNumbers_6] at hkeyImpl
  have hRangeEqOneLePow : (1 : ℝ) ≤ K.existsSubalgebraAlgebraicIndependent n := by
    have : 1 ≤ K.existsSubalgebraAlgebraicIndependent n := by unfold BoundedDegreeMulRightData.existsSubalgebraAlgebraicIndependent; omega
    exact_mod_cast this
  have hFieldTermLeMul : (K.sizeMvPolynomial N d n : ℝ) =
      K.arithmeticAbelianHeights_119 (K.sizeInProof_12 N d n) (K.mvPolynomialInProof_504 N d n) +
        4 * (n + 1) * K.mvPolynomialInProof_80 N d n * C' + 1 := by
    rw [natDenominatorInProof_4]; simp only [BoundedDegreeMulRightData.sizeMvPolynomial]; push_cast; ring
  rw [hFieldTermLeMul] at hJImpl
  exact fieldSimpInProof hHCIdentity_2 hJ0Impl (Nat.cast_nonneg n) hRangeEqOneLePow (Nat.cast_nonneg _) hkeyImpl hMulRight_4 hJImpl

private theorem logHeightBound_46 (K : BoundedDegreeMulRightData) (hJ₀ : MvPolynomialTotalDegreeCondition_28 K.arithmeticAbelianHeights_119)
    (hgp : ConeMvPolynomialCondition_3) (hF : ConeMvPolynomialCondition_2 K.boundedDegree_38)
    (hsplit : ConePrimeCondition) (hnfImpl : ConePrimeCondition_4 K.naturalInProof_27 K.naturalInProof_24)
    (hidImpl : ConePrimeCondition_5) (hnz : ConePrimeCondition_3)
    (hpts : ConePrimeCondition_2) (eqnCutSubIff : ConeNumberFieldCondition_4 K.naturalInProof_28 K.systemInProof_4)
    (naturalInProof_84 : ConeNumberFieldCondition_5 K.naturalInProof_23)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.CardEqnCondition N) (hg : 0 < g) (hCoeffLeN : g ≤ N)
    (heN : e ≤ N) (isIntegralAdjoin_72 : b ≤ N) (hsecImpl : 𝒞.PrimeSubfieldCondition_5 g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.elimAlgebraMap t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.elimAlgebraMap t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0) :
    g * logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L' ≤
      (e + 1 / (n + 1 : ℝ)) * logHeight t / finrank ℚ L +
        (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + (K.bound N d n : ℝ)) := by
  classical
  have hFinrankEqFinrankPos_4 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hFinrankEqFinrankPos_10 : 0 < finrank ℚ L' := Module.finrank_pos
  have hFinrankIdentity_39 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have hJ0Impl : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) hFinrankEqFinrankPos_4.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) hFinrankEqFinrankPos_4.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hLogHeightIdentity_8 : 0 ≤ logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L' :=
    div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hbound : ((K.bound N d n : ℕ) : ℝ) =
      (K.systemInProof_4 (N + d) n (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n) : ℝ) +
        N * (N * (K.sizeMvPolynomial N d n : ℝ) + K.naturalInProof_23 N) := by
    simp only [BoundedDegreeMulRightData.bound]; push_cast; ring
  have hC0Impl : (0 : ℝ) ≤ (K.systemInProof_4 (N + d) n (K.existsSubalgebraAlgebraicIndependent n) (K.mvPolynomialInProof_80 N d n) : ℝ) :=
    Nat.cast_nonneg _
  rw [mul_div_assoc, mul_div_assoc]
  by_cases hJImpl : logHeight t / finrank ℚ L ≤ K.sizeMvPolynomial N d n
  · have h1 := naturalInProof_84 𝒞 N hN L L' t y hrel
    rw [mul_div_assoc] at h1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hMulRight_7, -, -, -⟩ := id hN
    have hk₁ : (𝒞.k₁ : ℝ) ≤ N := by exact_mod_cast hMulRight_7
    have hCircleMapEqBy : (g : ℝ) ≤ N := by exact_mod_cast hCoeffLeN
    have h2 : (𝒞.k₁ : ℝ) * (logHeight t / finrank ℚ L) ≤ N * K.sizeMvPolynomial N d n :=
      mul_le_mul hk₁ hJImpl hJ0Impl (Nat.cast_nonneg _)
    have h3 : logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L' ≤
        N * K.sizeMvPolynomial N d n + K.naturalInProof_23 N := by linarith
    have h4 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) /
        finrank ℚ L') ≤ N * (N * K.sizeMvPolynomial N d n + K.naturalInProof_23 N) :=
      mul_le_mul hCircleMapEqBy h3 hLogHeightIdentity_8 (Nat.cast_nonneg _)
    have h5 : 0 ≤ (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) :=
      mul_nonneg (by positivity) hJ0Impl
    have h6Impl := mul_nonneg hg0 hdisc
    rw [hbound]
    linarith
  · push Not at hJImpl
    by_contra hContradiction
    push Not at hContradiction
    have h7 : (0 : ℝ) ≤ N * (N * (K.sizeMvPolynomial N d n : ℝ) + K.naturalInProof_23 N) := by positivity
    rw [hbound] at hContradiction
    exact finrankFinrankPos_26 K hJ₀ hgp hF hsplit hnfImpl hidImpl hnz hpts eqnCutSubIff hN hg hCoeffLeN heN isIntegralAdjoin_72 hsecImpl hp₀
      L L' hd t y hadj hrel hα ha₀ hJImpl (by linarith)

theorem hsizeHsplit : ComputableConditionCondition_19 := by
  intro hL hgp hsize hsplit hnorm hidImpl hnz hpts htow hgen hcone
  obtain ⟨J₀, hsuccInProof, hJ₀⟩ := hL
  obtain ⟨F, hFc, hF⟩ := hsize
  obtain ⟨a', p₀, hHnorm_9, hHnorm_7, hnfImpl⟩ := hnorm
  obtain ⟨a₁, C, hCpow, hCc, eqnCutSubIff⟩ := htow
  obtain ⟨subalgebraValuationSubring, hHcone_7, naturalInProof_84⟩ := hcone
  let K : BoundedDegreeMulRightData := ⟨a₁, C, a', p₀, F, J₀, subalgebraValuationSubring⟩
  refine ⟨K.bound, K.computableGtBound hCpow hCc hHnorm_9 hHnorm_7 hFc hsuccInProof hHcone_7, ?_⟩
  intro 𝒞 g e b N mulRightInProof_11 hN hg hCoeffLeN heN isIntegralAdjoin_72 hsecImpl d n hDifferentiableAtIdentity_4
  refine hgen 𝒞 g e d _ _ ?_
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  exact logHeightBound_46 K hJ₀ hgp hF hsplit hnfImpl hidImpl hnz hpts eqnCutSubIff naturalInProof_84 hN hg hCoeffLeN heN isIntegralAdjoin_72 hsecImpl hDifferentiableAtIdentity_4
    L L' hd' t y hadj hrel hα ha₀

end Arithmetic.AbelianHeights
