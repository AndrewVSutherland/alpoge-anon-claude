import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.SiegelModularVarieties.TangentSpaceHeights.LieLeNorm
import P.SiegelModularVarieties.TangentSpaceHeights.NoneLogHeight
import P.SiegelModularVarieties.TangentSpaceHeights.ForallMemUnionOptionIffTranscendental
set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.H
open Matrix Complex SiegelModularVarieties OptimalSubvarieties Filter Topology
open MvPolynomial (aeval pderiv X rename)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht logDiscr_2 submoduleInProof_3 rtImpl MvPolynomialAevalCondition matrixInProof_2 MetricBallCondition_4 DimFinrankCondition tendstoGtAtTop_2 derivLogDeriv hasDerivAtGtEval)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open OptimalSubvarieties.ThetaGaloisOrbits.K (factorialContainsSpecialLinear sumIdentity_5 arithmeticEqMvPolynomial primeInProof)

def MatrixPosDefCondition_4 {σ : Type} (N : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  ∃ P : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f ∧ IntegralClosureBounds.submoduleInProof_10 P N (4 ^ N)
section
variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]
def subalgebraInProof_9 (N : ℕ) (x : ι → K) : Set (MvPolynomial ι ℚ) := {f | MatrixPosDefCondition_4 N f ∧ aeval x f = 0}
def natDegreeBound (y v : ι → K) (f : MvPolynomial ι ℚ) : K := ∑ l, v l * aeval y (pderiv l f)
def subalgebraPowerSeries (𝓡 : Set (MvPolynomial ι ℚ)) (c : Finset ι) (y : ι → K) : Submodule K (ι → K) where
  carrier := {v | (∀ i ∈ c, v i = 0) ∧ ∀ f ∈ 𝓡, natDegreeBound y v f = 0}
  add_mem' a b := ⟨fun i h => by rw [Pi.add_apply, a.1 i h, b.1 i h, add_zero], fun f h => by
    rw [← add_zero (0 : K)]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (a.2 f h) (b.2 f h))
    simp only [natDegreeBound, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun f _ => by simp [natDegreeBound]⟩
  smul_mem' r v a := ⟨fun i h => by rw [Pi.smul_apply, a.1 i h, smul_zero], fun f h => by
    rw [← mul_zero r, ← a.2 f h]
    simp only [natDegreeBound, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
abbrev submoduleInProof_47 (N : ℕ) (x : ι → K) (c : Finset ι) : Submodule K (ι → K) := subalgebraPowerSeries (subalgebraInProof_9 N x) c x
structure AlgebraicNumbersMatrixIntermediate (x : ι → K) (c b : Finset ι) (σ Z : ℕ) (I : Finset ι) (p : ι → MvPolynomial (Option I) ℤ) : Prop where
  ind : IntegralClosureBounds.Indep (fun i : I => x i) Z
  sz : ∀ j, IntegralClosureBounds.submoduleInProof_10 (p j) σ (2 ^ σ)
  root : ∀ j, aeval (fun o : Option I => o.elim (x j) fun i => x i) (p j) = 0 ∧
    aeval (fun o : Option I => o.elim (x j) fun i => x i) (pderiv none (p j)) ≠ 0
  bas : ∀ i : I, p i = X none - X (some i)
  flag : ∀ j (i : I), (j ∈ c ∧ i.1 ∉ c) ∨ (j ∈ b ∧ i.1 ∉ b) → pderiv (some i) (p j) = 0
end
section
variable {ι : Type} [Fintype ι] {k : snocLast}
def comapIdentity (x : ι → k) : ι → ℂ := fun i => x i
def AnalyticAtComapIdentityCondition (N : ℕ) (x : ι → k) (c : Finset ι) (v : ι → k) : Prop := ∃ y : ℂ → ι → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = comapIdentity x ∧
  HasDerivAt y (comapIdentity v) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i ∈ c, y s i = x i) ∧ ∀ f ∈ subalgebraInProof_9 N x, aeval (y s) f = 0
def AnalyticAtInjectiveCondition_2 (N : ℕ) (x : ι → k) (c : Finset ι) : Prop := (∀ v ∈ submoduleInProof_47 N x c, AnalyticAtComapIdentityCondition N x c v) ∧ ∃ 𝓕 : Filter (ι → ℂ),
  pure (comapIdentity x) ≤ 𝓕 ∧ 𝓕 ≤ 𝓝 (comapIdentity x) ∧ (∀ᶠ y in 𝓕, (∀ f ∈ subalgebraInProof_9 N x, aeval y f = 0) ∧
    Module.finrank k (submoduleInProof_47 N x c) ≤ Module.finrank ℂ (subalgebraPowerSeries (subalgebraInProof_9 N x) c y)) ∧
  ∀ f : MvPolynomial ι ℚ, (∀ᶠ y in 𝓕, aeval y f = 0) → ∀ᶠ y in 𝓕, ∀ v ∈ subalgebraPowerSeries (subalgebraInProof_9 N x) c y, natDegreeBound y v f = 0
variable [NumberField k]
def mvPowerSeriesDvdDiagonal (x : ι → k) (c : Finset ι) : ℝ := ∑ i ∈ c, decreasingByInProof (x i)
def FinrankAbsoluteValueCondition (N : ℕ) (x : ι → k) (c : Finset ι) (supportLeLog : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop :=
  ∀ (ν τ : Type) [Fintype ν] [Fintype τ] (ρ a n : ℕ) (m : ν → ι) (d : Fin ρ → ι → k) (logLeNatAbs : ν → Bool) (t : τ → k) (y y' : k),
    0 < a → ρ = Module.finrank k (submoduleInProof_47 N x c) → (∀ i, d i ∈ submoduleInProof_47 N x c) → y' ≠ 0 →
    (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, logLeNatAbs j = true → x (m j) ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ supportLeLog O → v (x (m j)) = 1) ∧ ∀ E R, submoduleInProof_103 v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
        IntermediateFieldBaseSubmoduleSum v (castHomEqIffEq logLeNatAbs (x ∘ m) fun i j => d i (m j)) (maxAbsoluteValue v logLeNatAbs (x ∘ m)) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) →
      decreasingByInProof (y / y') ≤ a * Y + n * (ht t + 1)
structure TwoFamGenSymData (N : ℕ) (x : ι → k) (c : Finset ι) (supportLeLog : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop where
  contDiffAtInProof_2 : AnalyticAtInjectiveCondition_2 N x c
  fr : FinrankAbsoluteValueCondition N x c supportLeLog Y
  zero : submoduleInProof_47 N x c = ⊥ → ht x ≤ iteratedTower 5 N * Y
end
structure PosIioData (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  mapDomainEqDegree : ∀ X, iteratedTower 9 X ≤ G X
def MvPolynomialContainsSpecialLinear_2 (G : ℕ → ℕ) : Prop := ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Z : ℕ), ContainsSpecialLinearImpl Z → Fintype.card (σ ⊕ ν) ≤ Z → (∀ i, IntegralClosureBounds.submoduleInProof_10 (ρ i) Z (2 ^ Z)) →
  ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), factorialContainsSpecialLinear ρ x v → IntegralClosureBounds.Indep (x ∘ .inl) (G Z) →
    ∀ (a : NumberField.InfinitePlace F → σ → (σ ⊕ ν) × Fin 3) (b : NumberField.FinitePlace F → σ → (σ ⊕ ν) × Fin 3),
      (∀ w, arithmeticEqMvPolynomial x v (a w) ≠ 0) → (∀ w, arithmeticEqMvPolynomial x v (b w) ≠ 0) →
      sumIdentity_5 (arithmeticEqMvPolynomial x v) (fun I s => primeInProof (x (I s).1) (I s).2) a b ≤ (∑ l, Height.logHeight₁ (x l)) / Z + Module.finrank ℚ F *
        (G Z * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + Module.finrank ℚ F))

def ContainsSpecialLinearAevalIdentity_2 : Prop := ∀ (σ : Type) (a b : ℕ) (f f' : MvPolynomial σ ℚ), (MatrixPosDefCondition_4 a f → a ≤ b → MatrixPosDefCondition_4 b f) ∧
  (MatrixPosDefCondition_4 a f → MatrixPosDefCondition_4 b f' → MatrixPosDefCondition_4 (a + b) (f * f')) ∧ (MatrixPosDefCondition_4 a f → MatrixPosDefCondition_4 a f' → MatrixPosDefCondition_4 (a + 1) (f + f') ∧ MatrixPosDefCondition_4 (a + 1) (f - f')) ∧
  (∀ i, MatrixPosDefCondition_4 1 (X i : MvPolynomial σ ℚ) ∧ (MatrixPosDefCondition_4 a f → MatrixPosDefCondition_4 (2 * a) (pderiv i f))) ∧
  (∀ n : ℤ, n.natAbs ≤ a → MatrixPosDefCondition_4 a (n : MvPolynomial σ ℚ)) ∧ MatrixPosDefCondition_4 1 (MvPolynomial.C 2⁻¹ : MvPolynomial σ ℚ) ∧
  (∀ (τ : Type) (e : σ → τ), MatrixPosDefCondition_4 a f → MatrixPosDefCondition_4 a (rename e f)) ∧
  (∀ (κ : Type) (t : Finset κ) (F : κ → MvPolynomial σ ℚ), (∀ i ∈ t, MatrixPosDefCondition_4 a (F i)) → MatrixPosDefCondition_4 (a + t.card) (∑ i ∈ t, F i) ∧
    MatrixPosDefCondition_4 (a * t.card) (∏ i ∈ t, F i)) ∧
  ∀ P : MvPolynomial σ ℤ, IntegralClosureBounds.submoduleInProof_10 P a (2 ^ a) → MatrixPosDefCondition_4 a (MvPolynomial.map (Int.castRingHom ℚ) P)
def SubmoduleNatAbsCondition : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (k : snocLast) (x : ι → k) (x' : ι' → k) (c : Finset ι) (c' : Finset ι')
  (N N' : ℕ), (∀ v, AnalyticAtComapIdentityCondition N x c v → v ∈ submoduleInProof_47 N x c) ∧
  (∀ (κ : Type) [Fintype κ] (m : κ → ι) (n : κ → ℤ), ∑ i, (n i).natAbs < N → (∀ i, x (m i) ≠ 0) → ∏ i, x (m i) ^ n i = 1 →
    ∀ v ∈ submoduleInProof_47 N x c, ∑ i, n i * ((x (m i))⁻¹ * v (m i)) = 0) ∧
  ∀ e : ι → ι', x' ∘ e = x → (∀ i ∈ c, e i ∈ c') → N ≤ N' → (∀ v ∈ submoduleInProof_47 N' x' c', v ∘ e ∈ submoduleInProof_47 N x c) ∧
    (∀ v, AnalyticAtComapIdentityCondition N' x' c' v → AnalyticAtComapIdentityCondition N x c (v ∘ e)) ∧ ∀ e' : ι → ι', x' ∘ e' ∈ submoduleInProof_47 N x c → 2 * N + 1 + Fintype.card ι ≤ N' →
      ∀ v ∈ submoduleInProof_47 N' x' c', v ∘ e = 0 → v ∘ e' ∈ submoduleInProof_47 N x c
def TotalDegreeIdealCondition : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (x : ι → K) (c b : Finset ι) (f : ℕ → ℕ) (s : ℕ),
  ContainsSpecialLinearImpl s → c ⊆ b → (∀ n, iteratedTower 3 n ≤ f n) → ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, AlgebraicNumbersMatrixIntermediate x c b (iteratedTower 1 (f^[i] s)) (f^[i + 1] s) I p
def OrderIntermediateFieldCondition : Prop := ∀ (ι : Type) [Fintype ι] (k : snocLast) (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinearImpl σ → Fintype.card ι ≤ σ →
  iteratedTower 6 σ ≤ Z → AlgebraicNumbersMatrixIntermediate x c b σ Z I p → ∃ η : (I → ℂ) → ι → ℂ, AnalyticAt ℂ η (fun i => x i) ∧ η (fun i => x i) = comapIdentity x ∧
    ∀ᶠ t in 𝓝 fun i : I => (x i : ℂ), (∀ i : I, η t i = t i) ∧ ∀ f ∈ subalgebraInProof_9 σ x, aeval (η t) f = 0
def SmoothAdjoinCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : snocLast) (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinearImpl σ →
  Fintype.card ι ≤ σ → iteratedTower 6 σ ≤ Z → AlgebraicNumbersMatrixIntermediate x c b σ Z I p → AnalyticAtInjectiveCondition_2 σ x c ∧ Module.finrank k (submoduleInProof_47 σ x c) = (I \ c).card ∧
    (∀ v ∈ submoduleInProof_47 σ x ∅, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ a ∈ I, ∃ v ∈ submoduleInProof_47 σ x ∅, (∀ i ∈ I, v i = if i = a then 1 else 0) ∧
      (a ∉ c → ∀ i ∈ c, v i = 0) ∧ (a ∉ b → ∀ i ∈ b, v i = 0)
def NumberFieldContainsSpecialLinear : Prop := ∀ (ι : Type) [Fintype ι] (k : snocLast) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinearImpl σ →
  Fintype.card ι ≤ σ → AlgebraicNumbersMatrixIntermediate x c b σ Z I p → ht x ≤ iteratedTower 4 σ * (mvPowerSeriesDvdDiagonal x I + 1)
def AevalNumberFieldCondition : Prop := ∀ G, PosIioData G → MvPolynomialContainsSpecialLinear_2 G → ∀ (ι : Type) [Fintype ι] (k : snocLast) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p supportLeLog
  (t : ℝ), ContainsSpecialLinearImpl σ → 2 * Fintype.card ι ≤ σ → σ ≤ Z → AlgebraicNumbersMatrixIntermediate x c b σ (G Z) I p → submoduleInProof_3 k supportLeLog t →
    FinrankAbsoluteValueCondition σ x c supportLeLog (2 * ht x / Z + G Z * (logDiscr_2 k + Module.finrank ℚ k) + t + 2 * mvPowerSeriesDvdDiagonal x c + σ)
def IsAlgClosedCardCondition_2 : Prop := ∀ G, PosIioData G → MvPolynomialContainsSpecialLinear_2 G → ∀ (ι : Type) [Fintype ι] (k : snocLast) [NumberField k] (x : ι → k) (c b : Finset ι)
  (s n K : ℕ) supportLeLog (t h : ℝ), ContainsSpecialLinearImpl s → Fintype.card ι ≤ n → n ≤ s → c ⊆ b → submoduleInProof_3 k supportLeLog t → mvPowerSeriesDvdDiagonal x b ≤ h + mvPowerSeriesDvdDiagonal x c →
  (∀ v ∈ submoduleInProof_47 s x c, (∀ i ∈ b, v i = 0) → v = 0) →
  (∀ σ (Y : ℝ), s ≤ σ → mvPowerSeriesDvdDiagonal x c + (logDiscr_2 k + t + Module.finrank ℚ k) ≤ Y → TwoFamGenSymData σ x c supportLeLog Y → h ≤ G^[K] σ * Y) →
    h ≤ G^[(K + 7) * (2 ^ n + 1)] s * (mvPowerSeriesDvdDiagonal x c + (logDiscr_2 k + t + Module.finrank ℚ k))
def ContainsSpecialLinearNcardCondition : Prop := ∀ (ι ι' ν : Type) [Fintype ι] [Fintype ι'] [Fintype ν] (k : snocLast) (x : ι → k) (x' : ι' → k) (c : Finset ι)
  (c' : Finset ι') (N N' : ℕ) (e e' : ι → ι') (m : ν → ι') (𝒟 : ν → MvPolynomial ν ℚ), AnalyticAtInjectiveCondition_2 N' x' c' → x' ∘ e = x →
  (∀ i ∈ c, e i ∈ c') → x' ∘ e' ∈ submoduleInProof_47 N x c → 2 * N + 2 + Fintype.card ι ≤ N' → (∀ v ∈ submoduleInProof_47 N' x' c', v ∘ e = 0 → v = 0) →
  Module.finrank k (submoduleInProof_47 N x c) ≤ Module.finrank k (submoduleInProof_47 N' x' c') →
  (∀ j, (m j ∈ c' ∧ 𝒟 j = 0) ∨ ∃ i, m j = e i ∧ MatrixPosDefCondition_4 N (𝒟 j) ∧ x' (e' i) = aeval (x' ∘ m) (𝒟 j)) →
  ∀ z : ℂ → ν → ℂ, z 0 = comapIdentity (x' ∘ m) → (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt z (fun j => aeval (z s) (𝒟 j)) s) →
    ∀ f ∈ subalgebraInProof_9 N (x' ∘ m), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (z s) f = 0
def CharZeroAbsoluteValueCondition_13 : Prop := ∀ (σ k : Type) [Fintype σ] [Field k] [CharZero k] (v : AbsoluteValue k ℝ) (E : ℝ) (N : ℕ) (x : σ → k) f,
  ContainsSpecialLinearImpl N → Fintype.card σ ≤ N → MatrixPosDefCondition_4 N f → submoduleInProof_103 v E → v 2⁻¹ ≤ E → (∀ i, v (x i) ≤ E) → v (aeval x f) ≤ E ^ iteratedTower 3 N
def ValuationSubringMvPolynomial_2 : Prop := ∀ (F : Type) [Field F] (S : Set F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ S) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ S) ∨ ∃ (Y : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * Y = 1 ∧ ∀ b j, (Matrix.of Ω * Y) b j ∈ S

def ContainsSpecialLinearSpanBound : Prop := ∀ g M R, 4 ∣ M → 0 < M → ContainsSpecialLinearImpl R → g ≤ R → M ≤ R → ∀ (Z : Set (toLexInProof g M)) (c₀ : toLexInProof g M),
  ∃ (𝒟 : toLexInProof g M → toLexInProof g M → toLexInProof g M → MvPolynomialMulIdentityCondition g M) (W : toLexInProof g M → MvPolynomialMulIdentityCondition g M), (∀ c, MatrixPosDefCondition_4 (iteratedTower 5 R) (W c) ∧ ∀ a b, MatrixPosDefCondition_4 (iteratedTower 5 R) (𝒟 c a b)) ∧
    ∀ τ ∈ pNeEval g, {c | spanBound M τ c = 0} = Z → c₀ ∉ Z → mvPolynomialWittVector_2 τ c₀ 𝒟 W
def ContainsSpecialLinearAbsoluteValue : Prop := ∀ g M R, 4 ∣ M → 0 < M → ContainsSpecialLinearImpl R → g ≤ R → M ≤ R → ∀ τ ∈ pNeEval g, ∀ (k : snocLast) (c₀ c₁ : toLexInProof g M)
  (z : Fin g → ℂ) (u x : toLexInProof g M → k) (v : AbsoluteValue k ℝ) (E : ℝ), ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → spanBound M τ c₀ ≠ 0 → tendstoGtAtTop_2 M τ c₁ z ≠ 0 →
  submoduleInProof_103 v E → v 2⁻¹ ≤ E → (∀ c, (u c : ℂ) = matrixIdentity_3 M c₀ τ c ∧ (x c : ℂ) = tendstoGtAtTop_2 M τ c z / tendstoGtAtTop_2 M τ c₁ z ∧ v (x c) ≤ 1 ∧
    v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) → ∃ A : toLexInProof g M → toLexInProof g M → k, (∀ b c, v (A b c) ≤ E ^ iteratedTower 5 R) ∧
      ∀ w b, derivLogDeriv M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * derivLogDeriv M τ c₁ z w c
def SubringNumberFieldCondition_7 : Prop := ∀ g M, subringInProof 7 g M → ∀ r R, repEqTop g r M R → ∀ T ∈ detEqUniv g r, ∀ (c₀ : Ox r → toLexInProof g M) (k : snocLast)
  (x v : Option (elimAddCases g r M) → k) (c : Finset (Option (elimAddCases g r M))), (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → (x none : ℂ) = ThetaGaloisOrbits.mvPolynomialInProof_7 M →
  (∀ p, (x (some p) : ℂ) = OptimalSubvarieties.co M T p / OptimalSubvarieties.co M T (p.1, c₀ p.1)) → none ∈ c → (∀ a, some (none, a) ∈ c) →
  AnalyticAtComapIdentityCondition (E 10 R) x c v → ∃ Δ : Pt (g + r), Δ.IsSymm ∧ rankLeMinpoly Δ = 0 ∧
    ∀ p, (v (some p) : ℂ) = derivLogDeriv M (rankLeMinpoly T) (c₀ p.1) (valueNonpos T p.1) (valueNonpos Δ p.1) p.2
def SubContainsSpecialLinearCondition : Prop := ∀ r R (𝔲 : OptimalSubvarieties.Sub r) (s : Finset (ThetaGaloisOrbits.PrimrecConstCondition r)), ContainsSpecialLinearImpl R → r ≤ R → SubmoduleSpanCondition 𝔲 R →
  Function.Bijective (fun (S : 𝔲) (m : s) => ThetaGaloisOrbits.idealSpan_2 S.1 m.1) → ∃ (n : ℤ) (e : ThetaGaloisOrbits.PrimrecConstCondition r → Ox r → ℤ), n ≠ 0 ∧ n.natAbs ≤ iteratedTower 5 R ∧
    (∀ μ, PpImpl 𝔲 (e μ) ∧ (∀ o, (e μ o).natAbs ≤ iteratedTower 5 R) ∧ ∀ μ' ∉ s, e μ (some μ') = if μ' = μ then n else 0) ∧
    ∀ χ, PpImpl 𝔲 χ → (∀ μ ∉ s, χ (some μ) = 0) → χ = 0
def SubContainsSpecialLinearCondition_2 : Prop := ∀ g r M (𝔲 : OptimalSubvarieties.Sub r) (D : distLeAdd g r M 𝔲) R, ContainsSpecialLinearImpl R → MatrixPosCardBitsData D R → ∀ μ (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ))
  (c₀ : Ox r → toLexInProof g M), MatrixAttributeFromColsData R 𝒢 → ∃ e : Fin D.n → Ox r → ℤ, (∀ i, PpImpl 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a, (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : Pt (g + r)) (S : Pt r),
      Δ.IsSymm → rankLeMinpoly Δ = 0 → S.IsSymm → MetricBallCondition_4 𝔲 (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) T →
      (∀ f ∈ subalgebraInProof_9 (iteratedTower 2 R) (Sum.elim a (genIdentity c₀ e T)), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (genIdentity c₀ e (constantCoeffEqAlgebraMap T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → Ox r → ℤ), (∀ χ, PpImpl 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), genIdentity c₀ e' (constantCoeffEqAlgebraMap T Δ S s) j = genIdentity c₀ e' T j
def SubringNumberFieldCondition_6 : Prop := ∀ g M, subringInProof 7 g M → ∀ R, repEqTop g 0 M R → ∀ τ ∈ pNeEval g, ∀ (k : snocLast) [NumberField k] (y : toLexInProof g M × toLexInProof g M → k),
  ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ c, (y c : ℂ) = rtImpl (spanBound M τ) c) → ht y ≤ E 20 R * (logDiscr_2 k + Module.finrank ℚ k)
def IdealValuationSubringCondition : Prop := SubringCondition_11 7 fun g r M 𝔲 D _ => ∀ T ∈ detEqUniv g r, ∀ (k : snocLast) (e : elimAddCases g r M → ℤ), ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k →
  (∀ i, rtImpl (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (ThetaGaloisOrbits.idealSpan_2 S) = 0) → ∏ j, OptimalSubvarieties.co M T j ^ e j ∈ k

end MixedSiegelBounds.H
