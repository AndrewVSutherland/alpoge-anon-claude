import P.PureShimuraVarieties.LieLattices.UY

set_option autoImplicit false
noncomputable section
namespace PureShimura.SubgroupZModCondition
open Matrix Complex Dt

structure MatrixSubmoduleArithmeticAction (p : ℕ) where
  ν : AbsoluteValue ℂ ℝ
  σ : ℂ ≃+* ℂ
  sumLeMul : IsNonarchimedean ν
  hp : p.Prime ∧ ν p = (p : ℝ)⁻¹
  fr : ∀ a, ν (σ a) = ν a ∧ (ν a ≤ 1 → ν (σ a - a ^ p) < 1)
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {p n : ℕ} (v : MatrixSubmoduleArithmeticAction p)
def matrixInProof_4 (α : FlipCondition n ℚ) : FlipCondition n ℝ := α.map Rat.cast
def isAlgebraicIff (A : FlipCondition n ℤ) : FlipCondition n ℚ := A.map Int.cast
def MvPolynomialIsHomogeneousCondition_2 (N : ℕ) (α : FlipCondition n ℚ) : Prop := 0 < N ∧ α.det ≠ 0 ∧ ∃ A B, isAlgebraicIff A = (N : ℚ) • α ∧ isAlgebraicIff B = (N : ℚ) • α⁻¹
def Eqv (p M : ℕ) (α β : FlipCondition n ℚ) : Prop := ∃ (j : ℕ) (A : FlipCondition n ℤ), (p : ℚ) ^ j • (α - β) = (M : ℚ) • isAlgebraicIff A
def subringInProof (p M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M.Coprime p
def dNotMemAdjoin (y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := ⨆ i, v.ν (C.θ 3 y i)
def ValuationCondition (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = dNotMemAdjoin C v y ^ T.card) ∧
  ∀ τ : ℂ ≃+* ℂ, (∀ a, v.ν (τ a) = v.ν a) → ∀ i j, τ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j
def SubfieldWittVectorCondition (M κ : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := f ∈ D.castGtDet ∧ (∀ y ∈ D.X, v.ν (f y) ≤ dNotMemAdjoin C v y ^ κ) ∧
  ∀ γ ∈ D.subMembership M, ∀ y ∈ D.X, ∀ s : ℂ, C.θ 3 (arithmeticAction γ y) = s • C.θ 3 y → f (arithmeticAction γ y) = s ^ κ * f y
def ValuationLamCondition (D : Dt) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (m : ℕ) : Prop :=
  Asymptotics.IsBigO (nhdsWithin y D.X) f fun x => ‖x - y‖ ^ m
def MatrixTranslateIsSymmPhaseCases (E M : ℕ) (y₀ y₁ : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ κ m f, SubfieldWittVectorCondition C v M κ f → ValuationLamCondition D f y₀ m → ∃ (α : FlipCondition D.n ℚ) (j : ℕ),
  D.Hom D α ∧ p ^ j ≤ E ∧ MvPolynomialIsHomogeneousCondition_2 (p ^ j) α ∧ Eqv p M α 1 ∧
    v.ν (f (matrixInProof_4 α *ᵥ y₁)) ≤ dNotMemAdjoin C v (matrixInProof_4 α *ᵥ y₁) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E)
structure SubmoduleParSubalgebraMatrixBindData (y : MatrixMvPolynomialCondition D.n ℝ) (γ : ℕ → FlipCondition D.n ℤ) (c E e : ℕ) (x : MatrixMvPolynomialCondition D.n ℝ) (w : ℕ → memPts D.n) (𝔱 : CoeffConstantZeroCondition D.n)
    (δ₀ δ : FlipCondition D.n ℚ) : Prop where
  tor : D.IntegralIdentityLogCondition 𝔱 x ∧ (∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, MvPolynomialIsHomogeneousCondition_2 N δ₀
  zModIdentity : ∀ M, subringInProof p M → w M ∈ D.subMembership 3 ∧ ∀ M', subringInProof p M' → M ∣ M' → expSym M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, MvPolynomialIsHomogeneousCondition_2 N δ) ∧ MvPolynomialIsHomogeneousCondition_2 (p ^ E) (δ ^ e) ∧
    ∀ M, subringInProof p M → Eqv p M (isAlgebraicIff (w M).1 * δ ^ e) (isAlgebraicIff (γ M ^ (c * e) * (w M).1))
  step : ∀ M, subringInProof p M → MatrixTranslateIsSymmPhaseCases C v E M y (arithmeticAction (w M) x) ∧ MatrixTranslateIsSymmPhaseCases C v E M (arithmeticAction (w M) x) y
  fix : ∀ M, subringInProof p M → ∀ a, zeroLocusGt a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
def Sub (p E : ℕ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y x : MatrixMvPolynomialCondition D.n ℝ) (γ : ℕ → FlipCondition D.n ℤ) (w : ℕ → memPts D.n) (𝔱 : CoeffConstantZeroCondition D.n) : Prop :=
  x ∈ D.submoduleSubmodule U y ∧ 𝔱 ≤ U ∧ (∀ M, subringInProof p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, isAlgebraicIff (w M).1 *ᵥ a ∈ U) ∧
  ∀ (N : ℕ) (g : FlipCondition D.n ℚ), subringInProof p N → D.Hom D g → g *ᵥ zeroLocusGt t = zeroLocusGt t → MvPolynomialIsHomogeneousCondition_2 N g → (∃ A, isAlgebraicIff (γ (N ^ 2)) * g = g * isAlgebraicIff A) →
    Set.encard {Λ : Set (FlipCondition D.n ℚ) | ∃ (s : FlipCondition D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ MvPolynomialIsHomogeneousCondition_2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : FlipCondition D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * isAlgebraicIff (w (N ^ 2))⁻¹.1 * g * isAlgebraicIff A}} ≤ E
def CoeffEvalCondition (γ : ℕ → FlipCondition D.n ℤ) (t : MatrixMvPolynomialCondition D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : MatrixMvPolynomialCondition D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ a - a) i ∧ (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ b - b) i) →
    ∀ i, (3 : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def TrdegOverCondition_2 (p E : ℕ) (γ : ℕ → FlipCondition D.n ℤ) (w : ℕ → memPts D.n) (δ : FlipCondition D.n ℚ) : Prop :=
  (NumberFieldDifferentiableOnCondition → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, MvPolynomialIsHomogeneousCondition_2 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧
  ∀ (N : ℕ) (g : FlipCondition D.n ℚ), subringInProof p N → D.Hom D g → MvPolynomialIsHomogeneousCondition_2 N g → (∃ A, isAlgebraicIff (γ (N ^ 2)) * g = g * isAlgebraicIff A) →
    Set.encard {Λ : Set (FlipCondition D.n ℚ) | ∃ s ∈ Algebra.adjoin ℚ {δ}, ∃ d : ℕ, D.Hom D s ∧ d.Coprime N ∧ MvPolynomialIsHomogeneousCondition_2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : FlipCondition D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * isAlgebraicIff (w (N ^ 2))⁻¹.1 * g * isAlgebraicIff A}} ≤ E
def natDegreeBound (c p : ℕ) : ℕ := c * p ^ c * ∏ i ∈ Finset.Icc 1 c, (p ^ i - 1) ^ c
def PrimeTopCondition (P : Dt → Prop) (S : EvenAevalIdentityValuationData) : Prop := ∀ D, P D → ∃ (c : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : MatrixSubmoduleArithmeticAction p) y γ, c < p → v.σ ζ = ζ → ValuationCondition (S.C D) v y → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ TrdegOverCondition_2 p (p ^ c) γ w δ
def BoxSubmoduleCondition (P : Dt → Prop) (S : EvenAevalIdentityValuationData) : Prop := NumberFieldDifferentiableOnCondition → ∀ D, P D → ∃ c : ℕ, 0 < c ∧ ∀ y k η U (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), (S.C D).subalgebraInProof k y →
  (S.C D).DerivationMvPolynomialCondition k y η → D.IntegralIdentityLogCondition U y → D.MatrixSubmoduleCondition U B → (∀ i, |t i| ≤ B) → zeroLocusGt t ∈ U → (∀ a ∈ U, ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c ∧ Module.finrank ℚ k₁ ≤ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p) γ, ¬ p ∣ r → (∀ a ∈ k ⊔ k₁, v.σ a = a) → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ → CoeffEvalCondition γ t →
      ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ (E : ℝ) ≤ (X + p) ^ c ∧ Sub p E U t y x γ w 𝔱
def SubalgebraSubmoduleCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D y k, (S.C D).subalgebraInProof k y → ∀ l (v : MatrixSubmoduleArithmeticAction l), ∃ (s : ℕ) (Z : Fin s → MatrixMvPolynomialCondition D.n ℂ) (g : FlipCondition D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 (D.subDep y) : Set (MatrixMvPolynomialCondition D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ,
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).SrcTgtCoreConditionToRData σ y y u → Filter.Tendsto
      (fun j => v.ν (MvPolynomial.eval (fun i => (u (l ^ j) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => (g * (1 + (z - 1) • D.natDegreeNeEval_2 y + (z⁻¹ - 1) • D.pm y) * g⁻¹) i.1 i.2) Q = 0

structure SingleSubmoduleSpanCoprimeData (n l : ℕ) where
  L : LieLattice n
  wt : Fin n → Fin l → ℤ
  grImpl : ∀ i j k, L.c i k j ≠ 0 → wt k = wt i + wt j
  one : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  isCartanSubalgebraInProof : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)}
variable {l : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) {R : Type} [CommRing R]
def SingleSubmoduleSpanCoprimeData.finrankEqSubmodule (lam : Fin l → ℤ) (ϖ : Rˣ) : FlipCondition n R := diagonal fun i => ((ϖ ^ (H.wt i ⬝ᵥ lam) : Rˣ) : R)
def SingleSubmoduleSpanCoprimeData.K (A : Subring R) : Submonoid (FlipCondition n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧
  g = H.finrankEqSubmodule lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def SingleSubmoduleSpanCoprimeData.AddMonoidAlgebraCondition (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : FlipCondition n R) : Prop :=
  ∃ k ∈ H.K A, ∃ k' ∈ H.K A, b = k * H.finrankEqSubmodule μ ϖ * k'
def MvPolynomialSubgroupCondition_8 : Prop := ∀ n l (H : SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ), (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨
    H.wt i = 0) → (isKillingDistinct H.L ℚ).det ≠ 0 → ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
  IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
  ∀ lam b, H.AddMonoidAlgebraCondition O.toSubring μ ϖ b → H.AddMonoidAlgebraCondition O.toSubring μ ϖ (H.finrankEqSubmodule (-lam) ϖ * b * H.finrankEqSubmodule lam ϖ) →
    ∃ B : FlipCondition n (Polynomial F), (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = b ∧
      (B.map (Polynomial.eval 1)).IsDiag ∧ let A := (Polynomial.mapRingHom O.subtype).range
      let π := Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ
      H.AddMonoidAlgebraCondition A μ π B ∧ H.AddMonoidAlgebraCondition A μ π (H.finrankEqSubmodule (-lam) π * B * H.finrankEqSubmodule lam π)

end PureShimura.SubgroupZModCondition
