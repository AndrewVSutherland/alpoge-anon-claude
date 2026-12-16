import P.PureShimuraVarieties.LieLattices.CoprimeLam
import P.PureShimuraVarieties.LieLattices.LieTop

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulFinTwoEtaFinTwoTheory
open Matrix Complex Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv subringInProof dNotMemAdjoin MatrixTranslateIsSymmPhaseCases TrdegOverCondition_2 natDegreeBound SingleSubmoduleSpanCoprimeData)

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {p n : ℕ} (v : MatrixSubmoduleArithmeticAction p)
def ValuationCondition (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = dNotMemAdjoin C v y ^ T.card) ∧
  ∀ i j (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (C.θ 3 y i / C.θ 3 y j - q) < ε
structure SubmoduleParSubalgebraMatrixBindData (r₀ : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) (γ : ℕ → FlipCondition D.n ℤ) (c E e : ℕ) (x : MatrixMvPolynomialCondition D.n ℝ) (w : ℕ → memPts D.n) (𝔱 : CoeffConstantZeroCondition D.n)
    (δ₀ δ : FlipCondition D.n ℚ) : Prop where
  tor : D.IntegralIdentityLogCondition 𝔱 x ∧ (∀ b, b ∈ 𝔱 ↔ ∀ a ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, MvPolynomialIsHomogeneousCondition_2 N δ₀
  sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
  zModIdentity : ∀ M, subringInProof p M → w M ∈ D.subMembership 3 ∧ ∀ M', subringInProof p M' → M ∣ M' → expSym M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, MvPolynomialIsHomogeneousCondition_2 N δ) ∧ MvPolynomialIsHomogeneousCondition_2 (p ^ E) (δ ^ e) ∧
    IsIntegral ℤ ((p : ℚ) ^ c • δ) ∧ ∀ M, subringInProof p M → Eqv p M (isAlgebraicIff (w M).1 * δ ^ e) (isAlgebraicIff (γ M ^ (c * e) * (w M).1))
  one : ∀ j : ℕ, ∃ (d : ℕ) (A : FlipCondition D.n ℤ), d.Coprime (3 * r₀) ∧ let M := (3 * r₀) ^ (j + 1)
    (d : ℚ) • (isAlgebraicIff (w M).1 * δ - isAlgebraicIff (γ M ^ c * (w M).1)) = (M : ℚ) • isAlgebraicIff A
  step : ∀ M, subringInProof p M → MatrixTranslateIsSymmPhaseCases C v E M y (arithmeticAction (w M) x) ∧ MatrixTranslateIsSymmPhaseCases C v E M (arithmeticAction (w M) x) y
  fix : ∀ M, subringInProof p M → ∀ a, zeroLocusGt a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
section
variable (D : Dt) (r₀ : ℕ) [Fact r₀.Prime]
def Zd (h : MatrixMvPolynomialCondition D.n ℚ_[r₀]) : Prop :=
  ∃ s : Finset ℤ, Polynomial.aeval (ad D.L ℚ_[r₀] h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def ContainsSpecialLinearImpl (U₀ : CoeffConstantZeroCondition D.n) : Prop := ∀ a : MatrixMvPolynomialCondition D.n ℚ_[r₀], (minpoly ℚ_[r₀] (ad D.L ℚ_[r₀] a)).Separable →
  (∀ x ∈ U₀, ad D.L ℚ_[r₀] a *ᵥ (fun i => (x i : ℚ_[r₀])) ∈
    Submodule.span ℚ_[r₀] ((fun (x : MatrixMvPolynomialCondition D.n ℚ) i => (x i : ℚ_[r₀])) '' (U₀ : Set (MatrixMvPolynomialCondition D.n ℚ)))) →
  ∃ h h', Zd D r₀ h ∧ Zd D r₀ h' ∧ ad D.L ℚ_[r₀] h *ᵥ a = 0 ∧
    (∀ b b', ad D.L ℚ_[r₀] h *ᵥ b = 0 → ad D.L ℚ_[r₀] h *ᵥ b' = 0 → ad D.L ℚ_[r₀] b *ᵥ b' = 0) ∧
    ∀ b, ad D.L ℚ_[r₀] a *ᵥ b = 0 ↔ ad D.L ℚ_[r₀] h' *ᵥ b = 0
def subringInProof_5 (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ U₀, D.IntegralIdentityLogCondition U₀ y ∧ ContainsSpecialLinearImpl D r₀ U₀
end
def TopPrimeCondition : Prop := ∀ D U₀, Top.SubmoduleForAllDataCondition D U₀ → ∃ (r₀ : ℕ) (_ : Fact r₀.Prime), 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → subringInProof_5 D r₀ y
def CoeffEvalCondition (r₀ : ℕ) (γ : ℕ → FlipCondition D.n ℤ) (t : MatrixMvPolynomialCondition D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : MatrixMvPolynomialCondition D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ a - a) i ∧
    (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ b - b) i) → ∀ i, (r₀ : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def TopPrimeCondition_2 (S : EvenAevalIdentityValuationData) : Prop := ∀ (D : Dt) σ y u U, (S.C D).SrcTgtCoreConditionToRData σ y y u → D.IntegralIdentityLogCondition U y → SupportMonomialCondition u U U
def PrimeTopCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : MatrixSubmoduleArithmeticAction p) y γ, subringInProof_5 D r₀ y → expSym r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → ValuationCondition (S.C D) v y → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ TrdegOverCondition_2 p (p ^ c') γ w δ
def BoxSubmoduleCondition (S : EvenAevalIdentityValuationData) : Prop := NumberFieldDifferentiableOnCondition → ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), subringInProof_5 D r₀ y → (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → D.IntegralIdentityLogCondition U y → D.MatrixSubmoduleCondition U B →
  (∀ i, |t i| ≤ B) → zeroLocusGt t ∈ U → (∀ a ∈ U, ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p) γ, ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ → expSym r₀ (γ r₀) 1 → CoeffEvalCondition r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        SubgroupZModCondition.Sub p E U t y x γ w 𝔱
def SubalgebraSubmoduleCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D y k, (S.C D).subalgebraInProof k y → ∀ l (v : MatrixSubmoduleArithmeticAction l), ∃ (s : ℕ) (Z : Fin s → MatrixMvPolynomialCondition D.n ℂ) (g : FlipCondition D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 (D.subDep y) : Set (MatrixMvPolynomialCondition D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : FlipCondition D.n ℚ) (Q : MvPolynomial (Fin D.n × Fin D.n) ℂ),
    (∀ a, A *ᵥ a ∈ Submodule.span ℚ {b | ∃ x ∈ D.subDep y, ∃ x' ∈ D.subDep y, b = ad D.L ℚ x *ᵥ x'}) →
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).SrcTgtCoreConditionToRData σ y y u → Filter.Tendsto (fun j => v.ν (MvPolynomial.eval
      (fun i => ((isAlgebraicIff (u (l ^ j)) * A) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i =>
      (g * (1 + (z - 1) • D.natDegreeNeEval_2 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * A.map (Rat.cast : ℚ → ℂ)) i.1 i.2) Q = 0

variable {l : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (Ψ : Set (Fin l → ℤ)) {R : Type} [CommRing R]
def intermediateFieldInProof_13 (A : Subring R) : Submonoid (FlipCondition n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧
  u⁻¹.1 ∈ A ∧ g = H.finrankEqSubmodule lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def AddMonoidAlgebraCondition (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : FlipCondition n R) : Prop :=
  ∃ k ∈ intermediateFieldInProof_13 H Ψ A, ∃ k' ∈ intermediateFieldInProof_13 H Ψ A, b = k * H.finrankEqSubmodule μ ϖ * k'
def intermediateFieldInProof_12 (A : Subring R) (ϖ : Rˣ) (lam : Fin l → ℤ) (k : FlipCondition n R) : Prop :=
  k ∈ intermediateFieldInProof_13 H Ψ A ∧ H.finrankEqSubmodule (-lam) ϖ * k * H.finrankEqSubmodule lam ϖ ∈ intermediateFieldInProof_13 H Ψ A
def Loc (Q : ∀ {n l : ℕ} (_ : SingleSubmoduleSpanCoprimeData n l) (_ : Set (Fin l → ℤ)) (_ : ℕ) (F : Type) [Field F], ValuationSubring F → Fˣ → Prop) :
    Prop := ∀ n l (H : SingleSubmoduleSpanCoprimeData n l) (Ψ : AddSubgroup (Fin l → ℤ)),
  (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨ H.wt i = 0) → (isKillingDistinct H.L ℚ).det ≠ 0 →
  (∀ f : Fin n → ℤ, (∀ i j k, H.L.c i k j ≠ 0 → f k = f i + f j) → ∃ lam, ∀ i, f i = H.wt i ⬝ᵥ lam) →
  ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
    IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
    Q H Ψ c F O ϖ
def DifferentiableAnalyticAtCondition : Prop := Loc fun H Ψ _ _ _ O ϖ => ∀ μ lam b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AddMonoidAlgebraCondition H Ψ O.toSubring μ ϖ b →
  AddMonoidAlgebraCondition H Ψ O.toSubring μ ϖ (H.finrankEqSubmodule (-lam) ϖ * b * H.finrankEqSubmodule lam ϖ) → ∃ μ' k₀ k k',
    (∃ w ∈ intermediateFieldInProof_13 H Ψ O.toSubring, ∀ u, w * H.finrankEqSubmodule μ u = H.finrankEqSubmodule μ' u * w) ∧ intermediateFieldInProof_12 H Ψ O.toSubring ϖ lam k₀ ∧
    intermediateFieldInProof_12 H Ψ O.toSubring ϖ (lam + μ') k ∧ intermediateFieldInProof_12 H Ψ O.toSubring ϖ lam k' ∧ b = k₀ * k * H.finrankEqSubmodule μ' ϖ * k'
def SubalgebraForAllDataCondition : Prop := Loc fun H Ψ c F _ O ϖ => ∀ lam k, intermediateFieldInProof_12 H Ψ O.toSubring ϖ lam k → ∃ B : FlipCondition _ (Polynomial F),
  (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ (B.map (Polynomial.eval 1)).IsDiag ∧
    intermediateFieldInProof_12 H Ψ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) lam B
def PrimeSubgroupCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ G : Subgroup (GL (Fin 2) (ZMod p)),
  (∀ g : GL (Fin 2) (ZMod p), g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : ZMod p, (h.1 - a • (1 : FlipCondition 2 (ZMod p))).det ≠ 0) → G = ⊤

end PureShimura.MulFinTwoEtaFinTwoTheory
