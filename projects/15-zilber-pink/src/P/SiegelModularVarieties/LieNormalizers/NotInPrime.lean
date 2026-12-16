import P.SiegelModularVarieties.LieNormalizers.Base
import P.SiegelModularVarieties.LieNormalizers.Closed

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev snocLast := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := Pt g × (idealMvPowerSeries_2 g → ℝ) × (Fin n → ℂ)
abbrev subalgebraInProof_5 (g M n : ℕ) := (toLexInProof g M × toLexInProof g M) ⊕ (toLexInProof g M × toLexInProof g M) ⊕ Fin n
def inrInl_20 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def pointSubmodule (M : ℕ) (τ : Pt g) (p : idealMvPowerSeries_2 g → ℝ) (c : toLexInProof g M) : ℂ := inrInl_20 τ (fun i => ((c i : ℕ) : ℚ) / M) (mapsToIdentity τ p)
def co (M : ℕ) (x : Y g n) : subalgebraInProof_5 g M n → ℂ
  | .inl c => spanBound M x.1 c.1 / spanBound M x.1 c.2
  | .inr (.inl c) => pointSubmodule M x.1 x.2.1 c.1 / pointSubmodule M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def mvPolynomialInProof_7 (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
abbrev subringInProof_9 (g M n : ℕ) := toLexInProof g M ⊕ toLexInProof g M ⊕ Fin n
def CoeffIsWeightedHomogeneousCondition_3 {M : ℕ} (K : snocLast) (F : MvPolynomial (subringInProof_9 g M n) ℂ) : Prop := (∀ m, F.coeff m ∈ K) ∧
  ∃ e : ℕ × ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) (Sum.elim (fun _ => (0, 1)) fun _ => (0, 0))) e
def idealMvPolynomial_9 {M : ℕ} (𝒢 : Set (MvPolynomial (subringInProof_9 g M n) ℂ)) : Set (Y g n) := {x | x.1 ∈ pNeEval g ∧ ∀ F ∈ 𝒢,
  MvPolynomial.eval (Sum.elim (spanBound M x.1) (Sum.elim (pointSubmodule M x.1 x.2.1) fun j => ex (x.2.2 j))) F = 0}
def ToRCondition_3 (V : Set (Y g n)) (x : Y g n) : Prop := ∀ (v : Fin g → ℂ) (v' : Fin n → ℂ),
  (∀ (t : ℂ) p', mapsToIdentity x.1 p' = mapsToIdentity x.1 x.2.1 + t • v → (x.1, p', x.2.2 + t • v') ∈ V) → v = 0 ∧ v' = 0

structure TrdegOverCondition (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)
  v₀ : idealMvPowerSeries_2 g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev TrdegOverCondition.submoduleInProof_70 (D : TrdegOverCondition g n) : Submodule ℝ (idealMvPowerSeries_2 g → ℝ) := submoduleInProof_88 ℝ (D.B : Set (idealMvPowerSeries_2 g → ℚ))
abbrev TrdegOverCondition.submoduleInProof_33 (D : TrdegOverCondition g n) : Submodule ℂ (Fin n → ℂ) := submoduleInProof_88 ℂ (D.L : Set (Fin n → ℚ))
def TrdegOverCondition.SubringLamCondition (D : TrdegOverCondition g n) : Prop := MatrixMatrixCondition D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def TrdegOverCondition.mvPolynomialEqAdjoin (D : TrdegOverCondition g n) : Set (Y g n) := {x | x.1 ∈ existsSurjectiveMapRingHom D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.submoduleInProof_70 ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.submoduleInProof_33}
def natDegreeEqZeroLocus (x : Y g n) : Set (Y g n) := {x' | ∀ D : TrdegOverCondition g n, D.SubringLamCondition → x ∈ D.mvPolynomialEqAdjoin → x' ∈ D.mvPolynomialEqAdjoin}
def TrdegOverCondition.EncArrTopEncData (D : TrdegOverCondition g n) (N : ℕ) : Prop := MatrixSubmoduleCondition (D.𝔥 : Set (matrixSymplecticGroup g ℚ)) N ∧
  (∃ P : matrixSymplecticGroup g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, derivationInProof P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, derivationInProof P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def MatrixDerivationCondition (x : Y g n) (X : ℝ) : Prop := ∃ (D : TrdegOverCondition g n) (N : ℕ), D.SubringLamCondition ∧ D.mvPolynomialEqAdjoin = natDegreeEqZeroLocus x ∧ D.EncArrTopEncData N ∧ (N : ℝ) ≤ X
def TrdegOverCondition.subringInProof_13 (D : TrdegOverCondition g n) (x : Y g n) : Prop := D.SubringLamCondition ∧ SubSubmoduleCondition D.𝔥 x.1 ∧ (∀ b ∈ D.submoduleInProof_70, ofRealIdentity x.1 *ᵥ b ∈ D.submoduleInProof_70) ∧
  ∀ A ∈ D.𝔥, toR A *ᵥ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.submoduleInProof_70
def TrdegOverCondition.submoduleSubmoduleSubmodule (D : TrdegOverCondition g n) (x : Y g n) : Set (Y g n) :=
  {x' | x'.1 ∈ submoduleSubmodule D.𝔥 x.1 ∧ x'.2.1 - x.2.1 ∈ D.submoduleInProof_70 ∧ x'.2.2 - x.2.2 ∈ D.submoduleInProof_33}
def evalEqZero (x x' : Y g n) : Y (g + g) (n + n) :=
  (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x'.1),
    Sum.elim (Fin.append (x.2.1 ∘ .inl) (x'.2.1 ∘ .inl)) (Fin.append (x.2.1 ∘ .inr) (x'.2.1 ∘ .inr)),
    Fin.append x.2.2 x'.2.2)
def Lift (M : ℕ) (ξ : subalgebraInProof_5 g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ pNeEval g ∧ co M x = ξ
def mulIdentityEqMatrix (M : ℕ) (X : ℝ) (ξ finiteIndexInProof : subalgebraInProof_5 g M n → ℂ) : Prop := ∃ x x', Lift M ξ x ∧ Lift M finiteIndexInProof x' ∧
  ∃ (D : TrdegOverCondition (g + g) (n + n)) (N : ℕ), D.SubringLamCondition ∧ D.EncArrTopEncData N ∧ (N : ℝ) ≤ X ∧ evalEqZero x x' ∈ D.mvPolynomialEqAdjoin ∧
    ∀ x'', evalEqZero x x'' ∈ D.mvPolynomialEqAdjoin → x'' ∈ natDegreeEqZeroLocus x'
def LiftSubringCondition (M : ℕ) (𝒩 : Set (TrdegOverCondition g n)) (ξ : subalgebraInProof_5 g M n → ℂ) : Prop := ∃ x, Lift M ξ x ∧ ∃ D ∈ 𝒩, D.subringInProof_13 x ∧
  D.submoduleSubmoduleSubmodule x ⊆ natDegreeEqZeroLocus x ∧ ∃ x' ∈ D.submoduleSubmoduleSubmodule x, x' ≠ x

section
variable {κ : Type} [Fintype κ]
def numberFieldHeight (K : snocLast) (ξ : κ → ℂ) : Set (κ → ℂ) := {finiteIndexInProof | ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ finiteIndexInProof = fun i => σ (ξ i)}
def ht {k : snocLast} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def logDiscr_2 (k : snocLast) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def IsAlgebraicValuationCondition (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def submoduleInProof_3 (k : snocLast) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def NotInPrimeSubalgebraCondition (ξ finiteIndexInProof : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, IsAlgebraicValuationCondition O σ ∧ finiteIndexInProof = fun i => σ (ξ i)
end
def notInPrime {M : ℕ} (ξ : subalgebraInProof_5 g M n → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ j, O.valuation (ξ (.inr (.inr j))) ≠ 1

def NumberFieldMvPolynomialCondition_34 : Prop := ∀ g n, PrimesPminLogPminData fun M => ∀ (K : snocLast) [NumberField K] (𝒢 : Set (MvPolynomial (subringInProof_9 g M n) ℂ)) (C : ℝ → ℝ),
  (∀ F ∈ 𝒢, CoeffIsWeightedHomogeneousCondition_3 K F) → ∃ (c κ : ℕ) (𝒩 : Set (TrdegOverCondition g n)), 𝒩.Finite ∧ ∀ x ∈ idealMvPolynomial_9 𝒢, ∀ (k : snocLast) [NumberField k],
    (∀ i, co M x i ∈ k) → ToRCondition_3 (idealMvPolynomial_9 𝒢) x →
    (∀ ε X : ℝ, 0 < ε → 1 ≤ X → ({finiteIndexInProof ∈ numberFieldHeight K (co M x) | mulIdentityEqMatrix M X (co M x) finiteIndexInProof}.ncard : ℝ) ≤ C ε * X ^ ε) →
      MatrixDerivationCondition x (c * (Module.finrank ℚ k : ℝ) ^ κ) ∨ ∃ finiteIndexInProof ∈ numberFieldHeight K (co M x), LiftSubringCondition M 𝒩 finiteIndexInProof

def SubsemiringDepCondition : Prop := ∀ (K : snocLast) [NumberField K], ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (ξ : κ → ℂ) (k : snocLast) [NumberField k]
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = numberFieldHeight K ξ \ {ξ} →
  (∀ finiteIndexInProof ∈ T, ∀ (k' : snocLast) [NumberField k'], k ≤ k' → (∀ i, finiteIndexInProof i ∈ k') → submoduleInProof_3 k' (NotInPrimeSubalgebraCondition ξ finiteIndexInProof) (lam finiteIndexInProof)) →
    logDiscr_2 k ≤ c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ finiteIndexInProof ∈ T, lam finiteIndexInProof
def AffineHeightSubfieldCondition : Prop := ∀ g n, PrimesPminLogPminData fun M => ∀ (K : snocLast) [NumberField K] (𝒢 : Set (MvPolynomial (subringInProof_9 g M n) ℂ)),
  (∀ F ∈ 𝒢, CoeffIsWeightedHomogeneousCondition_3 K F) → ∃ C : ℝ, ∀ x ∈ idealMvPolynomial_9 𝒢, ∀ (k : snocLast) [NumberField k] (y : subalgebraInProof_5 g M n → k) (t : ℝ), K ≤ k → mvPolynomialInProof_7 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → ToRCondition_3 (idealMvPolynomial_9 𝒢) x → submoduleInProof_3 k (notInPrime (co M x)) t → ht y ≤ C * (logDiscr_2 k + t + Module.finrank ℚ k)
def SubalgebraNumberFieldCondition_3 : Prop := ∀ g n, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ 𝒩 : Set (TrdegOverCondition g n), 𝒩.Finite ∧
  ∀ (x : Y g n) (finiteIndexInProof : subalgebraInProof_5 g M n → ℂ) (k : snocLast) [NumberField k] (y : subalgebraInProof_5 g M n → k), x.1 ∈ pNeEval g → mvPolynomialInProof_7 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → (∀ i, finiteIndexInProof i ∈ k) →
    submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (co M x) finiteIndexInProof O ∧ (finiteIndexInProof ≠ co M x ∨ notInPrime finiteIndexInProof O)) (ht y / A + A ^ c) ∨
      LiftSubringCondition M 𝒩 finiteIndexInProof ∧ mulIdentityEqMatrix M (A ^ c) (co M x) finiteIndexInProof
def submoduleInProof_33 : Prop := ∀ g n, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : snocLast) [NumberField k] (y : subalgebraInProof_5 g M n → k),
  x.1 ∈ pNeEval g → (∀ i, (y i : ℂ) = co M x i) → MatrixDerivationCondition x ((Module.finrank ℚ k + ht y + 2) ^ c)
def SubmoduleCondition_54 : Prop := SubsemiringDepCondition → AffineHeightSubfieldCondition → SubalgebraNumberFieldCondition_3 → submoduleInProof_33 → NumberFieldMvPolynomialCondition_34

def NumberFieldMvPolynomialCondition_51 : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ C : ℝ, ∀ τ ∈ pNeEval g, ∀ (k : snocLast) [NumberField k] (y : toLexInProof g M × toLexInProof g M → k),
  mvPolynomialInProof_7 M ∈ k → (∀ c, (y c : ℂ) = spanBound M τ c.1 / spanBound M τ c.2) → ht y ≤ C * (logDiscr_2 k + Module.finrank ℚ k)
def InrInlCondition_10 (σ : ℂ ≃+* ℂ) (τ τ' : Pt g) (u : ℕ → matrixSymplecticGroup g ℤ) (p p' : idealMvPowerSeries_2 g → ℝ) (c : ℕ → idealMvPowerSeries_2 g → ℤ) : Prop :=
  (∀ (N N' : ℕ) i, 0 < N' → N ∣ N' → (N : ℤ) ∣ c N i - c N' i) ∧ ∀ (N N' : ℕ) (j : ℤ), 0 < N' → 2 * N ^ 2 ∣ N' → ∃ s : ℂ, s ≠ 0 ∧ ∀ a : idealMvPowerSeries_2 g → ℤ,
    σ (inrInl_20 τ (fun i => (a i : ℚ) / N) (mapsToIdentity τ fun i => j * p i / N)) =
      s * inrInl_20 τ' (fun i => ((u N' *ᵥ a) i : ℚ) / N) (mapsToIdentity τ' fun i => j * (p' i + c N' i) / N)
def ToRDerivationCondition : Prop := ∀ g σ (τ τ' : Pt g) u, SrcTgtCoreConditionToRData σ τ τ' u → (∀ p, ∃ p' c, InrInlCondition_10 σ τ τ' u p p' c) ∧
  (∀ p p' c q q' e, InrInlCondition_10 σ τ τ' u p p' c → InrInlCondition_10 σ τ τ' u q q' e → InrInlCondition_10 σ τ τ' u (p + q) (p' + q') (c + e)) ∧
  ∀ (φ φ' : matrixSymplecticGroup g ℤ) p p' c, ofRealIdentity τ * toR (derivationInProof φ) = toR (derivationInProof φ) * ofRealIdentity τ → SrcSubMembershipConstSrcData u u (derivationInProof φ) (derivationInProof φ') →
    InrInlCondition_10 σ τ τ' u p p' c → InrInlCondition_10 σ τ τ' u (toR (derivationInProof φ) *ᵥ p) (toR (derivationInProof φ') *ᵥ p') fun N => φ' *ᵥ c N
def PointSubmoduleNumberFieldCondition (M : ℕ) (k : snocLast) (τ : Pt g) (p : idealMvPowerSeries_2 g → ℝ) : Prop := ∀ c c', pointSubmodule M τ p c / pointSubmodule M τ p c' ∈ k
def NumberFieldMvPolynomialCondition_2 : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ τ ∈ pNeEval g, ∀ (k : snocLast) [NumberField k] (y : toLexInProof g M × toLexInProof g M → k),
  mvPolynomialInProof_7 M ∈ k → (∀ c, (y c : ℂ) = spanBound M τ c.1 / spanBound M τ c.2) → ∃ (G : AddSubgroup (idealMvPowerSeries_2 g → ℝ)) (q : (idealMvPowerSeries_2 g → ℝ) → ℝ),
    (∀ p, PointSubmoduleNumberFieldCondition M k τ p → p ∈ G) ∧ (∀ p ∈ G, 0 ≤ q p ∧ ∀ p' ∈ G, q (p + p') + q (p - p') = 2 * q p + 2 * q p') ∧
    (∀ p (z : toLexInProof g M × toLexInProof g M → k), (∀ c, (z c : ℂ) = pointSubmodule M τ p c.1 / pointSubmodule M τ p c.2) → q p ≤ ht z + c * (ht y + 1)) ∧
    (∀ φ : matrixSymplecticGroup g ℤ, ofRealIdentity τ * toR (derivationInProof φ) = toR (derivationInProof φ) * ofRealIdentity τ → ∀ p ∈ G, toR (derivationInProof φ) *ᵥ p ∈ G ∧
      q (toR (derivationInProof φ) *ᵥ p) ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * q p) ∧
    ∀ p ∈ G, q p * (Module.finrank ℚ k + ht y + 2) ^ c < 1 → ∃ (e : ℕ) (l : idealMvPowerSeries_2 g → ℤ), 0 < e ∧
      (e : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c ∧ (e : ℝ) • p = fun i => (l i : ℝ)

end OptimalSubvarieties.ThetaGaloisOrbits
