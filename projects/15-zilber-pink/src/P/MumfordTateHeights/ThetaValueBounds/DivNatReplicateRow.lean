import P.MumfordTateHeights.EffectiveLieBounds.ElimCardContainsSpecialLinear
import P.MumfordTateHeights.ThetaFunctions.WithReducibleRepeat
set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.Le
theorem finrankIdentity {j R : ℕ} {α β : Type} [Fintype α] [Fintype β] (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (Module.finrank ℚ (Matrix α β ℚ)) :=
  (h.mul h').lamInProof_2 (by rw [Module.finrank_matrix, Module.finrank_self, mul_one])
end SiegelOptimalBounds.Le
namespace OptimalSubvarieties
open SiegelOptimalBounds
def MulIdentityMvPolynomialCondition (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j R c ∧ MonoPowLePowRightCondition c f
namespace MulIdentityMvPolynomialCondition
variable {j k R a : ℕ} {f h : ℕ → ℕ}
theorem const (x : Le j R a) : MulIdentityMvPolynomialCondition j R fun _ => a := ⟨a, x, MonoPowLePowRightCondition.const a⟩
theorem idImpl : MulIdentityMvPolynomialCondition j R fun x => x := ⟨1, Le.ackBound, MonoPowLePowRightCondition.idImpl⟩
theorem mul (x : MulIdentityMvPolynomialCondition j R f) (y : MulIdentityMvPolynomialCondition j R h) : MulIdentityMvPolynomialCondition (j + 1) R fun N => f N * h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, a.add c, b.mul d⟩
theorem add (x : MulIdentityMvPolynomialCondition j R f) (y : MulIdentityMvPolynomialCondition j R h) : MulIdentityMvPolynomialCondition (j + 2) R fun N => f N + h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, (a.add c).add Le.ackBound, b.add d⟩
theorem pow (x : MulIdentityMvPolynomialCondition j R f) (y : Le j R a) : MulIdentityMvPolynomialCondition (j + 1) R fun N => f N ^ a :=
  let ⟨_, b, c⟩ := x; ⟨_, b.mul y, c.pow a⟩
theorem matrixAckMembership (hR : ContainsSpecialLinearImpl R) (x : MulIdentityMvPolynomialCondition 99 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ N, f N ≤ (N + 2) ^ c :=
  let ⟨c, a, b⟩ := x; ⟨c, polynomialIdentity_2 hR a, b⟩
theorem isNonarchimedeanIff (hR : ContainsSpecialLinearImpl R) (x : MulIdentityMvPolynomialCondition 98 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, a, h⟩ := x
  refine ⟨2 * c, polynomialIdentity_2 hR (Le.mul Le.ackBound a), fun X xNeZeroIsHomogeneousXNotMem => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one xNeZeroIsHomogeneousXNotMem]) c
end MulIdentityMvPolynomialCondition
end OptimalSubvarieties
section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex NumberField
open ThetaFunctions (eeImpl subringIdentity detIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof OpensDifferentiableAtToMulData SubringCondition_5 mulMemOfReal submoduleInProof_80 Dual)
def ContainsSpecialLinearCardCondition_24 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → ∃ c : ℝ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g,
  intermediateFieldInProof E J θ → SubringCondition_5 g E θ → g ≤ Fintype.card ι → AlgImpl (isAlgClosedIsLocalRing E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ AlgImpl (isAlgClosedIsLocalRing E θ M P)) ∧ (∀ a, toSubmoduleInProof a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → AlgImpl (isAlgClosedIsLocalRing E θ N P) ∧
      sInfAlg (isAlgClosedIsLocalRing E θ N P) ≤ sInfAlg (isAlgClosedIsLocalRing E θ M P) + c * (sInfAlg (isAlgClosedIsLocalRing E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |sInfAlg (isAlgClosedIsLocalRing E θ M (P + Q)) + sInfAlg (isAlgClosedIsLocalRing E θ M (P - Q)) - 2 * sInfAlg (isAlgClosedIsLocalRing E θ M P) - 2 * sInfAlg (isAlgClosedIsLocalRing E θ M Q)| ≤
        c * (sInfAlg (isAlgClosedIsLocalRing E θ M 0) + 1)
def ContainsSpecialLinearCharZero_2 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def NumberFieldHeightCondition_12 : Prop := ∃ c : ℕ, c ≤ 5 ∧ ∀ (k : snocLast) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
end OptimalSubvarieties.ThetaGaloisOrbits
end
section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField OptimalSubvarieties.ThetaGaloisOrbits
open ThetaFunctions (eeImpl subringIdentity detIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof addSubmonoidInProof Std SubringCondition_5 mulMemOfReal IsRat isAlgebraicIff matrixInProof_4 subalgebraEnd_2 MatrixDerivationCondition)
def ContainsSpecialLinearCardCondition_43 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : snocLast) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), intermediateFieldInProof E J θ → 0 < N' → 1 ≤ η → 60 * R * detIdentity E J w ≤ 1 →
  (∀ σ, subgroupRingAut k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), FinrankIdentitySubringIdentity E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → AlgImpl (isAlgClosedIsLocalRing E θ N ((t : ℝ) • w)) ∧ sInfAlg (isAlgClosedIsLocalRing E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖subringInProof_7 E (finrankIdentity N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * subringInProof_7 E (finrankIdentity N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + toSubmoduleInProof (N' • a)) = 0
def ContainsSpecialLinearCardCondition_33 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g
  (k : snocLast) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), intermediateFieldInProof E J θ → SubringCondition_5 g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → AlgImpl (isAlgClosedIsLocalRing E θ M 0) → sInfAlg (isAlgClosedIsLocalRing E θ M 0) ≤ X →
  (∀ j, AlgImpl (isAlgClosedIsLocalRing E θ M (vᵀ j)) ∧ sInfAlg (isAlgClosedIsLocalRing E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖isAlgClosedIsLocalRing E θ M P a‖) → ToSubmoduleMatrixCondition E θ k v → ValuationSubmonoidCondition v ((X + 2) ^ c)
def ContainsSpecialLinearNumberField_4 : Prop := ∀ r : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ (k : snocLast) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, SiegelModularVarieties.ex (z j) ∈ k ∧ sInfAlg ![1, SiegelModularVarieties.ex (z j)] ≤ X) → ValuationSubmonoidCondition (replicateRow Unit z) ((X + 2) ^ c)
def ContainsSpecialLinearCardCondition_26 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ m c : ℕ, m ≤ SiegelOptimalBounds.E 2 R₀ ∧
  c ≤ SiegelOptimalBounds.E 2 R₀ ∧ ∀ (E : Matrix ι ι ℤ) J (X : ℝ), addSubmonoidInProof E J → Std E →
  0 ≤ X → MatrixDerivationCondition (subalgebraEnd_2 J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, subsemiringDep E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ isAlgebraicIff (matrixInProof_123 (A l)) ∈ subalgebraEnd_2 J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      subalgebraEnd_2 J ⊆ Submodule.span ℚ (Set.range fun l => isAlgebraicIff (matrixInProof_123 (A l)))
def ContainsSpecialLinearCardCondition_17 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : snocLast) [NumberField k]
  (w : ι → ℝ) (N : ℕ), intermediateFieldInProof E J θ → 0 < N → (∀ σ, subgroupRingAut k σ → ∃ u b, FinrankIdentitySubringIdentity E θ N σ u w b) → ∃ k' : snocLast,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ SubmoduleMatrixCondition k' (isAlgClosedIsLocalRing E θ N w)
def ContainsSpecialLinearCardCondition_41 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card m ≤ R₀ → Fintype.card n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    SubmoduleSpanCondition U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ submoduleMatrix_6 K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0
end OptimalSubvarieties.ThetaValueBounds
end
section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing closedBallMembership IsSymmSubCondition SubringNumberFieldCondition_2 SubFinrankCondition submoduleField FlipClosedCondition submoduleMatrix MvPolynomialCardCondition)
open SiegelModularVarieties.MumfordTateBounds (subalgebraInProof DerivationMvPolynomialCondition PlaceSubmoduleCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def PolynomialIdentityExpCondition_2 (g M b : ℕ) : Prop := ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData (1 / N.polynomialIdentity g) τ → ∀ y,
  Real.exp (-(b * (1 + relBoundArithmeticAction τ))) ≤ ‖ringHomBound M τ y‖ ∧ ‖ringHomBound M τ y‖ ≤ b
def Lx (g M b : ℕ) : Prop := SiegelOptimalBounds.ValuationCondition g M b ∧ PolynomialIdentityExpCondition_2 g M b ∧ EffectiveLieBounds.TwoFamGenSymData g M ∧ EffectiveLieBounds.TwoFamGenSymData g (M ^ 2)
def ValuationConditionPolynomial_4 : Prop := ∀ g M R₀, SiegelOptimalBounds.ValuationCondition g M R₀ → ∃ e : ℕ, e ≤ SiegelOptimalBounds.E 15 R₀ ∧
  ∀ (τ : Pt g) k η, MatrixIsSymmHermiteHermiteData (1 / N.polynomialIdentity g) τ → subalgebraInProof M k τ → DerivationMvPolynomialCondition M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |ofRealIdentity τ i j| ≤ P) ∧ relBoundArithmeticAction τ ≤ P ∧ ThetaFunctions.MatrixDerivationCondition (ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ)) P ∧ ∃ 𝔩, PlaceSubmoduleCondition 𝔩 τ ∧ ThetaFunctions.MatrixDerivationCondition (MumfordTateBounds.mulEqDiagonal 𝔩) P
def ContainsSpecialLinearSubmonoid : Prop := ∀ g M, EffectiveLieBounds.TwoFamGenSymData g M → EffectiveLieBounds.TwoFamGenSymData g (M ^ 2) → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → M ≤ R₀ → ∃ C : ℕ, C ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (τ : Pt g) k, subalgebraInProof M k τ → ∃ k₁ : snocLast, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : OptimalSubvarieties.subringInProof_9 g r ℝ) k', k₁ ≤ k' →
    (∀ j, SubmoduleMatrixCondition k' (isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M (vᵀ j))) → ToSubmoduleMatrixCondition (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) k' v
def ContainsSpecialLinearSubring : Prop := ∀ g r m, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧
  ∀ τ ∈ pNeEval g, ∀ (v : OptimalSubvarieties.subringInProof_9 g r ℝ) (ψ : Fin m → matrixSymplecticGroup g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ derivationInProof (ψ l) ∈ ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity τ) ⊆ Submodule.span ℚ (Set.range fun l => derivationInProof (ψ l)) →
  ValuationSubmonoidCondition (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (derivationInProof (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ SubmoduleSpanCondition U ((X + 2) ^ c) ∧
    SubDepMatrixCondition τ v (algebraMapIdentity_5 q v₀) U
def ContainsSpecialLinearSubmodule_4 : Prop := ∀ g r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧
  ∀ (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (X : ℕ), SubmoduleSpanCondition U X → ∃ χ : Fin (r * r) → subalgebraInProof_3 r ℤ,
  (∀ l, NegZeroBoxCondition (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : Pt r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    ValuationSubmonoidCondition (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : subalgebraInProof_3 r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ SubmoduleSpanCondition L ((Y + 2) ^ c) ∧ IsSymmMatrixCondition_5 s U (algebraMapIdentity_5 q s₀) L
def ContainsSpecialLinearSubmodule_10 : Prop := ∀ g r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧
  ∀ (𝔩 𝔢 : Submodule ℚ (matrixSymplecticGroup g ℚ)) (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (s₀ : subalgebraInProof_3 r ℤ) (𝔥 : Lie (g + r)), SubmoduleSpanCondition 𝔩 X → SubmoduleSpanCondition 𝔢 X → SubmoduleSpanCondition U X → SubmoduleSpanCondition L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q' s₀) * A *
    (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q' s₀))⁻¹ = analyticAtIdentity c a v S ∧ SubringIsHomogeneousOneData a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  SubmoduleSpanCondition 𝔥.toSubmodule ((X + 2) ^ c)
def PolynomialIdentityLieCondition : Prop := ∀ g M b, Lx g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ e : ℕ, e ≤ SiegelOptimalBounds.E 16 R₀ ∧
  ∀ (T : Pt (g + r)) k (X : ℕ), MorGtSubmoduleCondition (1 / N.polynomialIdentity g) T → FiniteDimensionalMvPolynomial M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (U : _), PlaceSubmoduleCondition 𝔩 (rankLeMinpoly T) ∧ ThetaFunctions.MatrixDerivationCondition (MumfordTateBounds.mulEqDiagonal 𝔩) ((X + 2) ^ e) ∧
    ThetaFunctions.MatrixDerivationCondition (ThetaFunctions.subalgebraEnd_2 (-ofRealIdentity (rankLeMinpoly T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    SubmoduleSpanCondition U ((X + 2) ^ e) ∧ SubDepMatrixCondition (rankLeMinpoly T) (morGt T) (algebraMapIdentity_5 q v₀) U
def NumberFieldFinrankCondition_211 : Prop := ∀ g M b, Lx g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 17 R₀ ∧
  ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, ThetaGaloisOrbits.MvPolynomialAevalCondition M T k y →
    ∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ThetaGaloisOrbits.ht y + 2) ^ c
end OptimalSubvarieties.ThetaValueBounds
end
