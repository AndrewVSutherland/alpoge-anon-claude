import P.PureShimuraVarieties.LieLattices.CastEqOn
import P.PureShimuraVarieties.LieLattices.ModelSequenceOfBlowupsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open MvPolynomial
open W (PowLePowRightOneLeTwoCondition)

abbrev subringInProof_16 : Subring ℂ := (integralClosure ℤ ℂ).toSubring
abbrev subringInProof_41 : Subring ℂ := SiegelModularVarieties.F.AlgebraicNumbersImpl.toSubring
section
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R) (δ : σ → Derivation ℂ R R)
  (𝔇 : MvPolynomial σ ℂ) (d : ℕ)
def padicAlgCl_2 (K : Subring ℂ) : MvPolynomial σ K →+* R := eval₂Hom ((algebraMap ℂ R).comp K.subtype) x
def ValuationSubringValuationCondition (K : Subring ℂ) (r : R) : Prop := (padicAlgCl_2 x K).IsIntegralElem r
def rangeFilter : List σ → R →ₗ[ℂ] R
  | [] => .id
  | i :: l => (δ i).toLinearMap ∘ₗ rangeFilter l - ((l.length : R) * aeval x (pderiv i 𝔇)) • rangeFilter l
structure recInl : Prop where
  dom : IsDomain R ∧ ∀ r, ValuationSubringValuationCondition x ⊤ r
  grImpl : 1 ∈ V 0 ∧ (∀ i, x i ∈ V 1) ∧ ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k)
  ind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0
  aevalEqPolynomial : ∀ i, (∀ k, ∀ r ∈ V k, δ i r ∈ V (k + d)) ∧ δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0
  ddImpl : 𝔇.IsHomogeneous (d + 1) ∧ aeval x 𝔇 ≠ 0 ∧ ∀ μ, 𝔇.coeff μ ∈ subringInProof_16
def CardMonoCondition (T : Set R) (n : ℕ) : Prop := ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ T) →
  ∃ P : Fin (n + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0
def IsAlgebraicSubfieldCondition (Δ ν : ℕ) : Prop := CardMonoCondition x Set.univ ν ∧ ∃ R₀ : Subalgebra ℂ R, (∀ i, x i ∈ R₀) ∧ CardMonoCondition x R₀ Δ ∧ ∀ k, ∀ r ∈ V k,
  ∃ m : Multiset R, r ∈ m ∧ ∀ j, (m.map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ R₀
variable [Fintype σ]
def NumberFieldFinrankCondition_4 (B : ℝ) (k : ℕ) (r : R) : Prop := ∀ (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ), (∀ c, χ (algebraMap ℂ R c) = τ c) →
  ‖χ r‖ ≤ Real.exp B * ‖χ ∘ x‖ ^ k
variable [DecidableEq σ]
def maxFactorial (l : List σ) : ℕ := ∏ i, (l.count i).factorial
def optionEquivLeftEqAeval_3 (n : ℕ) (l : List σ) (r : R) : R := ((n : ℂ) ^ (2 * l.length) / maxFactorial l) • rangeFilter x δ 𝔇 l r
def MatrixSymCondition (n : ℕ) (P B : ℝ) (k : ℕ) (F : R) : Prop := F ∈ V k ∧ ∀ l, ValuationSubringValuationCondition x subringInProof_16 (optionEquivLeftEqAeval_3 x δ 𝔇 n l F) ∧
  NumberFieldFinrankCondition_4 x (B + l.length * P) (k + l.length * d) (optionEquivLeftEqAeval_3 x δ 𝔇 n l F)
variable {m : ℕ} (φ : Fin m → R) (κ : Fin m → ℕ)
def rangeEqTop (k : ℕ) : Set R := {g | ∃ (a : Fin m) (μ : σ →₀ ℕ), μ.degree + κ a = k ∧ g = aeval x (monomial μ (1 : ℂ)) * φ a}
def subgroupInProof_3 (K : Set ℂ) (k : ℕ) (r : R) : Prop := r ∈ AddSubmonoid.closure {u | ∃ c ∈ K, ∃ g ∈ rangeEqTop x φ κ k, u = c • g}
structure mvPolynomialWittVector_2 {A : Type} (ev : A → ℂ → R →ₐ[ℂ] ℂ) (O : A → ℕ → Ideal R) : Prop where
  hom : ∀ y t k, ∀ r ∈ V k, ev y t r = t ^ k * ev y 1 r
  ord : ∀ y, O y 0 = ⊤ ∧ ∀ j, ∀ r ∈ O y (j + 1), r ∈ O y j ∧ ev y 1 r = 0
  aevalEqPolynomial : ∀ y j k, ∀ r ∈ V k, (r ∈ O y (j + 1) → ∀ i, δ i r ∈ O y j) ∧
    (ev y 1 (aeval x 𝔇) ≠ 0 → ev y 1 r = 0 → (∀ i, δ i r ∈ O y j) → r ∈ O y (j + 1))
structure submoduleInProof_28 (n : ℕ) (P C : ℝ) (K : IntermediateField ℚ ℂ) : Prop where
  pos : 0 < n ∧ FiniteDimensional ℚ K ∧ ∀ a, ValuationSubringValuationCondition x subringInProof_16 (φ a)
  gen : ∀ k, (∀ r ∈ V k, ValuationSubringValuationCondition x subringInProof_41 r → subgroupInProof_3 x φ κ Set.univ k r) ∧ ∀ g ∈ rangeEqTop x φ κ k, MatrixSymCondition V x δ 𝔇 d n P (C + k * P) k g ∧
    ∀ l, subgroupInProof_3 x φ κ K (k + l.length * d) (rangeFilter x δ 𝔇 l g)
end
def MvPolynomialTotalDegreeCondition_13 (P : ∀ (_ e : ℕ) {R : Type} [CommRing R] [Algebra ℂ R], (ℕ → Submodule ℂ R) → (Fin (e + 1) → R) →
    (Fin (e + 1) → Derivation ℂ R R) → MvPolynomial (Fin (e + 1)) ℂ → ℕ → Prop) : Prop :=
  ∀ e, ∃ c, ∀ (R : Type) [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) x δ 𝔇 d, recInl V x δ 𝔇 d → P c e V x δ 𝔇 d

def ProConditionCharPCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun _ _ R _ _ V x δ 𝔇 d => AlgebraicIndependent ℂ x ∧ (∀ l l', l.Perm l' → rangeFilter x δ 𝔇 l = rangeFilter x δ 𝔇 l') ∧
  (∀ k l, ∀ r ∈ V k, rangeFilter x δ 𝔇 l r ∈ V (k + l.length * d)) ∧ ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O, mvPolynomialWittVector_2 V x δ 𝔇 ev O →
    ∀ y k j, ∀ r ∈ V k, (∀ l, r ∈ O y (j + l.length) → rangeFilter x δ 𝔇 l r ∈ O y j) ∧
      (ev y 1 (aeval x 𝔇) ≠ 0 → (∀ l, l.length < j → ev y 1 (rangeFilter x δ 𝔇 l r) = 0) → r ∈ O y j)
def SubringCondition_12 : Prop := MvPolynomialTotalDegreeCondition_13 fun _ _ R _ _ V x _ _ _ => (∀ B k r, ValuationSubringValuationCondition x subringInProof_16 r → NumberFieldFinrankCondition_4 x B k r → ∀ (A : Type) (X : Set A) a b,
    (∀ y ∈ X, ∃ χ : R →ₐ[ℂ] ℂ, χ r = a y ∧ χ ∘ x = b y) → W.SubmoduleMvPolynomialCondition X B k a b) ∧ ∀ k, ∀ r ∈ V k, ValuationSubringValuationCondition x subringInProof_41 r → ∃ C, NumberFieldFinrankCondition_4 x C k r
def MvPolynomialEvalCondition_4 : Prop := MvPolynomialTotalDegreeCondition_13 fun _ _ R _ _ V x δ _ _ => ∀ ν, CardMonoCondition x Set.univ ν → (∀ i r, ValuationSubringValuationCondition x subringInProof_41 r → ValuationSubringValuationCondition x subringInProof_41 (δ i r)) ∧
  ∃ (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), (∀ a, φ a ∈ V (κ a) ∧ ValuationSubringValuationCondition x subringInProof_16 (φ a)) ∧ ∀ k, ∀ r ∈ V k, ValuationSubringValuationCondition x subringInProof_41 r → subgroupInProof_3 x φ κ subringInProof_41 k r
def UltrafilterDerivationCondition_2 : Prop := MvPolynomialTotalDegreeCondition_13 fun c _ R _ _ _ x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ (Y C₀ : ℝ), (∀ a, NumberFieldFinrankCondition_4 x C₀ (κ a) (φ a) ∧
    ∀ i, subgroupInProof_3 x φ κ subringInProof_41 (κ a + d) (δ i (φ a))) → (∀ μ, PowLePowRightOneLeTwoCondition Y (𝔇.coeff μ)) → (d + 2 : ℝ) ≤ Y →
  ∃ (C : ℝ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K ∧ ∀ k, ∀ g ∈ rangeEqTop x φ κ k, ∀ l,
    subgroupInProof_3 x φ κ K (k + l.length * d) (rangeFilter x δ 𝔇 l g) ∧ NumberFieldFinrankCondition_4 x (C + (k + l.length) * Y ^ c) (k + l.length * d) (optionEquivLeftEqAeval_3 x δ 𝔇 1 l g)
def CharZeroFiniteDimensionalCondition_6 : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (A : ValuationSubring F) (π : A) (T : ℕ → E →+ E), ¬ IsUnit π → (∀ a : A, a ≠ 0 → ∃ k, a ∣ π ^ k) → π ≠ 0 →
  T 0 = AddMonoidHom.id E → (∀ m f g, T m (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, T p.1 f * T p.2 g) →
  (∀ m (a : A), IsIntegral A (T m (algebraMap F E a))) → ∀ m f, IsIntegral A f →
    IsIntegral A ((Module.finrank F E * algebraMap F E π ^ 3) ^ (2 * m) * T m f)
def ValuationSubringSurjectiveCondition_2 : Prop := ∀ (σ F E : Type) [Fintype σ] [DecidableEq σ] [Field F] [Field E] [Algebra (MvPolynomial σ subringInProof_41) F]
  [IsFractionRing (MvPolynomial σ subringInProof_41) F] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (j : MvPolynomial σ subringInProof_41 →+* E)
  (i₀ : subringInProof_16 →+* subringInProof_41) (D : σ → Derivation ℤ E E), (∀ p, j p = algebraMap F E (algebraMap _ F p)) → (∀ a, (i₀ a : ℂ) = a) →
  (∀ i p, D i (j p) = j (pderiv i p)) → ∀ (f y : E) (l : List σ) p, (j.comp (map i₀)).IsIntegralElem f →
  maxFactorial l * y = j (map i₀ p) * Module.finrank F E ^ (2 * l.length) * l.foldr (D ·) f → j.IsIntegralElem y →
    (j.comp (map i₀)).IsIntegralElem y
def SubringCondition_28 : Prop := CharZeroFiniteDimensionalCondition_6 → ValuationSubringSurjectiveCondition_2
def SubringCondition_22 : Prop := MvPolynomialTotalDegreeCondition_13 fun _ _ R _ _ V x δ 𝔇 _ => ∀ Δ ν (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), IsAlgebraicSubfieldCondition V x Δ ν →
  (∀ a, φ a ∈ V (κ a) ∧ ValuationSubringValuationCondition x subringInProof_16 (φ a)) → ∃ n, 0 < n ∧ n ≤ ν ^ Δ ∧ ∀ k, ∀ g ∈ rangeEqTop x φ κ k, ∀ l, ValuationSubringValuationCondition x subringInProof_16 (optionEquivLeftEqAeval_3 x δ 𝔇 n l g)
def SubringConditionCoeffCondition : Prop := ProConditionCharPCondition → MvPolynomialEvalCondition_4 → ValuationSubringSurjectiveCondition_2 → SubringCondition_22
def CoeffLogCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun c _ R _ _ V x δ 𝔇 d => ∀ (Δ ν : ℕ) (Y : ℝ), IsAlgebraicSubfieldCondition V x Δ ν → (∀ μ, PowLePowRightOneLeTwoCondition Y (𝔇.coeff μ)) →
  d + 2 + Δ + Real.log ν ≤ Y → ∃ (m : ℕ) (φ : Fin m → R), ∃ κ n C K, submoduleInProof_28 V x δ 𝔇 d φ κ n (Y ^ c) C K
def SubringConditionIdealCondition : Prop := SubringCondition_12 → MvPolynomialEvalCondition_4 → UltrafilterDerivationCondition_2 → SubringCondition_22 → CoeffLogCondition
def ElimInrAckCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun _ _ R _ _ V x δ 𝔇 d => ∀ (𝔭 : Ideal R) (J : Finset _) (h : ℕ → ℕ), Monotone h →
  (∀ k, ∀ g ∈ V k, g ∈ 𝔭 → (∀ i ∈ J, δ i g ∈ 𝔭) → ∀ i, δ i g ∈ 𝔭) →
  (∀ k (f : Fin (h k + 1) → R), (∀ i, f i ∈ V k) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∑ i, a i • f i ∈ 𝔭) → ∀ k j,
    ∃ Λ : R →ₗ[ℂ] Fin (j ^ J.card * h (k + j * d)) → ℂ, ∀ r ∈ V k, Λ r = 0 → ∀ l, l.length < j → rangeFilter x δ 𝔇 l r ∈ 𝔭
def LinearMapRangeCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun _ _ R _ _ V x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ n P C K (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O
  (Ξ : Finset A) (η : ℝ) (N : ℕ), submoduleInProof_28 V x δ 𝔇 d φ κ n P C K → mvPolynomialWittVector_2 V x δ 𝔇 ev O → 0 ≤ P → 0 ≤ η →
  (∀ b ∈ Ξ, ev b 1 (aeval x 𝔇) ≠ 0 ∧ W.CardCondition η (ev b 1 ∘ x)) → ∃ C' : ℝ, ∀ (k j q ρ : ℕ) (Λ : R →ₗ[ℂ] Fin ρ → ℂ)
    (E : Fin N → Submodule ℂ R), 0 < q → V k ≤ Submodule.span ℂ {r ∈ V k | ValuationSubringValuationCondition x subringInProof_41 r} →
    (∀ r ∈ V k, Λ r = 0 → ∀ b ∈ Ξ, r ∈ O b j) → (∀ t, ∃ f : Fin ((q + 1) * ρ + 1) → R, (∀ i, f i ∈ V k) ∧
      ∀ a : _ → ℂ, ∑ i, a i • f i ∈ E t → a = 0) →
    ∃ F, MatrixSymCondition V x δ 𝔇 d n P (C' + k * (P + 1) + (k + j) * (P + (d + 1) * η) / q) k F ∧ (∀ b ∈ Ξ, F ∈ O b j) ∧ ∀ t, F ∉ E t
def CardAevalCondition : Prop := E.LieSubgroupCondition → ProConditionCharPCondition → LinearMapRangeCondition
def IntermediateFieldInrInlCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun _ _ R _ _ V x δ 𝔇 d => ∀ N, ∃ C : ℝ, ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) n P B k F j,
  mvPolynomialWittVector_2 V x δ 𝔇 ev O → T.card ≤ N → 0 < n → 0 ≤ P → MatrixSymCondition V x δ 𝔇 d n P B k F → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∉ O b j) →
  ∃ G ∈ V (k + j * d), ValuationSubringValuationCondition x subringInProof_16 G ∧ NumberFieldFinrankCondition_4 x (C + B + j * P) (k + j * d) G ∧ (∀ b ∈ T, ev b 1 G ≠ 0) ∧
    ∀ y i, F ∈ O y (i + j) → G ∈ O y i
def MvPolynomialRingHomCondition : Prop := ∀ (σ : Type) [Fintype σ] (S : Finset (σ → ℂ)) (Φ : MvPolynomial σ ℂ) (m r : ℕ), Φ ≠ 0 →
  (∀ a ∈ S, Φ ∈ RingHom.ker (eval a) ^ m) → Fintype.card σ * Φ.totalDegree < (r + 1) * m →
  ∃ Ψ : MvPolynomial σ ℂ, Ψ ≠ 0 ∧ Ψ.totalDegree ≤ r ∧ ∀ a ∈ S, eval a Ψ = 0
def UnivAevalCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun _ e R _ _ V x δ 𝔇 _ => ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) ν k, ∀ F ∈ V k,
  mvPolynomialWittVector_2 V x δ 𝔇 ev O → CardMonoCondition x Set.univ ν → 0 < k → F ≠ 0 → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∈ O b k) →
  ∃ j ≤ (e + 1) * ν, ∃ Ψ : MvPolynomial _ ℂ, Ψ ≠ 0 ∧ Ψ.IsHomogeneous j ∧ ∀ b ∈ T, ev b 1 (aeval x Ψ) = 0
def IsIntegralElemCondition : Prop := ProConditionCharPCondition → MvPolynomialRingHomCondition → UnivAevalCondition

end PureShimura.AuxiliaryModularForms
