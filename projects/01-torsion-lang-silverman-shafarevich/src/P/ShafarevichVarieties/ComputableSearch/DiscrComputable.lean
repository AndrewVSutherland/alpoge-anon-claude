import P.ShafarevichVarieties.ComputableSearch.IsHomogeneousGen

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl
open Filter hiding map

namespace ProjectiveVarieties.E

structure CardSubMembershipCondition where
  (s N n d a b e T : ℕ)
  G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N ℂ
  y : Fin T → ℂ
  g : Matrix (Fin N) (Fin N) ℂ

def CardSubMembershipCondition.le (D : CardSubMembershipCondition) (σ : ℕ) : Prop := D.s + D.N + D.n + D.d + D.a + D.b + D.e + D.T ≤ σ ∧ ∀ j, (D.G j).totalDegree ≤ σ

def SubMonotoneRelRelMapData (P : CardSubMembershipCondition → ℕ → ℕ → Prop) : Prop := ∀ D, ∃ k, ∀ E, P D k E

def ComputableCondition_4 (P : CardSubMembershipCondition → ℕ → ℕ → Prop) : Prop := ∀ E : ℕ → ℕ → ℕ, Computable₂ E →
  affineHeightIdeal fun σ c => ∀ D : CardSubMembershipCondition, D.le σ → ∃ k ≤ c, P D k (E σ k)

def CardSubMembershipCondition.MatrixMvPolynomialMatrixZeroLocus (D : CardSubMembershipCondition) (k : ℕ) : Prop := ∀ e ≤ k, IsHomogeneousSubalgebraCondition D.n D.d D.a D.b e D.G

def DetInrGtCondition (D : CardSubMembershipCondition) (k toTInProof : ℕ) : Prop := D.g.det ≠ 0 → (∀ Y, instMulActionInProof Y (inrGt_2 D.G) = 0 → Y = 0) →
  (∀ α, (inrGt_2 D.G).coeff α ∈ existsNeZeroInjective D.y) → (∀ α, (aevalInProof D.g (inrGt_2 D.G)).coeff α ∈ existsNeZeroInjective D.y) → ∀ i j, AlgImpl k D.y (D.g i j)

def SubalgebraCondition_7 (D : CardSubMembershipCondition) (k toTInProof : ℕ) : Prop := D.MatrixMvPolynomialMatrixZeroLocus k → (∀ j, subalgebraInProof (existsNeZeroInjective D.y) D.d (D.G j)) → EffectiveFormValCondition D.n D.a D.b k D.G D.y

def InrGtCondition_2 (D : CardSubMembershipCondition) (k E : ℕ) : Prop := 0 < D.a ∧ D.b = 0 → D.MatrixMvPolynomialMatrixZeroLocus k →
  CoeffMatrixCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e (inrGt_2 D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, ValConditionCondition E k D.y τ ∧ MatrixAlgCondition k (inrGt_2 D.G) D.y τ

def InrGtCondition_3 (D : CardSubMembershipCondition) (k E : ℕ) : Prop := 0 < D.a ∧ 0 < D.b → D.MatrixMvPolynomialMatrixZeroLocus k →
  CoeffMatrixCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e (inrGt_2 D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, EffectiveFormInjectiveCondition_2 E k D.y τ ∧ MatrixAlgCondition k (inrGt_2 D.G) D.y τ

def ComputableMonotoneCondition_2 : Prop := ∀ f : ℕ → ℕ, Computable f → ∃ g : ℕ → ℕ, Computable g ∧ Monotone g ∧ f ≤ g

def CharZeroIntermediateFieldCondition_29 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → DerivationAckMembershipCondition ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, EffectiveFormInjectiveCondition_2 E k y τ

def ProjectiveVarietiesCondition_15 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), EffectiveFormInjectiveCondition_2 E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ EffectiveFormInjectiveCondition_2 E k y τ

def CharZeroAbsoluteValueCondition_11 : Prop := affineHeightIdeal fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K]
  (y : Fin T → K) (τ : Fin p → K) (z : Fin q → K) (t : Fin h → Fin q → Fin p → K) (π : (Fin m → Fin p) → K)
  (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (logLeNatAbs : Fin m → Fin q → K) (o : Option (Fin p)), k + q + h + m ≤ σ →
  (∀ l, z l ≠ 0) → (∀ j i a, v i a = ∑ l, t j l a * logLeNatAbs i l) →
  (MvPolynomialSubmoduleSubgroupData k (fun _ : Unit => (0 : K)) (fun j (u : Option (Fin p) × (Fin m → Fin q)) =>
      projectiveVarieties (u.1.elim 1 τ * singleIdentity_2 π (t j ∘ u.2))) (fun _ _ => 0) → ∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, w (logLeNatAbs i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * singleIdentity_2 π v) ≤ c * Λ ^ m) ∧
      (IsNonarchimedean w → w (c * (o.elim 1 τ * singleIdentity_2 π v)) ≤ Λ ^ m)) ∧
  (MvPolynomialSubmoduleSubgroupData k y (fun j => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => projectiveVarieties (u.1.elim 1 τ * singleIdentity_2 π (t j ∘ u.2)))
      fun l : Fin q ⊕ Fin q => projectiveVarieties_3 (t j (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) (fun _ _ => 0) →
    IsNonarchimedean w → w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ i l, w (z l) = 1 → w (logLeNatAbs i l) ≤ 1) →
      w (o.elim 1 τ * singleIdentity_2 π v) ≤ 1)

def NumberFieldHeightCondition_4 : Prop := affineHeightIdeal fun σ c => ∀ (k T : ℕ) (K : Type) [Field K] [NumberField K] (y : Fin T → K) (x : K), k + T ≤ σ →
  ValCondition k y x → Height.logHeight₁ x ≤ c * (finrank ℚ K + ∑ i, Height.logHeight₁ (y i))

def ComputableNumberFieldCondition_10 : Prop := ∃ E : ℕ → ℕ, Computable E ∧ affineHeightIdeal fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + T + finrank ℚ K ≤ σ → 0 < M → EffectiveFormInjectiveCondition_2 (E σ) k y τ →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i, y i ∈ O) → ∀ a, Height.logHeight₁ (τ a) ≤
    c * (1 + Real.log M + Real.log |(discr K : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (σ + 1)

def NumberFieldCondition_42 (Q : ∀ (_σ _c s N _n _d _a _b : ℕ) (K : Type) [Field K] [NumberField K] (_ : LieSubmoduleSubmoduleCondition_2 s N K), Prop) : Prop :=
  affineHeightIdeal fun σ c => ∀ (s N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (F : LieSubmoduleSubmoduleCondition_2 s N K), s + N + n + d + a + b ≤ σ →
    0 < a → ArithmeticActionMvPolynomial n d a b F → Q σ c s N n d a b K F

def subalgebraMvPolynomial {K : Type} [Field K] (M : ℕ) (P : ValuationSubring K → Prop) : Prop := ∀ O : ValuationSubring K,
  O.valuation (M : K) = 1 → P O

def NumberFieldIdealCondition_5 : Prop := ∃ c, ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ valuationLePow c (finrank ℚ K) |(discr K : ℝ)| ∧
    DerivationMvPolynomialCondition (D * valuationLePow c (finrank ℚ K) |(discr K : ℝ)|) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, DerivationMvPolynomialCondition (D * valuationLePow c (finrank ℚ K) |(discr K : ℝ)|) ((y - D * z : 𝓞 K) : K)

def NumberFieldMatrixCondition_23 : Prop := affineHeightIdeal fun σ c => ∀ (μ ν K : Type) [Fintype μ] [DecidableEq μ] [Fintype ν] [Field K] [NumberField K]
  (A : Matrix μ ν K) (M : ℕ) (H : ℝ), Fintype.card μ + Fintype.card ν ≤ σ → 0 < M → 1 ≤ H → (∀ i j, CardNatAbsCondition H (A i j)) →
  (subalgebraMvPolynomial M fun O => (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) → ∃ B : Matrix ν μ K,
    A * B = 1 ∧ ∀ i j, CardNatAbsCondition (valuationLePow c (finrank ℚ K) (H * |(discr K : ℝ)|)) (B i j) ∧ subalgebraMvPolynomial M fun O => B i j ∈ O

def TendstoFinsetSumCondition : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] (F : LieSubmoduleSubmoduleCondition_2 s N k), (d.factorial : k) ≠ 0 → SupportElimInrCondition d F →
  ((∀ z : elimInr s N → Fin (d + 1), eval (fun q => ((z q : ℕ) : k)) F = 0) → F = 0) ∧ ∀ β, valueEqZero_11 d F β ∈
    Submodule.span k (Set.range fun z : elimInr s N → Fin (d + 1) => evalEqUniv F fun q => ((z q : ℕ) : k))

def CoeffFinrankCondition : Prop := NumberFieldCondition_42 fun _ c _ N n d _ _ K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (∀ α, CardNatAbsCondition H (F.coeff α)) →
  (subalgebraMvPolynomial M fun O => MvPolynomialSubtypeCondition (N - (n + 1)) d O F) → ∃ e ≤ c, ∃ y : Fin c → K, CoeffMatrixCondition (existsNeZeroInjective y) (N - (n + 1)) e F ∧
    ∀ i, CardNatAbsCondition (valuationLePow c (finrank ℚ K) (H * |(discr K : ℝ)|)) (y i) ∧ subalgebraMvPolynomial (M * d.factorial) fun O => y i ∈ O

def FinrankCondition_2 : Prop := NumberFieldCondition_42 fun σ c _ _ _ _ _ _ K _ _ F => ∀ (k T p : ℕ) (φ : K →+* ℂ) (y : Fin T → K) (τ : Fin p → K)
  (H : ℝ), k ≤ σ → p ≤ σ → 1 ≤ H → MatrixAlgCondition k (map φ F) (φ ∘ y) (φ ∘ τ) → (∀ i, CardNatAbsCondition H (τ i)) →
    NumberFieldFinrankCondition_66 (c * finrank ℚ K) (valuationLePow c (finrank ℚ K) H) F

def FinrankDiscrCondition_2 : Prop := NumberFieldCondition_42 fun _ c _ N n d _ b K _ _ F => b = 0 → ∀ M : ℕ, 0 < M →
  (subalgebraMvPolynomial M fun O => MvPolynomialSubtypeCondition (N - (n + 1)) d O F) → NumberFieldFinrankCondition_66 (c * finrank ℚ K) (valuationLePow c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

def ComputableFinrankCondition : Prop := ∀ J : ℕ → ℕ, Computable J → NumberFieldCondition_42 fun σ c _ N n d _ b K _ _ F => 0 < b → finrank ℚ K ≤ σ →
  ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (subalgebraMvPolynomial M fun O => MvPolynomialSubtypeCondition (N - (n + 1)) d O F) → (∀ α, CardNatAbsCondition H (F.coeff α)) →
    ∃ c₀ ≤ c, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ J c₀ →
      NumberFieldFinrankCondition_66 (c₀ * finrank ℚ K) (valuationLePow c (finrank ℚ K) (M * |(discr K : ℝ)|) * H') F

def DetCondition_7 : Prop := affineHeightIdeal fun σ c => 0 < c ∧ ∀ (s N n d a b : ℕ) (k : Type) [Field k] (F : LieSubmoduleSubmoduleCondition_2 s N k), s + N + d ≤ σ →
  (c : k) ≠ 0 → 0 < a → 0 < d → SupportElimInrCondition d F → F ≠ 0 → IdealMvPolynomialCutMoveData n d a b (colLeSpan d F) → ∃ I, (matrixInProof_85 I F).det ≠ 0

def ProjectiveVarietiesCondition_17 : Prop := NumberFieldCondition_42 fun _ c _ N n d a b _ _ _ F => 0 < c ∧ subalgebraMvPolynomial c fun O => SubgroupConditionComapCondition n d a b O F →
  MvPolynomialSubtypeCondition (N - (n + 1)) d O F

def CoeffAevalCondition : Prop := NumberFieldCondition_42 fun _ c _ N _ _ _ _ K _ _ F => ∀ (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (∀ α, CardNatAbsCondition H (F.coeff α) ∧ CardNatAbsCondition H ((aevalInProof g.val F).coeff α)) → ∀ i j, CardNatAbsCondition (valuationLePow c (finrank ℚ K) H) (g.val i j)

def CoeffFinrankCondition_2 : Prop := NumberFieldCondition_42 fun _ c s N n d a b K _ _ F => ∀ (φ : K →+* ℂ) (H : ℝ), 1 ≤ H → (∀ α, DerivationMvPolynomialCondition H (F.coeff α)) →
  ∃ (D k e' : ℕ) (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N (𝓞 K)) (γ : singleIdentityLeD N n a ℂ) (Z : Set ℂ), 0 < D ∧ (D : ℝ) ≤ valuationLePow c (finrank ℚ K) H ∧
    n + 1 ≤ N ∧ (∀ j, (G j).IsHomogeneous d) ∧ gen (toAffinePoint (algebraMap (𝓞 K) K) G) = gen (valueEqZero_11 d F) ∧
    (∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α)) ∧ (∀ t ∈ Z, ∃ x : 𝓞 K, φ x = D * t) ∧
    IsHomogeneousSubalgebraCondition_2 Z n a b k e' (toAffinePoint (φ.comp (algebraMap (𝓞 K) K)) G) γ ∧ MatrixEvalCondition Z k (toAffinePoint (φ.comp (algebraMap (𝓞 K) K)) G)

def CoeffFinrankCondition_4 : Prop := NumberFieldCondition_42 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, DerivationMvPolynomialCondition H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ valuationLePow c (finrank ℚ K) H ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    subalgebraMvPolynomial D fun O : ValuationSubring L => SubgroupConditionIdealCondition n d a b O (map (algebraMap K L) F)

def CoeffFinrankCondition_3 : Prop := NumberFieldCondition_42 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, DerivationMvPolynomialCondition H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ valuationLePow c (finrank ℚ K) H ∧ ∀ O : ValuationSubring K, CondSuccCondition n a b O (D : K) (colLeSpan d F)

def MatrixCoeffCondition : Prop := NumberFieldCondition_42 fun _ c s N _ d _ _ K _ _ F => ∀ H : ℝ, 1 ≤ H →
  (∀ (g : Matrix (Fin N) (Fin N) K), (∀ α, DerivationMvPolynomialCondition H (F.coeff α)) → (∀ i j, DerivationMvPolynomialCondition H (g i j)) →
    ∀ α, DerivationMvPolynomialCondition (c * H ^ c) ((aevalInProof g F).coeff α)) ∧ ((∀ α, CardNatAbsCondition H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, DerivationMvPolynomialCondition (c * H ^ c) ((C ((t : K) ^ ((s + 1) * d)) * F).coeff α))

def FinrankDiscrCondition_4 : Prop := NumberFieldCondition_42 fun σ c _ N n d a b K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
  (subalgebraMvPolynomial M fun O => SubgroupConditionComapCondition n d a b O F) → NumberFieldFinrankCondition_66 (σ * finrank ℚ K) H F →
    ∃ g : GL (Fin N) K, ∀ α, DerivationMvPolynomialCondition (valuationLePow c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((aevalInProof g.val F).coeff α)

def AevalCoeffCondition_2 : Prop := NumberFieldCondition_42 fun _ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (subalgebraMvPolynomial M fun O => SubgroupConditionComapCondition n d a b O F) → (∀ α, DerivationMvPolynomialCondition H ((aevalInProof g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ valuationLePow c (finrank ℚ K) H ∧ ValuationSubringValuationCondition_6 M D g

def NumberFieldFinrankCondition_121 : Prop := affineHeightIdeal fun σ c => ∀ N ≤ σ, ∀ (K : Type) [Field K] [NumberField K] (M D : ℕ) (g : GL (Fin N) K),
  0 < D → ValuationSubringValuationCondition_6 M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ valuationLePow c (finrank ℚ K) |(discr K : ℝ)| ∧
    ValuationSubringValuationCondition_6 (M * t) 1 (g * γ) ∧ ∀ i j, DerivationMvPolynomialCondition (valuationLePow c (finrank ℚ K) (D * |(discr K : ℝ)|)) ((D : K) * γ.val i j)

def ComputableFinrankCondition_2 : Prop := ∃ c₁ : ℕ → ℕ, Computable c₁ ∧ NumberFieldCondition_42 fun σ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (H : ℝ), 0 < M →
  1 ≤ H → (subalgebraMvPolynomial M fun O => SubgroupConditionComapCondition n d a b O F) → NumberFieldFinrankCondition_66 (σ * finrank ℚ K) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ valuationLePow (c₁ N) (finrank ℚ K) |(discr K : ℝ)| ∧ ValuationSubringValuationCondition_6 (M * t) 1 g ∧
      ∀ α, CardNatAbsCondition (valuationLePow c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((aevalInProof g.val F).coeff α)

def FinrankDiscrCondition (ok : ℕ → ℕ → ℕ → Prop) : Prop := NumberFieldCondition_42 fun σ c _ N n d a b K _ _ F => ok b (finrank ℚ K) σ → ∀ M : ℕ, 0 < M →
  (subalgebraMvPolynomial M fun O => SubgroupConditionComapCondition n d a b O F) →
    ∃ g : GL (Fin N) K, ∀ α, DerivationMvPolynomialCondition (valuationLePow c (finrank ℚ K) (M * |(discr K : ℝ)|)) ((aevalInProof g.val F).coeff α)

def HeightOneSpectrumGoodReduction : Prop := NumberFieldCondition_42 fun _ c _ N n d a b K _ _ F => ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
  IdealMvPolynomialCutMoveData n d a b (colLeSpan d F) → (∀ v ∉ S, GoodReductionImpl n d a b (v.valuation K).valuationSubring (colLeSpan d F)) →
    ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ valuationLePow c (finrank ℚ K) |(discr K : ℝ)| ∧
      subalgebraMvPolynomial (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => SubgroupConditionComapCondition n d a b O (C (u : K) * aevalInProof g.val F)

def NumberFieldHeightOneSpectrum_21 (ok : ℕ → ℕ → ℕ → Prop) : Prop := affineHeightIdeal fun σ c => ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), N + d + a + b ≤ σ → 0 < a → ok b (finrank ℚ K) σ →
  IdealMvPolynomialCutMoveData n d a b I → MvPolynomialIsHomogeneousCondition_13 I → (∀ v ∉ S, GoodReductionImpl n d a b (v.valuation K).valuationSubring I) →
    ∃ (g : GL (Fin N) K) (G : Set (AddSubmonoidSubmoduleCarrier N K)), (∀ f, f ∈ move g I ↔ IsSaturated (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ (2 * finrank ℚ K) ^ c * SmoothHypersurfaces.EffectiveCase.cond S

def NumberFieldIdealCondition_10 : Prop := ∀ (N d : ℕ) (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset (Ideal (AddSubmonoidSubmoduleCarrier N K)), (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * ((d + 1) ^ N) ^ 2 * B) ∧ ∀ J, J ∈ T ↔
    ∃ G : Set (AddSubmonoidSubmoduleCarrier N K), (∀ f, f ∈ J ↔ IsSaturated (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B

end ProjectiveVarieties.E
