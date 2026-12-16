import P.ShafarevichVarieties.EffectiveSzpiroAndCount.Cond
import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module
open Filter hiding map

namespace SmoothHypersurfaces.EffectiveFormImpl

section CMFieldPropertiesImpl
variable {ι κ L : Type} [Fintype ι] [Field L] {p c : ℕ}

def residueIdentity {b : ℕ} (a : (Fin b → Option ι) → ℤ) : MvPolynomial ι ℤ := ∑ w, C (a w) * ∏ j, (w j).elim 1 X

def submoduleInProof_6 (b : ℕ) (P : MvPolynomial ι ℤ) : Prop := ∃ a : (Fin b → Option ι) → ℤ, (∀ w, (a w).natAbs ≤ b) ∧ P = residueIdentity a

def Val (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ P, submoduleInProof_6 b P ∧ aeval y P = t

def ValCondition (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ s, s ≠ 0 ∧ Val b y s ∧ Val b y (s * t)

def AlgImpl (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ a : Fin b → L, a ≠ 0 ∧ (∀ k, Val b y (a k)) ∧ ∑ k, a k * t ^ (k : ℕ) = 0

def LeadInlCarrier (E : ℕ) (τ : ι → L) : Prop := ∀ P, submoduleInProof_6 E P → aeval τ P = 0 → P = 0

def SubmonoidMatrixSubmoduleIdealData (b : ℕ) (τ : ι → L) (u : L) (v : ι → L) : Prop := ∃ R : MvPolynomial (Option ι) ℤ, submoduleInProof_6 b R ∧
  aeval (fun o : Option ι => o.elim u τ) R = 0 ∧ aeval (fun o : Option ι => o.elim u τ) (pderiv none R) ≠ 0 ∧
    ∀ a, aeval (fun o : Option ι => o.elim u τ) (pderiv (some a) R) +
      v a * aeval (fun o : Option ι => o.elim u τ) (pderiv none R) = 0

def MvPolynomialSubmoduleSubgroupData (b : ℕ) (y : ι → L) (h h' : Fin c → κ → L) : Prop := ∀ k : Fin c → κ, ∃ N ≤ b, 0 < N ∧ ∃ Q : Fin c → L,
  (∀ j, Val b (Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j))) (Q j)) ∧ (N : L) = ∑ j, h j (k j) * Q j

def arithmeticEqMvPolynomial (u : Fin p → L) (v : Fin p → Fin p → L) : L := (Matrix.of fun a i => v a i / u i).det

def factorialBound (s : L) (τ u : Fin p → L) (ξ : L) : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p) → L :=
  Sum.elim (fun i => s / i.elim 1 τ) fun o => o.elim ξ⁻¹ (Sum.elim u fun i => (u i)⁻¹)

def ValConditionCondition (E b : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ c ≤ b, ∃ m ≤ b, ∃ (u : Fin c → Fin p → L)
  (v : Fin c → Fin p → Fin p → L) (ξ : Fin c → L) (f : L), LeadInlCarrier E τ ∧ f ≠ 0 ∧ ValCondition b y f ∧ (∀ a, τ a ≠ 0 ∧ ValCondition b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ arithmeticEqMvPolynomial (u j) (v j) ≠ 0 ∧ ValCondition b y (ξ j) ∧ ∀ i, ValCondition b y (u j i) ∧ SubmonoidMatrixSubmoduleIdealData b τ (u j i) fun a => v j a i) ∧
  MvPolynomialSubmoduleSubgroupData b (fun _ : Unit => (0 : L)) (fun j (i : Option (Fin p)) => arithmeticEqMvPolynomial (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  MvPolynomialSubmoduleSubgroupData b y (fun j => factorialBound ((arithmeticEqMvPolynomial (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

def MatrixAlgCondition_2 {n : ℕ} (E b : ℕ) (F : MvPolynomial (Fin n) L) (y : ι → L) : Prop := ∃ p ≤ b, ∃ τ : Fin p → L,
  ValConditionCondition E b y τ ∧ ∃ g g' : Matrix (Fin n) (Fin n) L, g * g' = 1 ∧ (∀ i j, AlgImpl b y (g i j)) ∧
    ∀ α, AlgImpl b τ ((subst g F).coeff α)

end CMFieldPropertiesImpl

abbrev toLexInProof (n d N : ℕ) : Type := (Fin d → Fin n) ⊕ (Fin n × Fin n) × (Fin N → Option (Fin n))

section
variable {n d N : ℕ} {A : Type} [CommRing A]

def submoduleSubfieldZMod_3 (y : toLexInProof n d N → A) : MvPolynomial (Fin n) A := ∑ w : Fin d → Fin n, C (y (.inl w)) * ∏ j, X (w j)

def mvPolynomialInProof_501 (y : toLexInProof n d N → A) (i j : Fin n) : MvPolynomial (Fin n) A :=
  ∑ w : Fin N → Option (Fin n), C (y (.inr ((i, j), w))) * ∏ k, (w k).elim 1 X

def CompletionCondition (y : toLexInProof n d N → A) : Prop := ∀ i, X i ^ N = ∑ j, mvPolynomialInProof_501 y i j * pderiv j (submoduleSubfieldZMod_3 y)
end

def affineHeightIdeal (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, P σ (c σ)

def PrimrecFactorialCondition : Prop := ∀ f g : ℕ → ℕ, (Primrec f → Primrec g → (Primrec fun σ => f σ + g σ) ∧ (Primrec fun σ => f σ * g σ) ∧
    (Primrec fun σ => f σ ^ g σ) ∧ Primrec fun σ => (f σ).factorial) ∧ (Computable f → Computable g →
  (Computable fun σ => f σ + g σ) ∧ (Computable fun σ => f σ * g σ) ∧ (Computable fun σ => f σ ^ g σ) ∧
    Computable fun σ => (f σ).factorial)

def MvPolynomialTotalDegreeCondition_9 : Prop := ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι ℤ) (b : ℕ),
  (P.totalDegree ≤ b → (∀ α, (P.coeff α).natAbs ≤ b) → submoduleInProof_6 b P) ∧ (∀ᶠ b' in atTop, submoduleInProof_6 b' P) ∧ (submoduleInProof_6 b P →
    (∀ b', b ≤ b' → submoduleInProof_6 b' P) ∧ P.totalDegree ≤ b ∧ ∑ α ∈ P.support, (P.coeff α).natAbs ≤ b * (Fintype.card ι + 1) ^ b)

def SizedImpl : Prop := ∀ (ι L : Type) [Fintype ι] [Field L] [CharZero L] (y : ι → L) (t : L),
  (t ∈ IntermediateField.adjoin ℚ (Set.range y) → ∀ᶠ b in atTop, ValCondition b y t) ∧
  (IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) t → (∀ᶠ b in atTop, AlgImpl b y t) ∧
    ∀ [DecidableEq ι] (D : ι → Derivation ℚ L L), (∀ a i, D a (y i) = if a = i then 1 else 0) →
      ∀ᶠ b in atTop, SubmonoidMatrixSubmoduleIdealData b y t fun a => D a t)

def HeightTransferImpl : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E b p : ℕ) (y : ι → K),
  (∀ t, AlgImpl b (φ ∘ y) (φ t) ↔ AlgImpl b y t) ∧ ∀ τ' : Fin p → L, ValConditionCondition E b (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ ValConditionCondition E b y τ

def CharZeroAbsoluteValueCondition_3 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
  (w : AbsoluteValue L ℝ), MvPolynomialSubmoduleSubgroupData b y h h' → (∀ i, w (y i) ≤ 1) →
  (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k))

def CharZeroValuationSubringCondition_20 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Finite κ] [Field L] [CharZero L] (c : ℕ) (y : ι → L)
  (h h' : Fin c → κ → L), (∀ O : ValuationSubring L, Over ℚ O → (∀ i, y i ∈ O) →
    ∃ j, ∀ k, h' j k ∈ O → 1 ≤ O.valuation (h j k)) → ∀ᶠ b in atTop, MvPolynomialSubmoduleSubgroupData b y h h'

def TopIntSmulSubData : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K) (f : K),
  AlgebraicIndependent ℚ τ → (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * ackMembership τ i * ρ ^ m ∈ O) →
  ∃ (c : ℕ) (u : Fin c → Fin p → K) (ξ : Fin c → K) (D : Fin c → Fin p → Derivation ℚ K K),
    (∀ j, ξ j ≠ 0 ∧ arithmeticEqMvPolynomial (u j) (fun a i => D j a (u j i)) ≠ 0 ∧ (∀ a i, D j a (τ i) = if a = i then 1 else 0) ∧
      ∀ i, u j i ∈ IntermediateField.adjoin ℚ (Set.range τ)) ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ j, ξ j ∈ O ∧
      (∀ i, f * ackMembership τ i / (arithmeticEqMvPolynomial (u j) (fun a i => D j a (u j i)) * ξ j) ^ m ∈ O) ∧
        ((∀ i, y i ∈ O) → O.valuation (ξ j) < 1 ∨ ∀ i, O.valuation (u j i) = 1)

def CharZeroIntermediateFieldCondition_17 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (f : K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * ackMembership τ i * ρ ^ m ∈ O) →
      ∀ᶠ b in atTop, ∀ E, ValConditionCondition E b y τ

def IsHomogeneousIsSmoothFormCondition_3 : Prop := ∀ (n d N : ℕ) (A : Type) [CommRing A], (∀ y : toLexInProof n d N → A, (submoduleSubfieldZMod_3 y).IsHomogeneous d ∧
    (CompletionCondition y → IsSmoothForm (submoduleSubfieldZMod_3 y)) ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), submoduleSubfieldZMod_3 (φ ∘ y) = map φ (submoduleSubfieldZMod_3 y) ∧
      (CompletionCondition y → CompletionCondition (φ ∘ y)) ∧ (Function.Injective φ → CompletionCondition (φ ∘ y) → CompletionCondition y)) ∧
  ∀ (F : MvPolynomial (Fin n) A) (G : Fin n → Fin n → MvPolynomial (Fin n) A), F.IsHomogeneous d →
    (∀ i j, (G i j).totalDegree ≤ N) → ∃ y : toLexInProof n d N → A, submoduleSubfieldZMod_3 y = F ∧ mvPolynomialInProof_501 y = G

def SubMonotoneRelRelMapData : Prop := ∀ (n d N : ℕ) (y : toLexInProof n d N → ℂ), 3 ≤ d → CompletionCondition y → ∀ᶠ b in atTop, ∀ E, MatrixAlgCondition_2 E b (submoduleSubfieldZMod_3 y) y

def ComputableConditionCondition : Prop := ∀ E : ℕ → ℕ, Primrec E → affineHeightIdeal fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ N ≤ σ, ∀ y : toLexInProof n d N → ℂ,
  3 ≤ d → CompletionCondition y → ∃ b ≤ c, MatrixAlgCondition_2 (E b) b (submoduleSubfieldZMod_3 y) y

def NumberFieldPolynomialCondition : Prop := ∀ (b : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (τ : ι → K) (u : K) (v : ι → K),
  SubmonoidMatrixSubmoduleIdealData b τ u v → Height.logHeight₁ u ≤ b * ∑ a, Height.logHeight₁ (τ a) + finrank ℚ K * (b * (Fintype.card ι + 4))

def PrimrecNumberFieldCondition : Prop := ∃ E : ℕ → ℕ, Primrec E ∧ affineHeightIdeal fun σ c => ∀ (b p N : ℕ) (ι K : Type) [Fintype ι] [Field K]
  [NumberField K] (y : ι → K) (τ : Fin p → K), b ≤ σ → p ≤ b → 0 < N → ValConditionCondition (E b) b y τ →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ (2 * finrank ℚ K) ^ c * (1 + Real.log N + Real.log |(discr K : ℝ)|)

def MvPolynomialIsHomogeneousCondition_41 : Prop := ∀ (n e : ℕ) (L : Type) [Field L] (P : Fin n → MvPolynomial (Fin n) L), 0 < e →
  (∀ j, (P j).IsHomogeneous e) → (∀ i, ∃ k : ℕ, X i ^ k ∈ Ideal.span (Set.range P)) →
    ∀ i, X i ^ (n * e + 1) ^ n ∈ Ideal.span (Set.range P)

def IsHomogeneousAddSubmonoidCondition : Prop := affineHeightIdeal fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∃ e : MvPolynomialCertIsHomogeneousData n d, e.N ≤ c ∧ d ≤ e.N ∧
  (∀ l i j, (e.G l i j).IsHomogeneous (e.N - (d - 1))) ∧ ∀ (F : addSubmonoidInProof n) (H : ℝ), 1 ≤ H → (∀ α, ‖F.coeff α‖ ≤ H) →
    ∀ l, ‖val F (e.φ l)‖ ≤ c * H ^ c ∧ ∀ i j β, ‖val F ((e.G l i j).coeff β)‖ ≤ c * H ^ c

def CoeffFinrankCondition : Prop := ∀ (n d N : ℕ) (e : MvPolynomialCertIsHomogeneousData n d) (K : Type) [Field K] [CharZero K] (F : MvPolynomial (Fin n) K), 0 < d →
  0 < N → (∀ l i j, (e.G l i j).totalDegree ≤ e.N) → F.IsHomogeneous d → AlgebraicNumbersFixedClassesPadic N F → ∃ y : toLexInProof n d e.N → K,
    submoduleSubfieldZMod_3 y = F ∧ CompletionCondition y ∧ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → ∀ i, y i ∈ O

def valuationLePow (c r : ℕ) (H : ℝ) : ℝ := (2 * H) ^ (2 * r) ^ c

def SmoothHypersurfacesEffectiveForm : Prop := ∀ (c c' r r' k : ℕ) (H H' : ℝ), 1 ≤ r → 1 ≤ H → H ≤ valuationLePow c r H ∧ (k : ℝ) ≤ valuationLePow k r H ∧
  (c ≤ c' → r ≤ r' → H ≤ H' → valuationLePow c r H ≤ valuationLePow c' r' H') ∧ valuationLePow c r H * valuationLePow c' r H ≤ valuationLePow (c + c' + 1) r H ∧
  valuationLePow c r H ^ k ≤ valuationLePow (c + k) r H ∧ valuationLePow c r H ^ r ≤ valuationLePow (c + 1) r H ∧
  (r' ≤ k * r → valuationLePow c r' (valuationLePow c' r H) ≤ valuationLePow (c * (k + 1) + c' + 1) r H ∧ (r'.factorial : ℝ) ≤ valuationLePow (2 * k + 2) r H) ∧
  Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ valuationLePow (c + 1) r H ∧ r * Real.log (valuationLePow c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H)

def NumberFieldAlgCondition : Prop := affineHeightIdeal fun σ c => ∀ b ≤ σ, ∀ p ≤ σ, ∀ (L : Type) [Field L] [NumberField L] (a : Fin p → L) (y : L)
  (H : ℝ), 1 ≤ H → (∀ i, CardNatAbsCondition H (a i)) → AlgImpl b a y → CardNatAbsCondition (valuationLePow c (finrank ℚ L) H) y

def FinrankDiscrCondition_2 : Prop := affineHeightIdeal fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → AlgebraicNumbersFixedClassesPadic N F →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin n) L), finrank ℚ L ≤ c * finrank ℚ K ∧
      ∀ α, CardNatAbsCondition (valuationLePow c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val (map (algebraMap K L) F)).coeff α)

def NumberFieldMvPolynomialCondition_83 : Prop := affineHeightIdeal fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∀ (L : Type) [Field L] [NumberField L]
  (F : MvPolynomial (Fin n) L) (H : ℝ), 1 ≤ H → F.IsHomogeneous d → IsSmoothForm F → (∀ α, CardNatAbsCondition H (F.coeff α)) →
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ valuationLePow c (finrank ℚ L) H ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      lamInProof d D (valuationLePow c (finrank ℚ L) H) (map (algebraMap L L') (C ((b : L) ^ d) * F))

def AddSubmonoidIsHomogeneousCondition_6 : Prop := affineHeightIdeal fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ (F : addSubmonoidInProof n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
  (∀ g : GL (Fin n) ℂ, 3 ≤ d → EqvMvPolynomialCondition d H F → EqvMvPolynomialCondition d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c * H ^ 2) ∧
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) →
      ∀ α, ‖(subst g F).coeff α‖ ≤ c * H * B ^ d

def FreeNormedAddCommGroupCondition : Prop := ∀ (m : ℕ) (M V : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) →
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ (6 * m + 13) ^ m * ‖Q x‖

def NumberFieldIsGaloisCondition_26 : Prop := affineHeightIdeal fun σ c => ∀ n ≤ σ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois ℚ L] (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
  (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧
    ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
  (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
    ∃ γ : GL (Fin n) K, ∀ i j,
      DerivationMvPolynomialCondition (valuationLePow c (finrank ℚ K) 1 * finrank ℚ L ^ 4 * b * N * |(discr K : ℝ)| * B)
        (((g⁻¹).val * γ.val.map (algebraMap K L)) i j)

def NumberFieldHeightOneSpectrum_24 : Prop := affineHeightIdeal fun σ c => ∀ n ≤ σ, ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K), (∀ v ∉ S, g v = 1) →
    ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ valuationLePow c (finrank ℚ K) |(discr K : ℝ)| ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1

def FinrankDiscrCondition : Prop := affineHeightIdeal fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → AlgebraicNumbersFixedClassesPadic N F →
    ∃ g : GL (Fin n) K, ∀ α, DerivationMvPolynomialCondition (valuationLePow c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α)

def NumberFieldCardCondition_9 : Prop := ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset K, (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * B) ∧ ∀ x : K, Height.logHeight₁ x ≤ B → x ∈ T

structure ConductorLevelGenConditionSearchData : Prop where
  C0 : PrimrecFactorialCondition
  C1 : MvPolynomialTotalDegreeCondition_9
  C2Impl : MvPolynomialTotalDegreeCondition_9 → SizedImpl
  fEqFinrank : HeightTransferImpl
  logHeightDistinct : MvPolynomialTotalDegreeCondition_9 → CharZeroAbsoluteValueCondition_3
  matrixLeSubmodule : MvPolynomialTotalDegreeCondition_9 → CharZeroValuationSubringCondition_20
  evalNeEvalEval : SizedImpl → CharZeroValuationSubringCondition_20 → TopIntSmulSubData → CharZeroIntermediateFieldCondition_17
  xMemCard : IsHomogeneousIsSmoothFormCondition_3
  derivativeEqSubmodule : MvPolynomialIsHomogeneousCondition_3 → MvPolynomialIsHomogeneousCondition_6 → SizedImpl → HeightTransferImpl → CharZeroIntermediateFieldCondition_17 → IsHomogeneousIsSmoothFormCondition_3 → SubMonotoneRelRelMapData
  CardMvPolynomialCondition : MvPolynomialTotalDegreeCondition_9 → NumberFieldPolynomialCondition
  D0Impl : SmoothHypersurfacesEffectiveForm
  D1 : MvPolynomialIsHomogeneousCondition_41
  D2 : PrimrecFactorialCondition → MvPolynomialIsHomogeneousCondition_41 → IsHomogeneousAddSubmonoidCondition
  MatrixIntermediateFieldCondition_2 : MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → IsHomogeneousIsSmoothFormCondition_3 → CoeffFinrankCondition
  submonoidCondition : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → MvPolynomialTotalDegreeCondition_9 → NumberFieldAlgCondition
  MatrixSubringIdentityCondition : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → MvPolynomialIsHomogeneousCondition_3 → NumberFieldExpCondition → HeightTransferImpl → IsHomogeneousIsSmoothFormCondition_3 → ComputableConditionCondition → PrimrecNumberFieldCondition → IsHomogeneousAddSubmonoidCondition → CoeffFinrankCondition → NumberFieldAlgCondition → FinrankDiscrCondition_2
  submonoidInProof_8 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → IsHomogeneousAddSubmonoidCondition → MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldMvPolynomialCondition_83
  hMap_41 : PrimrecFactorialCondition → MvPolynomialIsHomogeneousCondition_3 → AddSubmonoidIsHomogeneousCondition_6
  primrecInProof_3 : FreeNormedAddCommGroupCondition
  hMap_93 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → CharZeroValuationSubringCondition → FreeNormedAddCommGroupCondition → NumberFieldIsIntegralCondition → NumberFieldTraceCondition → NumberFieldIsGaloisCondition_26
  hMap_117 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → NumberFieldHeightOneSpectrum_24
  hMap_88 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldExpCondition → NumberFieldMvPolynomialCondition_83 → ValuationSubringMvPolynomial_5 → AddSubmonoidIsHomogeneousCondition_6 → NumberFieldIsGaloisCondition_26 → FinrankDiscrCondition_2 → FinrankDiscrCondition
  hMap_79 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldExpCondition → FinrankDiscrCondition → ComputableNumberFieldCondition_2
  hMap_56 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldMvPolynomialCondition_83 → ValuationSubringMvPolynomial_5 → AddSubmonoidIsHomogeneousCondition_6 → FreeNormedAddCommGroupCondition → FinrankDiscrCondition → ComputableMvPolynomialCondition
  szpiro_3 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroValuationSubringCondition → NumberFieldExpCondition → NumberFieldHeightOneSpectrum_24 → FinrankDiscrCondition → SzpiroImpl
  hMap_42 : NumberFieldExpCondition → NumberFieldCardCondition_9
  szpiroCount_2 : PrimrecFactorialCondition → NumberFieldCardCondition_9 → SzpiroImpl → CountImpl

end SmoothHypersurfaces.EffectiveFormImpl
