import P.ShafarevichVarieties.GeneralTypeCase.CharZeroIdealCondition
import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.TranscendenceValuations.CurvePlaces.Points

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B IntermediateField
open Filter hiding map

namespace ProjectiveVarieties.C

section CMFieldPropertiesImpl
variable {N p : ℕ} {L J ι : Type} [Field L] [Fintype J] [Fintype ι]

def TotalDegreeEvalCondition (k : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) : Prop := (∃ x, Pt G x) ∧ ∀ a b : AddSubmonoidSubmoduleCarrier N L, a.totalDegree ≤ k → b.totalDegree ≤ k →
  (∀ x, Pt G x → eval x (a * b) = 0) → (∀ x, Pt G x → eval x a = 0) ∨ ∀ x, Pt G x → eval x b = 0

def linearIndependentIdentity (n m e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) (h : Fin N × (Fin (N - (n + 1)) → J) → AddSubmonoidSubmoduleCarrier N L)
    (u u' : Fin N × (Fin (N - (n + 1)) → J)) (κ : Fin (N - (n + 1)) → Fin N) : AddSubmonoidSubmoduleCarrier N L :=
  X u'.1 ^ (e + m * (n + 1)) * h u * adjugateEqPerm G u'.2 κ ^ m -
      X u.1 ^ (e + m * (n + 1)) * h u' * adjugateEqPerm G u.2 κ ^ m

def IsHomogeneousEvalCondition_6 (n d m e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) : Prop := ∃ h : Fin (n + 1) → Fin N × (Fin (N - (n + 1)) → J) → AddSubmonoidSubmoduleCarrier N L,
  (∀ i u, (h i u).IsHomogeneous (e + m * ((N - (n + 1)) * (d - 1))) ∧
    ∀ u' κ x, Pt G x → eval x (linearIndependentIdentity n m e G (h i) u u' κ) = 0) ∧ ∃ (x : Fin N → L) (u : _) (w : Fin n → Fin N → L),
    Pt G x ∧ (∀ a j, ∑ i, eval x (pderiv i (G j)) * w a i = 0) ∧ ∀ c : Fin (n + 1) → L, ∑ i, c i * eval x (h i u) = 0 →
      (∀ a, ∑ i, c i * ∑ j, eval x (pderiv j (h i u)) * w a j = 0) → c = 0

def SubalgebraSubalgebraCondition (Z : Set L) (c e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) : Prop := (∀ j, subalgebraInProof Z e (G j)) ∧ ∀ l, SubalgebraCondition Z e (elimInProof_7 c G) (X l ^ e)

def oneLeValuation {q m : ℕ} (τ : Fin p → L) (π : (Fin m → Fin p) → L) (Ξ : Fin p × Fin q → L) (t : Fin p → Fin p → L) :
    Option (Fin p) × (Fin m → Fin p) ⊕ Fin p × Fin q → L :=
  Sum.elim (fun u => projectiveVarieties (u.1.elim 1 τ * singleIdentity_2 π (t ∘ u.2))) fun u => projectiveVarieties (Ξ u)

def ElimCondition_2 (k : ℕ) {q c m : ℕ} (y : ι → L) (τ : Fin p → L) (π : (Fin m → Fin p) → L) (z : Fin q → L)
    (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) : Prop :=
  MvPolynomialSubmoduleSubgroupData k (fun _ : Unit => (0 : L)) (fun h => oneLeValuation τ π (Ξ h) (t h)) (fun _ _ => 0) ∧
    MvPolynomialSubmoduleSubgroupData k y (fun h => Sum.elim (oneLeValuation τ π (Ξ h) (t h)) fun u : Fin p × Fin q ⊕ Fin p × Fin q =>
      projectiveVarieties_3 ![Ξ h (u.elim id id)] (u.elim (fun u => z u.2) fun u => (z u.2)⁻¹))
      fun h => Sum.elim (fun _ => 0) fun u => (Ξ h (u.elim id id))⁻¹

def EffectiveFormCondition_3 (E k : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ q ≤ k, ∃ c ≤ k, ∃ m ≤ k, ∃ (z : Fin q → L)
  (v : Fin q → Fin p → L) (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) (π : (Fin m → Fin p) → L),
    EffectiveFormImpl.LeadInlCarrier E τ ∧ π ≠ 0 ∧ (∀ I, ValCondition k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ ValCondition k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ ValCondition k y (z l) ∧ EffectiveFormImpl.SubmonoidMatrixSubmoduleIdealData k τ (z l) (v l)) ∧ (∀ h, (∀ u, ValCondition k y (Ξ h u)) ∧ ∀ a b, ValCondition k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ ElimCondition_2 k y τ π z Ξ t

def SubalgebraEffectiveFormCondition (n k : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ e ≤ k, ∃ (χ : AddSubmonoidSubmoduleCarrier (n + 1) L)
  (a : Option (Fin (n + 1)) → AddSubmonoidSubmoduleCarrier N L) (f : Fin N → AddSubmonoidSubmoduleCarrier (n + 1) L), χ ≠ 0 ∧ subalgebraInProof {s | EffectiveFormImpl.Val k τ s} k χ ∧
    (∀ o, (a o).IsHomogeneous e ∧ subalgebraInProof {s | AlgImpl k y s} k (a o)) ∧ (∀ i, subalgebraInProof {s | AlgImpl k y s} k (f i)) ∧
    (∀ x t, Pt G x → eval x (a none) ≠ 0 → (∀ o, eval x (a (some o)) = eval x (a none) * t o) →
      eval t χ = 0 ∧ ∀ i j, x i * eval t (f j) = x j * eval t (f i)) ∧
    ∃ x t i, Pt G x ∧ eval x (a none) ≠ 0 ∧ (∀ o, eval x (a (some o)) = eval x (a none) * t o) ∧ eval t (f i) ≠ 0

def NumberFieldFinrankCondition_147 (n c : ℕ) (B : ℝ) [NumberField L] (I : Ideal (AddSubmonoidSubmoduleCarrier N L)) : Prop := ∃ (L' R : Type) (_ : Field L')
  (_ : NumberField L') (_ : Algebra L L') (_ : Field R) (_ : Algebra L' R) (x : Fin N → R) (t : Fin (n + 1) → R)
  (χ : AddSubmonoidSubmoduleCarrier (n + 1) L), finrank ℚ L' ≤ c ∧ BirationalCase.IsFunctionField (I.map (map (algebraMap L L'))) x ∧
    adjoin L' (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap L L') χ) = 0 ∧ χ.totalDegree ≤ c ∧
      ∀ α, Height.logHeight₁ (χ.coeff α) ≤ B

end CMFieldPropertiesImpl

def IsHomogeneousCondition_4 (D : CardSubMembershipCondition) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, EvalSubalgebraConditionCondition (D.N - (D.n + 1)) D.d e D.G) → TotalDegreeEvalCondition k D.G → IsHomogeneousEvalCondition_6 D.n D.d D.a D.e D.G →
  SubalgebraSubalgebraCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, EffectiveFormCondition_3 E k D.y τ ∧ SubalgebraEffectiveFormCondition D.n k D.G D.y τ

def CharZeroIsAlgClosedCondition_88 (Q : ∀ (N n _d : ℕ) (k R J : Type) [Field k] [Field R] [Algebra k R] [Fintype J] (_ : J → AddSubmonoidSubmoduleCarrier N k)
    (_ : Fin N → R) (_ : Fin n → Derivation k R R), Prop) : Prop := ∀ (N n d : ℕ) (k R J : Type) [Field k] [CharZero k]
  [IsAlgClosed k] [Field R] [Algebra k R] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N k) (x : Fin N → R) (y : Fin n → R) D,
    IsHomogeneousGenCondition n d 0 0 G → BaseCondition_2 G x → UniformBounds.subringInProof_4 y D → Q N n d k R J G x D

def AevalUniformBoundsCondition {N n : ℕ} {k R J : Type} [Field k] [Field R] [Algebra k R] (d : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N k) (x : Fin N → R)
    (D : Fin n → Derivation k R R) (ρ : (Fin (N - (n + 1)) → J) → R) : Prop :=
  (∀ ι ι' κ, ρ ι * aeval x (adjugateEqPerm G ι' κ) = ρ ι' * aeval x (adjugateEqPerm G ι κ)) ∧ (∃ ι, ρ ι ≠ 0) ∧ ∀ (m : ℕ) (g : R),
    UniformBounds.TwoFamGenSymData D m (fun _ => 1) g ↔ ∀ (O : ValuationSubring R) l ι, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      g * (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) ^ m ∈ O

def ProjectiveVarietiesCondition_2 : Prop := CharZeroIsAlgClosedCondition_88 fun _ _ d _ _ _ _ _ _ _ G x D => ∃ ρ, AevalUniformBoundsCondition d G x D ρ

def GeneralTypeCondition : Prop := CharZeroIsAlgClosedCondition_88 fun _ n d k R _ _ _ _ _ G _ _ => ∀ m e, 0 < m → IsHomogeneousEvalCondition_6 n d m e G → GT.GeneralType k R

def GenElimCondition_2 : Prop := CharZeroIsAlgClosedCondition_88 fun N n d k R _ _ _ _ _ G x _ => IdealMvPolynomialCutMoveData n d 0 0 (inrBound (gen G)) → ∀ (e s : ℕ) (σ : R),
  (∀ l, X l ^ e ∈ gen (elimInProof_7 (N - (n + 1)) G)) → (∀ (O : ValuationSubring R) l, Over k O → (∀ j, x j / x l ∈ O) →
    σ / x l ^ s ∈ O) → ∀ l, ∃ h : AddSubmonoidSubmoduleCarrier N k, h.IsHomogeneous (e + s) ∧ aeval x h = x l ^ e * σ

def GenGeneralTypeCondition : Prop := affineHeightIdeal fun σ m => 0 < m ∧ CharZeroIsAlgClosedCondition_88 fun N n d k R _ _ _ _ _ G _ _ => n ≤ σ →
  IdealMvPolynomialCutMoveData n d 0 0 (inrBound (gen G)) → GT.GeneralType k R → ∀ e, (∀ l, X l ^ e ∈ gen (elimInProof_7 (N - (n + 1)) G)) → IsHomogeneousEvalCondition_6 n d m e G

def GenIsPrimeCondition : Prop := CharZeroIsAlgClosedCondition_91 fun _ _ _ _ _ _ G => ∀ c, SubringGenCondition_2 c G → ((inrBound (gen G)).IsPrime ↔ ∀ k, TotalDegreeEvalCondition k G)

def CharZeroAlgebraicIndependent_9 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring K, Over ℚ O → DerivationAckMembershipCondition ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∃ (q c : ℕ) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K),
      (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧
      (∀ h (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t h j a * ∑ l, Ξ h (j, l) * (D (z l) / z l)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → ∃ h, (∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 π (t h ∘ I) ∈ O) ∧
        ∀ u, Ξ h u ∈ O ∧ ((∀ i, y i ∈ O) → O.valuation (z u.2) = 1 ∨ O.valuation (Ξ h u) < 1)

def CharZeroAdjoinCondition_7 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → DerivationAckMembershipCondition ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, EffectiveFormCondition_3 E k y τ

def ProjectiveVarietiesCondition_21 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), EffectiveFormCondition_3 E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ EffectiveFormCondition_3 E k y τ

def CharZeroAbsoluteValueCondition_9 : Prop := affineHeightIdeal fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K] (y : Fin T → K)
  (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin h → Fin p × Fin q → K)
  (t : Fin h → Fin p → Fin p → K) (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (logLeNatAbs : Fin m → Fin q → K)
  (o : Option (Fin p)) (Λ : ℝ), k + p + q + h + m ≤ σ → (∀ l, z l ≠ 0) → ElimCondition_2 k y τ π z Ξ t →
  (∀ s i a, v i a = ∑ j, t s j a * ∑ l, Ξ s (j, l) * logLeNatAbs i l) → 1 ≤ Λ → (∀ i l, w (logLeNatAbs i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * singleIdentity_2 π v) ≤ c * Λ ^ m) ∧ (IsNonarchimedean w →
      w (c * (o.elim 1 τ * singleIdentity_2 π v)) ≤ Λ ^ m ∧ (w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ b, w b < 1 → w b * Λ ≤ 1) →
        (∀ i l, w (z l) = 1 → w (logLeNatAbs i l) ≤ 1) → w (o.elim 1 τ * singleIdentity_2 π v) ≤ 1))

def ComputableNumberFieldCondition_14 : Prop := ∃ E : ℕ → ℕ, Computable E ∧ affineHeightIdeal fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + p + finrank ℚ K ≤ σ → 0 < M → EffectiveFormCondition_3 (E σ) k y τ → (subalgebraMvPolynomial M fun O => ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)

def CharZeroAlgebraicClosureCondition_4 : Prop := ∀ (N n d p : ℕ) (ι K R J : Type) [Fintype ι] [Field K] [CharZero K] [Field R] [Fintype J]
  [Algebra (AlgebraicClosure K) R] (φ : AlgebraicClosure K →+* ℂ) (y : ι → K) (τ : Fin p → K)
  (G : J → AddSubmonoidSubmoduleCarrier N (AlgebraicClosure K)) (x : Fin N → R), adjoin ℚ (Set.range y) = ⊤ → (∀ j, (G j).IsHomogeneous d) →
  BaseCondition_2 G x → Algebra.trdeg (AlgebraicClosure K) R = n → AdjoinRangeCondition_4 n R (algebraMap K (AlgebraicClosure K) ∘ τ) →
    ∀ᶠ k in atTop, SubalgebraEffectiveFormCondition n k (toAffinePoint φ G) (φ ∘ algebraMap K _ ∘ y) (φ ∘ algebraMap K _ ∘ τ)

def NumberFieldFinrankCondition_84 : Prop := affineHeightIdeal fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → AddSubmonoidSubmoduleCarrier N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p + finrank ℚ K ≤ σ → 1 ≤ B → BaseConditionTrdegCondition n d G →
  SubalgebraEffectiveFormCondition n k (toAffinePoint φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) → NumberFieldFinrankCondition_147 n c (c * B) (inrBound (gen G))

def ValuationSubringCondition_6 : Prop := (∀ (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → AddSubmonoidSubmoduleCarrier N K),
    (∀ Z, SubalgebraSubalgebraCondition Z c e G → SubalgebraSubalgebraCondition (φ '' Z) c e (toAffinePoint φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
      SubalgebraSubalgebraCondition Z c e (toAffinePoint φ G) → SubtypeCondition c O G) ∧ affineHeightIdeal fun σ e => ∀ (N c d q M : ℕ) (K : Type) [Field K] [NumberField K]
  (G : Fin q → AddSubmonoidSubmoduleCarrier N K), N + c + d + q ≤ σ → 0 < M → (∀ j, (G j).IsHomogeneous d) → (subalgebraMvPolynomial M fun O => SubtypeCondition c O G) →
    ∃ e' ≤ e, ∃ y : Fin e → K, SubalgebraSubalgebraCondition (existsNeZeroInjective y) c e' G ∧ subalgebraMvPolynomial M fun O => ∀ i, y i ∈ O

def NumberFieldFinrankCondition_85 : Prop := affineHeightIdeal fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N K),
  N + d + s + finrank ℚ K ≤ σ → 0 < M → IdealMvPolynomialCutMoveData n d 0 0 (inrBound (gen G)) → BaseConditionTrdegCondition n d G →
  (subalgebraMvPolynomial M fun O => SubtypeCondition (N - (n + 1)) O G) →
    NumberFieldFinrankCondition_147 n c (c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (inrBound (gen G))

def NumberFieldHeightOneSpectrum_13 : Prop := affineHeightIdeal fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), N + d ≤ σ → BirationalCase.IsSmoothIsSaturatedCondition n d S I → ∃ D ≤ c,
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin (c + 1) → AddSubmonoidSubmoduleCarrier N K), 0 < t ∧ (t : ℝ) ≤ valuationLePow c (finrank ℚ K) |(discr K : ℝ)| ∧
      inrBound (gen G) = move g I ∧ IdealMvPolynomialCutMoveData n D 0 0 (move g I) ∧ BaseConditionTrdegCondition n D G ∧
        subalgebraMvPolynomial (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => SubtypeCondition (N - (n + 1)) O G

def NumberFieldFinrankCondition_316 (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := affineHeightIdeal fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d + finrank ℚ K ≤ σ → Q c N n d K S

def IdealBirationalCaseCondition : Prop := NumberFieldFinrankCondition_316 fun c N n d K _ _ S => ∀ I : Ideal (AddSubmonoidSubmoduleCarrier N K), BirationalCase.IsSmoothIsSaturatedCondition n d S I →
  NumberFieldFinrankCondition_147 n c (c * SmoothHypersurfaces.EffectiveCase.cond S) I

def IdealCardCondition_2 : Prop := NumberFieldFinrankCondition_316 fun c N n d K _ _ S => ∃ T : Finset (Ideal (AddSubmonoidSubmoduleCarrier N K)),
  (T.card : ℝ) ≤ Real.exp (c * SmoothHypersurfaces.EffectiveCase.cond S) ∧ ∀ I, BirationalCase.IsSmoothIsSaturatedCondition n d S I →
    ∃ J ∈ T, BirationalCase.IsSmoothIsSaturatedCondition n d S J ∧ BirationalCase.Birational (AlgebraicClosure K) I J

def IdealAlgebraicClosureCondition : Prop := NumberFieldFinrankCondition_316 fun c N n d K _ _ S => ∀ (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCase.IsSmoothIsSaturatedCondition n d S I →
  BirationalCase.IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def NumberFieldIsAlgClosureCondition_4 : Prop := affineHeightIdeal fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), finrank ℚ K ≤ σ → 0 < M → ∃ T : Finset (IntermediateField K Ω), (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ c ∧
    ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, ValuationSubringIdealCondition {(M : K)⁻¹} y) → L ∈ T

def CharZeroIsAlgClosureCondition : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)) (c : ℕ)
  (𝓛 : Finset (IntermediateField K Ω)), (∀ L : IntermediateField K Ω, Module.rank K L ≤ c → (∀ y ∈ L, ValuationSubringIdealCondition T y) → L ∈ 𝓛) →
  ENat.card (R ≃ₐ[Ω] R) ≤ c → (∀ W ∈ 𝓕, UniformBounds.IntermediateFieldCharZeroCondition K W ∧ UniformBounds.NumberFieldHeightOneSpectrum K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    ValuationCondition_2 O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.encard ≤ (𝓛.card * c ^ c : ℕ)

end ProjectiveVarieties.C
