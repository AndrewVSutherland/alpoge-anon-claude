import P.TranscendenceValuations.ConstructibleSets.Cone
import P.TranscendenceValuations.ConstructibleSets.Uniform
import P.ShafarevichVarieties.EffectiveDefinability.EncArr
import P.TranscendenceValuations.ConstructibleSets.Length
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability
open MvPolynomial Filter DynamicalSetting ErgodicHeights.A AnalyticAtCondition_3
abbrev Pt (N : ℕ) := Fin (N + 1) → ℂ
abbrev valuationSubringTotalDegree (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
section uniformMordellCountSharpEqRoot
variable {ι : Type} (b : ℕ)
def CsImpl (U Z : Set (ι → ℂ)) : Prop := ∃ A : Fin b → valuationSubringInProof ι, (∀ i, (A i).totalDegree ≤ b) ∧ Z = {x ∈ U | ∀ i, eval x (A i) = 0}
def ValuationSubringTotalDegreeCondition_2 (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∀ π : Fin r → valuationSubringInProof ι, (∀ i, (π i).totalDegree ≤ 1) →
  ∃ A : valuationSubringInProof (Fin r), A ≠ 0 ∧ A.totalDegree ≤ b ∧ ∀ x ∈ S, eval (ev π x) A = 0
def ValuationSubringTotalDegreeCondition (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∃ (π : Fin r → valuationSubringInProof ι) (B : valuationSubringInProof (Fin r)), (∀ i, (π i).totalDegree ≤ 1) ∧ B ≠ 0 ∧ B.totalDegree ≤ b ∧
  ∀ t, eval t B ≠ 0 → ∃ x ∈ S, ev π x = t
def MvPolynomialEvalCondition_6 (Z : Set (ι → ℂ)) : Prop := ∃ r ≤ b, ∃ a ≤ b, ValuationSubringTotalDegreeCondition b r Z ∧ ValuationSubringTotalDegreeCondition_2 a (r + 1) Z ∧
  ∀ A : valuationSubringInProof ι, A.totalDegree ≤ a → (∀ x ∈ Z, eval x A = 0) ∨ ValuationSubringTotalDegreeCondition_2 b r {x ∈ Z | eval x A = 0}
variable {N M d : ℕ}
def subringInProof_9 (Y : Set (Pt N)) : Prop := CsImpl b {x | x ≠ 0} Y ∧ MvPolynomialEvalCondition_6 b Y ∧ ∀ x ∈ Y, ∀ c : ℂ, c ≠ 0 → c • x ∈ Y
def ElimInlCondition (Γ : Set (valuationSubringTotalDegree N M)) : Prop := CsImpl b (mvPolynomialLeCard ℂ N M) Γ ∧ MvPolynomialEvalCondition_6 b Γ ∧
  ∀ p ∈ Γ, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (p ∘ .inl)) (t • (p ∘ .inr)) ∈ Γ
def TwoNegCondition (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M d) (q : ℕ) (κ : ℂ) (R : Set (valuationSubringTotalDegree M M)) : Prop := κ ≠ 0 ∧ (∀ x : Pt M, Sum.elim x (0 : Pt M) ∈ R → x = 0) ∧
  ∀ x y, Sum.elim x y ∈ R → (∀ c : ℂ, Sum.elim (c • x) (c ^ q • y) ∈ R) ∧ Sum.elim (θ.eNNRealIdentity x) (κ • θ.eNNRealIdentity y) ∈ R
def ValuationSubringUnivCondition (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M d) (S : Set (Pt M)) : Prop := ∃ q ≤ b, ∃ κ R, ∃ g : valuationSubringInProof (Fin (M + 1)), 2 ≤ q ∧ CsImpl b Set.univ R ∧ TwoNegCondition θ q κ R ∧ g.totalDegree ≤ b ∧
  (∃ x ∈ S, eval x g ≠ 0) ∧ ∀ x ∈ S, eval x g ≠ 0 → ∃ y ∈ S, Sum.elim x y ∈ R
def subringInProof_5 (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y : Set (Pt N)) : Prop := subringInProof_9 b Y ∧ ∃ n ≤ b, ∃ j ≤ b, ∃ M ≤ b, ∃ (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M (d ^ j)) (S : Set (Pt M)) (Γ Z : Set (valuationSubringTotalDegree N M)) (g : valuationSubringInProof _),
  1 ≤ j ∧ subringInProof_9 b S ∧ ValuationSubringUnivCondition b θ S ∧ ElimInlCondition b Γ ∧ ElimInlCondition b Z ∧ Z ⊆ Γ ∧ (∀ p ∈ Γ, Sum.elim (f.eNNRealIdentity^[j] (p ∘ .inl)) (θ.eNNRealIdentity (p ∘ .inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.eNNRealIdentity^[n] '' Y ∧ g.totalDegree ≤ b ∧ (∃ p ∈ Z, eval p g ≠ 0) ∧
      ∀ p ∈ Γ, p ∘ .inr ∈ S → eval p g ≠ 0 → p ∈ Z
def subfieldInProof_2 (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Z : Set (Pt N)) : Prop := ∀ x ∈ Z, ∃ V, x ∈ V ∧ V ⊆ Z ∧ subringInProof_5 b f V
def AtTopHQCondition [Fintype ι] (Λ : ℕ) (y : ι → ℂ) : Prop := ∃ e ≤ b, ∃ q ≤ b, ∃ a a' : (Fin e → ι) → ℤ, 0 < e ∧ lengthInProof a ≤ b ∧ 0 < q ∧ 3 ^ (Λ * e) * lengthInProof a' ≤ q ∧
  q * inlIdentity_2 a (fun u => ∏ i, y (u i)) = inlIdentity_2 a' (fun u => ∏ i, y (u i)) ∧ inlIdentity_2 a (fun u => ∏ i, y (u i)) ≠ 0
def MatrixZModCondition_4 (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) : Prop := N ≤ b ∧ ∃ m ≤ b, ∃ G : Fin (N + 1) → Fin (N + 1) → valuationSubringInProof (Fin (N + 1)),
  (∀ i j, TotalDegreeCoeffCondition_4 b (G i j) ∧ (G i j).IsHomogeneous m) ∧ ∀ x i, x i ^ (m + d) = ∑ j, eval x (G i j) * f.eNNRealIdentity x j
def SizedSubfieldCondition (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y Z : Set (Pt N)) : Prop := SizedImpl b Z ∧ Z ⊆ Y ∧ subfieldInProof_2 b f Z ∧
  ∃ v ≤ b, MatrixZModCondition_4 v f ∧ ∀ x ∈ Y, x ∈ Z ∨ ∃ l ≤ b, AtTopHQCondition b ((v + 2) ^ (v + 5) + 1) (f.eNNRealIdentity^[l] x)
def IsAlgebraicCoeffCondition (g : valuationSubringInProof ι) : Prop := (∀ m, IsAlgebraic ℚ (g.coeff m)) ∧ ∃ e, g.IsHomogeneous e
def detLog (x : ι → ℂ) : Set (ι → ℂ) := {y | y ≠ 0 ∧ ∀ g, IsAlgebraicCoeffCondition g → eval x g = 0 → eval y g = 0}
def subalgebraInProof_20 (y : ι → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (y i)
end uniformMordellCountSharpEqRoot
def ValuationSubringIsTranscendenc (k : ℕ) (P : ∀ {N d : ℕ}, MvPolynomialIsHomogeneousAlgebraic ℂ N d → Set (Pt N) → Prop) : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y, QuantitativeComputableCondition k f → SizedImpl k Y → P f Y
def SubringContainsSpecialLinear : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (valuationSubringInProof ι)) r, elimInr p r → ∀ x ∉ idealMvPolynomial_9 p, ∃ (π : Fin (r + 1) → valuationSubringInProof ι) (A₀ : valuationSubringInProof (Fin (r + 1))), (∀ i, (π i).totalDegree ≤ 1) ∧
  eval (ev π x) A₀ ≠ 0 ∧ ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A
def ValuationSubringEvalCondition : Prop := ∀ (ι : Type) [Fintype ι] b (Z : Set (ι → ℂ)), MvPolynomialEvalCondition_6 b Z → Z.Nonempty ∧ ∀ A B : valuationSubringInProof ι, (∀ x ∈ Z, eval x (A * B) = 0) →
  (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def IdealValuationSubringCondition_4 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (valuationSubringInProof ι)) (Z : Set (ι → ℂ)), p.IsPrime → Z ⊆ idealMvPolynomial_9 p → Z ∈ gen p → ∀ᶠ b in atTop, MvPolynomialEvalCondition_6 b Z
def NumberFieldSubalgebraCondition_5 : Prop := ∀ N M, (∀ Y : Set (Pt N), (∀ b, subringInProof_9 b Y → IrredInlCondition Y) ∧ (IrredInlCondition Y → ∀ᶠ b in atTop, subringInProof_9 b Y)) ∧
  (∀ Γ : Set (valuationSubringTotalDegree N M), (∀ b, ElimInlCondition b Γ → IrredElimCondition Γ) ∧ (IrredElimCondition Γ → ∀ᶠ b in atTop, ElimInlCondition b Γ)) ∧ ∀ R : Set (valuationSubringTotalDegree N M), Closed Set.univ R → ∀ᶠ b in atTop, CsImpl b Set.univ R
def matrixInProof_191 : Prop := ∀ M d (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M d) q κ R, 2 ≤ d → 0 < q → Closed Set.univ R → TwoNegCondition θ q κ R →
  (∀ A x y, x ≠ 0 → Sum.elim x y ∈ R → q * prodMemF A (distBound_5 θ) x ≤ prodMemF A (distBound_5 θ) y) ∧
    ∀ i, ∃ P : Polynomial (valuationSubringInProof (Fin (M + 1))), P.Monic ∧ ∀ x y, Sum.elim x y ∈ R → P.eval₂ (eval y) (x i) = 0
def AevalConditionSubringCondition : Prop := ∀ A M d (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M d) S b, 2 ≤ d → IrredInlCondition S → ValuationSubringUnivCondition b θ S → DistBoundValuationSubringCondition A θ S
def AevalCondition_15 : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y b, 2 ≤ d → subringInProof_5 b f Y → MvPolynomialEvalCondition_8 f.cardLeFinrank Y
section hom
variable {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Pt M)} (H : HomogeneousImpl θ B) (l : ℕ) (c : ErgodicHeights.V.V H →ₗ[ℂ] ℂ)
def evalGtIdentity (p : ErgodicHeights.V.V H × ErgodicHeights.V.U H) : Pt M := Complex.exp (c p.1) • H.Φ ((l : ℂ) • p.1, (l : ℂ) ^ 2 • p.2)
def M1Impl : Prop := ∀ z₀ ∈ weierstrassPIdentity H, ∀ (a : ErgodicHeights.V.V H →ᵃ[ℂ] ErgodicHeights.V.U H) (b : ErgodicHeights.V.V H →ᵃ[ℂ] ℂ), ErgodicHeights.V.matrixInProof_9 H z₀ a b → ∃ χ : ℂ, ∀ z u,
  evalGtIdentity H l c (z + z₀, u + a z) = (χ * Complex.exp (l ^ 2 * b z)) • evalGtIdentity H l c (z, u)
def AlgebraicNumbersIsCMCondition (κ : ℂ) : Prop := κ ≠ 0 ∧ ∀ p (t : ℂ), θ.eNNRealIdentity (H.Φ p) = t • H.Φ (ErgodicHeights.V.expAevalIdentity H p) → κ • θ.eNNRealIdentity (evalGtIdentity H l c p) = t ^ l ^ 2 • evalGtIdentity H l c (ErgodicHeights.V.expAevalIdentity H p)
def M3Impl : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z₀ ∈ weierstrassPIdentity H, ∀ (a : ErgodicHeights.V.V H →ᵃ[ℂ] ErgodicHeights.V.U H) (b : ErgodicHeights.V.V H →ᵃ[ℂ] ℂ), ErgodicHeights.V.matrixInProof_9 H (m • z₀) a b → ∀ z u,
  evalGtIdentity H l c (z + m • z₀, u + a z) = Complex.exp (l ^ 2 * b z) • evalGtIdentity H l c (z, u)
def powEqMul_13 : Set (valuationSubringTotalDegree M M) := {w | ∃ p, ∃ t : ℂ, w = Sum.elim (t • H.Φ p) (t ^ l ^ 2 • evalGtIdentity H l c p)}
end hom
def SubringSubalgebraCondition : Prop := HomogeneousIntermediateField fun H => ∃ n > 0, ∀ k c, M1Impl H (1 + n * k) c
def CharZeroSymplecticGroupCondition : Prop := HomogeneousIntermediateField fun H => ∀ l, ∃ c κ, AlgebraicNumbersIsCMCondition H l c κ
def MorGtIsSymmCondition : Prop := HomogeneousIntermediateField fun H => ∀ l c κ, M1Impl H l c → AlgebraicNumbersIsCMCondition H l c κ → M3Impl H l c
def DetMatrixCondition : Prop := HomogeneousIntermediateField fun H => ∀ S p₀ L, ErgodicHeights.V.DimFinrankCondition H S p₀ L → ∃ n > 0, ∀ k c, ∀ v ∈ L, evalGtIdentity H (1 + n * k) c (p₀ + v) ∈ S
def StdElimCondition : Prop := HomogeneousIntermediateField fun {M _ _ _} H => Std H → ∀ l c, 0 < l → M3Impl H l c → ∀ x : Pt M, Sum.elim x (0 : Pt M) ∈ ErgodicHeights.V.AevalMatrixCondition (powEqMul_13 H l c) → x = 0
def StdTorsionCondition : Prop := HomogeneousIntermediateField fun {_ _ θ _} H => Std H → ∀ S, H.TorsionImpl S → ∀ᶠ b in atTop, ValuationSubringUnivCondition b θ S
def SubmoduleAevalConditionCondition : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y, 2 ≤ d → IrredInlCondition Y → MvPolynomialEvalCondition_8 f.cardLeFinrank Y → ∀ᶠ b in atTop, subringInProof_5 b f Y
def DistBoundCondition_3 : Prop := ∀ (A : MeasureIsProbabilityMeasureData) (ι : Type) [Fintype ι] b Λ (y : ι → ℂ), AtTopHQCondition b Λ y → Λ ≤ A.h y
def ValuationSubringIsHomogeneous_3 : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d), 2 ≤ d → (∀ A b x, MatrixZModCondition_4 b f → x ≠ 0 → A.h x ≤ prodMemF A (distBound_5 f) x + ((b + 2) ^ (b + 5) : ℕ)) ∧ ((∀ i, IsAlgebraicCoeffCondition (f.F i)) → ∃ b, MatrixZModCondition_4 b f)
def EvalDetLogCondition : Prop := ∀ n, ∃ c : ℝ, ∀ A, AnalyticAtCondition_3.IsAlgebraicInlIdentityCondition A → ∀ (x : Fin n → ℂ) (Λ : ℕ), x ≠ 0 → (∃ b, AtTopHQCondition b Λ x) ∨
  ∀ g, IsAlgebraicCoeffCondition g → eval x g ≠ 0 → ∃ y ∈ detLog x, subalgebraInProof_20 y ∧ eval y g ≠ 0 ∧ A.h y ≤ c * (Λ + 1)
def DetLogEvalCondition : Prop := ∀ N (x : Pt N), x ≠ 0 → IrredInlCondition (detLog x) ∧ ∀ P : Set (Pt N), (∀ y ∈ P, ∀ c : ℂ, c ≠ 0 → c • y ∈ P) →
  (∀ g, IsAlgebraicCoeffCondition g → eval x g ≠ 0 → ∃ y ∈ P ∩ detLog x, subalgebraInProof_20 y ∧ eval y g ≠ 0) → MvPolynomialEvalCondition_8 P (detLog x)
def DetLogEvalCondition_2 : Prop := ∀ A N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (x : Pt N) Λ, AnalyticAtCondition_3.IsAlgebraicInlIdentityCondition A → 2 ≤ d → (∀ i, IsAlgebraicCoeffCondition (f.F i)) → x ≠ 0 → (∃ l b, AtTopHQCondition b Λ (f.eNNRealIdentity^[l] x)) ∨ DistBoundValuationSubringCondition A f (detLog x)
def CardAlgebraicIndependentCondition : Prop := ∀ n (P : ℕ → (Fin n → ℂ) → Prop), (∀ x ≠ 0, ∃ g, IsAlgebraicCoeffCondition g ∧ eval x g ≠ 0 ∧ ∀ᶠ b in atTop, ∀ y ∈ detLog x, eval y g ≠ 0 → P b y) →
  ∀ᶠ b in atTop, ∀ x ≠ 0, P b x
def SubalgebraAtTopCondition : Prop := (∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d), 2 ≤ d → (∀ i, IsAlgebraicCoeffCondition (f.F i)) → ∀ x ∈ f.cardLeFinrank, ∃ y, ∃ c : ℂ, subalgebraInProof_20 y ∧ x = c • y) ∧
  ∀ N (T : Set (Pt N)), (∀ x ∈ T, (∀ c : ℂ, c ≠ 0 → c • x ∈ T) ∧ ∃ y, ∃ c : ℂ, subalgebraInProof_20 y ∧ x = c • y) → ∀ᶠ b in atTop, SizedImpl b (ErgodicHeights.V.AevalMatrixCondition T \ {0})
def AtTopSubfieldCondition : Prop := ∀ k, ValuationSubringIsTranscendenc k fun f Y => ∀ᶠ b in atTop, ∃ Z, SizedSubfieldCondition b f Y Z
def ColIdentityCardCondition : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y Z : Set (Pt N)) b, 2 ≤ d → (subfieldInProof_2 b f Z → MvPolynomialEvalCondition_8 f.cardLeFinrank Z) ∧ (0 ∉ Y → SizedSubfieldCondition b f Y Z → ∀ A, ∀ x ∈ Y, d ^ b * prodMemF A (distBound_5 f) x < 1 → x ∈ Z)
def AtTopSubmonoidCondition : Prop := (∀ k (P : ℕ → ∀ {N d : ℕ}, MvPolynomialIsHomogeneousAlgebraic ℂ N d → Set (Pt N) → Prop), (ValuationSubringIsTranscendenc k fun f Y => ∀ᶠ b in atTop, P b f Y) → ∀ᶠ b in atTop, ValuationSubringIsTranscendenc k (P b)) ∧
  ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Z : Set (Pt N)) k, 0 ∉ Z → MvPolynomialEvalCondition_8 f.cardLeFinrank Z → ∀ᶠ b in atTop, Z ⊆ isGaloisLeFinrank k (Z ∩ quantitativeComputable f b)
def submonoidInProof : Prop := ∀ L : subalgebraInProof_5.NatPrimrecPredNotEncData, L.G fun a _ => ValuationSubringIsTranscendenc a.unpair.1 fun f Y => ∃ Z, SizedSubfieldCondition a.unpair.2 f Y Z
def idealMvPowerSeries_3 : Prop := ∀ L : subalgebraInProof_5.NatPrimrecPredNotEncData, L.G fun a _ => ValuationSubringIsTranscendenc a.unpair.1 fun f Z => (∃ b ≤ a.unpair.1, subfieldInProof_2 b f Z) → Z ⊆ isGaloisLeFinrank a.unpair.1 (Z ∩ quantitativeComputable f a.unpair.2)
def ComputableSizedCondition_2 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ ∀ σ, σ ≤ G σ ∧ ValuationSubringIsTranscendenc σ fun f Y => let Z := isGaloisLeFinrank (G σ) (Y ∩ quantitativeComputable f (T σ))
  SizedImpl (G σ) Z ∧ Z ⊆ Y ∧ MvPolynomialEvalCondition_8 f.cardLeFinrank Z ∧ ∀ A, ∀ x ∈ Y, prodMemF A (distBound_5 f) x < 1 / (G σ + 1) → x ∈ Z
def SubmoduleSubalgebraCondition_9 : Prop := submoduleInProof_44 → NumberFieldHeightCondition → subalgebraInProof_5.EncArrCondition → submonoidInProof → idealMvPowerSeries_3 → AtTopSubfieldCondition → ColIdentityCardCondition → AtTopSubmonoidCondition → ComputableSizedCondition_2
def ComputableSizedCondition_3 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ (∀ σ, σ ≤ G σ) ∧
  ∀ (σ N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic AlgebraicClosureCarrier N d) (Y : Set (Fin (N + 1) → AlgebraicClosureCarrier)), QuantitativeComputableCondition σ f → SizedImpl σ Y →
    let Z := isGaloisLeFinrank (G σ) (Y ∩ quantitativeComputable f (T σ))
    SizedImpl (G σ) Z ∧ Z ⊆ Y ∧ MvPolynomialEvalCondition_8 f.cardLeFinrank Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def SubmoduleQuantitativeCondition : Prop := submoduleInProof_44 → NumberFieldHeightCondition → SubalgebraAtTopCondition → ComputableSizedCondition_2 → ComputableSizedCondition_3
def QuantitativeCondition_4 : Prop := ComputableSizedCondition_3 → ComputableSizedCondition
theorem rangeEqIdeal (h : ComputableSizedCondition_3) : QuantitativeImpl := by
  obtain ⟨G, T, a, b, -, c⟩ := h
  exact ⟨G, T, a, b, c⟩
end EffectiveDefinability
