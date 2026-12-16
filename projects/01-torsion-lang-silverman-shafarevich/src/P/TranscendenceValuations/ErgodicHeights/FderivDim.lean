import P.TranscendenceValuations.ErgodicHeights.Tangent
import P.TranscendenceValuations.ErgodicHeights.FaceProveClosedDistanceConstraints
import P.TranscendenceValuations.ErgodicHeights.AtTopDetCondition

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.addSubgroupInProof_2
open MvPolynomial Filter Topology DynamicalSetting ErgodicHeights.A
open Function (Injective Surjective Bijective)
abbrev Pt (N : ℕ) := Fin (N + 1) → ℂ
abbrev valuationSubringTotalDegree (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
structure HomogeneousStdElimFderivData {N d : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) where
  (j M : ℕ)
  θ : MvPolynomialIsHomogeneousAlgebraic ℂ M (d ^ j)
  B : Set (Pt M)
  H : HomogeneousImpl θ B
  Γ : Set (valuationSubringTotalDegree N M)
  hyp : 1 ≤ j ∧ Std H ∧ IrredElimCondition Γ ∧ (∀ p ∈ Γ, Sum.elim (f.eNNRealIdentity^[j] (p ∘ .inl)) (θ.eNNRealIdentity (p ∘ .inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1
section
variable {N d : ℕ} {f : MvPolynomialIsHomogeneousAlgebraic ℂ N d} (G : HomogeneousStdElimFderivData f)
def HomogeneousStdElimFderivData.X : Set (Pt N) := (· ∘ Sum.inl) '' G.Γ
def HomogeneousStdElimFderivData.subringMvPolynomial_3 (Y : Set (Pt N)) (Z : Set (valuationSubringTotalDegree N G.M)) : Prop := let S := (· ∘ Sum.inr) '' Z
  IrredElimCondition Z ∧ Z ⊆ G.Γ ∧ (· ∘ Sum.inl) '' Z = Y ∧ dim Y + dim G.B = dim S + dim G.X ∧ G.H.TorsionImpl S ∧ MvPolynomialEvalCondition_8 (⋃ k, G.θ.eNNRealIdentity^[k] '' S) G.B ∧
    ∃ 𝒜 : Set (AffineSubspace ℂ (V.V G.H × V.U G.H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, Module.finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, G.H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def HomogeneousStdElimFderivData.HasDerivAtCondition (Y : Set (Pt N)) (x : Pt N) : Prop := ∃ (σ : E (dim G.X) → Pt N) (l : E (dim G.X) → V.V G.H × V.U G.H) (L : Submodule ℂ (V.V G.H × V.U G.H)),
  AnalyticAt ℂ σ 0 ∧ AnalyticAt ℂ l 0 ∧ σ 0 = x ∧ Injective (fderiv ℂ σ 0) ∧ Surjective (fderiv ℂ l 0) ∧ (∀ᶠ w in 𝓝 0, Sum.elim (σ w) (G.H.Φ (l w)) ∈ G.Γ) ∧
    map σ (𝓝[{w | l w - l 0 ∈ L}] 0) = 𝓝[Y] x ∧ tangentImpl Y x = fderiv ℂ σ 0 '' {v | fderiv ℂ l 0 v ∈ L}
end
def FrameElimCondition_2 (P : ∀ {N d : ℕ}, MvPolynomialIsHomogeneousAlgebraic ℂ N d → Set (Pt N) → Prop) : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y, 2 ≤ d → IrredInlCondition Y → P f Y
def EvalMatrixCondition : Prop := ∀ A, FrameElimCondition_2 fun f Y => DistBoundValuationSubringCondition A f Y → ∃ G : HomogeneousStdElimFderivData f, ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) → ∃ n Z, G.subringMvPolynomial_3 (f.eNNRealIdentity^[n] '' Y) Z ∧ ∃ p ∈ Z, eval p g ≠ 0
def MatrixIdealCondition : Prop := ∀ H, (∀ A n, W.SubmoduleIsSaturatedCondition_2 H (W.matrixInProof_188 A) n) → W.SubmoduleSubalgebraCondition_6 H → W.MatrixAnalyticOnNhdCondition H → EvalMatrixCondition
def SmoothAdjoinCondition : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (valuationSubringInProof ι)) k, elimInr p k → ∃ w ∉ p, ∀ x ∈ idealMvPolynomial_9 p, eval x w ≠ 0 → ∃ γ : E k → ι → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧
  Injective (fderiv ℂ γ 0) ∧ map γ (𝓝 0) = 𝓝[idealMvPolynomial_9 p] x ∧ ∀ v, v ∈ Set.range (fderiv ℂ γ 0) ↔ ∀ P ∈ p, ∑ i, eval x (pderiv i P) * v i = 0
def DimEvalCondition : Prop := FrameElimCondition_2 fun f Y => (∀ n, IrredInlCondition (f.eNNRealIdentity^[n] '' Y) ∧ dim (f.eNNRealIdentity^[n] '' Y) = dim Y ∧ ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 →
    Bijective (fderiv ℂ f.eNNRealIdentity^[n] x) → fderiv ℂ f.eNNRealIdentity^[n] x '' tangentImpl Y x = tangentImpl (f.eNNRealIdentity^[n] '' Y) (f.eNNRealIdentity^[n] x)) ∧
  (∀ Y', IrredInlCondition Y' → Y ⊆ Y' → dim Y' ≤ dim Y → Y = Y') ∧ ∀ x ∈ Y, ∀ O ∈ 𝓝[Y] x, MvPolynomialEvalCondition_8 O Y
def BijectiveFderivBijectiveCondition : Prop := FrameElimCondition_2 fun f Y => ∀ x ∈ f.bijectiveFderiv Y, x ≠ 0 → (∀ k, Bijective (fderiv ℂ f.eNNRealIdentity^[k] x)) ∧ ∃ a, ∃ π > 0, ∀ b ≥ a, ∀ k, ∃ c : ℂ, c ≠ 0 ∧
  f.eNNRealIdentity^[b + π * k] x = c • f.eNNRealIdentity^[b] x ∧ fderiv ℂ f.eNNRealIdentity^[b + π * k] x '' tangentImpl Y x = fderiv ℂ f.eNNRealIdentity^[b] x '' tangentImpl Y x
def BasisDifferentiableCondition : Prop := ∀ N d (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (G : HomogeneousStdElimFderivData f), 2 ≤ d → ∃ g, (∃ p ∈ G.Γ, eval p g ≠ 0) ∧ ∀ Y Z, G.subringMvPolynomial_3 Y Z → (∃ p ∈ Z, eval p g ≠ 0) →
  ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 → G.HasDerivAtCondition Y x
def MeasurableSpaceMeasureCondition : Prop := ∀ N M k (Γ : Set (valuationSubringTotalDegree N M)) (γ : ℕ → E k → Pt N) (η : ℕ → E k → Pt M) x, IrredElimCondition Γ → dim Γ = k + 1 →
  (∀ i, AnalyticAt ℂ (γ i) 0 ∧ AnalyticAt ℂ (η i) 0 ∧ γ i 0 = x ∧ Injective (fderiv ℂ (γ i) 0) ∧ ∀ᶠ w in 𝓝 0, Sum.elim (γ i w) (η i w) ∈ Γ) →
    ∃ i i', i < i' ∧ ∃ h : E k → E k, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ ∀ᶠ w in 𝓝 0, γ i' w = γ i (h w) ∧ ∃ c : ℂ, η i' w = c • η i (h w)
def SubfieldAddSubmonoidCondition : Prop := FrameElimCondition_2 fun f Y => ∀ (G : HomogeneousStdElimFderivData f) x, x ∈ Y → G.HasDerivAtCondition Y x → x ∈ f.bijectiveFderiv Y → f.submoduleInProof_22 Y
def SubringContainsSpecialLinear_2 : Prop := FrameElimCondition_2 fun f Y => MvPolynomialEvalCondition_8 (f.bijectiveFderiv Y) Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.eNNRealIdentity^[n] x)) ∧ MvPolynomialEvalCondition_8 f.cardLeFinrank Y ∧
  ∀ n, MvPolynomialEvalCondition_8 (f.bijectiveFderiv (f.eNNRealIdentity^[n] '' Y)) (f.eNNRealIdentity^[n] '' Y)
def SubmoduleBijectiveCondition : Prop := FrameElimCondition_2 fun f Y => f.submoduleInProof_22 Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.eNNRealIdentity^[n] x)) → MvPolynomialEvalCondition_8 (f.bijectiveFderiv Y) Y
def StdTorsionCondition_3 : Prop := HomogeneousIntermediateField fun {_ _ θ _} H => Std H → ∀ S, H.TorsionImpl S → ∀ m > 0, ∀ c : ℂ, H.φ ^ m = c • 1 → θ.submoduleInProof_22 S
def LieSubmoduleSubmoduleCondition_8 : Prop := FrameElimCondition_2 fun f Y => ∀ (G : HomogeneousStdElimFderivData f) Z, G.subringMvPolynomial_3 Y Z → G.θ.submoduleInProof_22 ((· ∘ Sum.inr) '' Z) → f.submoduleInProof_22 Y

theorem submoduleInProof_317 {N d n : ℕ} {f : MvPolynomialIsHomogeneousAlgebraic ℂ N d} {Y} (h : f.submoduleInProof_22 (f.eNNRealIdentity^[n] '' Y)) : f.submoduleInProof_22 Y :=
  let ⟨a, b, l, e⟩ := h
  ⟨a + n, b + n, by omega, by simpa only [Function.iterate_add, Set.image_comp] using e⟩
theorem addSubgroupInProof_31 (ex : NumberFieldHeightCondition) (smImpl : P.AtTopDetCondition) (finiteTypeEqSpec : EvalMatrixCondition) (pu : DimEvalCondition) (ch : BasisDifferentiableCondition) (en : SubfieldAddSubmonoidCondition) (totalDegreeIffEval : SubringContainsSpecialLinear_2) (bkImpl : SubmoduleBijectiveCondition) : BijectiveFderivSubmoduleCondition := by
  refine fun N d f hd Y y => ⟨fun h => ?_, fun h => bkImpl N d f Y hd y h.1 h.2⟩
  obtain ⟨b, p, q⟩ := totalDegreeIffEval N d f Y hd y h
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := finiteTypeEqSpec A N d f Y hd y (smImpl A N d f Y hd y p)
  obtain ⟨g, g0Impl, hg⟩ := ch N d f G hd
  obtain ⟨n, Z, o, z⟩ := hG g g0Impl
  obtain ⟨w, ⟨u, setoidInProof_20, u0⟩, hw⟩ := hg _ Z o z
  refine ⟨submoduleInProof_317 (n := n) (by_contra fun t => u0 (q n w (fun x hx => by_contra fun k => t ?_) u setoidInProof_20)), b⟩
  exact en N d f _ hd ((pu N d f Y hd y).1 n).1 G x hx.2 (hw x hx.2 k) hx.1
theorem submoduleCondition_43 (ex : NumberFieldHeightCondition) (smImpl : P.AtTopDetCondition) (finiteTypeEqSpec : EvalMatrixCondition) (pu : DimEvalCondition) (sp : StdTorsionCondition_3) (primeInProof : LieSubmoduleSubmoduleCondition_8) : SubmoduleCondition_12 := by
  intro N d f hd Y y p
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := finiteTypeEqSpec A N d f Y hd y (smImpl A N d f Y hd y p)
  obtain ⟨j, st, bi, mvPolynomialIff, on, zilberPinkConjectureEqToL⟩ := G.hyp
  obtain ⟨n, Z, o, -⟩ := hG 1 (bi.1.2.1.imp fun _ h => ⟨h, by simp⟩)
  refine or_iff_not_imp_right.2 fun t => submoduleInProof_317 (primeInProof N d f _ hd ((pu N d f Y hd y).1 n).1 G Z o (by_contra fun k => t ?_))
  exact ⟨n, G.j, G.M, G.θ, G.B, G.H, G.Γ, j, bi, mvPolynomialIff, on, zilberPinkConjectureEqToL, o.2.2.1 ▸ Set.image_mono o.2.1,
    fun m hm c e => k (sp _ _ _ _ G.H (hd.trans (Nat.le_self_pow (by omega) d)) st _ o.2.2.2.2.1 m hm c e)⟩

end ErgodicHeights.addSubgroupInProof_2
