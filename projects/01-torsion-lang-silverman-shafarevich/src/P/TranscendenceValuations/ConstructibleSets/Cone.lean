import P.TranscendenceValuations.ErgodicHeights.FderivDim

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.repEqZero
open MvPolynomial Filter Topology DynamicalSetting ErgodicHeights.A ErgodicHeights.addSubgroupInProof_2
open ErgodicHeights.V (AevalMatrixCondition PpImpl DimFinrankCondition SubmoduleMatrixCondition)
section
variable {K M d : ℕ} (h : MvPolynomialIsHomogeneousAlgebraic ℂ K d) (g : MvPolynomialIsHomogeneousAlgebraic ℂ M d) (β : Fin (M + 1) → Fin (K + 1))
def ValuationCondition (W : Set (Pt K)) : Prop := ∃ A, (∃ x ∈ W, eval x A ≠ 0) ∧ ∀ x ∈ W, eval x A ≠ 0 → x ∘ β ∈ g.cardLeFinrank → x ∈ AevalMatrixCondition {x' ∈ W ∩ h.cardLeFinrank | x' ∘ β = x ∘ β}
variable {h}
def PrimrecConstCondition (G : HomogeneousStdElimFderivData h) (Z : Set (valuationSubringTotalDegree K G.M)) : Prop := G.H.TorsionImpl ((· ∘ Sum.inr) '' Z) ∧ Maximal (fun Z' => IrredElimCondition Z' ∧ Z' ⊆ G.Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ (· ∘ Sum.inr) '' Z) Z
end
def UniformBoundsCondition (P : ∀ {K M d : ℕ}, MvPolynomialIsHomogeneousAlgebraic ℂ K d → MvPolynomialIsHomogeneousAlgebraic ℂ M d → (Fin (M + 1) → Fin (K + 1)) → Prop) : Prop :=
  ∀ K M d (h : MvPolynomialIsHomogeneousAlgebraic ℂ K d) (g : MvPolynomialIsHomogeneousAlgebraic ℂ M d) β, 2 ≤ d → (∀ x, h.eNNRealIdentity x ∘ β = g.eNNRealIdentity (x ∘ β)) → P h g β
def MvPolynomialTopCondition : Prop := UniformBoundsCondition fun h g β => ∀ W, IrredInlCondition W → MvPolynomialEvalCondition_8 h.cardLeFinrank W → ValuationCondition h g β W
def Cone {ι : Type} (T : Set (ι → ℂ)) : Prop := ∀ x ∈ T, ∀ c : ℂ, c ≠ 0 → c • x ∈ T

def SubgroupEvalCondition : Prop := ∀ A, FrameElimCondition_2 fun f Y => DistBoundValuationSubringCondition A f Y → ∃ G : HomogeneousStdElimFderivData f, subgroupInProof G.H ∧ ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) →
  ∃ n Z, PrimrecConstCondition G Z ∧ (· ∘ Sum.inl) '' Z = f.eNNRealIdentity^[n] '' Y ∧ ∃ p ∈ Z, eval p g ≠ 0
def MatrixIsDomainCondition : Prop := ∀ H, (∀ A n, W.SubmoduleIsSaturatedCondition_2 H (W.matrixInProof_188 A) n) → W.SubmoduleSubalgebraCondition_6 H → W.MatrixAnalyticOnNhdCondition H → SubgroupEvalCondition
def IsDomainFiniteTypeCondition_15 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R] (j : A →ₐ[ℂ] R),
  ∃ g : R, g ≠ 0 ∧ ∀ (P : Ideal R) (q : Ideal A), P.IsPrime → q.IsPrime → g ∉ P → RingHom.ker j ≤ q → q ≤ P.comap j → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap j = q
def IdealValuationSubringCondition_5 : Prop := (∀ (ι : Type) [Fintype ι] (T : Set (ι → ℂ)) (w : Ideal (valuationSubringInProof ι)), w.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) →
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ ∃ᶠ y in gen q, y ∈ T) ∧
  ∀ N (T : Set (Pt N)), Cone T → ∀ x ∈ AevalMatrixCondition T, x ≠ 0 → ∃ S, IrredInlCondition S ∧ x ∈ S ∧ S ⊆ AevalMatrixCondition T ∧ MvPolynomialEvalCondition_8 T S
def SubringMatrixCondition_3 : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : valuationSubringInProof κ →ₐ[ℂ] R) (θ : κ → valuationSubringInProof κ),
  φ.toRingHom.IsIntegral → (bind₁ θ : valuationSubringInProof κ →ₐ[ℂ] valuationSubringInProof κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → ∃ g : R, g ≠ 0 ∧ ∀ (T : Set (κ → ℂ)) (w : Ideal R),
    (∀ s ∈ T, PpImpl (ev θ) s ∧ s ∈ idealMvPolynomial_9 (RingHom.ker j)) → w.IsPrime → g ∉ w → (∀ P, (∀ y ∈ T, eval y P = 0) → j P ∈ w) → ∀ a ∉ w,
      ∃ P : Ideal R, P.IsPrime ∧ a ∉ P ∧ PpImpl (Ideal.comap φ) P ∧ ∀ Q, (∀ y ∈ T, eval y Q = 0) → j Q ∈ P
def ConeCondition : Prop := ∀ M D (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D), 2 ≤ D → Cone θ.cardLeFinrank ∧ (∀ x ∈ θ.cardLeFinrank, x ∈ AevalMatrixCondition {y | PpImpl θ.eNNRealIdentity y ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • x}) ∧
  ∀ n, (∀ x, θ.eNNRealIdentity^[n] x ∈ θ.cardLeFinrank ↔ x ∈ θ.cardLeFinrank) ∧ ∃ θ' : MvPolynomialIsHomogeneousAlgebraic ℂ M (D ^ n), θ'.eNNRealIdentity = θ.eNNRealIdentity^[n] ∧ (0 < n → θ'.cardLeFinrank = θ.cardLeFinrank)
def ElimInlCondition_5 : Prop := ∀ N M D (g : MvPolynomialIsHomogeneousAlgebraic ℂ N D) (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D) (Δ : Set (valuationSubringTotalDegree N M)), 2 ≤ D → IrredElimCondition Δ → (∀ p ∈ Δ, Sum.elim (g.eNNRealIdentity (p ∘ .inl)) (θ.eNNRealIdentity (p ∘ .inr)) ∈ Δ) →
  ∀ y ∈ g.cardLeFinrank, MvPolynomialEvalCondition_8 θ.cardLeFinrank {s | Sum.elim y s ∈ Δ}
def StdFderivCondition : Prop := HomogeneousIntermediateField fun H => Std H → (∀ p v (c : ℂ), fderiv ℂ H.Φ p v = c • H.Φ p → v = 0) ∧ ∃ 𝒟 : Set ((V.V H × V.U H) ≃ᵃ[ℂ] V.V H × V.U H), 𝒟.Countable ∧
  (∀ γ ∈ 𝒟, ∀ p, ∃ c : ℂ, H.Φ (γ p) = c • H.Φ p) ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ 𝒟, p' = γ p
def ValuationSubringIsHomogeneous : Prop := V.MvPolynomialSubringCondition_3 fun E _ _ _ => ∀ (X : Set E) k, IsClosed X → IsClosed {q | ∃ L : Submodule ℂ E, Module.finrank ℂ L = k ∧ ∀ v ∈ L, q + v ∈ X}
def StdTorsionCondition_2 : Prop := HomogeneousIntermediateField fun H => Std H → ∀ S p, H.TorsionImpl S → H.Φ p ∈ S → ∃ p₀ L, DimFinrankCondition H S p₀ L ∧ p - p₀ ∈ L
def ClosureCondition : Prop := HomogeneousIntermediateField fun H => ∀ (z z' : V.V H) L L', SubmoduleMatrixCondition H z → SubmoduleMatrixCondition H z' → T.IsAlgebraicCondition_2 H L → T.IsAlgebraicCondition_2 H L' → ∀ x, x - z ∈ L → x - z' ∈ L' → x ∈ closure {y | SubmoduleMatrixCondition H y ∧ y - z ∈ L ∧ y - z' ∈ L'}
def StdSubgroupCondition_3 : Prop := HomogeneousIntermediateField fun {_ _ θ _} H => ∀ S S' p₀ p₁ L L' p, DimFinrankCondition H S p₀ L → DimFinrankCondition H S' p₁ L' → p - p₀ ∈ L → p - p₁ ∈ L' → H.Φ p ∈ AevalMatrixCondition (θ.cardLeFinrank ∩ S ∩ S')
def StdSubgroupCondition_2 : Prop := HomogeneousIntermediateField fun {_ _ θ B} H => Std H → subgroupInProof H → ∀ S T, H.TorsionImpl S → T ⊆ B → Cone T → (∀ x ∈ AevalMatrixCondition T, x ≠ 0 → x ∈ T) → MvPolynomialEvalCondition_8 θ.cardLeFinrank T →
  ∀ x ∈ S ∩ T, (∃ p, ∃ c : ℂ, x = c • H.Φ p) → x ∈ AevalMatrixCondition {y ∈ S ∩ T | PpImpl θ.eNNRealIdentity y}
def MatrixContainsSpecialLinearCondition : Prop := UniformBoundsCondition fun {_ M _} h g β => ∀ G : HomogeneousStdElimFderivData h, (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → let Δ := mvPolynomialLeCard ℂ M G.M ∩ AevalMatrixCondition ((· ∘ Sum.map β id) '' G.Γ)
  IrredElimCondition Δ ∧ (· ∘ Sum.inr) '' Δ ⊆ G.B ∧ ∀ p ∈ Δ, Sum.elim (g.eNNRealIdentity^[G.j] (p ∘ .inl)) (G.θ.eNNRealIdentity (p ∘ .inr)) ∈ Δ
def SubgroupInlCondition : Prop := UniformBoundsCondition fun h g β => ∀ G : HomogeneousStdElimFderivData h, subgroupInProof G.H → (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → ∃ a, (∃ p ∈ G.Γ, eval p a ≠ 0) ∧ ∀ Z, PrimrecConstCondition G Z → ∃ e, (∃ p ∈ Z, eval p e ≠ 0) ∧
  ∀ p ∈ Z, eval p (a * e) ≠ 0 → p ∘ .inl ∘ β ∈ g.cardLeFinrank → p ∘ .inl ∈ AevalMatrixCondition {x ∈ (· ∘ Sum.inl) '' Z ∩ h.cardLeFinrank | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}
def EvalInlCondition : Prop := UniformBoundsCondition fun {K _ _} h g β => ∀ L (Z : Set (valuationSubringTotalDegree K L)) a, IrredElimCondition Z → (∃ p ∈ Z, eval p a ≠ 0) → (∀ p ∈ Z, eval p a ≠ 0 → p ∘ .inl ∘ β ∈ g.cardLeFinrank →
  p ∘ .inl ∈ AevalMatrixCondition {x ∈ (· ∘ Sum.inl) '' Z ∩ h.cardLeFinrank | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}) → ValuationCondition h g β ((· ∘ Sum.inl) '' Z)
def AddSubgroupMatrixCondition_3 : Prop := UniformBoundsCondition fun h g β => ∀ W n, IrredInlCondition W → ValuationCondition h g β (h.eNNRealIdentity^[n] '' W) → ValuationCondition h g β W

theorem int (ex : NumberFieldHeightCondition) (smImpl : P.AtTopDetCondition) (finiteTypeEqSpec : SubgroupEvalCondition) (hs : SubgroupInlCondition) (mulIdentity_9 : EvalInlCondition) (pu : AddSubgroupMatrixCondition_3) : MvPolynomialTopCondition := by
  intro K M d h g β hd o W w D
  by_cases z : ∀ x ∈ W, x ∘ β = 0
  · exact ⟨1, w.1.2.1.imp fun _ m => ⟨m, by simp⟩, fun x m _ _ P q => D P (fun y n => q y ⟨n.symm, (z y n.2).trans (z x m).symm⟩) x m⟩
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, t, hG⟩ := finiteTypeEqSpec A K d h W hd w (smImpl A K d h W hd w D)
  have it : ∀ n x, h.eNNRealIdentity^[n] x ∘ β = 0 → x ∘ β = 0 := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n ih => exact fun x e => g.hYEqZero _ (congrFun ((o x).symm.trans (ih _ e)))
  obtain ⟨a, a0, ha⟩ := hs K M d h g β hd o G t (by
    obtain ⟨n, Z, m, e, -⟩ := hG 1 (G.hyp.2.2.1.1.2.1.imp fun _ m => ⟨m, by simp⟩)
    by_contra k
    refine z fun x hx => it n x ?_
    obtain ⟨p, q, r⟩ := e.ge ⟨x, hx, rfl⟩
    exact by_contra fun s => k ⟨p, m.2.1.2.1 q, fun u => s (r ▸ u)⟩)
  obtain ⟨n, Z, m, e, p, p1, p2⟩ := hG a a0
  obtain ⟨b, ⟨q, q1Impl, q2Impl⟩, hb⟩ := ha Z m
  refine pu K M d h g β hd o W n w (e ▸ mulIdentity_9 K M d h g β hd o _ Z _ m.2.1.1 (by_contra fun k => ?_) hb)
  exact (m.2.1.1.1.2.2 a b fun y s => by_contra fun u => k ⟨y, s, u⟩).elim (fun u => p2 (u p p1)) fun u => q2Impl (u q q1Impl)

end ErgodicHeights.repEqZero
