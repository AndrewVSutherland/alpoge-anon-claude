import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearIntermediate3
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix PureShimura.GradedRingModels

variable {p : ℕ} [Fact p.Prime] {v : valuationSubringInProof p} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {M : ℕ} (a : EtaleCoordinates v C s M) (b : EtaleCoordinates v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (subringInProof_3 : (B →+* v.V) → MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def CharZeroIsAlgebraicCondition_5 (f : Fin (C.r 3) → a.R) (r : a.R) : Prop := ∀ (F : Type) [Field F] [CharZero F] (z : a.R →+* F),
  IsAlgebraic (Subring.closure (z '' (Set.range f ∪ {c | ∀ i, a.d i c = 0}))) (z r)
def SubringCondition_8 (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → FlipCondition s.N b.R),
  ((∀ k r r', CharZeroIsAlgebraicCondition_5 b f (w k r r')) ∧ ∀ j, CharZeroIsAlgebraicCondition_5 b f (b.t j)) ∧
  (∀ x' ψ y β E E', subringInProof_3 x' y β → a.subringInProof_3 (x'.comp ι) y E → b.subringInProof_3 ψ (algebraicIndependentEqZero β y) E' →
    ((p : ℂ) ^ e) • (E' * idealEqFinrank β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → AddSubgroupMonoEqZeroOfNegEqZeroOf c ∧ FrameMatrixCondition s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
def MatrixSubringCondition_25 {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (e : Fin (C.r 3) → m.κ) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x' y β I τ (ϑ : B →+* IntegralExpansions.matrixInProof_9 T ℂ), subringInProof_3 x' (o.pr y) (o.mat β) → IntegralExpansions.OverValuationCondition m v.V y I τ →
    (∀ r, MvPowerSeries.constantCoeff (ϑ r) = x' r) → (∀ j l, ϑ (ι (f j)) * τ (m.z (e l)) = ϑ (ι (f l)) * τ (m.z (e j))) →
    ∀ j l, ϑ (g j) * τ (T.ρ β⁻¹ (m.z (e l))) = ϑ (g l) * τ (T.ρ β⁻¹ (m.z (e j)))
variable (v C s) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (𝒜 : ∀ M, Set (EtaleCoordinates v C s M))
structure FamImpl {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)) (r m₀ : ℕ) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) {T : subgroupInProof} (o : SubgroupMatRangeMatData T D)
    (m : T.AlgebraicNumbersMatrixIntermediate) (e₀ : Fin (C.r 3) → m.κ) : Prop extends IntermediateFieldAllSubringXData v C s H 𝒜 𝒢 r m₀ c 𝔱 where
  stabInProof_12 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ subringInProof_3 e g, EvalDistinctExpSymCondition a ι subringInProof_3 g k e i 𝓗 ∧ MatrixSubringCondition_25 a ι subringInProof_3 g o m e₀ f ∧ ∀ b ∈ 𝒜 3, ∀ i' f', OverSpecOpensData b i' f' → SubringCondition_8 a b ι subringInProof_3 g i' f'
  evalDistinct : ∀ a ∈ 𝒜 3, ∀ i f, OverSpecOpensData a i f → ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k →
    (∃ y, subfieldInProof_2 v C (h.map (Int.castRingHom _)) y) → ¬ (p : a.R) ∣ MvPolynomial.aeval f h
  exp : ∀ a ∈ 𝒜 3, ∀ i f, OverSpecOpensData a i f → ∀ x y E I τ, a.subringInProof_3 x (o.pr y) E → IntegralExpansions.OverValuationCondition m v.V y I τ → ∃ Θ : a.R →+* IntegralExpansions.matrixInProof_9 T ℂ,
    (∀ r, IntegralExpansions.subringInProof_21 v.V (Θ r) ∧ MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (e₀ l)) = Θ (f l) * τ (m.z (e₀ j))
variable {v C s H 𝒜} {Φ : ∀ {M} (a : EtaleCoordinates v C s M), (a.R →+* a.R) → FlipCondition s.N a.R}
theorem phiDom {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {r m₀ e₀ c 𝔱 δ}
    (F : FamImpl v C s H 𝒜 𝒢 r m₀ c 𝔱 o m e₀) (G : BoundMaxOfFnData v C s H 𝒜 Φ c δ) : IntermediateFieldPhiIsDomainXData v C s H 𝒜 Φ 𝒢 r m₀ c 𝔱 δ :=
  { F.toIntermediateFieldAllSubringXData, G with
    phi := fun M a h => ⟨(F.dom M a h).1, (F.dom M a h).2, G.matrixPolynomial M a h⟩
    sig := fun σ σ' M y y' u h1 h2 h3 a ha => by
      obtain ⟨b, hb, ι, ⟨c, hc, j, s1, s2⟩, h⟩ := F.evalGtToSubring σ σ' M y y' u h1 h2 h3 a ha
      exact ⟨b, hb, ι, fun i => ⟨(congrArg ι (s1.1 i).1).symm.trans (s2.1 i).1,
        fun r => (congrArg ι ((s1.1 i).2 r)).symm.trans ((s2.1 i).2 r)⟩, G.iso M a ha b hb c hc ι j s1 s2, h⟩
    stabInProof_20 := F.stabInProof_12.imp fun _ h M j 𝓗 h1 a ha i f h2 => by
      obtain ⟨B, r, ι, subringInProof_3, e, g, h, -, h'⟩ := h M j 𝓗 h1 a ha i f h2
      refine ⟨B, r, ι, subringInProof_3, e, g, h, fun b hb i' f' h3 => ?_⟩
      obtain ⟨e, n, u, w, -, k⟩ := h' b hb i' f' h3
      exact ⟨e, n, u, w, k⟩ }

end PureShimura.matrixInProof_3
