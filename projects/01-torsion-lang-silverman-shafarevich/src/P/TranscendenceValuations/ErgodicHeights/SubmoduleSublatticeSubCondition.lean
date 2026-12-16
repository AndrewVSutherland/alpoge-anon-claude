import P.TranscendenceValuations.ErgodicHeights.SubmoduleCondition
import P.TranscendenceValuations.ErgodicHeights.IsSaturated
import P.TranscendenceValuations.ErgodicHeights.BallEncard

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.A
open MvPolynomial MeasureTheory Filter ValuationHeightToolkit
open VectorFieldLieBracketTheory.submoduleResidueField (submoduleCompletion coneImpl)
def numberFieldHeight (τ : IsUnitCondition) (S S' : EvenAevalIdentityValuationData ℂ) (e : S.ι ≃ S'.ι) : Prop := S'.d = S.d ∧ S'.n = S.n ∧ S'.I = (idealValuationSubring_3 τ S.I).map (rename e : S.R →ₐ[ℂ] S'.R) ∧
  ∀ i, S'.F (e i) = rename e (mapDomainEqDegree τ S.F i)
def GenAtTopCondition (A : NumberFieldFinrankCondition_4) {ι I : Type} (p : Ideal (valuationSubringInProof ι)) (S : I → EvenAevalIdentityValuationData ℂ) (s : ∀ i, (S i).ι → valuationSubringInProof ι) : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ x in gen p, ∀ i, ∀ᶠ l in atTop, A.h ((S i).eNNRealIdentity^[l] (ev (s i) x)) ≤ ε * (S i).d ^ l
def SubmoduleCondition_56 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (W : W.submoduleInProof_6) (O : W.V) (K : W.F) (m : ErgodicHeights.W.AlgebraicNumbersMatrixIntermediate W.s W.d K), ErgodicHeights.W.OverValuationCondition_2 O → ErgodicHeights.W.EvalAtTopCondition (fun _ _ x => A.h x) O m →
  (K = ⊤ → ErgodicHeights.W.MatrixDerivationCondition (fun _ _ x => A.h x) O) ∧ ∀ D, ErgodicHeights.W.TrdegOverCondition_2 O m.y D → ∀ n (K' : Fin n → W.F) (m' : ∀ i, ErgodicHeights.W.AlgebraicNumbersMatrixIntermediate W.s W.d (K' i)) (P : ∀ i, (m' i).S.ι → m.S.R),
    (∀ i, (∃ e, ∀ j, (P i j).IsHomogeneous e) ∧ (∃ j, P i j ∉ D) ∧ ∃ c : W.Ω, (m' i).y = c • fun j => aeval m.y (P i j)) → GenAtTopCondition A D (fun i => (m' i).S) P
def SubmoduleConditionIdealCondition : Prop := ∀ A : NumberFieldFinrankCondition_4, W.SubmoduleCondition_6 fun _ _ x => A.h x
def LieMvPolynomialCondition_5 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (S : EvenAevalIdentityValuationData ℂ) o r (p : Ideal S.R), S.I ≤ p → Z.elimInProof_6 r p o → (∀ a, ∀ b > 0, ⨅ j, S.push^[a + b * j] p = S.I) →
  GenAtTopCondition A p (fun _ : Unit => S) (fun _ => X) → ∀ᵐ τ ∂A.P, ∀ S' e G, numberFieldHeight τ S S' e → submoduleCompletion S' G → Z.StrictMonoUnivCondition S' G (e o) r ((idealValuationSubring_3 τ p).map (rename e : S.R →ₐ[ℂ] S'.R))
def ValuationSubringEvalCondition_2 : Prop := ElimInrCondition_3 fun ι _ p r => ∀ (A : NumberFieldFinrankCondition_4) (I : Type) [Fintype I] (S : I → EvenAevalIdentityValuationData ℂ) (s : ∀ i, (S i).ι → valuationSubringInProof ι) (σ : valuationSubringInProof ι) (i₀ : I), σ ∉ p → (∃ D, ∀ i, ∃ a > 0, (S i).d ^ a = D) →
  (∀ i, ∀ x ∈ idealMvPolynomial_9 p, eval x σ ≠ 0 → ev (s i) x ∈ coneImpl (S i)) → ContainsSpecialLinearImpl p (s i₀) → GenAtTopCondition A p S s → ∀ᵐ τ ∂A.P, ∀ (S' : I → EvenAevalIdentityValuationData ℂ) (e : ∀ i, (S i).ι ≃ (S' i).ι)
    (G : ∀ i, ((S' i).ι → ℂ) → ℝ), (∀ i, numberFieldHeight τ (S i) (S' i) (e i) ∧ submoduleCompletion (S' i) (G i)) → let Y := {x ∈ idealMvPolynomial_9 (idealValuationSubring_3 τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}
      let u := fun i x => G i (ev (mapDomainEqDegree τ (s i)) x ∘ (e i).symm)
      ∀ φ : Fin r → I, ∃ c : NNReal, Z.tendstoGtAtTop_2 Y (u ∘ φ) = c • Z.tendstoGtAtTop_2 Y fun _ : Fin r => u i₀
def AevalValuationSubringCondition {N d : ℕ} (f : DynamicalSetting.MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) (W : W.submoduleInProof_6) (O : W.V) (a b : ℕ) (x : Fin (N + 1) → W.Ω) : Prop :=
  0 < b ∧ W.d = d ^ b ∧ ErgodicHeights.W.isAlgClosedIsLocalRing (totalDegreeEqAeval x) = ⊤ ∧ (∃ c : W.Ω, W.s ∘ x = c • (fun w i => aeval w (f.F i))^[b] x) ∧ ErgodicHeights.W.OverValuationCondition_2 O ∧
    ∃ D, ErgodicHeights.W.TrdegOverCondition_2 O x D ∧ ∀ e (P : valuationSubringInProof (Fin (N + 1))), P.IsHomogeneous e → (P ∈ D ↔ ∀ y ∈ f.eNNRealIdentity^[a] '' Y, eval y P = 0)
def DynamicalSettingAevalCondition : Prop := ∀ N d (f : DynamicalSetting.MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y, 2 ≤ d → DynamicalSetting.IrredInlCondition Y → ∃ W O a b x, AevalValuationSubringCondition f Y W O a b x
def AevalCondition_6 {d : ℕ} (W : W.submoduleInProof_6) (C : addSubgroupLam d) (y : C.κ → W.Ω) : Prop := y ≠ 0 ∧ C.J ≤ colLeSpan ℂ y ∧ ∃ a b, 0 < a ∧ d ^ a = W.d ^ b ∧ ∃ c : W.Ω, ⇑(W.s ^ b) ∘ y = c • (fun w i => aeval w (C.F i))^[a] y
def SubmoduleAevalConditionCondition : Prop := ∀ (A : NumberFieldFinrankCondition_4) (W : W.submoduleInProof_6) (O : W.V) d d' (C : addSubgroupLam d) (C' : addSubgroupLam d') y y', 2 ≤ d → 2 ≤ d' → ErgodicHeights.W.OverValuationCondition_2 O → AevalCondition_6 W C y → AevalCondition_6 W C' y' → totalDegreeEqAeval y' ⊆ ErgodicHeights.W.isAlgClosedIsLocalRing (totalDegreeEqAeval y) →
  ∀ j j' D, y j ≠ 0 → y' j' ≠ 0 → OverValuationCondition O (Sum.elim (y · / y j) (y' · / y' j')) D → ∃ c : ℝ, ∀ δ > 0, ∀ᶠ z in gen D, prodMemF A C' (z ∘ .inr) ≤ c * prodMemF A C (z ∘ .inl) + δ
def sublatticeSub : Prop := ∀ S : EvenAevalIdentityValuationData ℂ, (∀ x ∈ idealMvPolynomial_9 S.I, ∀ c : ℂ, c • x ∈ idealMvPolynomial_9 S.I) ∧ Set.MapsTo (ev S.F) (idealMvPolynomial_9 S.I) (idealMvPolynomial_9 S.I) ∧ (∀ x ∈ idealMvPolynomial_9 S.I, ev S.F x = 0 → x = 0) ∧
  ∀ G, submoduleCompletion S G → ∀ x ∈ coneImpl S, G x = grImpl S.F S.d x
def SubmoduleSublatticeSubCondition : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → IntegrableLogCondition → submoduleInProof_44 → sublatticeSub → SubmoduleAevalConditionCondition → SubmoduleCondition_56
def DynamicalSettingSubmoduleCondition : Prop := ∀ (A : NumberFieldFinrankCondition_4) N d (f : DynamicalSetting.MvPolynomialIsHomogeneousAlgebraic ℂ N d) Y W O a b x, 2 ≤ d → DynamicalSetting.IrredInlCondition Y → DistBoundValuationSubringCondition A f Y → AevalValuationSubringCondition f Y W O a b x → ErgodicHeights.W.MatrixDerivationCondition (fun _ _ x => A.h x) O
def SubmoduleSublatticeSubCondition_5 : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → IntegrableLogCondition → submoduleInProof_44 → sublatticeSub → SubmoduleAevalConditionCondition → DynamicalSettingSubmoduleCondition
def EvalContainsSpecialLinearCondition : Prop := DerivationSubringCondition fun A _ _ _ _ d p r C s => ∀ δ σ μ, σ ∉ p → (∀ i, ∀ x ∈ idealMvPolynomial_9 p, eval x σ ≠ 0 → ev (s i) x ≠ 0) → ContainsSpecialLinearImpl p (evalEqSum C s 0) → CardSubmoduleCondition (aevalIdentity_2 p (evalEqSum C s 0)) r δ →
  SubmoduleTendstoCondition A p (smImpl A p C s) μ → ∀ᵐ τ ∂A.P, let Y := {x ∈ idealMvPolynomial_9 (idealValuationSubring_3 τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}; let u := fun i z => grImpl (mapDomainEqDegree τ (C i).F) d (ev (mapDomainEqDegree τ (s i)) z)
    Z.elimInr r Y ∧ (∀ i, Z.submoduleInProof_23 Y (u i)) ∧ (Z.tendstoGtAtTop_2 Y fun (_ : Fin r) z => ∑ i, u i z) = δ • μ τ
def IntermediateFieldCountableCondition : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → valuationSubringInProof ι) (p : Ideal (valuationSubringInProof ι)) o, ∃ c, ∀ n, SpanCoeffCondition c ((Ideal.comap (bind₁ F))^[n] p ⊔ .span {X o - 1})
def IdealValuationSubringCondition_12 : Prop := ∀ (A : NumberFieldFinrankCondition_4) d (C : addSubgroupLam d) o r N (p : Ideal (valuationSubringInProof C.κ)), 2 ≤ d → Z.elimInProof_6 r p o → Z.elimInProof_6 N C.J o → (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ C.F))^[a + b * j] p = C.J) →
  (∀ ε > 0, ∃ᶠ x in gen p, prodMemF A C x < ε) → ∀ᵐ τ ∂A.P, let G := grImpl (mapDomainEqDegree τ C.F) d
    let μ := fun r p => (Z.tendstoGtAtTop_2 (Z.idealInProof (idealValuationSubring_3 τ p) o) (fun _ : Fin r => G) Set.univ)⁻¹ • Z.tendstoGtAtTop_2 (Z.idealInProof (idealValuationSubring_3 τ p) o) fun _ : Fin r => G
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ K.TendstoAtTopCondition_3 Set.univ atTop
      (fun M => (φ M : ENNReal)⁻¹ • ∑ n ∈ Finset.range (φ M), (μ r p).map fun x => Z.finrankEqProd o ((ev (mapDomainEqDegree τ C.F))^[n] x)) (μ N C.J)
def SubmoduleSublatticeSubCondition_2 : Prop := IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → IntegrableLogCondition → submoduleInProof_44 → NumberFieldFinrankCondition_2 → ValuationSubringAevalCondition_2 → ValuationSubringContainsSpecial → MeasurableSpaceMeasureCondition_2 → SubmoduleCompletionMeasureCondition → GenNeBotCondition → NumberFieldSubmoduleCondition → EvalContainsSpecialLinearCondition → IntermediateFieldCountableCondition → K.SubringPullCondition_2 → K.MA → K.ForAllDataSubMembershipCondition → IdealValuationSubringCondition_12
def SubmoduleSublatticeSubCondition_4 : Prop := IdealValuationSubringCondition_2 → IntegrableLogCondition → submoduleInProof_44 → ElimInrValuationSubringCondition → sublatticeSub → K.MA → Z.SubmoduleCompletionMapsToCondition → IdealValuationSubringCondition_12 → LieMvPolynomialCondition_5
def ValuationSubringIsHomogeneous_7 : Prop := ∀ d (C : addSubgroupLam d), 2 ≤ d → ∀ a > 0, ∃ F : C.κ → valuationSubringInProof C.κ, (∀ k, (F k).IsHomogeneous (d ^ a)) ∧ (∀ τ, ev (mapDomainEqDegree τ F) = (ev (mapDomainEqDegree τ C.F))^[a]) ∧
  ∀ x ∈ idealMvPolynomial_9 C.J, x ≠ 0 → (∀ τ : IsUnitCondition, grImpl (mapDomainEqDegree τ F) (d ^ a) (τ ∘ x) = grImpl (mapDomainEqDegree τ C.F) d (τ ∘ x)) ∧
    ∀ A : NumberFieldFinrankCondition_4, Tendsto (fun l => A.h ((ev F)^[l] x) / (d ^ a : ℕ) ^ l) atTop (nhds (prodMemF A C x))
def SubmoduleSublatticeSubCondition_3 : Prop := ValuationSubringIsHomogeneous_7 → ElimInrValuationSubringCondition → IdealValuationSubringCondition_2 → IntegrableLogCondition → submoduleInProof_44 → IdealValuationSubringCondition_3 → ValuationSubringContainsSpecial → MvPolynomialEvalCondition_4 → SubmoduleCompletionMeasureCondition → sublatticeSub → EvalContainsSpecialLinearCondition → K.SubringPullCondition_2 → K.MA → K.ForAllDataSubMembershipCondition → K.ForAllDataMeasureCondition → Z.LocMeasureCondition_3 → ValuationSubringEvalCondition_2
end ErgodicHeights.A
