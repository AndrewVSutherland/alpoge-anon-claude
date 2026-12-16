import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TopCanonicalHeightsCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p}
def TopMatrixCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt (PureShimuraBounds.Y.subringInProof_5 D)) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (g : subgroupInProof_12 D (S.C D)) => PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt (PureShimuraBounds.Y.subringInProof_5 D)) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt (PureShimuraBounds.Y.subringInProof_5 D)) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (ζ : ℂ) => IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (v : MatrixSubmoduleArithmeticAction p),
  c < p → ToMonoidHomUnderTheory.affineHeightIdeal v → v.σ ζ = ζ → ∃ e : padicAlgCl D (S.C D) p, e.v = v ∧ e.tosubgroupInProof_12 = g
def MvPolynomialTopCondition_12 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, matrixInProof_3.Lift a φ) ∧ ∀ φ, matrixInProof_3.Lift a φ →
  (e.subMemSubmodule a φ).SubringLamCondition p e.H e.μ ⊤ ∧ ∀ φ', matrixInProof_3.Lift a φ' → ∀ (A : Type) [CommRing A] (ψ : A →+* A) x G, IsRegularIsAdicCompleteCondition p A → Lift p ψ →
    repEqZero p e.H (e.subMemSubmodule a φ) ψ x G → repEqZero p e.H (e.subMemSubmodule a φ') ψ x G
def MvPolynomialTopCondition_7 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D C p _} e c => (∀ S ∈ ({subgroupZMod D p, e.subfieldOneMem} ∪ {S | ∃ M, S = existsSingle D p M} : Set (Set _)), 1 ∈ S ∧
    ∀ a ∈ S, IsUnit a ∧ a⁻¹ ∈ S ∧ ∀ b ∈ S, a * b ∈ S) ∧ e.subfieldOneMem ⊆ subgroupZMod D p ∧
  (∀ a ∈ subgroupZMod D p, (∃ N, IsUnitMvPolynomialCondition N a) ∧ ∃ d α, Nat.Coprime d p ∧ matrixInProof_3.DenEqvCondition D D d α ∧ (matrixInProof_10 p α)⁻¹ * a ∈ existsSingle D p 3) ∧
  (∀ y y' u, C.SrcTgtCoreConditionToRData e.v.σ y y' u → ∃ u' ∈ existsSingle D p 3, subfieldInProof_3 u u') ∧
  ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (h : MatrixMvPolynomialCondition D.n ℚ_[q.1.1]), MulFinTwoEtaFinTwoTheory.Zd D q.1.1 h → ∃ τ ∈ e.subfieldOneMem,
    (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : MatrixMvPolynomialCondition D.n ℚ_[q.1.1]) (i : ℤ), ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
      τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
def MvPolynomialTopCondition_5 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 11)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => (∀ P : Pt e, P.SubringLamCondition → KillingFormToSubmoduleCondition P P ∧ (∃ E c x, RelativeInequalityAt (⟨P.y, P.a, E⟩ : Pt e) c x 1) ∧
    (∃ Q b, KillingFormToSubmoduleCondition P Q ∧ intermediateFieldMatrix Q 1 b) ∧ ∀ k ∈ existsSingle D p 3, KillingFormToSubmoduleCondition P (P.existsDetNatAbs k) → k = 1) ∧
  (∀ P Q : Pt e, (Eq P Q → Eq Q P) ∧ (KillingFormToSubmoduleCondition P Q → KillingFormToSubmoduleCondition Q P ∧ (∀ T, KillingFormToSubmoduleCondition Q T ∨ Eq Q T → KillingFormToSubmoduleCondition P T) ∧
    ∀ η ∈ subgroupZMod D p, KillingFormToSubmoduleCondition (P.existsDetNatAbs η) (Q.existsDetNatAbs η))) ∧
  ∀ (P : Pt e) c x h, RelativeInequalityAt P c x h → (∀ η ∈ e.subfieldOneMem, ∃ c' x' h', RelativeInequalityAt (P.existsDetNatAbs η) c' x' h') ∧ (∀ Q c' x' h', KillingFormToSubmoduleCondition P Q → RelativeInequalityAt Q c' x' h' →
      ∃ x'' h'', RelativeInequalityAt Q c x'' h'' ∧ ∀ f, e.v.ν (x'' f - x f).1 < 1) ∧ (∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h',
      ∃ Q, KillingFormToSubmoduleCondition P Q ∧ RelativeInequalityAt Q c x' h') ∧ (∀ Q, KillingFormToSubmoduleCondition P Q → RelativeInequalityAt Q c x h → Eq P Q) ∧
    ∀ η ∈ e.subfieldOneMem, ∀ c' x' h', RelativeInequalityAt (P.existsDetNatAbs η) c' x' h' → ∃ k ∈ ChevalleyGroups.G e.H ⊤ e.w.V.toSubring, AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k ∧ h = h' * k
def MvPolynomialTopCondition_11 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 13)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => (∀ P Q : Pt e, subringInProof_13 P Q → subringInProof_13 Q P ∧ (∀ T, subringInProof_13 Q T ∨ Eq Q T → subringInProof_13 P T) ∧
    (∀ η ∈ e.subfieldOneMem, subringInProof_13 (P.existsDetNatAbs η) (Q.existsDetNatAbs η)) ∧ (∀ g, subringInProof_13 (P.finrankIdentity g) (Q.finrankIdentity g)) ∧
    ∀ c x h c' x' h', RelativeInequalityAt P c x h → RelativeInequalityAt Q c' x' h' → IsUnit h → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (h⁻¹ * h') → Eq P Q) ∧
  ∀ (P : Pt e) h b, intermediateFieldMatrix P h b → subringInProof_13 P P ∧ (∃ k ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.finrankEqSubmodule e.μ e.ϖ) ∧
    (∀ η ∈ e.subfieldOneMem, ∃ h', intermediateFieldMatrix (P.existsDetNatAbs η) h' b ∧ e.SubalgebraToSubringCondition h h') ∧
    (∀ g ∈ ChevalleyGroups.G e.H ⊤ ⊤, intermediateFieldMatrix (P.finrankIdentity g) (g * h) (g * b * (g.map e.σ)⁻¹)) ∧
    (∀ Q h' b', intermediateFieldMatrix Q h' b' → (subringInProof_13 P Q → b = b' ∧ e.SubalgebraToSubringCondition h h') ∧ (KillingFormToSubmoduleCondition P Q → ∃! g, g ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ subringInProof_13 P (Q.finrankIdentity g))) ∧
    ∀ Z, SubmoduleCondition e.H e.μ ⊤ Z → (∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) →
      ∃ Q c x h', subringInProof_13 P Q ∧ RelativeInequalityAt Q c x h' ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (h'⁻¹ * (e.C h * ex e.H Z))
def MvPolynomialTopCondition_18 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 11)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ∀ (f : ℕ) (P : Pt e), (∀ c x h, RelativeInequalityAt P c x h → ∃ P', numberFieldHeight (e.v.σ ^ f) P P') ∧
  ∀ P', numberFieldHeight (e.v.σ ^ f) P P' → (∀ Q Q', numberFieldHeight (e.v.σ ^ f) Q Q' → (Eq P Q → Eq P' Q') ∧ (KillingFormToSubmoduleCondition P Q → KillingFormToSubmoduleCondition P' Q') ∧ (subringInProof_13 P Q → subringInProof_13 P' Q')) ∧
    (∀ η ∈ e.subfieldOneMem, numberFieldHeight (e.v.σ ^ f) (P.existsDetNatAbs η) (P'.existsDetNatAbs η)) ∧
    (∀ g, numberFieldHeight (e.v.σ ^ f) (P.finrankIdentity g) (P'.finrankIdentity (g.map (e.σ ^ f : e.K ≃+* e.K)))) ∧
    (∀ P'', numberFieldHeight e.v.σ P' P'' → numberFieldHeight (e.v.σ ^ (f + 1)) P P'') ∧
    ∀ h b, intermediateFieldMatrix P h b → intermediateFieldMatrix P' (h.map (e.σ ^ f : e.K ≃+* e.K)) (b.map (e.σ ^ f : e.K ≃+* e.K))
def MvPolynomialTopCondition_37 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 14)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → Pt e) (a : ι → FlipCondition D.n (expAevalIdentity p)),
  subringInProof p M → (M * N * p) ^ c < s.card → θ ∈ subgroupZMod D p → (∀ i ∈ s, TopIsAlgebraicCondition (P i) γ ∧ KillingFormToSubmoduleCondition (P i) ((P i).existsDetNatAbs θ) ∧
    a i ∈ subgroupZMod D p ∧ IsUnitMvPolynomialCondition 1 ((a i)⁻¹ * γ * a i) ∧ IsUnitMvPolynomialCondition N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ existsSingle D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.subfieldOneMem ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ KillingFormToSubmoduleCondition ((P i).existsDetNatAbs η) (P j)
def MvPolynomialTopCondition_71 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 13)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ∀ Λ (P : Pt e) h b h', intermediateFieldMatrix P h b → e.SubalgebraToSubringCondition h h' → h' ∈ ChevalleyGroups.G e.H Λ ⊤ →
  (∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.finrankEqSubmodule e.μ e.ϖ) → ∃ Δ : ValuationAlgebraMapNatTraceDualData Λ P, Δ.h = h'
def TopMatrixCondition_3 (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt (PureShimuraBounds.Y.subringInProof_5 D)) (PureShimuraBounds.Y.mvPolynomialInProof_3 3) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt (PureShimuraBounds.Y.subringInProof_5 D)) (PureShimuraBounds.Y.mvPolynomialInProof_3 3) PureShimuraBounds.Y.subringInProof_5 fun (ζ : ℂ) => 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p) x 𝔱 (f : ℕ) u,
  c < p → v.σ ζ = ζ → c ∣ f → DetTopCondition_2 D 𝔱 x →
  (S.C D).SrcTgtCoreConditionToRData (v.σ ^ f) x x u → ∃ δ, DetTopCondition D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, subringInProof p M → Eqv p M δ (isAlgebraicIff (u M))
def MatrixSubringCondition_27 : Prop := ∀ (D : Dt) (r₀ : ℕ), 0 < r₀ → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 D).depGt (PureShimuraBounds.Y.subringInProof_5 r₀)) (PureShimuraBounds.Y.mvPolynomialInProof_3 4) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] x 𝔱 δ' (g : FlipCondition D.n (expAevalIdentity p)) (f : ℕ),
  0 < f → DetTopCondition_2 D 𝔱 x → DetTopCondition D 𝔱 δ' → Lie.IsUnitCondition D.L g → (∀ a ∈ 𝔱, (g *ᵥ fun i _ => (a i : ℚ_[_])) = fun i _ => (a i : ℚ_[_])) →
  g ^ f = matrixInProof_10 p δ' → ∃ δ, DetTopCondition D 𝔱 δ ∧ δ ^ f = δ' ^ c ∧ ∀ q, q.1.1 ∣ r₀ → (matrixInProof_10 p δ).map (· q) = (g ^ c).map (· q)
end PureShimura.PadicFrobenius
