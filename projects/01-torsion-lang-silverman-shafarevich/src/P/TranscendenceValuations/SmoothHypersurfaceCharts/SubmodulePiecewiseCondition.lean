import P.TranscendenceValuations.SmoothHypersurfaceCharts.RationalPoint
import P.TranscendenceValuations.SmoothHypersurfaceCharts.Integral
import P.TranscendenceValuations.ResidueMaps.SubalgebraAckMembershipCondition

set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65
open IntermediateField FunctionFieldHeights ValuationHeightToolkit UniformBounds GT Set
open Classical in
def evalGtIdentity (Ω : Type) {R ι : Type} [Field Ω] [Field R] [Algebra Ω R] (J : Set ι) (x : ι → R) : submoduleInProof_69 Ω R := fun _ _ _ _ e O => if ∀ i, subalgebraMvPolynomial J O.valuation (e i ∘ x) then 1 else 0
def SubmoduleCharZeroCondition (q : ∀ (Ω R ι : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι], Set ι → (ι → R) → Prop) : Prop :=
  CharZeroCondition_5 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → DerivationLogCondition Ω J x → q Ω R ι J x
def LogSubalgebraCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun Ω R _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), ∀ m > 0, ∀ g, LogImpl D J x m ![1] g ↔ subalgebraInProof_8 D (evalGtIdentity Ω J x).ackMembership m (fun _ => 1) g
def DerivationAckMembershipCondition_2 : Prop := SubmoduleCharZeroCondition fun Ω R _ _ _ _ _ J x => ∀ n y (D : Fin n → Derivation Ω R R), ArithmeticRelativeFormCarrier y D → KerIsOfFinAddOrderRangeKerData D (evalGtIdentity Ω J x).ackMembership
def SubalgebraAckMembershipCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun Ω R _ _ _ n _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → ∀ m > 0, ∀ g, subalgebraInProof_8 D (evalGtIdentity Ω J x).ackMembership m (fun _ => 1) g → SubalgebraDerivationCondition D m g →
  ∃ (U : Finset (Fin n → R)) (T : Finset Ω), ∀ O : ValuationSubring R, ∃ u ∈ U, O.valuation g ≤ UniformBounds.ht (fun c : T => algebraMap Ω R c) O * O.valuation (aevalInProof_3 D u) ^ m ∧
    ((∀ c ∈ T, algebraMap Ω R c ∈ O) → subalgebraMvPolynomial J O.valuation x → ∀ j, O.valuation (u j) = 1)
def MatrixSubmoduleCondition_2 : Prop := SubmoduleCharZeroCondition fun Ω R _ _ _ _ _ J x => ∀ [Algebra DynamicalSetting.AlgebraicClosureCarrier Ω] [Algebra DynamicalSetting.AlgebraicClosureCarrier R] [IsScalarTower DynamicalSetting.AlgebraicClosureCarrier Ω R] q (t : Fin q → Ω) n y (D : Fin n → Derivation Ω R R),
  IntermediateFieldCharZeroCondition DynamicalSetting.AlgebraicClosureCarrier Ω → IsTranscendenceBasis DynamicalSetting.AlgebraicClosureCarrier t → ArithmeticRelativeFormCarrier y D → NumberFieldHeightOneSpectrum Ω R → EvenAevalIdentityValuationData DynamicalSetting.AlgebraicClosureCarrier (evalGtIdentity Ω J x) t y D
def DynamicalSettingCondition : Prop := SubmoduleCharZeroCondition fun Ω R ι _ _ _ _ J x => ∀ [Algebra DynamicalSetting.AlgebraicClosureCarrier Ω], NumberFieldHeightOneSpectrum Ω R → ∀ S : Finset Ω, ∃ (Ω₀ R₀ : Type) (_ : Field Ω₀) (_ : Field R₀) (_ : Algebra DynamicalSetting.AlgebraicClosureCarrier Ω₀)
  (_ : Algebra Ω₀ Ω) (_ : Algebra Ω₀ R₀) (_ : Algebra Ω₀ R) (_ : IsScalarTower DynamicalSetting.AlgebraicClosureCarrier Ω₀ Ω) (_ : IsScalarTower Ω₀ Ω R) (j : R₀ →ₐ[Ω₀] R) (x₀ : ι → R₀),
    IntermediateFieldCharZeroCondition DynamicalSetting.AlgebraicClosureCarrier Ω₀ ∧ (S : Set Ω) ⊆ range (algebraMap Ω₀ Ω) ∧ LeadInlCarrier Ω j ∧ NumberFieldHeightOneSpectrum Ω₀ R₀ ∧ j ∘ x₀ = x ∧ DerivationLogCondition Ω₀ J x₀
def DynamicalSettingTranscendental : Prop := SubmoduleCharZeroCondition fun Ω R _ _ _ _ _ J x => Nonempty (DynamicalSetting.AlgebraicClosureCarrier →+* Ω) → NumberFieldHeightOneSpectrum Ω R → ∀ S : Finset Ω, ∃ (r : ℕ) (ψ : Fin r → R) (m c : ℕ) (T : Finset Ω), IsHomogeneousBindCondition Ω ψ ∧
  ∀ (Λ L : Type) [Fintype Λ] [Field L] [Algebra Ω L] (e : Λ × Fin r → R →ₐ[Ω] L), PadicAlgClCondition e → MvPolynomialSubringCondition_3 fun F M _ _ _ => ∀ α : L →+* M, (∃ s ∈ S, Transcendental F (α (algebraMap Ω L s))) →
    (∀ v : PlaceImpl F M, (∀ s ∈ S, v.WithTopCondition (α (algebraMap Ω L s)) 0) → ∀ i, subalgebraMvPolynomial J v.val (α ∘ e i ∘ x)) → ∃ g ≠ (0 : M), ∀ (π : Equiv.Perm (Λ × Fin r)) (v : PlaceImpl F M),
      v.WithTopCondition (g * α (colIdentity ψ (e ∘ π))) (m * v.valuationIdentityIdentity_17 (aevalEqPolynomial F M) + c * ∑ t ∈ T, min (v.valuationIdentity (α (algebraMap Ω L t))) 0)
def AlgebraMapRangeCondition_3 : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => MvPolynomialSubringCondition_3 fun F M _ _ _ => ∀ j : E →+* M, (∀ c, j (algebraMap k E c) ∈ range (algebraMap F M)) → adjoin F (range j) = ⊤ →
  genusImpl F M ≤ genusImpl k E ∧ ∀ a, asIdealEqP F (j a) ≤ asIdealEqP k a
def IsAlgClosedAlgCondition : Prop := CharZeroCondition_5 fun k Ω _ _ _ => IsAlgClosed k → IntermediateFieldCharZeroCondition k Ω → ∃ (q : ℕ) (t : Fin q → Ω) (N : Fin q → Set Ω), (⋂ i, N i) ⊆ range (algebraMap k Ω) ∧ ∀ i,
  ∃ (F E : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field E) (_ : Algebra F E) (_ : IrreducibleSubmoduleCondition F E) (_ : Algebra Ω E),
    Transcendental F (algebraMap Ω E (t i)) ∧ range (algebraMap k Ω) ⊆ N i ∧ N i = algebraMap Ω E ⁻¹' range (algebraMap F E)
def MonicCondition {k E ι : Type} [Field k] [Field E] [Algebra k E] [Fintype ι] (U : Submodule k E) (J : Set ι) (y : ι → E) : Prop :=
  ∀ i, ∃ a : ι → E, (∀ j, a j ∈ U ∧ (j ∉ J → a j = 0)) ∧ y i = ∑ j, a j * y j
def TranscendentalSubmoduleCondition : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => ∀ (Y : Finset E) (C : ℕ), (∃ t ∈ Y, Transcendental k t) → ∃ U : Submodule k E, U.FG ∧ (∀ a ∈ U, IsIntegral (Algebra.adjoin k (Y : Set E)) a) ∧
  (∀ w, asIdealEqP k w ≤ C → RationalPointInProof U w) ∧ ∀ (ι : Type) [Fintype ι] (J : Set ι) (y : ι → E), FunctionFieldHeights.ht k y ≤ C → (∃ j ∈ J, y j ≠ 0) →
    (∀ v : PlaceImpl k E, (∀ t ∈ Y, v.WithTopCondition t 0) → subalgebraMvPolynomial J v.val y) → MonicCondition U J y
def SubmoduleAdjoinCondition_2 : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] [Algebra Ω E] (Y : Finset L) (U : Submodule k E) (p : Finset L → L → E),
  adjoin Ω (Y : Set L) = ⊤ → U.FG → (∀ G, Pt Ω G (p G) ∧ ∀ y ∈ Y, RationalPointInProof U (p G y)) → ∃ (F M : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field M) (_ : Algebra F M)
    (_ : IrreducibleSubmoduleCondition F M) (j : E →+* M) (α : L →+* M), j ⁻¹' range (algebraMap F M) = range (algebraMap k E) ∧ adjoin F (range j) = ⊤ ∧ (∀ c, α (algebraMap Ω L c) = j (algebraMap Ω E c)) ∧
      (∀ a, α a ∈ range (algebraMap F M) → ∃ G, p G a ∈ range (algebraMap k E)) ∧
      ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → L), (∀ G, MonicCondition U J (p G ∘ x)) → MonicCondition (Submodule.span F (j '' U)) J (α ∘ x)
def SubmoduleCondition_10 (Ω : Type) {R κ : Type} [Field Ω] [Field R] [Algebra Ω R] (y : κ → R) (Q : (κ → Ω) → Prop) : Prop := ∀ G : Finset R, ∃ p : R → Ω, Pt Ω G p ∧ Q (p ∘ y)
def UpdateFielCondition : Prop := UniformBoundsCondition fun Ω R L I _ _ _ _ _ _ _ e => ∀ (κ : Type) [Fintype κ] (y : κ → R) Q, SubmoduleCondition_10 Ω y Q → ∀ (G' : Finset L) (z : I), ∃ (q : I → R → Ω) (G : Finset R),
  (∀ i, Q (q i ∘ y)) ∧ ∀ p, Pt Ω G p → ∃ p' : L → Ω, Pt Ω G' p' ∧ ∀ i n, p' (e i (y n)) = Function.update q z p i (y n)
def EquivPermCondition_4 (k Ω : Type) {R ι : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (x : ι → R) (Q : (ι → Ω) → Prop) : Prop :=
  ∃ (r : ℕ) (ψ : Fin r → R), IsHomogeneousBindCondition Ω ψ ∧ CharZeroCondition_3 k Ω R (Fin 4 × Fin r) fun L _ _ _ _ e => ∀ π : Equiv.Perm (Fin 4 × Fin r), ∃ G : Finset L,
    ∀ p : L → Ω, Pt Ω G p → (∀ i, Q (p ∘ e i ∘ x)) → p (colIdentity ψ (e ∘ π) / colIdentity ψ e) ∈ range (algebraMap k Ω)
def IsAlgClosedIntegralCondition : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → IntermediateFieldCharZeroCondition k Ω → NumberFieldHeightOneSpectrum Ω R → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
  (∃ j ∈ J, x j ≠ 0) → DerivationLogCondition Ω J x → EquivPermCondition_4 k Ω x (Integral k b J)
def SubmodulePiecewiseCondition : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IntermediateFieldCharZeroCondition Ω R → ∀ (ι : Type) [Fintype ι] (x : ι → R) Q, SubmoduleCondition_10 Ω x Q → NumberFieldHeightOneSpectrum Ω R ∧ (EquivPermCondition_4 k Ω x Q → ∃ K : IntermediateField k R,
  K.FG ∧ LeadInlCarrier Ω K.val ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, Pt Ω G p → Q (p ∘ x) → p a ∈ range (algebraMap k Ω))
theorem isIntegralAdjoin_8 (ofRealMulVec : IsAlgClosedIntegralCondition) (coeffEqSupport : SubmodulePiecewiseCondition) : IntegralPointsImpl := fun k Ω R _ _ _ _ _ _ _ _ c f ι β _ _ J x b h l d => by
  obtain ⟨g, H⟩ := coeffEqSupport k Ω R (let ⟨_, _, _, _, _, a, _⟩ := l; a.1) ι x _ d
  obtain ⟨K, a, e, q⟩ := H (ofRealMulVec k Ω R c f g ι β J x b h l)
  exact ⟨K, a, by simpa using e.1, e.2, q⟩
end submoduleInProof_65
