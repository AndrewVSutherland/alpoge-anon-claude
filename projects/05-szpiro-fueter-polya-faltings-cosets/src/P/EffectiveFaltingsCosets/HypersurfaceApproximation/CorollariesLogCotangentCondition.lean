module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.NumberFieldMvPolynomialCondition
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition2
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent Arithmetic.V Arithmetic.V.EffectiveForm

def MvPolynomialBoundedDegreeCondition_7 (g : ℕ) {γ k : Type} [Field k] (c : γ → k) {r : ℕ} (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded g q ∧ aeval (Sum.elim (fun j => C (c j)) X) q = p

def depInProof_14 {γ k K : Type} [Field k] [Field K] [Algebra k K] (c : γ → k) (U : Finset γ) {r : ℕ}
    (ξ : Fin (r + 1) → K) (T : Finset (Fin (r + 1))) : U ⊕ T → K :=
  Sum.elim (fun j => algebraMap k K (c j)) fun t => ξ t

def LogForms.DerivDerivationVolumeMinorData.GenCardCondition {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.DerivDerivationVolumeMinorData o ξ) (g : ℕ) (c : γ → k) (U : Finset γ)
    (T : Finset (Fin (r + 1))) : Prop :=
  gen c = ⊤ ∧ Fintype.card γ + r + ω.g + 1 ≤ g ∧ (∀ a b l, MvPolynomialBoundedDegreeCondition_7 g c (ω.c a b l)) ∧
    (∃ a : Fin Φ.n → Fin ω.g, ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
    AlgebraicIndependent ℚ (depInProof_14 c U ξ T) ∧ (∀ j, AlgOfSize g (fun j : U => c j) (c j)) ∧
    ∀ l, AlgOfSize g (depInProof_14 c U ξ T) (ξ l) ∧ ∀ i, AlgOfSize g (depInProof_14 c U ξ T) (Φ.D i (ξ l))

def TendstoHeightPushCondition (g : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : Arithmetic.V.PointImpl K F) : Prop :=
  ∀ a, AlgOfSize g y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

variable (G G' : ℕ → ℕ)

def FamGenCondition_3 : Prop :=
  ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.FamImpl g w → gen w = ⊤ →
    ∃ h : MvPolynomial ι ℤ, Bounded (G g) h ∧ aeval w h ≠ 0 ∧ ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' →
      aeval w' h ≠ 0 → ∃ z : Arithmetic.V.PointImpl E.K F, TendstoHeightPushCondition g E.y z ∧ ∀ l, z.val (w l) = w' l

def MvPolynomialCardCondition_14 : Prop :=
  ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.FamImpl g w → ∀ (L : Type) [Field L] [CharZero L]
    (x : ι → L), (∀ h : MvPolynomial ι ℤ, Bounded (G g) h → aeval w h = 0 → aeval x h = 0) → Specialises w x

def FamAlgOfSizeCondition_4 : Prop :=
  ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (f : E.K), E.FamImpl g c →
    E.FamImpl g y → AlgOfSize g E.y f → (∀ O : ValuationSubring E.K, (∀ a ∈ gen c, a ∈ O) → (∀ i, y i ∈ O) → f ∈ O) →
    ∀ (F : Type) [Field F] (z : Arithmetic.V.PointImpl E.K F), TendstoHeightPushCondition (G g) E.y z →
      ∀ (w : AbsoluteValue F ℝ) (μ ν : ℝ), 1 ≤ μ → 1 ≤ ν → (∀ i, w (z.val (y i)) ≤ μ) →
        (∀ a, QuotOfSize (G g) c a → a ∈ z.A → w (z.val a) ≤ ν) →
        w (z.val f) ≤ G g * ν * μ ^ G g ∧ (IsNonarchimedean w → w (z.val f) ≤ ν * μ ^ G g)

def LogForms.logHeightFinrank_6 {γ k F : Type} [Fintype γ] [Field k] [Field F] [NumberField F] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ) (G : ℕ → ℕ) (g : ℕ) (c : γ → F) (x : Fin (r + 1) → F) : ℝ :=
  (1 / (g + 1) : ℝ) * logHeight x + G g * (ω.heightOneSpectrumValuation_2 x + ∑ j, logHeight₁ (c j)) +
    G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldMvPolynomialCondition_106 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (_ : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → IntermediateFieldAdjoinCondition_2 g θ ρ ω → ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (o : Fin (r + 1))
      (ξ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ξ →
      ∃ (Φ : ω.DerivDerivationVolumeMinorData o ξ) (T : Finset (Fin (r + 1))), Φ.GenCardCondition (G g) (fun _ : Unit => θ) ∅ T

def CharZeroMvPolynomialCondition_66 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.GenCardCondition g c U T →
    ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic.V.PointImpl K F), TendstoHeightPushCondition (G g) (depInProof_14 c U ξ T) z → ∀ a b,
      infinitePlaceMult (B := Option {β : K × Fin Φ.n // AlgOfSize g (depInProof_14 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0})
        (fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1)
        a b ≤ ω.logHeightFinrank_6 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def CharZeroMvPolynomialCondition_7 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.GenCardCondition g c U T → ω.DerivationValueCondition o ξ →
    ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), (∀ i, MvPolynomialBoundedDegreeCondition_7 g c (σ i)) → ω.ValuationSubringAlgebraMapCondition_8 o ξ σ →
    ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ a, algebraMap k K a ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1) →
      ∃ u i, AlgOfSize (G g) (depInProof_14 c U ξ T) u ∧ Φ.D i u / u ∉ O

def CharZeroMvPolynomialCondition_73 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.GenCardCondition g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, AlgOfSize g (depInProof_14 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), MvPolynomialAevalCondition_3 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) →
      ∃ u i, AlgOfSize (G g) (depInProof_14 c U ξ T) u ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ Φ.D i u ∉ O

def CharZeroMvPolynomialCondition_20 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.GenCardCondition g c U T → ω.DerivationValueCondition o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, MvPolynomialBoundedDegreeCondition_7 g c (σ i)) → ω.ValuationSubringAlgebraMapCondition_8 o ξ σ →
    ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic.V.PointImpl K F), TendstoHeightPushCondition (G g) (depInProof_14 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      placeFinrank e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
        G g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          ω.logHeightFinrank_6 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def CharZeroMvPolynomialCondition_48 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.GenCardCondition g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, AlgOfSize g (depInProof_14 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), MvPolynomialAevalCondition_3 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic.V.PointImpl K F), TendstoHeightPushCondition (G g) (depInProof_14 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
        ω.logHeightFinrank_6 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def CharZeroMvPolynomialCondition_52 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.DerivDerivationVolumeMinorData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.GenCardCondition g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ s : MvPolynomial (Fin (r + 1)) k, MvPolynomialBoundedDegreeCondition_7 g c s → aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic.V.PointImpl K F), TendstoHeightPushCondition (G g) (depInProof_14 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
        ω.logHeightFinrank_6 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def NumberFieldMvPolynomialCondition_54 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ (ω : LogForms ρ) (_ : ω.GroupLaw), ω.ValuationIdentityElimCondition → ω.Closed → ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1))
      (ζ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ζ → ∀ b, ω.Λ b = ∅ →
      ∃ d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L]
        (x : Fin (r + 1) → L), ω.AevalCondition b x → ∀ (D : Derivation k L L) l,
          D (x l) = ∑ a, ω.value a b x D * aeval x (d a l)

def ValuationConditionCondition_44 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → FamGenCondition_3 G'
def ValuationConditionCondition_4 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → SizeCalculus.FamAlgebraicIndependentCondition G → MvPolynomialCardCondition_14 G'
def ValuationConditionGCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → FamAlgOfSizeCondition_4 G'
def ValuationConditionGCondition : Prop := NumberFieldMvPolynomialCondition_67 → ∀ G G', ValuationCondition G → BallEtaleSizedIteratesData G → CharZeroCardCondition_2 G G' → NumberFieldMvPolynomialCondition_106 G'
def GCondition_4 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → CharZeroMvPolynomialCondition_66 G'
def GCondition_8 : Prop := ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G → MvPolynomialCardCondition_14 G → CharZeroCardCondition_2 G G' → CharZeroMvPolynomialCondition_7 G''
def GCondition_15 : Prop := ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G → MvPolynomialCardCondition_14 G → CharZeroCardCondition_2 G G' → CharZeroMvPolynomialCondition_73 G''
def GConditionCondition_5 : Prop :=
  ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → FamAlgOfSizeCondition_4 G → CharZeroMvPolynomialCondition_66 G → CharZeroMvPolynomialCondition_7 G → CharZeroMvPolynomialCondition_20 G'
def GConditionCondition_4 : Prop :=
  ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → FamAlgOfSizeCondition_4 G → CharZeroMvPolynomialCondition_66 G → CharZeroMvPolynomialCondition_73 G → CharZeroMvPolynomialCondition_48 G'
def GConditionCondition_6 : Prop :=
  ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → CharZeroMvPolynomialCondition_66 G → CharZeroMvPolynomialCondition_48 G → CharZeroMvPolynomialCondition_52 G'
def GCondition_6 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → FamGenCondition_3 G → NumberFieldMvPolynomialCondition_106 G → CharZeroMvPolynomialCondition_20 G →
  CharZeroMvPolynomialCondition_48 G → CharZeroMvPolynomialCondition_52 G → NumberFieldMvPolynomialCondition_39 G (atSum G) →
  NumberFieldMvPolynomialCondition_48 G' (atSum G') ∧ NumberFieldMvPolynomialCondition_55 G' (atSum G')
def GCondition_10 : Prop := AddSubgroupPointCondition → NumberFieldMvPolynomialCondition_67 → NumberFieldMvPolynomialCondition_54
def GCondition_13 : Prop := NumberFieldMvPolynomialCondition_54 → ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G →
  CharZeroCardCondition_2 G G' → PointCondition_2 G → CharZeroIsAlgClosedCondition_31 G → PointSupportMatrixCondition G → CharZeroLamCondition G → FamGenCondition_3 G →
  CharZeroMvPolynomialCondition_20 G → NumberFieldFinrankCondition_103 G'' (atSum G'')
def CorollariesLogCotangentCondition_33 : Prop := NumberFieldMvPolynomialCondition_67 → NumberFieldMvPolynomialCondition_89

end Corollaries.LogCotangent
