import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesValuation

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof

variable {T : subgroupInProof} (m m' : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (p : ℕ) (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R)
def ixImpl : ℕ := (m'.Γ.comap (MulAut.conj g).toMonoidHom).relIndex m.Γ
structure addSubgroupInProof_2 : Prop where
  valuationLtOne : T.EvalIsCompactCondition ∧ TwoFamGenSymData m V p ∧ TwoFamGenSymData m' V p ∧ m.DifferentiableExpCondition_2 V
  pb : PbImpl s g Φ ∧ s.1 ∈ AlgebraicNumbersImpl ∧ V.valuation (s.1 * p ^ T.k) = 1
  le : ixImpl m' m g⁻¹ ≤ p + 1
def submoduleInProof_25 (x : T.X) : Prop := m.Pt V x ∧ m'.Pt V (s • g • x)
abbrev zzImpl : Set T.R := .range fun j => Φ (m'.z j)
def SubmoduleCompletionExplicitCondition_2 : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) V p s g Φ, addSubgroupInProof_2 m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) ∧
  (∀ w, m'.valuationInProof V (bkImpl Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) → m.valuationInProof V w ∧ submoduleInProof_23 V fun K π =>
    ToMultisetCondition (KInProof T K (zzImpl m' Φ)) (KInProof T K (zzImpl m' Φ ∪ .range m.z)) w p (distBound_5 T π) fun i => T.ι (m.z i)) ∧
  ∀ x, submoduleInProof_25 m m' V s g x → ∃ w, m'.valuationInProof V (bkImpl Φ w) ∧ ∃ i, w.valuation (T.ι (m.z i)) = 1
def SubalgebraIsTranscendenceBasis : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) V p s g Φ x, addSubgroupInProof_2 m m' V p s g Φ → submoduleInProof_25 m m' V s g x → ∀ N ∈ T.Op,
  (N.subgroupOf m'.Γ).Normal → (∀ γ ∈ N, γ ∈ m'.Γ → g⁻¹ * γ * g ∈ m.Γ) → p ∣ N.relIndex m'.Γ
variable {κ κ' : Type} [Field κ] [Field κ'] {m m' V}
def mvPowerSeries (r : m.A V ⊤ →+* κ) : Prop := (∀ a, r a = 0 ↔ a ∈ m.aevalIdentity_2 V ⊤) ∧ ∀ b, ∃ a a', b = r a / r a'
def onePointSubfield (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (i : m.κ) : m.A V ⊤ := ⟨m.z i, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
variable (r : m.A V ⊤ →+* κ) (r' : m'.A V ⊤ →+* κ') (φ : κ' →+* κ)
def mvPowerSeries_7 (j : ℕ) (b : κ) : Prop := ∃ (d : ℕ) (a a' : m.A V ⊤), T.matrixInProof_16 (d + j) a.1 ∧ T.matrixInProof_16 d a'.1 ∧ r a' ≠ 0 ∧ b * r a' = r a
def SubringMapsCondition (τ : T.R →ₐ[AlgebraicNumbersImpl] matrixInProof_9 T ℂ) : Prop := ∀ a', subringInProof_21 V (τ (Φ a'.1)) ∧ ∀ a b, φ (r' a') * r b = r a → subringInProof_5 V (τ (Φ a'.1 * b.1 - a.1))
def subalgebraInProof_8 (N : ℕ) : Prop := (∀ j, mvPowerSeries_7 r 1 (φ (r' (onePointSubfield m' V j)))) ∧ TotalDegreeTopCondition φ.fieldRange ⊤ N ∧
  φ '' (r' '' {a | a.1 ∈ T.coeffEqSupport V ⊤}) = r '' {a | a.1 ∈ T.coeffEqSupport V ⊤}
structure filterInProof : Prop where
  pb : PbImpl s g Φ
  mvPolynomialIffValuation : ∃ w, m.valuationInProof V w ∧ m'.valuationInProof V (bkImpl Φ w) ∧ ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1
  idealIdentity : subalgebraInProof_8 r r' φ p
  ins : (∀ y, y ^ p ∈ φ.range) ∧ ¬ Function.Surjective φ
  int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))
  reg : ∀ γ ∈ m.Γ, ∀ γ' ∈ m'.Γ, ∀ Φ' x I τ, PbImpl s (γ' * g * γ) Φ' → OverValuationCondition m V x I τ → m'.Pt V (s • (γ' * g * γ) • x) →
    SubringMapsCondition Φ' r r' φ τ
def ProCondition (P : ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (_ : ℕ) (κ κ' : Type) [Field κ] [Field κ'],
    (m.A V ⊤ →+* κ) → (m'.A V ⊤ →+* κ') → Prop) : Prop := ∀ T m m' V p (κ κ' : Type) [Field κ] [Field κ'] r r',
  TwoFamGenSymData m V p → TwoFamGenSymData m' V p → mvPowerSeries r → mvPowerSeries r' → P T m m' V p κ κ' r r'
def IsOfFinAddOrderLinearIndependent : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) V p s g Φ, addSubgroupInProof_2 m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) →
  ∀ f, T.ι f ∈ KInProof T ⊤ (.range m.z ∪ zzImpl m' Φ) → (∀ w, m'.valuationInProof V (bkImpl Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) →
    m.valuationInProof V w ∧ T.ι f ∈ w ∧ submoduleInProof_23 V fun K π => ∀ y ∈ KInProof T K (.range m.z ∪ zzImpl m' Φ), y ∈ w →
      ∃ a ∈ KInProof T K (.range m.z), w.valuation (y - a) ≤ w.valuation (distBound_5 T π)) →
  ∀ x I τ, OverValuationCondition m V x I τ → m'.Pt V (s • g • x) → subringInProof_21 V (τ f)
def submoduleSubmodule_2 : Prop := ProCondition fun _ m m' V p _ _ _ _ r r' => ∀ s g Φ s' Φ' x x', addSubgroupInProof_2 m m' V p s g Φ → addSubgroupInProof_2 m' m V p s' g⁻¹ Φ' →
  submoduleInProof_25 m m' V s g x → submoduleInProof_25 m' m V s' g⁻¹ x' → ∃ φ, filterInProof p s g Φ r r' φ
def IntermediateFieldGeneralType : Prop := ProCondition fun T m m' V _ _ κ' _ _ r r' => ∀ (m'' : T.AlgebraicNumbersMatrixIntermediate) (realInProof_77 : Type) [Field realInProof_77] (r'' : m''.A V ⊤ →+* realInProof_77)
  s g Φ φ x I τ Φ' (φ' : realInProof_77 →+* κ') I' τ', PbImpl s g Φ → OverValuationCondition m V x I τ → SubringMapsCondition Φ r r' φ τ → OverValuationCondition m' V (s • g • x) I' τ' →
    SubringMapsCondition Φ' r' r'' φ' τ' → SubringMapsCondition (Φ'.trans Φ) r r'' (φ.comp φ') τ
def CharZeroIsAlgClosedCondition_5 : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ w, m.valuationInProof V w → ∀ E : Finset T.R, (∀ f ∈ E, T.ι f ∈ w) → ∃ a : m.A V ⊤,
  a ∉ m.aevalIdentity_2 V ⊤ ∧ ∀ x, (∀ i, T.ev x (m.z i) ∈ V) → V.valuation (T.ev x a.1) = 1 → ∃ γ ∈ m.Γ, ∀ f ∈ E, T.ev (γ • x) f ∈ V ∧
    (V.valuation (T.ev (γ • x) f) < 1 ↔ w.valuation (T.ι f) < 1)

def pderivEqTotalDegree {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun μ => (μ i + 1) * coeff (μ + .single i 1) F
structure KillKillData (c : m.κ →₀ ℕ) (I : toLexInProof m) (D : Fin (T.n + 1) → Derivation ℤ κ κ) : Prop where
  dual : (of fun i b => D i (r (onePointSubfield m V (I b)))) = 1
  span : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
    ∀ y, δ y = ∑ i, δ (r (onePointSubfield m V (I i))) * χ (D i y)
  jac : ∀ (I' : toLexInProof m) (J J' : m.A V ⊤), J.1 = m.J I → J'.1 = m.J I' → r J' = r J * (of fun i b => D i (r (onePointSubfield m V (I' b)))).det ^ T.k
  evalEqCons : ∀ j y, mvPowerSeries_7 r j y → ∑ i, r (onePointSubfield m V (I i)) * D i y = j * y
  ker : ∀ y, (∀ i, D i y = 0) ↔ ∃ y', y = y' ^ p
  reg : ∀ i (a h : m.A V ⊤), h.1 = prodMemF m c I → ∃ (N : ℕ) (b : m.A V ⊤), r h ^ N * D i (r a) = r b ∧ ∀ x τ, T.ev x h.1 ≠ 0 →
    inrInl m x I τ → τ h.1 ^ N * pderivEqTotalDegree i (τ a.1) = τ b.1
def PrimeCharPCondition_38 : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (r : ℕ) (y : Fin r → κ)
  (D : Fin r → Derivation ℤ κ κ), (of fun i b => D i (y b)) = 1 →
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) ∧
    ((∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) → ∀ x, (∀ i, D i x = 0) → ∃ x', x = x' ^ p)
def ProConditionValuationSubring : Prop := ProCondition fun T m _ V p _ _ _ _ r _ => T.EvalIsCompactCondition → ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = prodMemF m c I → r h ≠ 0 → ∃ D, KillKillData p r c I D
def PtsTailGtCondition : Prop := ProCondition fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = prodMemF m c I → ∀ b : κ,
  (∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 → (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) →
    b ∈ O) → ∃ (N : ℕ) (a : m.A V ⊤), r h ^ (N + 1) * b = r a
def SpanAdjoinCondition : Prop := ProCondition fun T m m' V _ κ κ' _ _ r r' => T.EvalIsCompactCondition → m.DifferentiableExpCondition_2 V → m'.DifferentiableExpCondition_2 V → ∀ χ : κ' →+* κ, subalgebraInProof_8 r r' χ 1 →
  ∃ θ, θ ≠ 0 ∧ mvPowerSeries_7 r 0 θ ∧ ∀ j, r.IsIntegralElem (θ * χ (r' (onePointSubfield m' V j)))
def PolynomialDifferentiableCondition : Prop := ProCondition fun T m m' V p κ κ' _ _ r r' => T.EvalIsCompactCondition → m.DifferentiableExpCondition_2 V → m'.DifferentiableExpCondition_2 V → ∀ φ : κ' →+* κ, subalgebraInProof_8 r r' φ (p ^ T.n) →
  (∀ j l, ∃ y, φ (r' (onePointSubfield m' V j) / r' (onePointSubfield m' V l)) = y ^ p) → ∃ χ : κ' →+* κ, subalgebraInProof_8 r r' χ 1 ∧ (∀ y, mvPowerSeries_7 r' 0 y → χ y ^ p = φ y) ∧
    (∀ j, r.IsIntegralElem (χ (r' (onePointSubfield m' V j)))) ∧ ∀ i, (χ.comp r').IsIntegralElem (r (onePointSubfield m V i))
def SubgroupSubmoduleCondition_3 : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) K π s, m.submoduleInProof_43 K → ∃ (d : ℕ) (D : T.R), T.matrixInProof_16 d D ∧ ∀ K' V p, K ≤ K' → m.submoduleInProof_43 K' →
  m.ValuationCondition V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), mvPowerSeries r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, mvPowerSeries_7 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.matrixInProof_16 (d + j) a.1 ∧ r D' * b = r a
def MatrixValuationCondition (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (d : ℕ) (S : Set T.X) : Prop :=
  ∀ a : m.A V ⊤, T.matrixInProof_16 d a.1 → (∀ x ∈ S, V.valuation (T.ev x a.1) < 1) → a ∈ m.aevalIdentity_2 V ⊤
def ElimMatrixCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (d : ℕ) (S : Set T.X), (∀ x ∈ S, m.RationalPointInProof AlgebraicNumbersImpl x) →
  (∀ f ∈ T.aevalEqU m.Γ, T.matrixInProof_16 d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) →
    ∃ S₀ ⊆ S, S₀.Finite ∧ PrimeValuationSubringCondition fun _ V => MatrixValuationCondition m V d S₀ ∧ ∀ x ∈ S₀, m.Pt V x
def submoduleInProof_49 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) (v : Fin T.n → T.R →ₗ[AlgebraicNumbersImpl] ℂ) : Prop := (∀ i f f', v i (f * f') = T.ev x f * v i f' + T.ev x f' * v i f) ∧
  ∀ (c₀ : ℂ) (c : Fin T.n → ℂ), (∀ j, c₀ * T.ev x (m.z j) + ∑ i, c i * v i (m.z j) = 0) → c = 0
structure FamImpl (r : m.A V ⊤ →+* κ) (x : T.X) (s : Fin T.n → ℂˣ) (δ : Fin T.n → T.G) (Φ : Fin T.n → T.R ≃ₐ[AlgebraicNumbersImpl] T.R)
    (φ : Fin T.n → κ →+* κ) : Prop where
  pf : ∀ j, filterInProof p (s j) (δ j) (Φ j) r r (φ j)
  fix : m.Pt V x ∧ ∀ j, s j • δ j • x = x ∧ ∀ i, Commute (δ i) (δ j)
  tg : ∃ (v : _) (l : Fin T.n → Fin T.n → ℂ), submoduleInProof_49 m x v ∧ ∀ j i, (∀ f, v i (Φ j f) = l j i * v i f) ∧
    V.valuation (l j i) = if i = j then V.valuation p else 1
def ProConditionFamCondition_3 : Prop := ProCondition fun T m _ V p _ _ _ _ r _ => T.EvalIsCompactCondition → ∀ x s δ Φ φ, FamImpl p r x s δ Φ φ → (∀ i j, Commute (φ i) (φ j)) ∧
  subalgebraInProof_8 r r (List.ofFn φ).prod (p ^ T.n) ∧ ∀ j l, ∃ y, (List.ofFn φ).prod (r (onePointSubfield m V j) / r (onePointSubfield m V l)) = y ^ p
def RangeAlgebraMapCondition : Prop := ProCondition fun T m _ V p _ _ _ _ r _ => T.EvalIsCompactCondition → m.DifferentiableExpCondition_2 V → ∀ x s δ Φ φ, FamImpl p r x s δ Φ φ → ∀ (d : ℕ) (D : m.A V ⊤) S,
  r D ≠ 0 → (∀ b, mvPowerSeries_7 r 1 b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.matrixInProof_16 (d + 1) a.1 ∧ r D * b = r a) → MatrixValuationCondition m V (d + 2) S →
  (∀ y ∈ S, m.Pt V y ∧ (∀ i, V.valuation (T.ev y (m.z i) ^ p - T.ev y (m.z i)) < 1) ∧
    ∀ j, ∃ γ ∈ m.Γ, ∃ γ' ∈ m.Γ, s j • (γ' * δ j * γ) • y = y) →
  ∀ j l, (List.ofFn φ).prod (r (onePointSubfield m V j) / r (onePointSubfield m V l)) = (r (onePointSubfield m V j) / r (onePointSubfield m V l)) ^ p

end PureShimura.IntegralExpansions
