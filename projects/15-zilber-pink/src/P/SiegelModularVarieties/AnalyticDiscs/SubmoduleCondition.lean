import P.SiegelModularVarieties.AnalyticDiscs.MatrixConditionCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def aevalIdentity_28 (τ : Pt g) (x : idealMvPowerSeries_2 g → ℝ) : ℝ := x ⬝ᵥ matrixInProof_17 τ *ᵥ x

def DifferentiableOnBallCondition_4 : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) HsInProof →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def BallEqvCondition : Prop := ∀ (g : ℕ) (a : AnalyticOnNhdBallMapsToKroneckerData g), a.subalgebraSubring → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def AevalIdentityArithmeticAction_2 : Prop := SequenceOfBlowupsCondition.LamAlgebraicNumbersCondition → SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → DifferentiableOnBallCondition_4 → BallEqvCondition
def AevalIdentityArithmeticAction : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ pNeEval g, (∀ (γ : submoduleAddSubmonoid g) x, aevalIdentity_28 (arithmeticActionImpl γ.1 τ) (castMatrix ℝ γ *ᵥ x) = aevalIdentity_28 τ x) ∧
  (∀ B, 1 ≤ B → Bd B (ofRealIdentity τ) → Bd (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ pNeEval g,
    (∀ (B μ : ℝ) (A : matrixSymplecticGroup g ℝ), 0 ≤ μ → Bd B (ofRealIdentity τ) → Bd B (ofRealIdentity τ') → (∀ x, aevalIdentity_28 τ' (A *ᵥ x) ≤ μ ^ 2 * aevalIdentity_28 τ x) →
      Bd (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : submoduleAddSubmonoid g, Eqv κ (arithmeticActionImpl γ.1 τ) (arithmeticActionImpl γ.1 τ')) ∧
      (∀ B, Bd B (ofRealIdentity τ) → Bd (κ * B) (ofRealIdentity τ')) ∧
      ∀ (B : ℝ) (γ : submoduleAddSubmonoid g), τ' = arithmeticActionImpl γ.1 τ → Bd B (ofRealIdentity τ) → Bd (C * B * κ) γ.1 ∧ Bd (C * B * κ) (γ⁻¹).1
def CoefficientNormAnalyticOnNhd : Prop := coefficientNormImpl → TendstoFilterCondition → AevalIdentityArithmeticAction
def AnalyticOnNhdMapsToCondition_7 : Prop := ∀ (g : ℕ) (β : ℂ → submoduleInProof_9 g), AnalyticOnNhd ℂ β HsInProof → Set.MapsTo β HsInProof (submoduleInProof_11 g) → ∀ u₀ ∈ HsInProof, ∀ u ∈ HsInProof,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def EqvSymCondition_2 : Prop := BallEqvCondition → AevalIdentityArithmeticAction → AnalyticOnNhdMapsToCondition_7
def EqvSymCondition : Prop := ∀ (g k : ℕ) (a : AnalyticOnNhdBallMapsToKroneckerData g), a.subalgebraSubring → (∀ b, BoundCondition InrInlCondition_2 k a b → b.subalgebraSubring ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : submoduleInProof_9 g → submoduleInProof_9 g'), AnalyticOnNhd ℂ f (submoduleInProof_11 g) → Set.MapsTo f (submoduleInProof_11 g) (submoduleInProof_11 g') →
      (a.map f).subalgebraSubring ∧ BoundCondition InrInlCondition_2 k (a.map f) (b.map f)) ∧
  (∀ b : AnalyticOnNhdBallMapsToKroneckerData g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → InrInlCondition_2 a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* submoduleAddSubmonoid g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, BoundCondition InrInlCondition_2 k a (a.map (submoduleInProof_13 (ρ δ)))) → SubGenBotBotMemCases A m γ → BoundCondition InrInlCondition_2 (m * (k + 1) + 1) a (a.map (submoduleInProof_13 (ρ γ)))
def MatrixAnalyticOnNhdCondition_2 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → ComputableTrdegCondition → BallEqvCondition → AevalIdentityArithmeticAction → EqvSymCondition
def MatrixAnalyticOnNhdCondition : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), Dv 4 (T - 1) →
  (∀ n : ℕ, Bd (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def AnalyticOnNhdMapsToCondition : Prop := ∀ (g m : ℕ) (β : ℂ → submoduleInProof_9 g), AnalyticOnNhd ℂ β HsInProof → Set.MapsTo β HsInProof (submoduleInProof_11 g) → 0 < m →
  (∀ u ∈ HsInProof, β (u + m) = β u) → ∃ b, subfieldInProof_3 β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def AnalyticOnNhdMapsToCondition_5 : Prop := BallEqvCondition → AevalIdentityArithmeticAction → AnalyticOnNhdMapsToCondition
def AnalyticOnNhdMapsToCondition_3 : Prop := ∀ (g m : ℕ) (β : ℂ → submoduleInProof_9 g) (T : submoduleAddSubmonoid g), AnalyticOnNhd ℂ β HsInProof → Set.MapsTo β HsInProof (submoduleInProof_11 g) → 0 < m →
  CoreCondition 4 T.1 1 → (∀ u ∈ HsInProof, β (u + m) = submoduleInProof_13 T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ SubringIsHomogeneousOneData (T.1 - 1) ∧
    (T = 1 → ∃ b, subfieldInProof_3 β b) ∧ (valuationSubringInProof_8 β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (arithmeticActionImpl T.1 (sym (β I))) ∧
    ∀ b, subfieldInProof_3 β b → Eqv (4 * m) (sym (β I)) (sym b)
def MvPolynomialSubgroupCondition_24 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → AevalIdentityArithmeticAction → AnalyticOnNhdMapsToCondition_7 → MatrixAnalyticOnNhdCondition → AnalyticOnNhdMapsToCondition → AnalyticOnNhdMapsToCondition_3
def submoduleInProof_70 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (inrIdentitySubmodule g (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid g)) (X r : ℝ) (y : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → CardInrIdentityCondition X S Γ →
  (∀ u ∈ HsInProof, eval (mvPolynomialEqLam r y u) h ≠ 0) → (∀ u ∈ HsInProof, ∀ q, (mvPolynomialEqLam r y u, q) ∈ S → ∃ β, AnalyticOnNhdSubfieldCondition S r y β ∧ β u = q) ∧
    ∀ β, AnalyticOnNhdSubfieldCondition S r y β → (∀ β', AnalyticOnNhdSubfieldCondition S r y β' → ∀ γ ∈ Γ, β' I = inrIdentity γ (β I) → ∀ u ∈ HsInProof, β' u = inrIdentity γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β (u + m) = inrIdentity T (β u)
def SubmoduleMvPolynomialCondition_4 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4 → MvPolynomialSubgroupCondition_16 → submoduleInProof_70
def MvPolynomialSubgroupCondition_10 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)) (b : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def PolynomialNatDegreeCondition_6 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → BallEqvCondition → AevalIdentityArithmeticAction → MvPolynomialSubgroupCondition_10
def PolynomialNatDegreeCondition : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def MvPolynomialExpCondition : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), CardNatAbsCondition X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (mvPolynomialInProof_16 h)
def MvPolynomialBallCondition_2 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → CardNatAbsCondition X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (mvPolynomialInProof_16 h) ≠ 0
def BallAlgebraicIndependentCondition : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def MvPolynomialBallCondition : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → CardNatAbsCondition X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := mvPolynomialEqLam r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ HsInProof, eval (mvPolynomialEqLam r y u) (mvPolynomialInProof_16 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → EvalGtNcardCondition (mvPolynomialInProof_16 h) b o') ∧ eval o D ≠ 0 ∧ (evalGt (mvPolynomialInProof_16 h) b o).Finite ∧
    (evalGt (mvPolynomialInProof_16 h) b o).Nonempty ∧ ((evalGt (mvPolynomialInProof_16 h) b o).ncard : ℝ) ≤ X ∧ EvalGtMvPolynomialCondition (evalGt (mvPolynomialInProof_16 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → ExpElimCondition (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def SymCondition_4 : Prop := SubsemiringDepCondition → PolynomialNatDegreeCondition → MvPolynomialExpCondition → MvPolynomialBallCondition_2 → MvPolynomialBallCondition

def SupIdentityCondition : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → matrixSymplecticGroup g R) →ₐ[R] matrixSymplecticGroup (g + g) R, (∀ a, φ a = fromBlocksSubmatrix a) ∧
    (∀ a : Bool → matrixSymplecticGroup g R, (fromBlocksSubmatrix a)ᵀ = fromBlocksSubmatrix fun j => (a j)ᵀ) ∧ fromBlocksSubmatrix (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → matrixSymplecticGroup g R) i j p q, fromBlocksSubmatrix a (Sum.map (supIdentity i) (supIdentity i) p) (Sum.map (supIdentity j) (supIdentity j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : nonUnitalSubalgebra (g + g), ∃ j p, x = Sum.map (supIdentity j) (supIdentity j) p) ∧
  ∃ φ : (Bool → submoduleAddSubmonoid g) →* submoduleAddSubmonoid (g + g), ∀ γ, (φ γ).1 = fromBlocksSubmatrix fun j => (γ j).1
def MapsToCondition : Prop := ∀ g, (∀ j, ∃ π : submoduleInProof_9 (g + g) →L[ℂ] submoduleInProof_9 g, ∀ v, π v = symSubmatrix j v) ∧
  (∃ ι : (Bool → submoduleInProof_9 g) →L[ℂ] submoduleInProof_9 (g + g), ∀ v, ι v = fromBlocksSym v) ∧ (∀ j, Set.MapsTo (symSubmatrix j) (submoduleInProof_11 (g + g)) (submoduleInProof_11 g)) ∧
  ∀ v : Bool → submoduleInProof_9 g, (∀ j, symSubmatrix j (fromBlocksSym v) = v j) ∧ ((∀ j, v j ∈ submoduleInProof_11 g) → fromBlocksSym v ∈ submoduleInProof_11 (g + g) ∧
    castAddNatAdd (fromBlocksSym v) = fromBlocksSubmatrix (fun j => castAddNatAdd (v j)) ∧
    (∀ (γ : submoduleAddSubmonoid (g + g)) (δ : Bool → submoduleAddSubmonoid g), γ.1 = fromBlocksSubmatrix (fun j => (δ j).1) →
      submoduleInProof_13 γ (fromBlocksSym v) = fromBlocksSym fun j => submoduleInProof_13 (δ j) (v j)) ∧
    ∀ κ (v' : Bool → submoduleInProof_9 g), (∀ j, v' j ∈ submoduleInProof_11 g) → Eqv κ (sym (fromBlocksSym v)) (sym (fromBlocksSym v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def CoefficientNormMvPolynomialCondition : Prop := coefficientNormImpl → SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → SupIdentityCondition → MapsToCondition
def MvPolynomialSubgroupCondition_8 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (inrIdentitySubmodule g d e))
  (Γ : Bool → Subgroup (submoduleAddSubmonoid g)), (∀ j, MvPolynomialSubgroupMemZeroLocusData h (S j) (Γ j) ∧ SubgroupCardCondition (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (submoduleAddSubmonoid (g + g))) (ρ : Bool → Γ' →* submoduleAddSubmonoid g),
    MvPolynomialSubgroupMemZeroLocusData h {p | ∃ v, p.2.1 = fromBlocksSym v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = fromBlocksSubmatrix fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → submoduleAddSubmonoid g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def LamSurjectiveCondition_2 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SupIdentityCondition → MapsToCondition → MvPolynomialSubgroupCondition_8
def LamSurjectiveCondition : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → ArithmeticSubmoduleMatrixCondition K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def KroneckerMapMatrixCondition : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : SequenceOfBlowupsCondition.MatrixMatrixMvPolynomialSymData g p), ∃ R' : SequenceOfBlowupsCondition.MatrixMatrixMvPolynomialSymData g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.matrixInProof_114 a = kroneckerMap (· * ·) (R.matrixInProof_114 a) 1 + kroneckerMap (· * ·) 1 (R.matrixInProof_114 a)
def MvPolynomialSubgroupCondition_45 : Prop := SequenceOfBlowupsCondition.U1Impl → SequenceOfBlowupsCondition.IdealCondition → KroneckerMapMatrixCondition
def MvPolynomialSubgroupCondition_50 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → IsConnected S → ∀ Λ : Set (DerivationConstLinOrdCases g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, kroneckerMapCast_2 γ * y * kroneckerMapCast_2 γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (Dd (castAddNatAdd p.2.1 - castAddNatAdd q.2.1) (castAddNatAdd p.2.1 - castAddNatAdd q.2.1)) Λ
def MvPolynomialSubgroupCondition_49 : Prop := SequenceOfBlowupsCondition.MatrixIdealConditionCondition → KroneckerMapMatrixCondition → SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv → MvPolynomialSubgroupCondition_50
def MvPolynomialSubgroupCondition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → IsConnected S → ∃ Z : matrixSymplecticGroup g ℝ, (∀ γ ∈ Γ, castMatrixMatrix ℝ γ Z = Z) ∧
    ∀ p ∈ S, SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_43 Γ (castAddNatAdd p.2.1 - Z)
def SymMvPolynomialCondition : Prop := SequenceOfBlowupsCondition.IdealCondition → SequenceOfBlowupsCondition.SubmoduleCondition_7 → SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition → LieSubmoduleCondition → MvPolynomialSubgroupCondition
def asIdealLeFinrank {d e : Type} (S : Set (inrIdentitySubmodule (g + g) d e)) : Set (Bool → Pt g) := (fun p j => sym (symSubmatrix j p.2.1)) '' S
def MvPolynomialSubgroupCondition_3 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule (g + g) d e))
  (Γ : Subgroup (submoduleAddSubmonoid (g + g))) (ρ : Bool → Γ →* submoduleAddSubmonoid g), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → IsConnected S → FamElimInrDepNilData S Γ ρ →
  (∀ γ ∈ Γ, CoreCondition 4 γ.1 1) → FamImpl ρ (asIdealLeFinrank S)
def SymCondition_3 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SupIdentityCondition → MapsToCondition → MvPolynomialSubgroupCondition_50 → MvPolynomialSubgroupCondition → MvPolynomialSubgroupCondition_3

structure TwoFamGenSymData {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* submoduleAddSubmonoid g) (𝒯 : Set (Bool → Pt g)) (A : Set G) (a : AnalyticOnNhdBallMapsToKroneckerData g)
    (τ₀ : Bool → Pt g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  evalEqZero_3 : FamImpl ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.subalgebraSubring ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, BoundCondition InrInlCondition_2 k a (a.map (submoduleInProof_13 (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (arithmeticActionImpl (ρ j γ).1 (τ₀ j))
  evalMemMul : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), LieValuationPrimesCondition_3 𝔥 (τ false) ∧ MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def MvPolynomialSubgroupCondition_36 : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule (g + g) (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid (g + g)))
  (ρ : Bool → Γ →* submoduleAddSubmonoid g), 2 ≤ X → CardNatAbsCondition X h → MvPolynomial.X none ∣ h → MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ → SubgroupCardCondition S → IsConnected S →
  FamElimInrDepNilData S Γ ρ → (∀ γ ∈ Γ, CoreCondition 4 γ.1 1) → CardInrIdentityCondition X S Γ → LieSymCondition c₀ X S →
  ∃ r y n β mapsToIdentity T A a τ₀, MvPolynomialSubgroupIndKroneckerData (mvPolynomialInProof_16 h) S Γ ρ X r y n β mapsToIdentity T ∧ TwoFamGenSymData c₀ ρ (asIdealLeFinrank S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : submoduleAddSubmonoid g, Bd (Real.exp (X ^ c)) (ofRealIdentity (arithmeticActionImpl α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (arithmeticActionImpl (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, subfieldInProof_3 (fun u => symSubmatrix j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def SubmoduleCondition_49 : Prop := SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.IdealCondition → SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3 → ComputableTrdegCondition → MvPolynomialSubgroupCondition_17 → MvPolynomialSubgroupCondition_41 → AevalIdentityArithmeticAction → EqvSymCondition → AnalyticOnNhdMapsToCondition_3 → submoduleInProof_70 → MvPolynomialSubgroupCondition_10 → BallAlgebraicIndependentCondition → MvPolynomialBallCondition →
  MapsToCondition → MvPolynomialSubgroupCondition_3 → MvPolynomialSubgroupCondition_36
end SiegelModularVarieties.GaloisOrbitLemmas
