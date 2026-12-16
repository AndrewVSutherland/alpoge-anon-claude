import P.CurvesOverFunctionFields.PlacesAndReductionData.PrimEnd

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedVariables false

def EndSubmoduleCondition : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V)
  (W : Submodule L V), SubmoduleFinrankBoundCondition e ζ T W → ∑ j ∈ range e, finInf ζ T W j = finrank L W ∧
  ⨆ j ∈ range e, W ⊓ T.eigenspace (ζ ^ j) = W ∧
  ∀ (ι : Type) [Fintype ι] (v : ι → V) (k : ι → ℕ), LinearIndependent L v → (∀ i, v i ∈ W) →
    (∀ i, T (v i) = ζ ^ k i • v i) → ∑ i, ((k i % e : ℕ) : ℝ) / e ≤ rangeFinInf e ζ T W ∧
      (Submodule.span L (Set.range v) = W → rangeFinInf e ζ T W = ∑ i, ((k i % e : ℕ) : ℝ) / e ∧
        matrixEqExp e ζ T W = (univ.filter fun i => k i % e ≠ 0).card)

def EndSubmoduleCondition_3 : Prop := ∀ (L V V' : Type) [Field L] [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V']
  (e : ℕ) (ζ : L) (T : End L V) (T' : End L V') (W : Submodule L V) (f : V →ₗ[L] V'), SubmoduleFinrankBoundCondition e ζ T W →
  (∀ v ∈ W, f (T v) = T' (f v)) → SubmoduleFinrankBoundCondition e ζ T (W ⊓ LinearMap.ker f) ∧ SubmoduleFinrankBoundCondition e ζ T' (W.map f) ∧
    ∀ j, finInf ζ T W j = finInf ζ T (W ⊓ LinearMap.ker f) j + finInf ζ T' (W.map f) j

def EndSubmoduleCondition_2 : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (ζ : L) (T : End L V)
  (W : ι → Submodule L V), iSupIndep W → (∀ i, Module.Finite L (W i)) → (∀ i, ∀ v ∈ W i, T v ∈ W i) →
    ∀ j, finInf ζ T (⨆ i, W i) j = ∑ i, finInf ζ T (W i) j

def EndZModCondition : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V) (o : ℕ)
  (W : ZMod (o + 2) → Submodule L V), SubmoduleFinrankBoundCondition e ζ T (⨆ i, W i) → o + 2 ∣ e → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (i + 1)) → (finrank L ↥(⨆ i, W i) : ℝ) ≤ 4 * rangeFinInf e ζ T (⨆ i, W i)

def SubmoduleZModSubfieldModulesData : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (e : ℕ) (ζ : L)
  (T : End L V) (W : ι → Submodule L V) (σ : Equiv.Perm ι), SubmoduleFinrankBoundCondition e ζ T (⨆ i, W i) → σ ^ e = 1 → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (σ i)) → ∃ B : ℝ, rangeFinInf e ζ T (⨆ i, W i) = ∑ i with σ i = i, rangeFinInf e ζ T (W i) + B ∧
    matrixEqExp e ζ T (⨆ i, W i) ≤ ∑ i with σ i = i, matrixEqExp e ζ T (W i) + 4 * B ∧
    ∑ i with σ i ≠ i, (finrank L (W i) : ℝ) ≤ 4 * B

def IsCMCondition : Prop := ∀ (L α : Type) [Field L] (e : ℕ) (ζ : L) (E : Finset α) (signIdentity : α → α) (π : Equiv.Perm α),
  0 < e → IsPrimitiveRoot ζ e → π ^ e = 1 →
  (∀ β ∈ E, π β ∈ E ∧ signIdentity β ∈ E ∧ signIdentity β ≠ β ∧ signIdentity (signIdentity β) = β ∧ signIdentity (π β) = π (signIdentity β)) →
    matrixEqExp e ζ (LinearMap.funLeft L L π.symm) (mvPolynomialLeCard L E signIdentity) ≤
      4 * rangeFinInf e ζ (LinearMap.funLeft L L π.symm) (mvPolynomialLeCard L E signIdentity) ∧
    ((E.filter fun β => π β ≠ β ∧ π β ≠ signIdentity β).card : ℝ) ≤ 8 * rangeFinInf e ζ (LinearMap.funLeft L L π.symm) (mvPolynomialLeCard L E signIdentity)

def UnivFilterCondition : Prop := ∀ (n D : ℕ) (m : ℕ → ℕ), 2 ≤ n → n ≤ 16 * (D + 1) → ∑ i ∈ range n, m i = D →
  (∀ i, 3 * n * m i ≤ 3 * n + 4 * D) → n * ∑ i ∈ Ico 1 n, m i ≤ 2000 * ∑ i ∈ range n, m i * i ∧
    (4000 ≤ D → 2 * n ≤ ∑ i ∈ range n, m i * i)

def CardCondition_51 : Prop := ∀ (n r d g s : ℕ) (O : Finset ℕ), 0 < r → r < n → 0 < d → d + 2 = 2 * g + s →
  O.card + 1 = d + g → (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) → (∀ j, 1 ≤ j → j < d → j ∈ O) → (g = 1 → 2 ∈ O) →
  (n ≤ d ∨ (∃ o, o ∣ n ∧ n = d + o ∧ 2 ≤ s ∧ s - 1 ∣ n) ∨ (s = 1 ∧ (n ≤ 3 * d ∨ n ≤ 2 * d + 4))) →
    n ≤ r + ∑ j ∈ O, j * r % n ∨ (g = 1 ∧ d = 1 ∧ n ≤ 4 * r + ∑ j ∈ O, j * r % n) ∨
      (n = 3 ∧ s = 4 ∧ d = 2) ∨ (n = 2 ∧ s = 3 ∧ d = 1)

def SupportMonomialCondition : Prop := ∀ (L K K' : Type) [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K'] [IrreducibleSubmoduleCondition L K]
  [IrreducibleSubmoduleCondition L K'] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K'), X'.D (φ X.x) ≠ 0 ∧
  (∀ f, X'.D (φ f) = φ (X.D f) * X'.D (φ X.x)) ∧
  ∀ (P : PlaceImpl L K) (P' : PlaceImpl L K'), P' = P.injectiveIdentity_2 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ →
    (∀ q, q ≠ 0 → P'.valuationIdentity (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.valuationIdentity q + 2 * X.K P) ∧
    ∀ q, P.oneLeFinrank (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.aevalIff_4 / X'.D P'.aevalIff_4) ^ 2) = P.val (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2)

def ClosedAppSubAppData : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (X : Frame L K),
  (∀ P : PlaceImpl L K, arithmeticActionImpl 1 P = P ∧ aevalIdentity_12 1 P = 1) ∧ pull X 1 = 1 ∧ ∀ φ ψ : K ≃ₐ[L] K,
    (∀ P, arithmeticActionImpl (φ * ψ) P = arithmeticActionImpl φ (arithmeticActionImpl ψ P)) ∧ pull X (φ * ψ) = pull X φ * pull X ψ ∧
    (∀ n : ℕ, arithmeticActionImpl (φ ^ n) = (arithmeticActionImpl φ)^[n] ∧ pull X (φ ^ n) = pull X φ ^ n) ∧ Function.Bijective (arithmeticActionImpl φ) ∧
    (∀ P f, (arithmeticActionImpl φ P).valuationIdentity (φ f) = P.valuationIdentity f ∧ (arithmeticActionImpl φ P).val (φ f) = P.val f) ∧
    (IsOfFinOrder φ → ∀ P, 0 < mapsToIdentity φ P ∧ mapsToIdentity φ P ∣ orderOf φ) ∧
    ∀ P, arithmeticActionImpl φ P = P → (∀ f, f ≠ 0 → P.valuationIdentity (φ f / f) = 0 ∧ P.val (φ f / f) = aevalIdentity_12 φ P ^ P.valuationIdentity f) ∧
      (∀ q, q ≠ 0 → P.valuationIdentity (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = aevalIdentity_12 φ P ^ (P.valuationIdentity q + 2 * X.K P + 2)) ∧
      (arithmeticActionImpl ψ P = P → aevalIdentity_12 (φ * ψ) P = aevalIdentity_12 φ P * aevalIdentity_12 ψ P)

def PlaceIsOfFinOrderCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (φ : K ≃ₐ[L] K)
  (P : PlaceImpl L K), IsOfFinOrder φ → arithmeticActionImpl φ P = P → IsPrimitiveRoot (aevalIdentity_12 φ P) (orderOf φ)

def IsOfFinOrderPlaceCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∃ (h : ℕ) (Z : Finset (PlaceImpl L K)), (∀ P, P ∈ Z ↔ mapsToIdentity φ P ≠ orderOf φ) ∧
    2 * (genusImpl L K : ℤ) - 2 = orderOf φ * (2 * (h : ℤ) - 2) + ∑ P ∈ Z, (((orderOf φ / mapsToIdentity φ P : ℕ) : ℤ) - 1)

def DistCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∀ Q, mapsToIdentity φ Q < orderOf φ → mapsToIdentity φ Q ≤ 2 * genusImpl L K + 2 ∧
    ∀ P, arithmeticActionImpl φ P = P → P ≠ Q → mapsToIdentity φ Q ≤ 2 * genusImpl L K + 1

def ComputableNumberFieldCondition_3 : Prop := FrameCondition_10 fun L K _ _ _ _ E φ _ _ d s => ∃ (h : ℕ) (R : Finset (PlaceImpl L K)),
  (d : ℤ) = orderOf φ * (2 * (h : ℤ) - 2) + ∑ Q ∈ R, ((orderOf φ : ℤ) - (1 - E Q) * mapsToIdentity φ Q) ∧
  (s : ℤ) = ∑ Q ∈ R, E Q * mapsToIdentity φ Q ∧ (∀ Q ∈ R, E Q = 1 ∨ mapsToIdentity φ Q < orderOf φ) ∧
  ∀ P, E P = 1 → arithmeticActionImpl φ P = P → P ∈ R

def OrderOfCondition : Prop := FrameCondition_10 fun _ _ _ _ _ _ _ φ _ _ d _ => orderOf φ ≤ 16 * d

def ArithmeticActionOrderOfCondition : Prop := FrameCondition_10 fun _ _ _ _ _ _ E φ _ _ d s => ∀ P, E P = 1 → arithmeticActionImpl φ P = P → orderOf φ ≤ d ∨
  (∃ o, o ∣ orderOf φ ∧ orderOf φ = d + o ∧ ∃ Q, E Q = 1 ∧ s = mapsToIdentity φ Q + 1) ∨
  (s = 1 ∧ (orderOf φ ≤ 3 * d ∨ orderOf φ ≤ 2 * d + 4))

def PlaceInjectiveCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (P : PlaceImpl L K),
  (∀ (ι : Type) (v : ι → K), (∀ i, v i ≠ 0) → (Function.Injective fun i => P.valuationIdentity (v i)) → LinearIndependent L v) ∧
  ∀ W : Submodule L K, Module.Finite L W →
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.valuationIdentity q = j

def PullFinrankCondition : Prop := FrameCondition_10 fun L K _ _ _ X E φ e ζ d s => SubmoduleFinrankBoundCondition e ζ (pull X φ) (X.R 2 E) ∧
  finrank L (X.R 2 E) + 1 = d + genusImpl L K ∧ ((2 : ℤ) • X.K + E).asIdealEqP + s = 2 * d ∧
  ∀ j, finInf ζ (pull X φ) (X.R 2 E) j ≠ 0 → e ∣ j * orderOf φ

def OrderOfFinInfCondition : Prop := FrameCondition_10 fun L _ _ _ _ X E φ _ ζ _ _ => ∀ j,
  3 * orderOf φ * finInf ζ (pull X φ) (X.R 2 E) j ≤ 3 * orderOf φ + 4 * finrank L (X.R 2 E)

def toAffinePoint_2 : Prop := FrameCondition_10 fun _ _ _ _ _ X E φ e ζ d _ =>
  matrixEqExp e ζ (pull X φ) (X.R 2 E) ≤ 2000 * rangeFinInf e ζ (pull X φ) (X.R 2 E) ∧
    (φ ≠ 1 → 5000 ≤ d → 2 ≤ rangeFinInf e ζ (pull X φ) (X.R 2 E))

def FiniteDimensionalSubalgebraCondition : Prop := FrameCondition_10 fun L K _ _ _ X E _ _ _ d s => ∀ P, E P = 1 → ∃ O : Finset ℕ,
  O.card + 1 = d + genusImpl L K ∧ (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) ∧ (∀ j, 1 ≤ j → j < d → j ∈ O) ∧
  (genusImpl L K = 1 → 2 ∈ O) ∧ ∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.valuationIdentity q + 2 * X.K P + 2 = j

def ExpSymSubmoduleValuationSubringData : Prop := FrameCondition_10 fun _ _ _ _ _ X E φ e ζ _ _ => ∀ P k (O : Finset ℕ), arithmeticActionImpl φ P = P → aevalIdentity_12 φ P = ζ ^ k →
  (∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.valuationIdentity q + 2 * X.K P + 2 = j) →
    ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e ≤ rangeFinInf e ζ (pull X φ) (X.R 2 E)

def AnalyticOnNhdSubfieldCondition : Prop := FrameCondition_10 fun L K _ _ _ X E φ e ζ d _ => φ ≠ 1 → ∀ P (k : ℕ), E P = 1 → arithmeticActionImpl φ P = P →
  aevalIdentity_12 φ P = ζ ^ k → 1 ≤ (k : ℝ) / e + rangeFinInf e ζ (pull X φ) (X.R 2 E) ∨
    (genusImpl L K = 1 ∧ d = 1 ∧ 1 ≤ 4 * ((k : ℝ) / e) + rangeFinInf e ζ (pull X φ) (X.R 2 E)) ∨
    (1 / 4 ≤ (k : ℝ) / e ∧ ∃ Q, E Q = 1 ∧ mapsToIdentity φ Q = 3) ∨
    (1 / 2 ≤ (k : ℝ) / e ∧ φ ^ 2 = 1 ∧ ∃ Q, E Q = 1 ∧ mapsToIdentity φ Q = 2)

def SchemeSettingImpl : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (X : Frame L K)
  (P Q : PlaceImpl L K), genusImpl L K = 0 → P ≠ Q →
  (∀ φ : K ≃ₐ[L] K, (arithmeticActionImpl φ P = P → arithmeticActionImpl φ Q = Q → aevalIdentity_12 φ P * aevalIdentity_12 φ Q = 1) ∧ (arithmeticActionImpl φ P = Q → arithmeticActionImpl φ Q = P → φ ^ 2 = 1)) ∧
  ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) = 1 ∧
    Q.val (y * (Q.aevalIff_4 / X.D Q.aevalIff_4) ^ 2) = 1

def FrameSingleCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (X : Frame L K) (E : EqnLocallyOpensToBaseData L K),
  (∀ P, E P = 0 ∨ E P = 1) → 0 < (X.K + E).asIdealEqP → ∀ P, E P = 1 →
    ∃ q ∈ X.R 2 (E + .single P 1), P.val (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) = 1

def TopRangeBoundCondition : Prop := LamDataCondition fun L _ S G e ζ _ => G.σ ^ e = 1 ∧ G.π ^ e = 1 ∧
  (∀ (k : ℕ) β, ((G.π ^ k) β).1 = (G.σ ^ k) β.1 ∧ (G.π ^ k) (S.topInProof β) = S.topInProof ((G.π ^ k) β)) ∧
  (∀ β, (G.π β ∈ S.rangeBound ↔ β ∈ S.rangeBound) ∧ (G.π β ∈ S.topIdentity ↔ β ∈ S.topIdentity)) ∧
  (∀ β ∈ S.topIdentity, S.signIdentity (G.π β) = G.π (S.signIdentity β)) ∧ (∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.RelativeInequalityAt k i φ) ∧
  (∀ k i φ, G.RelativeInequalityAt k i φ → (∀ ψ, G.RelativeInequalityAt k i ψ → ψ = φ) ∧ (∀ m, G.RelativeInequalityAt (k * m) i (φ ^ m)) ∧
    (0 < S.d i → CellData (S.X i) (S.wittVectorRangeBound i) φ e ζ (S.d i).toNat (S.val i))) ∧ ((∀ i, G.submoduleMatrix_2 i) → G.Φ = 1)

def RelativeInequalityAtSingleCondition : Prop := LamDataCondition fun L _ S G e ζ _ => SubmoduleFinrankBoundCondition e ζ G.T (S.mvPowerSeries_2 2 0) ∧ G.T ^ e = 1 ∧
  (∀ i, ∀ q ∈ zMemRange S i, G.T q ∈ zMemRange S (G.σ i)) ∧
  (∀ i φ, G.RelativeInequalityAt 1 i φ → ∀ y, G.T (Pi.single i y) = Pi.single i (pull (S.X i) φ y)) ∧
  ∀ q ∈ S.mvPowerSeries_2 2 0, ∀ β ∈ S.rangeBound,
    (G.π β).2.val (G.T q (G.π β).1 * S.gen (G.π β) ^ (2 : ℤ)) = β.2.val (q β.1 * S.gen β ^ (2 : ℤ))

def DepSubalgebraEndDegreeDepData : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L), S.GenusRangeBoundCondition → ∃ f : (∀ i, S.K i) →ₗ[L] (S.endInProof → L),
  (∀ q ∈ S.mvPowerSeries_2 2 0, ∀ β, f q β = if β ∈ S.topIdentity then β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) else 0) ∧
  S.mvPowerSeries_2 2 0 ⊓ LinearMap.ker f = ⨆ i, zMemRange S i ∧ (S.mvPowerSeries_2 2 0).map f = mvPolynomialLeCard L S.topIdentity S.signIdentity ∧
  ∀ i, S.d i = 0 → zMemRange S i = ⊥

def ClsPrimesCondition : Prop := LamDataCondition fun L _ S G e ζ _ => matrixEqExp e ζ G.T (S.mvPowerSeries_2 2 0) ≤ 2000 * G.A e ζ ∧
  (∀ i φ, G.RelativeInequalityAt 1 i φ → 0 < S.d i → rangeFinInf e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.wittVectorRangeBound i)) ≤ G.A e ζ) ∧
  (∀ i, ¬G.submoduleMatrix_2 i → 5000 ≤ S.d i → 2 ≤ G.A e ζ) ∧ (G.existsMatrixFull.card : ℝ) ≤ 8 * G.A e ζ

def LamTopIdentityCondition_2 : Prop := LamDataCondition fun _ _ S G _ ζ lam => ∀ β ∈ S.topIdentity,
  (∀ k φ φ', (G.π ^ k) β = β → G.RelativeInequalityAt k β.1 φ → G.RelativeInequalityAt k (S.signIdentity β).1 φ' →
    aevalIdentity_12 φ β.2 * aevalIdentity_12 φ' (S.signIdentity β).2 = ζ ^ (k * (lam β + lam (S.signIdentity β)))) ∧
  ∀ φ, G.π β = S.signIdentity β → G.RelativeInequalityAt 2 β.1 φ → aevalIdentity_12 φ β.2 = ζ ^ (lam β + lam (S.signIdentity β))

def ElimExpCondition : Prop := LamDataCondition fun _ _ S G e _ lam => ∀ β ∈ S.topIdentity,
  (G.submoduleMatrix_2 β.1 → G.submoduleMatrix_2 (S.signIdentity β).1 → 1 ≤ normLeN S e lam β) ∧ (G.submoduleMatrix_2 (S.signIdentity β).1 → G.π β = β) ∧
  (β ∉ G.existsMatrixFull → (G.submoduleMatrix_2 β.1 ∨ S.d β.1 < 5000) → (G.submoduleMatrix_2 (S.signIdentity β).1 ∨ S.d (S.signIdentity β).1 < 5000) →
    1 / 10 ^ 11 ≤ normLeN S e lam β)

def LamTopIdentityCondition : Prop := LamDataCondition fun L _ S G e ζ lam => ∀ β ∈ S.topIdentity, ¬G.submoduleMatrix_2 β.1 → G.submoduleMatrix_2 (S.signIdentity β).1 →
  1 ≤ normLeN S e lam β + G.A e ζ ∨ (genusImpl L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ 1 ≤ 4 * normLeN S e lam β + G.A e ζ) ∨
  (1 / 2 ≤ normLeN S e lam β ∧ ∃ β' ∈ S.topIdentity, β'.1 = β.1 ∧ (S.signIdentity β').1 = β.1 ∧ 1 ≤ normLeN S e lam β')

def RealZMODConditionCondition : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L), S.GenusRangeBoundCondition → S.submonoidMatrix →
  (∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) → ∃ β ∈ S.topIdentity, β.1 ∉ s ∧ (S.signIdentity β).1 ∈ s) ∧
  (S.rangeBound = ∅ → ∀ i, 0 < S.d i) ∧ (S.rangeBound ≠ ∅ → ∃ β ∈ S.topIdentity, (S.signIdentity β).1 ≠ β.1 ∨ S.d β.1 = ∑ i, S.d i) ∧
  ∀ c : ℤ, (∀ i, S.d i < c) → c ≤ ∑ i, S.d i → ∑ i, S.d i ≤ c * S.topIdentity.card

def TopIdentitySignIdentityCondition_4 : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (l : S.endInProof → ℝ) (p : ℝ), S.GenusRangeBoundCondition →
  (∀ β ∈ S.topIdentity, 0 ≤ l β ∧ l (S.signIdentity β) = l β) → (p ≤ 0 ∨ p ≤ (∑ β ∈ S.topIdentity, l β) / 4 ∨
    (∃ β ∈ S.topIdentity, ((S.signIdentity β).1 ≠ β.1 ∨ 2 ≤ S.d β.1) ∧ p ≤ l β) ∨
    ∃ β ∈ S.topIdentity, ∃ β' ∈ S.topIdentity, (S.signIdentity β).1 ≠ β.1 ∧ β'.1 = β.1 ∧ (S.signIdentity β').1 = β.1 ∧ p ≤ l β / 2 + 3 / 4 * l β') →
      TopIdentityGenusCondition S l p

def SubRelCondition : Prop := LamDataCondition fun _ _ S G e ζ lam => 10 ^ 20 ≤ ∑ i, S.d i → (S.rangeBound ≠ ∅ ∨ G.Φ ≠ 1) →
  TopIdentityGenusCondition S (normLeN S e lam) (1 - G.A e ζ) ∧ (2 ≤ G.A e ζ ∨ ∃ β ∈ S.topIdentity, 1 / 10 ^ 11 ≤ normLeN S e lam β)

def ArithmeticCondition_320 : Prop := GenusConditionEtaleCoordinates_3 fun _ _ _ _ _ _ _ _ _ C b _ M => ∃ N', PrimCondition C b M N'

def LamAlgebraMapCondition_3 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N N' : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), (∃ e u ζ γ, lamInProof N N' b e u ζ γ) ∧ ∀ e u ζ γ, lamInProof N N' b e u ζ γ →
    ∀ (k n : ℕ) (c : Ω), c ≠ 0 → logLeNatAbs (b.1 c) = n * logLeNatAbs (b.1 u) →
      b.1 ((γ ^ k) c / c - algebraMap L Ω (ζ ^ (k * n))) < 1

def NumberFieldFinrankCondition_12 : Prop := GenusConditionEtaleCoordinates_3 fun _ Ω _ _ _ _ _ _ _ C b S M => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.MatrixAlgCondition γ b →
  ∃ G : IsUnitCondition S, (∀ k, KillingFormToSubmoduleCondition M (topEqAlg C (γ ^ k)) G k) ∧ ∀ β, M.lengthInProof (G.π β) = M.lengthInProof β

def RangeBoundTopCondition_6 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (j : CommAlgebraMapNeTopData Ω F F) (G : IsUnitCondition S) (k : ℕ),
  KillingFormToSubmoduleCondition M j G k → ∀ β ∈ S.rangeBound, ∀ φ φ' (c : Ω) (η : L), (G.π ^ k) β = β → (G.π ^ k) (S.topInProof β) = S.topInProof β →
  G.RelativeInequalityAt k β.1 φ → G.RelativeInequalityAt k (S.topInProof β).1 φ' → M.par β * M.par (S.topInProof β) = algebraMap Ω F c →
  b (j.τ c / c - algebraMap L Ω η) < 1 → aevalIdentity_12 φ β.2 * aevalIdentity_12 φ' (S.topInProof β).2 = η

def AlgebraMapCondition_20 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ (j : CommAlgebraMapNeTopData Ω F F) (G : IsUnitCondition S), KillingFormToSubmoduleCondition M j G 1 → j.σ X.x = X.x → ∀ q, (∀ i, M.mvPolynomialEqEval_2 X 2 i q ≤ 1) →
    M.ratFuncEqTop X 2 (j.σ q) = G.T (M.ratFuncEqTop X 2 q)) ∧
  ∀ q (a : Ω) (η : L), (∀ i, M.mvPolynomialEqEval_2 X 2 i q ≤ 1) → b (a - algebraMap L Ω η) < 1 → M.ratFuncEqTop X 2 (a • q) = η • M.ratFuncEqTop X 2 q

def SubmoduleSpanCondition_18 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R 2 0 → UnivSupCondition b (sSupInProof X 2 b) q → (∀ j i, M.mvPolynomialEqEval_2 X 2 i (q j) ≤ 1) ∧
    LinearIndependent L (fun j => M.ratFuncEqTop X 2 (q j)) ∧
    Submodule.span L (Set.range fun j => M.ratFuncEqTop X 2 (q j)) = S.mvPowerSeries_2 2 0

def LamRangeBoundCondition : Prop := GenusConditionEtaleCoordinates_3 fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : IsUnitCondition S), PrimCondition C b M N' →
  lamInProof C.N N' b e u ζ γ → (∀ k, KillingFormToSubmoduleCondition M (topEqAlg C (γ ^ k)) G k) → (∀ β, M.lengthInProof (G.π β) = M.lengthInProof β) →
  (∀ β ∈ S.rangeBound, ∃ c ∈ N'.1, M.par β * M.par (S.topInProof β) = algebraMap Ω F c) →
    (∃ lam, DataImpl S G e ζ lam ∧ ∀ β ∈ S.topIdentity, M.differentialEqAevalAeval β = normLeN S e lam β * b.mvPolynomialIdentity C.N) ∧
      (S.rangeBound = ∅ → G.Φ = 1 → C.ValuationCondition b)

def LamCondition_19 : Prop := GenusConditionEtaleCoordinates_3 fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : IsUnitCondition S) (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), lamInProof C.N N' b e u ζ γ → KillingFormToSubmoduleCondition M (topEqAlg C γ) G 1 → SubmoduleFinrankBoundCondition e ζ G.T (S.mvPowerSeries_2 2 0) → SubgroupSubalgebraCondition C b q c →
  (∀ j, c j ∈ N'.1) → G.A e ζ * b.mvPolynomialIdentity C.N = ∑ j, logLeNatAbs (b.1 (c j)) ∧
    matrixEqExp e ζ G.T (S.mvPowerSeries_2 2 0) = (univ.filter fun j => logLeNatAbs (b.1 (c j)) ≠ 0).card

def GenusConditionGenusCondition_4 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ genusImpl Ω F → ∀ b (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), SubgroupSubalgebraCondition C b q c → (∀ p ≤ 0, EtaleCoordinatesTopIdentityCondition L C.X b.1 p) ∧ 0 ≤ delta L C.X b.1 ∧
    (univ.filter fun j => logLeNatAbs (b.1 (c j)) ≠ 0).card * b.mvPolynomialIdentity C.N ≤ 2000 * ∑ j, logLeNatAbs (b.1 (c j)) ∧
    (¬C.ValuationCondition b → (∀ p ≤ b.mvPolynomialIdentity C.N - ∑ j, logLeNatAbs (b.1 (c j)), EtaleCoordinatesTopIdentityCondition L C.X b.1 p) ∧
      2 * b.mvPolynomialIdentity C.N ≤ ∑ j, logLeNatAbs (b.1 (c j)) + 10 ^ 12 * delta L C.X b.1)

def ValuationSubringUniformBounds : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => ∀ b r, r + 3 = 3 * genusImpl Ω F →
  ∃ (q : Fin r → F) (c : Fin r → Ω), SubgroupSubalgebraCondition C b q c

def IsAlgebraicCondition : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => ∀ b (r : ℕ) (q : Fin r → F) (c : Fin r → Ω),
  SubgroupSubalgebraCondition C b q c →
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ (univ.filter fun j => logLeNatAbs (b.1 (c j)) ≠ 0).card * b.mvPolynomialIdentity C.N

def CanonCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ N : GenElimCondition L t,
  SubmoduleColIdentityCondition (canonInProof N) ∧ eNNRealLeBall (canonInProof N) = N.overEqLift

def DerivationParCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ N : GenElimCondition L t,
  (∀ c, (∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) → c ∈ N.1) ∧ ∀ d : Derivation ℤ Ω Ω, (d t = 0 ∨ d t = 1) →
    (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
      (∀ c ∈ N.1, d c ∈ N.1) ∧ ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c)

def DerivationAlgebraMapCondition_3 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) (d : Derivation ℤ Ω Ω), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) →
  ∀ w ∈ N.1, logLeNatAbs (b.1 w) = b.mvPolynomialIdentity N → d w ≠ 0 ∧ logLeNatAbs (b.1 (d w)) = -canonInProof N b ∧
    ∀ c ∈ N.1, b.1 c ≤ 1 → b.1 (d c) ≤ b.1 (d w)

def ValuationConditionCondition : Prop := GenusConditionCondition_16 fun L _ _ _ _ _ _ _ t C _ d₀ d a₀ a => ∀ b : FieldPointAbsoluteValueStrictData L t, ∀ w ∈ C.N.1,
  logLeNatAbs (b.1 w) = b.mvPolynomialIdentity C.N → ∀ q ∈ C.X.R 2 0,
    b.1 ((if C.ValuationCondition b then 1 else w) / d₀ w * flipCondition C.X a₀ q) ≤ C.ν 2 b q ∧
    ∀ i, b.1 (flipCondition C.X (a i) q - d i w / d₀ w * flipCondition C.X a₀ q) ≤ C.ν 2 b q

def matrixFderiv : Prop := GenusConditionCondition_16 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => DerivationCondition_5 C.X ∧
  (∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) → flipCondition C.X a₀ q ∈ C.N.1 ∧ ∀ i, flipCondition C.X (a i) q ∈ C.N.1) ∧
  (∃ f : F →ₗ[Ω] Ω, (∀ q ∈ C.X.R 2 0, f q = flipCondition C.X a₀ q) ∧ (C.X.R 2 0).map f = ⊤) ∧
  (∃ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0) ∧
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → LinearIndependent Ω e ∧ arithmeticEqMvPolynomial C.X a₀ a e ≠ 0 ∧
    ∀ g : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, arithmeticEqMvPolynomial C.X a₀ a (fun i => ∑ j, g i j • e j) = g.det * arithmeticEqMvPolynomial C.X a₀ a e

def ImpCongrRightData : Prop := GenusConditionCondition_16 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => ∀ b (q e : Fin (r + 1) → F) (c : Fin (r + 1) → Ω),
  SubgroupSubalgebraCondition C b q c → Submodule.span Ω (Set.range e) = C.X.R 2 0 →
    polynomialMvPolynomial_2 C a₀ a e b ≤ (if C.ValuationCondition b then 0 else b.mvPolynomialIdentity C.N) - ∑ j, logLeNatAbs (b.1 (c j))

def GenusSubmoduleCondition : Prop := GenusConditionCondition_16 fun L Ω F _ _ _ _ _ _ C r _ _ a₀ a => 10 ^ 20 ≤ genusImpl Ω F →
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → ∀ b, EtaleCoordinatesTopIdentityCondition L C.X b.1 (polynomialMvPolynomial_2 C a₀ a e b) ∧
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ 2000 * (10 ^ 12 * delta L C.X b.1 - 2 * polynomialMvPolynomial_2 C a₀ a e b) ∧
    ∀ q ∈ C.X.R 2 0, (b.1 (flipCondition C.X a₀ q) : ℝ) ≤
      Real.exp (canonInProof C.N b + 10 ^ 12 * delta L C.X b.1 - polynomialMvPolynomial_2 C a₀ a e b) * C.ν 2 b q

def FamCardCondition : Prop := ∀ (L Ω V : Type) [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] (t : Ω),
  ElimInrCondition L t → ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) (f : V →ₗ[Ω] Ω) (ψ : FieldPointAbsoluteValueStrictData L t → ℝ), SubmoduleSpanCondition_2 ν W →
  W.map f = ⊤ → SubmoduleColIdentityCondition ψ → (∀ b, ∀ v ∈ W, (b.1 (f v) : ℝ) ≤ Real.exp (ψ b) * ν b v) →
    integralIdentity_2 ν W - eNNRealLeBall ψ ≤ integralIdentity_2 ν (W ⊓ LinearMap.ker f)

def IsCMConditionCardConditionCondition_6 : Prop := EndSubmoduleCondition
def IsCMConditionCardConditionCondition_4 : Prop := EndSubmoduleCondition → EndSubmoduleCondition_3
def IsCMConditionCardConditionCondition_3 : Prop := EndSubmoduleCondition_2
def IsCMConditionCardConditionCondition_2 : Prop := EndSubmoduleCondition → EndZModCondition
def IsCMConditionCardConditionCondition_5 : Prop := EndSubmoduleCondition → EndSubmoduleCondition_2 → EndZModCondition → SubmoduleZModSubfieldModulesData
def IsCMConditionCardConditionCondition : Prop := EndSubmoduleCondition → SubmoduleZModSubfieldModulesData → IsCMCondition
def CardConditionDistConditionCondition : Prop := UnivFilterCondition
def CardConditionDistConditionCondition_2 : Prop := CardCondition_51
def DistConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → SupportMonomialCondition
def DistConditionCondition_7 : Prop := CardInjectiveSupportMonomialPrimes → SupportMonomialCondition → ClosedAppSubAppData
def DistConditionCondition_6 : Prop := CardInjectiveSupportMonomialPrimes → ClosedAppSubAppData → PlaceIsOfFinOrderCondition
def DistConditionCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → ClosedAppSubAppData → IsOfFinOrderPlaceCondition
def DistConditionCondition_3 : Prop := ClosedAppSubAppData → IsOfFinOrderPlaceCondition → DistCondition
def DistConditionCondition_4 : Prop := ClosedAppSubAppData → IsOfFinOrderPlaceCondition → ComputableNumberFieldCondition_3
def DistConditionCardConditionCondition_2 : Prop := ClosedAppSubAppData → DistCondition → ComputableNumberFieldCondition_3 → OrderOfCondition
def DistConditionCardConditionCondition : Prop := ClosedAppSubAppData → DistCondition → ComputableNumberFieldCondition_3 → ArithmeticActionOrderOfCondition
def CardConditionCondition_26 : Prop := CardInjectiveSupportMonomialPrimes → PlaceInjectiveCondition
def CardConditionCondition_22 : Prop := CardInjectiveSupportMonomialPrimes → SupportMonomialCondition → ClosedAppSubAppData → PullFinrankCondition
def CardConditionCondition_14 : Prop := CardInjectiveSupportMonomialPrimes → SupportMonomialCondition → ClosedAppSubAppData → IsOfFinOrderPlaceCondition → PlaceInjectiveCondition → PullFinrankCondition → OrderOfFinInfCondition
def CardCondition_15 : Prop := EndSubmoduleCondition → UnivFilterCondition → OrderOfCondition → PullFinrankCondition → OrderOfFinInfCondition → toAffinePoint_2
def CardConditionSchemeSettingCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceInjectiveCondition → PullFinrankCondition → FiniteDimensionalSubalgebraCondition
def CardConditionSchemeSettingCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → EndSubmoduleCondition → ClosedAppSubAppData → PlaceInjectiveCondition → PullFinrankCondition → ExpSymSubmoduleValuationSubringData
def CardConditionSchemeSettingCondition_3 : Prop := CardCondition_51 → ClosedAppSubAppData → PlaceIsOfFinOrderCondition → ArithmeticActionOrderOfCondition → FiniteDimensionalSubalgebraCondition → ExpSymSubmoduleValuationSubringData → AnalyticOnNhdSubfieldCondition
def SchemeSettingCondition : Prop := CardInjectiveSupportMonomialPrimes → ClosedAppSubAppData → SchemeSettingImpl
def SchemeSettingIsCMConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → FrameSingleCondition
def SchemeSettingIsCMConditionCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → GenusRangeBoundCondition_2 → ClosedAppSubAppData → TopRangeBoundCondition
def SchemeSettingIsCMConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → GenusRangeBoundCondition_2 → SupportMonomialCondition → TopRangeBoundCondition → RelativeInequalityAtSingleCondition
def SchemeSettingIsCMConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → GenusRangeBoundCondition_2 → SchemeSettingImpl → FrameSingleCondition → DepSubalgebraEndDegreeDepData
def IsCMConditionSchemeSettingCondition : Prop := GenusRangeBoundCondition_2 → EndSubmoduleCondition → EndSubmoduleCondition_3 → SubmoduleZModSubfieldModulesData → IsCMCondition → PullFinrankCondition → toAffinePoint_2 → TopRangeBoundCondition → RelativeInequalityAtSingleCondition →
  DepSubalgebraEndDegreeDepData → ClsPrimesCondition
def SchemeSettingCondition_2 : Prop := GenusRangeBoundCondition_2 → ClosedAppSubAppData → SchemeSettingImpl → TopRangeBoundCondition → LamTopIdentityCondition_2
def ArithmeticCondition_41 : Prop := GenusRangeBoundCondition_2 → ClosedAppSubAppData → PlaceIsOfFinOrderCondition → OrderOfCondition → TopRangeBoundCondition → LamTopIdentityCondition_2 → ElimExpCondition
def ArithmeticConditionCondition_33 : Prop := GenusRangeBoundCondition_2 → ClosedAppSubAppData → AnalyticOnNhdSubfieldCondition → TopRangeBoundCondition → ClsPrimesCondition → LamTopIdentityCondition_2 → ElimExpCondition → LamTopIdentityCondition
def ArithmeticConditionCondition_49 : Prop := GenusRangeBoundCondition_2 → RealZMODConditionCondition
def ArithmeticConditionCondition_28 : Prop := GenusRangeBoundCondition_2 → TopIdentitySignIdentityCondition_4
def ArithmeticConditionCondition_57 : Prop := GenusRangeBoundCondition_2 → TopRangeBoundCondition → ClsPrimesCondition → ElimExpCondition → LamTopIdentityCondition → RealZMODConditionCondition → TopIdentitySignIdentityCondition_4 → SubRelCondition
def ArithmeticConditionCondition_45 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → ArithmeticCondition_320
def ArithmeticCondition_228 : Prop := NormValuationMeanVData → LamAlgebraMapCondition_3
def ArithmeticCondition_39 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → NumberFieldFinrankCondition_12
def LamConditionCondition_8 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → ClosedAppSubAppData → RangeBoundTopCondition_6
def LamConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → AlgebraMapCondition_20
def LamConditionCondition : Prop := NormValuationMeanVData → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → AlgebraMapCondition_20 → SubmoduleSpanCondition_18
def LamConditionCondition_9 : Prop := SkelGaussSumVertexParData → MvPolynomialIsPreconnectedCondition → LamAlgebraMapCondition_3 → RangeBoundTopCondition_6 → LamRangeBoundCondition
def LamConditionCondition_12 : Prop := EndSubmoduleCondition → LamAlgebraMapCondition_3 → AlgebraMapCondition_20 → SubmoduleSpanCondition_18 → LamCondition_19
def LamConditionCanonConditionCondition : Prop := NormValuationMeanVData → SkelGaussSumVertexParData → GenusConditionEtaleCoordinates → GenusConditionDeltaCondition → RelativeInequalityAtSingleCondition → ClsPrimesCondition → SubRelCondition → ArithmeticCondition_320 →
  LamAlgebraMapCondition_3 → NumberFieldFinrankCondition_12 → LamRangeBoundCondition → LamCondition_19 → GenusConditionGenusCondition_4
def CanonConditionSpanConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → ValuationSubringUniformBounds
def CanonConditionSpanConditionCondition : Prop := NormValuationMeanVData → GenusConditionSubmoduleCondition → IsAlgebraicCondition
def CanonConditionSpanConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → CanonCondition
def SpanCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → DerivationParCondition
def DerivativeConditionMatrixFderiv : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → DerivationParCondition → DerivationAlgebraMapCondition_3
def DerivativeConditionMatrixFderiv_2 : Prop := NormValuationMeanVData → FrameDerivationCondition → GenusConditionDerivationCondition → DerivativeCondition → DerivationAlgebraMapCondition_3 → ValuationConditionCondition
def MatrixFderivPositivityCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → DerivationParCondition → matrixFderiv
def MatrixFderivPositivityCondition : Prop := NormValuationMeanVData → DerivationParCondition → DerivationAlgebraMapCondition_3 → ValuationConditionCondition → matrixFderiv → ImpCongrRightData
def PositivityCanonConditionCondition : Prop := NormValuationMeanVData → GenusConditionGenusCondition_4 → ValuationSubringUniformBounds → IsAlgebraicCondition → DerivationAlgebraMapCondition_3 → ValuationConditionCondition → ImpCongrRightData → GenusSubmoduleCondition
def LiftEtaleCoordinatesCondition : Prop := NormValuationMeanVData → FamCardCondition
def LiftCountCondition : Prop := NormValuationMeanVData → GenusConditionSubmoduleCondition → GenusConditionDeltaCondition → PositivityImpl → SubgroupEquivBoxPminData → CanonCondition → ValuationConditionCondition → matrixFderiv → GenusSubmoduleCondition →
  FamCardCondition → CountImpl

end Arithmetic.FunctionFieldCurves.AutomorphismAge
