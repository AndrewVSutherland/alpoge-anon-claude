import P.SiegelThetaBounds.ThetaMapImages.ValuationValuationSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology Metric
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 IC ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 ExpElimCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound SubringValuationCondition padicIntDistinct mvPolynomialInProof_26 IsAlgebraicValuationCondition)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus MatrixIsOpenConvexIsConnectedData inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
variable (D : Dt)
def Eqv (κ : ℝ) (y y' : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ x, x ⬝ᵥ D.summableGtExp y' *ᵥ x ≤ κ * (x ⬝ᵥ D.summableGtExp y *ᵥ x) ∧ x ⬝ᵥ D.summableGtExp y *ᵥ x ≤ κ * (x ⬝ᵥ D.summableGtExp y' *ᵥ x)
def LieValuationPrimesCondition_3 (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := D.IntegralIdentityLogCondition U y ∧ ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.subDep y
def MatrixDerivationCondition (y : MatrixMvPolynomialCondition D.n ℝ) (Y : ℝ) : Prop := ∃ (U : CoeffConstantZeroCondition D.n) (X : ℕ), U ≠ ⊥ ∧ D.valuationPrimes U y ∧ U ≤ D.subDep y ∧ D.MatrixSubmoduleCondition U X ∧ (X : ℝ) ≤ Y
def subfieldInProof_3 (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) (b : MatrixMvPolynomialCondition D.n ℝ) : Prop := b ∈ D.X ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def valuationSubringInProof_8 (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ ∈ D.subMembership 3, ‖arithmeticAction γ (β (y * I))‖ ≤ B
structure PrImpl (g : MatrixMvPolynomialMatrixZeroLocus) where
  pt : Bool → submoduleInProof_9 g → MatrixMvPolynomialCondition D.n ℝ
  ρ : Bool → submoduleAddSubmonoid g →* D.subMembership 3
  mem : ∀ j, ∀ v ∈ g.X, pt j v ∈ D.X ∧ ∀ γ, pt j (submoduleInProof_13 γ v) = arithmeticAction (ρ j γ).1 (pt j v)
  analyticAtGtPolynomial : ∀ j, AnalyticOnNhd ℂ (fun v => D.co D.y₀ (pt j v)) g.X
variable {D} {g : MatrixMvPolynomialMatrixZeroLocus}
def CardInrIdentityCondition {d e : Type} (X : ℝ) (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) : Prop :=
  ∀ w, ∃ T : Finset (ZModTailDistSigData g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧ ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, inrIdentity γ q ∈ T
def AnalyticOnNhdSubfieldCondition {d e : Type} [Fintype e] (S : Set (inrIdentitySubmodule g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → ZModTailDistSigData g e) : Prop :=
  AnalyticOnNhd ℂ β HsInProof ∧ ∀ u ∈ HsInProof, (mvPolynomialEqLam r y u, β u) ∈ S
def LieSymCondition {d e : Type} (R : PrImpl D g) (c₀ : ℕ) (X : ℝ) (S : Set (inrIdentitySubmodule g d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, ExpElimCondition Z p.1 →
  (∃ N, D.EncArrTopEncData (R.pt false p.2.1) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧ ∃ γ ∈ D.subMembership 3, ‖arithmeticAction γ (R.pt false p.2.1)‖ ≤ Real.exp ((X + Z) ^ c₀)
structure MvPolynomialSubgroupIndKroneckerData {d e : Type} [Fintype e] (R : PrImpl D g) (h : MvPolynomial (Option d) ℂ) (S : Set (inrIdentitySubmodule g (Option d) e))
    (Γ : Subgroup (submoduleAddSubmonoid g)) (X r : ℝ) (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → ZModTailDistSigData g e) (mapsToIdentity : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ HsInProof, eval (mvPolynomialEqLam r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  colIdentity : ∀ i, AnalyticOnNhdSubfieldCondition S r y (β i)
  all : ∀ β', AnalyticOnNhdSubfieldCondition S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ HsInProof, β' u = inrIdentity γ (β i u)
  finrankBound_3 : ∀ u ∈ HsInProof, ∀ q, (mvPolynomialEqLam r y u, q) ∈ S → ∃ β', AnalyticOnNhdSubfieldCondition S r y β' ∧ β' u = q
  mapsToIdentity : ∀ i, 0 < mapsToIdentity i ∧ (mapsToIdentity i : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β i (u + mapsToIdentity i) = inrIdentity (T i).1 (β i u)
  aevalIdentity : ∀ i j, IsNilpotent ((R.ρ j (T i)).1.1 - 1)
  lim : ∀ i j, R.ρ j (T i) = 1 → ∃ b, subfieldInProof_3 D (fun u => R.pt j (β i u).1) b
  mvPolynomialAeval_4 : ∀ i j, valuationSubringInProof_8 D (fun u => R.pt j (β i u).1) → R.ρ j (T i) = 1
def lam (R : PrImpl D g) (l : ℕ) (v v' : FlipCondition D.n (ZMod l)) (κ : D.subMembership 3) (T γ : submoduleAddSubmonoid g) : Bool → Prop
  | true => fractionRingAlgebraMap l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1 * v = v' * fractionRingAlgebraMap l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1
  | false => Commute (fractionRingAlgebraMap l (R.ρ false (γ * T * γ⁻¹)).1.1) v
def IdealMvPolynomialCondition_8 : Prop := ∀ (D : Dt) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule g (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid g)), 2 ≤ X → CardNatAbsCondition X h →
  MvPolynomial.X none ∣ h → MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, expSym 4 (R.ρ j γ).1.1 1) → CardInrIdentityCondition X S Γ →
  LieSymCondition R c₀ X S → ∃ r y n β mapsToIdentity T, MvPolynomialSubgroupIndKroneckerData R (mvPolynomialInProof_16 h) S Γ X r y n β mapsToIdentity T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.subMembership 3), LieValuationPrimesCondition_3 D U (R.pt false s.2.1) → D.AddSubmonoidFormIsHomogeneousData U N v → (N : ℝ) ≤ Real.exp X →
      MatrixDerivationCondition D (R.pt false s.2.1) (X ^ c) ∨ ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ i v',
          ((∃ b, subfieldInProof_3 D (fun u => R.pt false (β i u).1) b ∧ subfieldInProof_3 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) →
            R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) → ArithmeticSubmoduleMatrixCondition K c fun γ : Γ => lam R l (fractionRingAlgebraMap l v) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → ArithmeticSubmoduleMatrixCondition K c fun γ : Γ => lam R l (fractionRingAlgebraMap l v) v' (κ i) (T i) γ false)

variable (C : D.BaseBaseIsAlgebraicYData) {m n : ℕ}
structure CardZModCondition (m : ℕ) where
  (z ζ : Fin m)
  χ : Bool → Fin m
  u : Bool → Fin (C.r 3) → Fin m
  ρ : Fin (C.r 3) → Fin m
  μ : Finset (Fin (C.r 3)) → Fin m
  c₀ : Fin (C.r 3)
  t : Bool
variable {C} (I : CardZModCondition C m)
def Is {F : Type} [CommRing F] (X : ℕ) (ξ : Fin m → F) : Prop :=
  (∃ T ∈ C.𝒯 3, ∃ A ≤ X, (I.t → A = 0) ∧ ∀ j, ξ (I.χ j) * ∏ c ∈ T, ξ (I.u j c) = ξ I.z ^ A) ∧
  (I.t → (∃ c, ξ I.z = ξ (I.u false c) - ξ (I.u true c)) ∧ ∀ c, ξ (I.u false c) - ξ (I.u true c) = ξ I.z * ξ (I.ρ c)) ∧
  (¬ I.t → ∀ T ∈ C.𝒯 3, ∏ c ∈ T, ξ (I.u false c) = ξ I.z * ξ (I.μ T))
def PairThetaRatioTuple (ζ : ℂ) (x : Bool → MatrixMvPolynomialCondition D.n ℝ) (ξ : Fin m → ℂ) : Prop := ξ I.ζ = ζ ∧
  ∀ j, x j ∈ D.X ∧ C.θ 3 (x j) I.c₀ ≠ 0 ∧ ∀ c, ξ (I.u j c) = totalDegreeEqAeval (C.θ 3) I.c₀ (x j) c
section
variable {ζ : ℂ} {m₀ l Y : ℕ} (Λ : Ls C ζ m₀ l Y) (v v' : FlipCondition D.n (ZMod l)) {F : Type} [Field F]
abbrev Ls.A := Fin m₀ × Fin Λ.k
def ValuationSubmonoidCondition (U : Bool → Λ.A → F) (O : ValuationSubring F) (g : Λ.G) : Prop := ∀ a, O.valuation (U false a - Λ.mapDomainEqDegree g (U true) a) < 1
def subgroupEquiv_3 (g : Λ.G) : Prop := ∃ E, ¬ l ∣ E ∧ Commute (Λ.red g ^ E) v
def MvPolynomialAevalCondition_48 {A : Type} (ξ : Fin m → F) (U U' : A → F) (O : ValuationSubring F) : Prop := ∀ P Q : MvPolynomial (Fin m ⊕ A) ℤ,
  (aeval (Sum.elim ξ U) P = 0 ↔ aeval (Sum.elim ξ U') P = 0) ∧ (aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q ∈ O →
    O.valuation (aeval (Sum.elim ξ U') P / aeval (Sum.elim ξ U') Q - aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q) < 1)
def ConjugateOrCentralizeCase (ξ : Fin m → F) (U : Bool → Λ.A → F) (O : ValuationSubring F) : Bool → Prop
  | true => ∃ g, ValuationSubmonoidCondition Λ U O g ∧ Λ.red g * v = v' * Λ.red g
  | false => ∀ g, MvPolynomialAevalCondition_48 ξ (U false) (Λ.mapDomainEqDegree g (U false)) O → subgroupEquiv_3 Λ v g
structure subgroupInProof_3 (L : Type) [Field L] where
  U : Bool → Λ.A → L
  j : L →+* ℂ
  x : Bool → MatrixMvPolynomialCondition D.n ℝ
variable {Λ} {L : Type} [Field L] [CharZero L]
def subgroupInProof_3.MatrixGeneralPositionCondition (G : subgroupInProof_3 Λ L) (φ : L → ℂ) (x : Bool → MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ j a, φ (G.U j a) = Λ.U I.c₀ (x j) a
def subgroupInProof_3.SubringLamCondition (G : subgroupInProof_3 Λ L) (ξ : Fin m → L) : Prop := PairThetaRatioTuple I ζ G.x (fun i => G.j (ξ i)) ∧ G.MatrixGeneralPositionCondition I G.j G.x
def subgroupInProof_3.K (G : subgroupInProof_3 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (submoduleMatrix_5 T) L :=
  IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true))
variable (Λ)
def subalgebraInProof_6 (P : ℕ) (x : Bool → MatrixMvPolynomialCondition D.n ℝ) (S : Fin m → ℂ) (w : ValuationSubring ℂ) : Bool → Prop
  | true => ∀ g, ValuationSubmonoidCondition Λ (fun j => Λ.U I.c₀ (x j)) w g → Λ.red g * v = v' * Λ.red g
  | false => ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (ξ : Fin m → L) (G : subgroupInProof_3 Λ L) (ev : IC (Set.range ξ) →+* ℂ),
      G.SubringLamCondition I ξ → G.MatrixGeneralPositionCondition I (val ev) x → (∀ i, val ev (ξ i) = S i) →
      (∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) → ∃ s : Finset (IC (Set.range ξ)),
        ∀ (τ : L ≃+* L) g, (∀ i, τ (ξ i) = ξ i) → (∀ a ∈ s, w.valuation (val ev (τ a - a)) < 1) →
          (∀ a, τ (G.U false a) = Λ.mapDomainEqDegree g (G.U false) a) → subgroupEquiv_3 Λ v g
structure CardSubMembershipCondition (ζ : ℂ) (x : Bool → MatrixMvPolynomialCondition D.n ℝ) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : subringInProof_12 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ModelInProof S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, submoduleInProof_10 Q X (2 ^ X) ∧ T 0 = ξ I.z * aeval ξ Q
  loc : PairThetaRatioTuple I ζ x S
  ty : Is I X ξ
end
def SubalgebraSubIffCondition (C : D.BaseBaseIsAlgebraicYData) : Prop := ∃ c : ℕ, ∀ y k η, C.subalgebraInProof k y → C.DerivationMvPolynomialCondition k y η →
  ∃ N, D.EncArrTopEncData y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def CanonicalHeightsImpl : Prop := SubmonoidEndCondition fun D C ζ => ∀ m n, SubalgebraSubIffCondition C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : CardZModCondition C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), CardSubMembershipCondition I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N₀ v → N₀ ≤ 2 ^ X →
  MatrixDerivationCondition D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (mulIdentity : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < mulIdentity ∧ mulIdentity ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : Ls C ζ m₀ l Y), l.Prime → ¬ l ∣ mulIdentity → 2 ≤ Y →
    ∃ (G : subgroupInProof_3 Λ L) (evalEqZero_5 : subringInProof_12 T →+* ℂ) (O : ValuationSubring L), CardSubMembershipCondition I ζ x S X Z T ξ evalEqZero_5 N ∧ G.SubringLamCondition I ξ ∧ G.MatrixGeneralPositionCondition I (val evalEqZero_5) x ∧
      SubmoduleLiftCondition T (G.K T ξ) (T 0 * aeval T J) ∧ SiegelModularVarieties.IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, ValuationSubmonoidCondition Λ G.U (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[submoduleMatrix_5 T] L), B.card * K ≤ c * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) ∧ IsSaturatedImpl O B ∧
        ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ I.z)) < 1 → ConjugateOrCentralizeCase Λ (fractionRingAlgebraMap l v) v' ξ G.U (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 O σ) I.t → finrankBound (G.K T ξ) σ ∈ B
def PrimeValuationCondition (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → MatrixMvPolynomialCondition D.n ℝ) {k : snocLast} (y : Fin m → k) (v : FlipCondition D.n ℤ) (𝒬 : Finset ℕ)
    (w : ℕ → ValuationSubring k) : Prop :=
  (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧ (w p).valuation (y I.z) < 1) ∧
  ∀ l Y (Λ : Ls C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ (N₁ : ℕ) (v' : _), 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ p ∈ 𝒬, ¬ p ∣ N₁ →
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w p → subalgebraInProof_6 I Λ (fractionRingAlgebraMap l v) v' P x (fun i => y i) O I.t
def SubringNumberFieldCondition : Prop := SubmonoidEndCondition fun D C ζ => ∀ m₀ m c₁, SubalgebraSubIffCondition C → CanonicalHeightsCondition_2 C ζ m₀ → ∃ c : ℕ, ∀ (I : CardZModCondition C m) x (k : snocLast) [NumberField k]
  (y : Fin m → k) U (N P : ℕ) v 𝒬 w, PairThetaRatioTuple I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N v →
  2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P → PrimeValuationCondition I ζ m₀ c₁ P x y v 𝒬 w →
  MatrixDerivationCondition D (x false) (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
end PureShimura.H
