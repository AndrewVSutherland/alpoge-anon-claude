import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR
import P.SiegelThetaBounds.IntegralClosureBounds.BinaryPolynomial
import P.SiegelThetaBounds.ThetaCharacteristics.ValuationEven
import P.SiegelModularVarieties.AnalyticDiscs.KroneckerMapFinSumFinEquiv
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def MvPolynomialSubringCondition (a : LtImpl g) (c : toLexInProof g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def CardSubalgebraCondition (T : Finset (toLexInProof g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : LtImpl g, ∃ c ∈ T, MvPolynomialSubringCondition a c
def SubalgebraSubIffCondition (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : Pt g) k η, subalgebraInProof M k τ → DerivationMvPolynomialCondition M k τ η →
  ∃ N, MumfordTateBounds.EncArrTopEncData τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def subringInProof (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, MatrixZModCondition g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ CardSubalgebraCondition T) ∧ FromBlocksMetricCondition g M ∧ SubalgebraSubIffCondition g M
structure CardZModCondition (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : toLexInProof g M → Fin m)
abbrev PrimrecPrimrecRelCondition (g M : ℕ) := (Finset (toLexInProof g M) × toLexInProof g M) ⊕ (Finset (toLexInProof g M) × (toLexInProof g M → ℕ) × toLexInProof g M)
def Is {F : Type} [CommRing F] (I : CardZModCondition g M m) (X : ℕ) (ξ : Fin m → F) : PrimrecPrimrecRelCondition g M → Prop
  | .inl (T, c₁) => CardSubalgebraCondition T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, CardSubalgebraCondition T ∧ Disjoint T Z) ∧ ∃ b : LtImpl g, ∀ c, MvPolynomialSubringCondition b c → c ∈ Z ∨ 0 < a c
def PairThetaRatioTuple (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (τ τ' : Pt g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ pNeEval g ∧ τ' ∈ pNeEval g ∧ spanBound M τ c₀ ≠ 0 ∧ spanBound M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = matrixIdentity_3 M c₀ τ c ∧ ξ (I.u' c) = matrixIdentity_3 M c₀ τ' c
def detNeAlgebraMap (l : ℕ) (c₀ : toLexInProof g M) (τ : Pt g) (a : LtImpl g) : ℂ := submoduleInProof_74 (2 * l) τ a / spanBound M τ c₀
def submonoidInProof_3 (N : ℕ) (a : matrixSymplecticGroup g ℤ) : Prop := CoreCondition N a 1 ∨ CoreCondition N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : DerivationConstLinOrdCases g ℤ) (ω z : F) (U U' : LtImpl g → F) (O : ValuationSubring F)
def ValuationSubmonoidCondition (a : matrixSymplecticGroup g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def SubmonoidSubmoduleCondition : Prop := ∃ γ : submoduleAddSubmonoid g, submonoidInProof_3 32 γ.1 ∧ ValuationSubmonoidCondition ω U U' O γ.1
def idealInProof_8 (N : matrixSymplecticGroup g ℤ) : Prop := Dv l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ Dv l (kroneckerMapCast N * v - v * kroneckerMapCast N)
def submoduleInProof_25 (a η : LtImpl g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def AevalIdentitySubmoduleSystem (N : matrixSymplecticGroup g ℤ) (s : ℤ) (a : LtImpl g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * aevalIdentity_2 (N *ᵥ a) a) = D * l * b
def ThetaSymplecticWitness : PrimrecPrimrecRelCondition g M → Prop
  | .inl _ => ∃ γ : submoduleAddSubmonoid g, submonoidInProof_3 32 γ.1 ∧ ValuationSubmonoidCondition ω U U' O γ.1 ∧ Dv l (kroneckerMapCast_2 γ * v - v' * kroneckerMapCast_2 γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ idealInProof_8 l v N ∧ ∀ a, ∃ η D k, submoduleInProof_25 l z U O a η D k ∧ AevalIdentitySubmoduleSystem l N s a D k
def subalgebraInProof_6 : PrimrecPrimrecRelCondition g M → Prop
  | .inl _ => ∀ γ : submoduleAddSubmonoid g, submonoidInProof_3 32 γ.1 → ValuationSubmonoidCondition ω U U' O γ.1 → Dv l (kroneckerMapCast_2 γ * v - v' * kroneckerMapCast_2 γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ idealInProof_8 l v N ∧ ∀ a η D k, submoduleInProof_25 l z U O a η D k → AevalIdentitySubmoduleSystem l N s a D k
end
def IsAlgebraicValuationCondition (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure GeneralPositionImpl (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : LtImpl g → L)
  j : L →+* ℂ
  (τ τ' : Pt g)
structure GeneralPositionImpl.SubringLamCondition (G : GeneralPositionImpl g L) (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : PairThetaRatioTuple I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = matrixInProof_49 (2 * l) k
  sys : ∀ a, G.j (G.U a) = detNeAlgebraMap l c₀ G.τ a ∧ G.j (G.U' a) = detNeAlgebraMap l c₀ G.τ' a
def GeneralPositionImpl.MatrixGeneralPositionCondition (G : GeneralPositionImpl g L) (c₀ : toLexInProof g M) (l : ℕ) (φ : L → ℂ) (τ τ' : Pt g) : Prop :=
  (∀ k, φ (G.ζ k) = matrixInProof_49 (2 * l) k) ∧ ∀ a, φ (G.U a) = detNeAlgebraMap l c₀ τ a ∧ φ (G.U' a) = detNeAlgebraMap l c₀ τ' a
def GeneralPositionImpl.K (G : GeneralPositionImpl g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (submoduleMatrix_5 T) L :=
  IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def finrankBound {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def natDegreeNeEval_2 {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def SubringValuationCondition (T : Fin (n + 1) → L) (E : IntermediateField (submoduleMatrix_5 T) L) (ev : subringInProof_12 T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ subringInProof_15 T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure CardSubMembershipCondition (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (t : PrimrecPrimrecRelCondition g M) (τ τ' : Pt g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : subringInProof_12 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ModelInProof S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, IntegralClosureBounds.submoduleInProof_10 Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : PairThetaRatioTuple I c₀ τ τ' S
  ty : Is I X ξ t
def padicIntDistinct (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def mvPolynomialInProof_26 (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev submoduleInProof_26 (g n m : ℕ) := inrIdentitySubmodule (g + g) (Option (Fin n)) (Fin m)
def linearIndependentIff (q : ZModTailDistSigData (g + g) (Fin m)) : Pt g := sym (symSubmatrix false q.1)
def spanIff (q : ZModTailDistSigData (g + g) (Fin m)) : Pt g := sym (symSubmatrix true q.1)
structure MvPolynomialSubmoduleSubgroupData (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (submoduleInProof_26 g n m)) (Γ : Subgroup (submoduleAddSubmonoid (g + g)))
    (ρ : Bool → Γ →* submoduleAddSubmonoid g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : CardNatAbsCondition Y (mvPolynomialInProof_26 J)
  deg : J.totalDegree ≤ Y
  evalEqFderiv : MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ SequenceOfBlowupsCondition.submoduleInProof_11 (g + g)
  zMod_5 : ∀ γ : Γ, ∀ p ∈ S, linearIndependentIff (SequenceOfBlowupsCondition.inrIdentity γ.1 p.2) = arithmeticActionImpl (ρ false γ).1 (linearIndependentIff p.2) ∧
    spanIff (SequenceOfBlowupsCondition.inrIdentity γ.1 p.2) = arithmeticActionImpl (ρ true γ).1 (spanIff p.2)
  conn : IsConnected S
  detEqFromCols : FamElimInrDepNilData S Γ ρ
  four : ∀ γ ∈ Γ, CoreCondition 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ adjoinLeSubmodule g M ∧ CoreCondition 4 (ρ j γ).1 1
  valuationInProof_11 : CardInrIdentityCondition Y S Γ
  pts : ∀ p ∈ S, PairThetaRatioTuple I c₀ (linearIndependentIff p.2) (spanIff p.2) p.2.2 ∧ ∃ φ : subringInProof_12 T →+* ℂ,
    p.1 = padicIntDistinct (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[submoduleMatrix_5 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ subringInProof_12 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * mvPolynomialInProof_8 T J) ^ k
end

def NumberFieldSubalgebraCondition_3 : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ 𝒯, MatrixZModCondition g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ CardSubalgebraCondition T
def NumberFieldSubalgebraCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ A B : ℕ, ∀ (τ : Pt g) (k : snocLast) [NumberField k] (c₀ : toLexInProof g M) (y : toLexInProof g M → k),
  subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = matrixIdentity_3 M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def SubringNumberFieldCondition_3 : Prop := ∀ g M, subringInProof g M → ∃ c : ℕ, ∀ (τ : Pt g) (k : snocLast) [NumberField k] (c₀ : toLexInProof g M) (y : toLexInProof g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = matrixIdentity_3 M c₀ τ c) →
  LieValuationPrimesCondition_3 𝔥 τ → MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ IsAlgebraicValuationCondition O σ ∧ ∃ c, σ (y c) ≠ y c) →
  MatrixDerivationCondition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def SubringNumberFieldCondition : Prop := ∀ g M m, subringInProof g M → ∃ c : ℕ, ∀ (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (t : PrimrecPrimrecRelCondition g M) (τ τ' : Pt g)
  (k : snocLast) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : DerivationConstLinOrdCases g ℤ) (v' : ℕ → DerivationConstLinOrdCases g ℤ) (𝒬 : Finset ℕ),
  PairThetaRatioTuple I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → subalgebraInProof_6 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (detNeAlgebraMap l c₀ τ) (detNeAlgebraMap l c₀ τ') O t) →
  MatrixDerivationCondition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def CanonicalHeightsImpl : Prop := ∀ g M m n, subringInProof g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : CardZModCondition g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  MatrixDerivationCondition τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (mulIdentity : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < mulIdentity ∧ mulIdentity ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → X ^ c < l →
    ∃ (G : GeneralPositionImpl g L) (evalEqZero_5 : subringInProof_12 T →+* ℂ) (O : ValuationSubring L), CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ evalEqZero_5 N ∧
      G.SubringLamCondition I c₀ l ξ ∧ G.MatrixGeneralPositionCondition c₀ l (val evalEqZero_5) τ τ' ∧ SubmoduleLiftCondition T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ I.z)) < 1 → SubmonoidSubmoduleCondition (ξ I.ζ) G.U G.U' (natDegreeNeEval_2 O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[submoduleMatrix_5 T] L), B.card * K ≤ c * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) ∧ IsSaturatedImpl O B ∧
        ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ I.z)) < 1 →
          ThetaSymplecticWitness l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (natDegreeNeEval_2 O σ) t → finrankBound (G.K T ξ) σ ∈ B
end SiegelModularVarieties.GaloisOrbitLemmas
