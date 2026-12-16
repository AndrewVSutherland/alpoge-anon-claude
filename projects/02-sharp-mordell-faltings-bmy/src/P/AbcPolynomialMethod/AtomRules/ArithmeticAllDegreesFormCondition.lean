import P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import P.AbcPolynomialMethod.AtomRules.RelativeInequalityAt
import P.ResidueGeometry.PrimeErrorTerms.ContainsSpecialLinearIdentity
import P.AbcPolynomialMethod.WittExtensionAxioms.LamCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} (ξ : SubmoduleZModCarrier W n) (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : G.matrixInProof_2 dep → A → WittVectorSubfieldCarrier p) (σ : ℝ)
def subInProof_29 (x : G.DepTightData dep (ι → WittVectorSubfieldCarrier p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.finrankIdentity dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def subInProof_57 (s : UltrafilterTendstoAtTopRepData) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p) (x : submoduleInProof_6 (IhCases ι V)) : W.M.Sub Unit :=
  (x.accCard fun a => G.UltrafilterTendstoAtTopRepData.S dep s (G.pointInProof y a)).eval (subInProof_29 ξ Z w σ)
def relDep_2 (s : UltrafilterTendstoAtTopRepData) : ℝ :=
  RealValuedLattice.rel ((G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ Z w σ))
    ((G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ Z w σ))
end Values

def DepCardCondition_3 (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UltrafilterTendstoAtTopRepData, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : G.matrixInProof_2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
      (y : V → ι → WittVectorSubfieldCarrier p), ModFibreTransportBotData ζ ξ (σ ^ 2) l → IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * relDep_2 ξ Z w σ s ∧ ∀ x x' : submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (IhCases.SubringLamCondition k) → x'.ForAllDataInProof (IhCases.SubringLamCondition k) →
        subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ k →
        |RealValuedLattice.rel (subInProof_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subInProof_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmoduleSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s

def NormFinrankPrimeCondition (F : Type) [Field F] [NumberField F] (T : FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → normFinrank M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallMachineData T Q J q M y e →
    ∃ L : RelativeInequalityAtArithmeticData T s m (fun v l => normFinrank (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W T.n) (ξ : SubmoduleZModCarrier W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* WittVectorSubfieldCarrier p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → MixedSampleSpace → ZMod (p ^ T.n))
        (w : G.matrixInProof_2 T.dep → A → WittVectorSubfieldCarrier p), p ≠ q ∧ IsUnit (τ M) ∧ ModFibreTransportBotData ζ ξ (σ ^ 2) l ∧ IsUniformLocal (fun ω α => Z α ω) ∧
        OrthonormalCondition (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → WittVectorSubfieldCarrier p, (∀ v l, (q : WittVectorSubfieldCarrier p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ uniformMordellCountSharpEqRoot T s, |RealValuedLattice.val (x.eval L.val) -
            RealValuedLattice.val ((x.map (G.DepTightData.map fun v : Pt T => y' v.1)).eval (subInProof_29 ξ Z w σ))| ≤
              subalgebraMvPolynomial_2 x * (1 / (1200 * (m : ℝ) ^ 6))

def NumberFieldOrderReductionCondition_8 (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (J : ℝ), OrderReductionHypotheses T s m → RulesCondition T →
    sizeMvPolynomial (P m) F ≤ J → NormFinrankPrimeCondition F T s m (P m) J

def AbcStatementRelativeInequalityAt_3 : Prop := ∀ D P : ℕ → ℕ, DepCardCondition_3 D → NumberFieldOrderReductionCondition_8 P → NumberFieldRulesConditionCondition (constantM D P)

open Classical in
def PrimeNeZeroCondition_61 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResidueGeometry.hiEnd η l ≤ ResidueGeometry.lo η l') → 7 ≤ p →
    ∃ 𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ, (𝒥.SubmoduleZModCondition_2 ∧ LamCondition_5 𝒥) ∧ ∀ l : Λ, ∃ S : ResidueGeometry.LamDenseIsDenseLamData W n l η,
      E.DenseGeometryEstimates.CoeffConditionCondition_2 S ∧ ∀ (j : Fin n) E, IsUniformLocal E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero_2 (S.T.G (j + 1) E)

def MaxLogCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.WidthExponentTheory.maxInProof_5 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : PrimesPminLogPminData d n, PowBoundAddBoundLamSqLeData S (E.WidthExponentTheory.maxInProof_5 n) J t ∧ ContainsSpecialLinearImpl n (E.WidthExponentTheory.maxInProof_5 n) (E.WidthExponentTheory.maxInProof_5 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, SubmoduleZModCarrier (p := P) (A.res P) n, ∀ P ∈ S.W, ModFibreTransportBotData (S.ζ' P) (ξ P) S.κ' S.lam

def ArithmeticAllDegreesFormCondition_78 : Prop := PrimeNeZeroCondition_61 → MaxLogCondition_3

end Arithmetic.AllDegreesForm
