import P.AbcPolynomialMethod.AtomRules.FoundationsLemmas
import P.AbcPolynomialMethod.AtomRules.ComputableArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

def ArithmeticCondition_266 (F : ℕ → ℕ) : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), T.ArithmeticBoundConditionCondition → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → ArithmeticPrimeCondition T s m (F m) J
def ArithmeticConditionArithmetic : Prop := ∀ F : ℕ → ℕ, ArithmeticCondition_266 F → Arithmetic.E.ConstantMCondition F

def ArithmeticOrderReductionHypotheses_7 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), OrderReductionHypotheses T s m → ∀ (b : Bool) (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)),
  subalgebraMvPolynomial_2 (up T s b x) ≤ 7 * m ^ 2 * subalgebraMvPolynomial_2 x
def ArithmeticRulesCondition_3 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData), T.ArithmeticBoundConditionCondition → ∀ r ∈ T.rules,
  subalgebraMvPolynomial_2 (r.K T.o) = 1 + (r.pl.map fun f => subalgebraMvPolynomial_2 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.ForAllDataInProof (fun a => a.SubringLamCondition T.k ∧ a.subalgebraInProof T.small) ∧
    (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SubringLamCondition T.k

def ArithmeticOrderReductionHypotheses_5 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), OrderReductionHypotheses T s m →
  (G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.DistCondition T a) ∧
  (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.DistCondition T a)
def ArithmeticOrderReductionHypotheses_4 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), OrderReductionHypotheses T s m → ∀ x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V),
  x.ForAllDataInProof (fun a => a.SubringLamCondition T.k ∧ a.subalgebraInProof T.small) → (up T s false x).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T none a)
def ArithmeticOrderReductionHypotheses_6 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), OrderReductionHypotheses T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (Arithmetic.IhCases.t z U θ : Arithmetic.IhCases T.ι T.V).SubringLamCondition T.k →
  (up T s true (.atom (.t z U θ))).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T (some z) a)
def ArithmeticLatticeCondition_3 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏] (val : RelativeInequalityAt T → 𝔏) (b : Bool)
  (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)), (up T s b x).eval val ≤ (G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).eval val
def ArithmeticLatticeCondition : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏] (val : RelativeInequalityAt T → 𝔏) (β : G.FamElimInrDepNilData T.dep),
  (G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def ArithmeticLatticeCondition_2 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏] (val : RelativeInequalityAt T → 𝔏) (r : Arithmetic.SubmoduleAtomRulesData T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def ArithmeticRelativeInequalityAt : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeInequalityAtArithmeticData T s m dp w ε) (v : Option T.V) (x : submoduleInProof_6 (RelativeInequalityAt T)), x.ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T v a) → subalgebraMvPolynomial_2 x ≤ w →
  -((3 * (subalgebraMvPolynomial_2 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def ArithmeticRelativeInequalityAt_2 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeInequalityAtArithmeticData T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : submoduleInProof_6 (RelativeInequalityAt T)),
  x.ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T v a) → x'.ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T v a) → subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def ArithmeticCondition_169 : Prop := ArithmeticRelativeInequalityAt → ArithmeticRelativeInequalityAt_2

def ArithmeticOrderReductionHypotheses_11 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeInequalityAtArithmeticData T s m dp w ε), OrderReductionHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixImpl r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def ArithmeticOrderReductionHypotheses_8 : Prop := ArithmeticRelativeInequalityAt_2 → ArithmeticOrderReductionHypotheses_5 → ArithmeticOrderReductionHypotheses_6 → ArithmeticOrderReductionHypotheses_4 → ArithmeticOrderReductionHypotheses_7 → ArithmeticRulesCondition_3 → ArithmeticRulesCondition → ArithmeticOrderReductionHypotheses_11
def ArithmeticOrderReductionHypotheses_10 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeInequalityAtArithmeticData T s m dp w ε), OrderReductionHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixImpl r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) +
      RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def ArithmeticOrderReductionHypotheses_9 : Prop := ArithmeticRelativeInequalityAt_2 → ArithmeticOrderReductionHypotheses_11 → ArithmeticOrderReductionHypotheses_4 → ArithmeticOrderReductionHypotheses_6 → ArithmeticOrderReductionHypotheses_7 → ArithmeticRulesCondition_3 → ArithmeticRulesCondition → ArithmeticLatticeCondition_2 → ArithmeticOrderReductionHypotheses_10
def ArithmeticOrderReductionHypotheses : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeInequalityAtArithmeticData T s m dp w ε), OrderReductionHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) +
      RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def ArithmeticCondition_189 : Prop := ArithmeticOrderReductionHypotheses_10 → ArithmeticRelativeInequalityAt → ArithmeticOrderReductionHypotheses_4 → ArithmeticOrderReductionHypotheses_6 → ArithmeticOrderReductionHypotheses_7 → ArithmeticLatticeCondition_3 → ArithmeticLatticeCondition → ArithmeticRulesCondition_3 → ArithmeticRulesCondition → ArithmeticLatticeCondition_2 → ArithmeticOrderReductionHypotheses

def ArithmeticPrimeCondition_2 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p)
  (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ) (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)),
  G.subInProof_4 s ζ E σ y' x =
    ((up T s b x).map (G.DepTightData.map fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.prodGt_2 ζ E σ)
def ArithmeticZModCondition : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.ArithmeticBoundConditionCondition → Arithmetic.E.AdmLogSmallRulesData T Q J q y e →
  (∀ v, Arithmetic.E.ZMODCondition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def ArithmeticOrderReductionHypotheses_2 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), OrderReductionHypotheses T s m →
  (∀ x ∈ uniformMordellCountSharpEqRoot T s, x.ForAllDataInProof (RelativeInequalityAt.SubringLamCondition T m) ∧ subalgebraMvPolynomial_2 x ≤ 35 * m ^ 3) ∧ ((uniformMordellCountSharpEqRoot T s).map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ uniformMordellCountSharpEqRoot T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ uniformMordellCountSharpEqRoot T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ uniformMordellCountSharpEqRoot T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ uniformMordellCountSharpEqRoot T s
def ArithmeticCondition_146 : Prop := ArithmeticOrderReductionHypotheses_7 → ArithmeticOrderReductionHypotheses_4 → ArithmeticOrderReductionHypotheses_6 → ArithmeticRulesCondition_3 → ArithmeticRulesCondition → ArithmeticOrderReductionHypotheses_2

def LatticeRelCondition : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [RealValuedLattice L₁] [Lattice L₂] [RealValuedLattice L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |RealValuedLattice.val a - RealValuedLattice.val a'| ≤ α → |RealValuedLattice.val (a ⊓ b) - RealValuedLattice.val (a' ⊓ b')| ≤ β →
  |RealValuedLattice.rel a b - RealValuedLattice.rel a' b'| ≤ α + β
def ArithmeticOrderReductionHypotheses_3 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeInequalityAtArithmeticData T s m dp w ε), OrderReductionHypotheses T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ)
    (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.DepForAllDataCondition_2 T (uniformMordellCountSharpEqRoot T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) -
      RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def SumCondition_4 : Prop := ArithmeticPrimeCondition_2 → ArithmeticOrderReductionHypotheses_2 → LatticeRelCondition → ArithmeticOrderReductionHypotheses_3
def SumCondition_3 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def ArithmeticCondition_174 : Prop := ∀ (k m : ℕ) (C γ spanToList : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * spanToList → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / spanToList +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end Arithmetic.E.AtomRulesTheory
