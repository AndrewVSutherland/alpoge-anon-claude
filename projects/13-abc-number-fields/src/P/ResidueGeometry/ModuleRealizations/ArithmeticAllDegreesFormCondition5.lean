import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition2
import P.AbcPolynomialMethod.WittExtensionAxioms.NeZeroPowNeZero
import P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver
import P.ResidueGeometry.PrimeErrorTerms.Exact
import P.ResidueGeometry.PrimeErrorTerms.BackLine
import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime]

def subfieldInProof_7 (D : ℕ) (t : PrimeFieldClosure p) : PrimeFieldClosure p := (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm t
def adjoinRoot (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : (PrimeFieldClosure p)ˣ :=
  Units.map (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm.toMonoidHom t

def AtTopCondition_2 (p : ℕ) {L : Type} [CompleteRankLattice L] (x : ℕ → L2Filtration L) (y : L2Filtration L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, CondSuccCondition (x D) y (c / (p : ℝ) ^ D)

abbrev IsUnitRealZMODConditionCarrier (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ WittVectorSubfieldCarrier p
def IsUnitRealZMODConditionCarrier.IsUnitRealZMODConditionCondition (v : IsUnitRealZMODConditionCarrier p) : Prop := ∃ l, IsUnit (v l)
def IsUnitRealZMODConditionCarrier.RealZMODCondition (n : ℕ) (v v' : IsUnitRealZMODConditionCarrier p) : Prop := ∀ l, (p : WittVectorSubfieldCarrier p) ^ n ∣ v l - v' l
def mvPolynomialInProof_30 {m : ℕ} (a : VectorModPow p m) : IsUnitRealZMODConditionCarrier p := a.mapRange (fun x => (x.val : WittVectorSubfieldCarrier p)) (by simp)
def sumMvPolynomial {m : ℕ} (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) : IsUnitRealZMODConditionCarrier p :=
  v.sum fun l x => x • mvPolynomialInProof_30 (g.1 (basisVec l))
def wittVectorTeichmuller {m : ℕ} (u : List (VectorModPow p m × PrimeFieldClosure p)) : IsUnitRealZMODConditionCarrier p :=
  (u.map fun l => WittVector.teichmuller p l.2 • mvPolynomialInProof_30 l.1).sum
def submoduleSubfieldSubfield {m : ℕ} (D : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) : List (VectorModPow p m × PrimeFieldClosure p) :=
  u.map fun l => (l.1, subfieldInProof_7 D l.2)

section Abstract
variable {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

def SubmoduleSubfieldSubfieldCondition_2 : Prop := ∀ u u' : List (VectorModPow p m × PrimeFieldClosure p), (∀ l ∈ u, l.1 0 = 0) →
    (∀ l ∈ u', l.1 0 = 0) →
  (wittVectorTeichmuller u).RealZMODCondition (m + 1) (wittVectorTeichmuller u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, CondSuccCondition (X.finrankEqSubmodule D (submoduleSubfieldSubfield D u)) (X.finrankEqSubmodule D (submoduleSubfieldSubfield D u')) (c / (p : ℝ) ^ D)

def SubmoduleSubfieldSubfieldCondition_3 : Prop := ∀ u : List (VectorModPow p m × PrimeFieldClosure p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  CondSuccCondition (X.finrankEqSubmodule D (submoduleSubfieldSubfield D u)) (X.finrankEqSubmodule D' (submoduleSubfieldSubfield D' u)) (c / (p : ℝ) ^ D)

structure WordSubmoduleSubfieldSubfieldRule where
  pt : IsUnitRealZMODConditionCarrier p → Ω.F
  word : ∀ (u : List (VectorModPow p m × PrimeFieldClosure p)) w, (∀ l ∈ u, l.1 0 = 0) → (wittVectorTeichmuller u).RealZMODCondition (m + 1) w →
    AtTopCondition_2 p (fun D => X.finrankEqSubmodule D (submoduleSubfieldSubfield D u)) (pt w)
  move : ∀ (g : stableGLModPow p m) (w : IsUnitRealZMODConditionCarrier p), w 0 = 0 → g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (sumMvPolynomial g w)
  submoduleLeSum : ∀ a (t : (PrimeFieldClosure p)ˣ) (w : IsUnitRealZMODConditionCarrier p), a ≠ 0 → w 0 = 0 →
    AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * w a)))

structure LineRealZMODConditionIntRuleData extends WordSubmoduleSubfieldSubfieldRule X where
  line : IsUnitRealZMODConditionCarrier p → ℕ → Ω.F
  congr : ∀ (v v' : IsUnitRealZMODConditionCarrier p) j, v 0 = 0 → v' 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
      v.RealZMODCondition (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : VectorModPow p m) j, a 0 = 0 → SubgroupZModFinrankIdentityCondition a → j ≤ m + 1 → line (mvPolynomialInProof_30 a) j = X.ζ (isHomogeneousMemAlgebraMap a j)
  hSubmoduleSubfieldIdentity : ∀ (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) j, v 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
      g.1 (basisVec 0) = basisVec 0 →
    valuationStrictBound g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (sumMvPolynomial g v) j
  hJLeAdd : ∀ a (t : (PrimeFieldClosure p)ˣ) (v : IsUnitRealZMODConditionCarrier p) j, a ≠ 0 → v 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
    AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) j)
  swap : ∀ (g : stableGLModPow p m) (i : ℕ) (v : IsUnitRealZMODConditionCarrier p) j, v 0 = 0 → v i = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
    (∀ l, g.1 (basisVec l) = basisVec (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  overLine : ∀ (v : IsUnitRealZMODConditionCarrier p) j, v 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
      X.Over {N | FinrankIdentityCondition 1 0 N} (line v j)
  cNePow : ∀ (v : IsUnitRealZMODConditionCarrier p) j, v 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0)) =
        pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0))
end Abstract

def PrimeSubfieldCondition_6 (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}, SubfieldActSubgroupZModModulesData m Ω κ →
    Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ), p ≠ 2 → Q X

def PrimeSubfieldCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, CondSuccCondition (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, AtTopCondition_2 p x y) ∧
  (∀ y y', AtTopCondition_2 p x y → AtTopCondition_2 p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.mass = 1 → 0 ≤ c → CondSuccCondition y y' c → dist y y' ≤ c

def PrimeMatrixCondition_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A]
    [DecidableEq A]
  (Q : Matrix A A (WittVectorSubfieldCarrier p) → Prop), (∀ a b (c : ℤ), a ≠ b →
      Q (Matrix.transvection a b (c : WittVectorSubfieldCarrier p))) →
  (∀ a (t : (PrimeFieldClosure p)ˣ), Q (Matrix.diagonal
      (Function.update 1 a (WittVector.teichmuller p (t : PrimeFieldClosure p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : WittVectorSubfieldCarrier p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def PrimeMatrixCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A]
    [Fintype σ]
  (w : Matrix σ A (WittVectorSubfieldCarrier p)), OrthonormalCondition w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (WittVectorSubfieldCarrier p)),
      g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def ArithmeticAllDegreesFormCondition_15 : Prop := PrimeSubfieldCondition_2 → PrimeSubfieldCondition_6 fun X => SubmoduleSubfieldSubfieldCondition_2 X → SubmoduleSubfieldSubfieldCondition_3 X →
    Nonempty (WordSubmoduleSubfieldSubfieldRule X)
def ArithmeticAllDegreesFormCondition_17 : Prop := PrimeSubfieldCondition_2 → PrimeMatrixCondition_8 → PrimeMatrixCondition_7 →
  PrimeSubfieldCondition_6 fun X => Nonempty (WordSubmoduleSubfieldSubfieldRule X) → Nonempty (LineRealZMODConditionIntRuleData X)

section Rule
variable [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}

def matrixInProof_90 {A σ : Type} [DecidableEq A] (l : A) (t : (PrimeFieldClosure p)ˣ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    Matrix σ A (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : PrimeFieldClosure p) * w α k else w α k

def MatrixSubfieldCondition (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) {A : Type} [Fintype A] [DecidableEq A]
    (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (l : A) (N : MatrixZModCondition W.M) : Prop :=
  (∀ a, N.DifferentiableOnIccCondition (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (t : (PrimeFieldClosure p)ˣ),
      OrthonormalCondition w →
    AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (adjoinRoot D t)) • ξ Z w a) (ξ Z (matrixInProof_90 l t w) a)

structure BaseSubmoduleZModRuleData (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a,
      IsUniformLocal (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MixedSampleSpace → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
        IsUniformLocal (fun ω α => Z α ω) →
    IsUniformLocal (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → OrthonormalCondition w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : subgroupEquiv), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w w' : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ α l, (p : WittVectorSubfieldCarrier p) ^ n ∣ w α l - w' α l) → ξ Z w a =
        ξ Z w' a
  submoduleLeSum : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (l : A),
      IsUniformLocal (fun ω α => Z α ω) →
    ∃ N, MatrixSubfieldCondition ζ ξ Z l N
  indepFunGt : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → MixedSampleSpace → ZMod (p ^ n)),
    IsUniformLocal (fun ω α => Z α ω) → IsUniformLocal (fun ω α => Z' α ω) → ∃ V : B → MixedSampleSpace → ZMod (p ^ n),
      IsUniformLocal (fun ω α => Sum.elim Z V α ω) ∧ IsUniformLocal (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCondition ζ ξ (Sum.elim Z V) (.inr b) N ∧
          MatrixSubfieldCondition ζ ξ (Sum.elim Z' V) (.inr b) N
  mvPolynomialDvdAeval : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ZMod (p ^ n)),
    α ≠ γ → IsUniformLocal (fun ω α => E α ω) → (∀ k, subMembership (fun j => a (α, j)) (k + i) ≤
        subMembership (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def GamZModCondition (ξ : SubmoduleZModCarrier W (m + 1)) : Prop :=
  BaseSubmoduleZModRuleData (S.gramEqDet (gam U) (m + 1)) ξ ∧
      ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) ξ
        (Function.update (fun k => isHomogeneousIdentity ι (basisVec (i k) : VectorModPow p m)) l
            (isHomogeneousIdentity ι (∑ k, c k • basisVec (i k) : VectorModPow p m))) l N ∧
      N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (∑ k, c k • basisVec (i k) : VectorModPow p m)) ∧ N.totalDegreeIffEval =
          S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) (i l))

def LamGamCondition (ξ : SubmoduleZModCarrier W (m + 1)) : Prop :=
  GamZModCondition S U lam m ξ ∧ BaseSubmoduleZModBotData (S.gramEqDet (gam U) (m + 1)) ξ (weightInner p (gam U) (gam U))

def LamSubmoduleCondition_2 (ok : ∀ {A : Type}, (A → WittVectorSubfieldCarrier p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)),
      LamGamCondition S U lam m ξ →
    LamGamCondition S U lam o finiteIndexInProof → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittVectorSubfieldCarrier p)), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ok (w ()) →
      finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
               ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def DerivationMatrixPosValuationData {A : Type} (w : A → WittVectorSubfieldCarrier p) : Prop := ∃ (a b : A) (c : ℕ) (t : PrimeFieldClosure p), a ≠ b ∧ w a = 1 ∧
  w b = (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def PrimeNeZeroCondition_3 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}, PrimePowerFiltrationSystem D →
    Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) [W.IsDense] (D : PrimeDigitModel W) (S : PrimePowerFiltrationSystem D)
      (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam → Q S U lam m

def LamSubfieldCondition : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
      (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)
    (Λ : LineRealZMODConditionIntRuleData X) (h : subgroupEquiv) (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (j : ℕ),
    (∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam ι N) → v 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
        g.1 (basisVec 0) = basisVec 0 →
    valuationStrictBound g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → moveVar h (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) = isHomogeneousIdentity ι (g.1 (basisVec l))) →
    h • isHomogeneousInProof hφ (Λ.line v j) = isHomogeneousInProof hφ (Λ.line (sumMvPolynomial g v) j)

def LamCondition_4 : Prop := PrimeSubfieldCondition_2 → LamSubfieldCondition →
    (PrimeSubfieldCondition_6 fun X => Nonempty (LineRealZMODConditionIntRuleData X)) →
  PrimeNeZeroCondition_3 fun S U lam m => ∃ ξ, GamZModCondition S U lam m ξ

def PrimeNeZeroCondition_5 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}, BotStepLinesCases W n →
    SubmoduleZModCarrier W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n)
      (κ : ℝ), 0 < n → p ≠ 2 →
    ValuationSubringMvPolynomial ζ κ → BaseSubmoduleZModRuleData ζ ξ → Q ζ ξ κ

def LamCondition_3 : Prop := PrimeMatrixCondition_8 → PrimeMatrixCondition_7 → PrimeNeZeroCondition_5 fun _ ξ _ =>
    SubmoduleZModCondition_4 ξ
def LamCondition_2 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun ζ ξ κ => SubmoduleZModCondition_4 ξ → BaseSubmoduleZModBotData ζ ξ κ
def LamCondition_9 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ → ∀ κ₁ l,
    SubmoduleZModSmulOnePointData ζ κ κ₁ l → SubmoduleZModCondition_21 ξ l
def LamCondition_8 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_3 fun S U lam m => LamSubmoduleCondition_2 S U lam m DerivationMatrixPosValuationData
def LamGamCondition_4 : Prop := PrimeNeZeroCondition_3 fun S U lam m => LamSubmoduleCondition_2 S U lam m DerivationMatrixPosValuationData →
    LamSubmoduleCondition_2 S U lam m fun _ => True
def LamGamCondition_2 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ _ _ S U lam m =>
    (∀ o, ∃ finiteIndexInProof, LamGamCondition S U lam o finiteIndexInProof) →
  (LamSubmoduleCondition_2 S U lam m fun _ => True) → ∀ ξ, LamGamCondition S U lam m ξ →
    SubmoduleZModCondition_8 (S.gramEqDet (gam U) (m + 1)) ξ (weightInner p (gam U) (gam U))
def PrimeNeZeroCondition_28 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun ζ ξ κ => SubmoduleZModCondition_4 ξ → BaseSubmoduleZModBotData ζ ξ κ →
    SubmoduleZModCondition_8 ζ ξ κ →
  SubmoduleZModCondition_15 ξ κ
def PrimeNeZeroCondition_50 : Prop := PrimeNeZeroCondition_5 fun ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_15 ξ κ → SubmoduleZModCondition_25 ξ κ
def PrimeNeZeroCondition_63 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (c : Core W) (n : ℕ)
    (ζ : BotStepLinesCases c.W' n)
  (ξ : SubmoduleZModCarrier c.W' n) (κ : ℝ), (BaseSubmoduleZModRuleData ζ ξ → BaseSubmoduleZModRuleData (backInProof c ζ) fun Z w a =>
      c.evalEqZero_2 (ξ Z w a)) ∧
    (SubmoduleZModCondition_8 ζ ξ κ → SubmoduleZModCondition_8 (backInProof c ζ) (fun Z w a => c.evalEqZero_2 (ξ Z w a)) κ)
def PrimeNeZeroCondition_72 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (c : Core W)
    (D : PrimeDigitModel c.W') (S : PrimePowerFiltrationSystem D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ windowRange p → SubringLamCondition p (gam U) lam →
    ∃ ξ, ModFibreTransportBotData (backInProof c (S.gramEqDet (gam U) (m + 1))) ξ (weightInner p (gam U) (gam U)) lam
def ArithmeticAllDegreesFormCondition_71 : Prop := PrimeNeZeroCondition_72 → PrimeNeZeroCondition_68

theorem lamOdd_2 (lim : PrimeSubfieldCondition_2) (uniformMordellCountSharpEqRoot : PrimeMatrixCondition_8) (frame : PrimeMatrixCondition_7)
    (congr : PrimeSubfieldCondition_6 fun X => SubmoduleSubfieldSubfieldCondition_2 X) (rangeBound_2 : PrimeSubfieldCondition_6 fun X => SubmoduleSubfieldSubfieldCondition_3 X)
    (orbit : ArithmeticAllDegreesFormCondition_15)
    (line : ArithmeticAllDegreesFormCondition_17) (supportEqAlgebraMap : LamSubfieldCondition) (rule : LamCondition_4) (transport : LamCondition_3)
    (bGt : LamCondition_2)
    (modulus : LamCondition_9) (leaf : LamCondition_8) (cardIffValuationIdentity : LamGamCondition_4) (action : LamGamCondition_2)
    (aevalEqAlgebraMap : PrimeNeZeroCondition_28)
    (fibre : PrimeNeZeroCondition_50) (inc : PrimeNeZeroCondition_63) : PrimeNeZeroCondition_72 := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.seven_le; omega
  have lines : PrimeSubfieldCondition_6 fun X => Nonempty (LineRealZMODConditionIntRuleData X) := fun p _ m Ω κ X h =>
    line lim uniformMordellCountSharpEqRoot frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h)
        (rangeBound_2 p m Ω κ X h))
  have full : ∀ o, ∃ ξ, LamGamCondition S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim supportEqAlgebraMap lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, bGt lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1
        (transport uniformMordellCountSharpEqRoot frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : SubmoduleZModCondition_8 (S.gramEqDet (gam U) (m + 1)) ξ (weightInner p (gam U) (gam U)) :=
    action p c.W' D S U lam m hU hI ok full
      (cardIffValuationIdentity p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).evalEqZero_2 c
  have rule' := (inc p W c _ _ ξ (weightInner p (gam U) (gam U))).1 hξ.1.1
  have act' : SubmoduleZModCondition_8 _ (fun Z w a => c.evalEqZero_2 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : SubmoduleZModCondition_4 fun Z w a => c.evalEqZero_2 (ξ Z w a) :=
      transport uniformMordellCountSharpEqRoot frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := bGt lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have isUnitComap : SubmoduleZModCondition_15 (fun Z w a => c.evalEqZero_2 (ξ Z w a)) _ :=
      aevalEqAlgebraMap lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _
      (smulGram c (S.lamInProof_3 ok.pf ok.le)), isUnitComap,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr isUnitComap, tr, act'⟩

end Arithmetic.AllDegreesForm
