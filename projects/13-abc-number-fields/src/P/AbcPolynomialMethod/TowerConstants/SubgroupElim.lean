import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

class CardNatAbsCondition where
  sz : ℕ → ℕ
  factorialBound : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  normLePow : ℕ → ℕ → ℕ → ℕ
  powBoundInProof_92 : ∀ d n M, normLePow d n M ≤ arithmeticConstantTuple_2 d n M

variable [CardNatAbsCondition]

abbrev CardZModCondition (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (CardNatAbsCondition.sz k)) × (Fin s → Fin (k * k * CardNatAbsCondition.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def resultantIffRoots (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := CardNatAbsCondition.normLePow (Fintype.card ι) n (intermediateFieldInProof_7 k s)
def traceEnd_2 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (resultantIffRoots ι n s k + 1)) (m : ι) :
    Fin (traceEnd ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (CardNatAbsCondition.powBoundInProof_92 _ _ _))

section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure toAffinePoint_2 : Prop where
  le : s ≤ k
  pos : 0 < intermediateFieldInProof_2 k s
  count : arithmeticConstantTuple k s s / CardNatAbsCondition.sz k < (intermediateFieldInProof_2 k s / 2) ^ Fintype.card (elimInr (subgroupInProof_11 ι κ φ n s))
  theta : 3 ≤ intermediateFieldInProof_2 k s * CardNatAbsCondition.sz k
  normLePow : resultantIffRoots ι n s k < CardNatAbsCondition.sz k
  log : (k + 1 : ℝ) * Real.log ((gBImpl (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
      eCImpl k / k * CardNatAbsCondition.sz k
  uniformMordellCountSharpEqRoot : (k + 2) ^ s * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4) ≤ CardNatAbsCondition.sz k

variable {ι κ φ s k}
def maxSubgroup (x : CardZModCondition ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (CardNatAbsCondition.sz k : ℝ≥0)
def subgroupInProof_14 (x : CardZModCondition ι φ s k) : subgroupInProof ι κ φ s → ℝ≥0
  | .inl l => maxSubgroup x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxSubgroup x l
  | _ => 1
def subEvalIdentity (x : CardZModCondition ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (CardNatAbsCondition.sz k : ℝ)

variable (κ)
open Classical in
def singleIdentityLeD (i : Fin s) : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) :=
  .submoduleInProof_45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (subgroupInProof_10 κ i) (2 * intermediateFieldInProof_2 k s)))
    ((Finset.univ : Finset (ι → Fin (resultantIffRoots ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, traceEnd_2 g))) (subgroupInProof_10 κ i) (2 * intermediateFieldInProof_2 k s)))

open Classical in
def subgroupInProof_25 (x : CardZModCondition ι φ s k) (i : Fin s) : subgroupInProof ι κ φ s → ℝ≥0 :=
  fun l => if l ∈ subgroupInProof_10 κ i then subgroupInProof_14 x l else 0

open Classical in
def subgroupElim_4 (x : CardZModCondition ι φ s k) (i : Fin s) (Pre : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))) :
    SubmoduleAtomRulesData (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)) where
  z := .inr (.inl i)
  T := subgroupInProof_10 κ i
  θ := intermediateFieldInProof_2 k s
  ω := subgroupInProof_25 κ x i
  γ := intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := maxIntermediateField k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n }

def subgroupElim_3 (x : CardZModCondition ι φ s k) : ℕ → submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))
  | 0 => natAddZeta κ n
  | j + 1 => if h : j < s then subgroupElim_3 x j ⊓ (subgroupElim_4 κ n x ⟨j, h⟩ (subgroupElim_3 x j)).K (.inl ()) else subgroupElim_3 x j

def subgroupElim (x : CardZModCondition ι φ s k) (i : Fin s) : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) :=
  (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def subgroupElim_2 (x : CardZModCondition ι φ s k) : FinDecDepRulesData where
  ι := subgroupInProof ι κ φ s
  V := elimInProof_6 ι s (traceEnd ι n s k)
  fin := inferInstance
  dec := decInProof_2 ι κ φ s
  k := CardNatAbsCondition.sz k
  n := n
  dep := subgroupInProof_11 ι κ φ n s
  τ := subgroupInProof_14 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)
end subgroupElim_2

end Arithmetic.ConstantTuple.RuleSystem
