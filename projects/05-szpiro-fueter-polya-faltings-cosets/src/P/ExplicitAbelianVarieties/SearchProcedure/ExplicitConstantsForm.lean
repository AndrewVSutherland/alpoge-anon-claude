import P.ExplicitAbelianVarieties.ThetaHeightBounds.TorsionBound
import P.ExplicitAbelianVarieties.SearchProcedure.Below

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix AckCondition

abbrev ExplicitConstantsFormImpl (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : DepSubalgebraEndDegreeDepData f) (y : FactorialCarrier (Fin g)
    (denseInProof_2 g k) → DepSubalgebraEndDegreeDepData f)

def evalIdentity_50 {r t : ℕ} (l : FactorialCarrier (Fin g) t) (b : FactorialCarrier (Fin g) r) : DepSubalgebraEndDegreeDepData f :=
  evalIdentity_2 ζ y (valuationInteger l) ((denseInProof_2 g k / r) • valuationInteger b)

def AevalCondition_2 (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (δ : DepSubalgebraEndDegreeDepData f)
    (c : Finset (FactorialCarrier (Fin g) k))
    (v : Fin m → FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k) → DepSubalgebraEndDegreeDepData f) (o : Fin m → DepSubalgebraEndDegreeDepData f)
    (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → DepSubalgebraEndDegreeDepData f) : Prop :=
  let M := denseInProof_2 g k
  let t := fun (b : FactorialCarrier (Fin g) (16 * k)) (l : FactorialCarrier (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (valuationInteger b).1 ⬝ᵥ (valuationInteger a).2 - (valuationInteger b).2 ⬝ᵥ
      (valuationInteger a).1 then evalIdentity_50 k ζ y l b else 0
  let z := fun {r : ℕ} (b : FactorialCarrier (Fin g) r) => evalIdentity_50 k ζ y (0 : FactorialCarrier (Fin g) 1) b
  ((∃ a ∈ c, valuationInteger a = 0) ∧ FactorialIooCondition ζ y) ∧ (rangeCard (Sum.elim v t) = rangeCard v ∧
    rangeCard v = rangeCard t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ rangeCard F +
      rangeCard (fun l (μ : Fin (denseInProof g (16 * k)) → Fin m) => ∏ a,
        v (μ a) l) = m ^ denseInProof g (16 * k)) ∧
    (∀ l, valuationInteger l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : FactorialCarrier (Fin g) 8, BelowSizeCondition Z finProdFinEquivFinFunctionFinEquiv
      (fun b' : FactorialCarrier (Fin g) 8 =>
        if RealZMODCondition 2 (valuationInteger b') (valuationInteger b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : FactorialCarrier (Fin g) (16 * k), RealZMODCondition (16 * k / 9) (valuationInteger a) 0 →
      RealZMODCondition (16 * k / 9) (valuationInteger b) 0 →
      BelowSizeCondition Z finProdFinEquivFinFunctionFinEquiv
        (fun b' : FactorialCarrier (Fin g) (16 * k) =>
          if RealZMODCondition (16 * k / 3) (valuationInteger b') (valuationInteger b) then z b' else 0) (3 * δ)
            (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (RealZMODCondition (4 * M * k) (valuationInteger l) ((4 * M) • valuationInteger a) →
      SymIdentityFinFunctionFinEquiv Z κ (2 * δ) (v i l) (v i' l)) ∧
      (RealZMODCondition (16 * M / 3 * k) (valuationInteger l) ((16 * M / 3) • valuationInteger a) →
        SymIdentityFinFunctionFinEquiv Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (δ : DepSubalgebraEndDegreeDepData f)
    (c : Finset (FactorialCarrier (Fin g) k))
    (v : Fin m → FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k) → DepSubalgebraEndDegreeDepData f) (o : Fin m → DepSubalgebraEndDegreeDepData f)
    (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → DepSubalgebraEndDegreeDepData f) :
      Decidable (AevalCondition_2 k ζ y Z κ δ c v o F) := by
  unfold AevalCondition_2
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def RangePiFinsetCondition (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → DepSubalgebraEndDegreeDepData f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => piFinsetImage f (MatrixAddRightEmbeddingData.addSubgroupInProof_8 B), LowOrbitRangeActionData T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → DepSubalgebraEndDegreeDepData f) → Prop) [∀ s f κ,
    Decidable (@P s f κ)] :
    Decidable (RangePiFinsetCondition T H B P) := by
  unfold RangePiFinsetCondition
  infer_instance

def LeadingDenominatorCondition (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → Fin n → ℚ) : Prop :=
      RangePiFinsetCondition T H B fun {_ f} κ =>
  ∃ ζ ∈ piFinsetImage f (MatrixAddRightEmbeddingData.addSubgroupInProof_8 B), ∃ y ∈ Fintype.piFinset fun _ =>
    piFinsetImage f (MatrixAddRightEmbeddingData.addSubgroupInProof_8 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => piFinsetImage f (MatrixAddRightEmbeddingData.addSubgroupInProof_8 B),
      AevalCondition_2 k ζ y (degreeLeFinrank f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
        F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → Fin n → ℚ) :
      Decidable (LeadingDenominatorCondition T δ g k H B o F) := by
  unfold LeadingDenominatorCondition
  infer_instance

def explicitConstantsForm_6 {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) :
    ExplicitConstantsFormImpl n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def explicitConstantsForm (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (ExplicitConstantsFormImpl n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 =>
      MatrixAddRightEmbeddingData.piFinsetAddSubgroup T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (denseInProof p.1 (16 * k)) → Fin p.2.1 =>
        MatrixAddRightEmbeddingData.piFinsetAddSubgroup T ((H + 1) ^ (3 * n)) |
        LeadingDenominatorCondition T δ p.1 k H B x.1 x.2}.image fun x => explicitConstantsForm_6 x.1 x.2

def factorialNatAbs (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n +
    (MatrixAddRightEmbeddingData.matrixAdjoinRoot T δ).det.num.natAbs + (b + n) + 3

end ExplicitAbelianVarieties.AbelianVarietyEnumeration

end

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

def factorialInProof_53 (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def factorialInProof_149 (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + factorialInProof_53 D R A.factorial

def blockSizeLamIdentity {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  factorialInProof_149 (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end ExplicitAbelianVarieties.AbelianVarietyEnumeration

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open AckCondition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def explicitConstantsForm_9 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsFormImpl n) :=
  let S := towerConstFactorial (b + n) (factorialNatAbs T δ b) E
  let k := (factorialInProof_12 (b + n) S).factorial
  let H := factorialInProof_22 (b + n) (factorialNatAbs T δ b) S + 2 * denseInProof_2 b k ^ 2
  explicitConstantsForm T δ b k H (blockSizeLamIdentity T H)

def explicitConstantsForm_4 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsFormImpl n) :=
  explicitConstantsForm_9 T (factorialRange e C (b + n)) δ b

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
