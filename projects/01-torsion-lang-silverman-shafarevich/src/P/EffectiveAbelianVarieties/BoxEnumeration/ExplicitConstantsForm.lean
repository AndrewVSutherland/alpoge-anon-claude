import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.BoundedDegree
import P.EffectiveAbelianVarieties.BoxEnumeration.DecidableOfIffPiFinset
import P.EffectiveAbelianVarieties.LevelThetaRelations.FactorialIooCondition
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PrimcodableAlgebraicCondition

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix ThetaCharacteristics.K GetDMulHeightTheory AckCondition

abbrev ExplicitConstantsFormImpl (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : DepSubalgebraEndDegreeDepData f) (y : toLexInProof (Fin g) (denseInProof_2 g k) → DepSubalgebraEndDegreeDepData f)

def evalIdentity_50 {r t : ℕ} (l : toLexInProof (Fin g) t) (b : toLexInProof (Fin g) r) : DepSubalgebraEndDegreeDepData f :=
  evalIdentity_2 ζ y (SpanBoundArithmeticActionCondition.up l) ((denseInProof_2 g k / r) • SpanBoundArithmeticActionCondition.up b)

def EvalIdentityCondition (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (δ : DepSubalgebraEndDegreeDepData f) (c : Finset (toLexInProof (Fin g) k))
    (v : Fin m → toLexInProof (Fin g) (16 * k * denseInProof_2 g k) → DepSubalgebraEndDegreeDepData f) (o : Fin m → DepSubalgebraEndDegreeDepData f)
    (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → DepSubalgebraEndDegreeDepData f) : Prop :=
  let M := denseInProof_2 g k
  let t := fun (b : toLexInProof (Fin g) (16 * k)) (l : toLexInProof (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ (SpanBoundArithmeticActionCondition.up a).2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ (SpanBoundArithmeticActionCondition.up a).1 then evalIdentity_50 k ζ y l b else 0
  let z := fun {r : ℕ} (b : toLexInProof (Fin g) r) => evalIdentity_50 k ζ y (0 : toLexInProof (Fin g) 1) b
  ((∃ a ∈ c, SpanBoundArithmeticActionCondition.up a = 0) ∧ FactorialIooCondition ζ y) ∧ (rangeCard (Sum.elim v t) = rangeCard v ∧ rangeCard v = rangeCard t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ rangeCard F +
      rangeCard (fun l (μ : Fin (denseInProof g (16 * k)) → Fin m) => ∏ a, v (μ a) l) = m ^ denseInProof g (16 * k)) ∧
    (∀ l, SpanBoundArithmeticActionCondition.up l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : toLexInProof (Fin g) 8, BelowSizeCondition Z finProdFinEquivFinFunctionFinEquiv
      (fun b' : toLexInProof (Fin g) 8 => if RealZMODCondition 2 (SpanBoundArithmeticActionCondition.up b') (SpanBoundArithmeticActionCondition.up b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : toLexInProof (Fin g) (16 * k), RealZMODCondition (16 * k / 9) (SpanBoundArithmeticActionCondition.up a) 0 → RealZMODCondition (16 * k / 9) (SpanBoundArithmeticActionCondition.up b) 0 →
      BelowSizeCondition Z finProdFinEquivFinFunctionFinEquiv
        (fun b' : toLexInProof (Fin g) (16 * k) => if RealZMODCondition (16 * k / 3) (SpanBoundArithmeticActionCondition.up b') (SpanBoundArithmeticActionCondition.up b) then z b' else 0) (3 * δ) (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (RealZMODCondition (4 * M * k) (SpanBoundArithmeticActionCondition.up l) ((4 * M) • SpanBoundArithmeticActionCondition.up a) → SymIdentityFinFunctionFinEquiv Z κ (2 * δ) (v i l) (v i' l)) ∧
      (RealZMODCondition (16 * M / 3 * k) (SpanBoundArithmeticActionCondition.up l) ((16 * M / 3) • SpanBoundArithmeticActionCondition.up a) → SymIdentityFinFunctionFinEquiv Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (δ : DepSubalgebraEndDegreeDepData f) (c : Finset (toLexInProof (Fin g) k))
    (v : Fin m → toLexInProof (Fin g) (16 * k * denseInProof_2 g k) → DepSubalgebraEndDegreeDepData f) (o : Fin m → DepSubalgebraEndDegreeDepData f)
    (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → DepSubalgebraEndDegreeDepData f) : Decidable (EvalIdentityCondition k ζ y Z κ δ c v o F) := by
  unfold EvalIdentityCondition
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def RangePiFinsetCondition (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → DepSubalgebraEndDegreeDepData f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => piFinsetImage f (rangeImage_2 B), LowOrbitRangeActionData T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → DepSubalgebraEndDegreeDepData f) → Prop) [∀ s f κ, Decidable (@P s f κ)] :
    Decidable (RangePiFinsetCondition T H B P) := by
  unfold RangePiFinsetCondition
  infer_instance

def LeadingDenominatorCondition (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → Fin n → ℚ) : Prop := RangePiFinsetCondition T H B fun {_ f} κ =>
  ∃ ζ ∈ piFinsetImage f (rangeImage_2 B), ∃ y ∈ Fintype.piFinset fun _ => piFinsetImage f (rangeImage_2 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => piFinsetImage f (rangeImage_2 B),
      EvalIdentityCondition k ζ y (degreeLeFinrank f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (denseInProof g (16 * k)) → Fin m) → Fin n → ℚ) : Decidable (LeadingDenominatorCondition T δ g k H B o F) := by
  unfold LeadingDenominatorCondition
  infer_instance

def explicitConstantsForm_6 {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) : ExplicitConstantsFormImpl n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def explicitConstantsForm (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (ExplicitConstantsFormImpl n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (denseInProof p.1 (16 * k)) → Fin p.2.1 => box T ((H + 1) ^ (3 * n)) |
        LeadingDenominatorCondition T δ p.1 k H B x.1 x.2}.image fun x => explicitConstantsForm_6 x.1 x.2

def computableLePair (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (ExplicitConstantsFormImpl n)) :=
  (Nat.rfind fun B => Part.some (decide (RangePiFinsetCondition T H B fun _ => True))).map (explicitConstantsForm T δ b k H)

def factorialNatAbs (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n + (algebraMapLeMul T δ).det.num.natAbs + (b + n) + 3

def partExplicitConstantsForm_2 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsFormImpl n)) :=
  let S := towerConstFactorial (b + n) (factorialNatAbs T δ b) E
  let k := (factorialInProof_12 (b + n) S).factorial
  computableLePair T δ b k (factorialInProof_22 (b + n) (factorialNatAbs T δ b) S + 2 * denseInProof_2 b k ^ 2)

def partExplicitConstantsForm (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsFormImpl n)) :=
  partExplicitConstantsForm_2 T (factorialRange e C (b + n)) δ b

open GaloisIsCommMonObjOfIsProperOfTheory

noncomputable def encodableEncode {K : snocLast} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : AlgebraicNumbers := (∑ i, v i • β i : K)

noncomputable def ExplicitConstantsFormImpl.subInProof_8 {K : snocLast} (β : Module.Basis (Fin n) ℚ K) (x : ExplicitConstantsFormImpl n) : AlgebraicNumbersCarrier :=
  (x.1.map (encodableEncode β), x.2.map (·.map (Prod.map (encodableEncode β) id)))

def NumberFieldBasisCondition_14 : Prop := ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ (K : snocLast) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodableEncode β δ) → ∃ out ∈ partExplicitConstantsForm T e C δ b,
      (∀ x ∈ out, ∃ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧ XIdentityGetCondition (x.subInProof_8 β) A) ∧
        ∀ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ x ∈ out, XIdentityGetCondition (x.subInProof_8 β) A

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
