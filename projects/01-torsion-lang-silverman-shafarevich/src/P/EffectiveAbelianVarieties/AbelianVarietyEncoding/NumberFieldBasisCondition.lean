import P.EffectiveAbelianVarieties.BoxEnumeration.NumberFieldBasisCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Factorial

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset ThetaCharacteristics.K GetDMulHeightTheory AckCondition

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (ToLexDenseCarrier g k) := inferInstance

instance : Fintype (ToLexDenseCarrier g k) := inferInstance

instance : DecidableEq (ExplicitConstantsFormImpl n) := inferInstance

def RealZMODConditionElimCondition (q d : ℕ) (o : Fin m → DepSubalgebraEndDegreeDepData f) (v : Fin m → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f)
    (v' : Fin m' → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f) (S : Finset (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) : Prop :=
  let mvPolynomialIffEval := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) => (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, RealZMODCondition q (SpanBoundArithmeticActionCondition.up l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, rangeCard (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t, o (u.2 t) else 0) mvPolynomialIffEval) ≠ rangeCard mvPolynomialIffEval

instance (q d : ℕ) (o : Fin m → DepSubalgebraEndDegreeDepData f) (v : Fin m → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f)
    (v' : Fin m' → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f) (S : Finset (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) :
    Decidable (RealZMODConditionElimCondition q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def NullCondition (r : DepSubalgebraEndDegreeDepData f) (v : Fin m → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f) (l l' : ToLexDenseCarrier g k) : Prop :=
  ∀ i j, symIdentity_5 r (v i l) * v j l' = symIdentity_5 r (v j l) * v i l'

instance (r : DepSubalgebraEndDegreeDepData f) (v : Fin m → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f) (l l' : ToLexDenseCarrier g k) :
    Decidable (NullCondition r v l l') := by
  unfold NullCondition
  infer_instance

variable (f g k n) in
abbrev ExplicitConstantsFormCarrier : Type := Σ m, ((Fin m → DepSubalgebraEndDegreeDepData f) × (Fin m → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f)) × ExplicitConstantsFormImpl n

instance : DecidableEq (ExplicitConstantsFormCarrier n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (DepSubalgebraEndDegreeDepData f)) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (q d : ℕ)

def RealZMODConditionCondition (x y : ExplicitConstantsFormCarrier n g k f) : Prop := ∃ S : Finset (ToLexDenseCarrier g k × ToLexDenseCarrier g k),
  (∃ p ∈ S, SpanBoundArithmeticActionCondition.up p.1 = 0 ∧ SpanBoundArithmeticActionCondition.up p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, RealZMODCondition (16 * k * denseInProof_2 g k) (SpanBoundArithmeticActionCondition.up p'.1) (2 • SpanBoundArithmeticActionCondition.up p.1) ∧
      RealZMODCondition (16 * k * denseInProof_2 g k) (SpanBoundArithmeticActionCondition.up p'.2) (2 • SpanBoundArithmeticActionCondition.up p.2)) ∧
    (∀ r ∈ Z, (∀ i, symIdentity_5 r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, NullCondition r x.2.1.2 p.1 p'.1 ∧ NullCondition r y.2.1.2 p.2 p'.2) ∧
    RealZMODConditionElimCondition q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ RealZMODConditionElimCondition q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : ExplicitConstantsFormCarrier n g k f) : Decidable (RealZMODConditionCondition Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _

def ExplicitConstantsFormImpl.encodableEncode (x : ExplicitConstantsFormImpl n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def explicitConstantsForm_7 (L : Finset (ExplicitConstantsFormCarrier n g k f)) : Finset (ExplicitConstantsFormImpl n) :=
  {x ∈ L | ∀ y ∈ L, RealZMODConditionCondition Z κ q d x y → x.2.2.encodableEncode ≤ y.2.2.encodableEncode}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def RealZMODConditionPiFinsetCondition (B : ℕ) (ζ : DepSubalgebraEndDegreeDepData f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (denseInProof g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f) : Prop :=
  ∃ c : Finset _, (∀ a, RealZMODCondition q (SpanBoundArithmeticActionCondition.up a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ => piFinsetImage f (rangeImage_2 B),
    EvalIdentityCondition k ζ y (degreeLeFinrank f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (B : ℕ) (ζ : DepSubalgebraEndDegreeDepData f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (denseInProof g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → ToLexDenseCarrier g k → DepSubalgebraEndDegreeDepData f) :
    Decidable (RealZMODConditionPiFinsetCondition κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def rangeBiUnion (H B : ℕ) (ζ : DepSubalgebraEndDegreeDepData f) : Finset (ExplicitConstantsFormCarrier n g k f) := (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (denseInProof g (16 * k)) → Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : ToLexDenseCarrier g k => piFinsetImage f (rangeImage_2 B) |
    RealZMODConditionPiFinsetCondition κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2), explicitConstantsForm_6 x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def explicitConstantsForm_5 (g k q d H B : ℕ) : Finset (Finset (ExplicitConstantsFormImpl n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => piFinsetImage f (rangeImage_2 B)) ×ˢ piFinsetImage f (rangeImage_2 B) | LowOrbitRangeActionData T H B x.1 ∧
      x.2 ^ (2 * denseInProof_2 g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * denseInProof_2 g k ^ 2), x.2 ^ j ≠ 1}.image fun x =>
        explicitConstantsForm_7 (degreeLeFinrank f B) x.1 q d (rangeBiUnion g k x.1 q T δ H B x.2)

def explicitConstantsForm_2 (S : Finset (Finset (ExplicitConstantsFormImpl n))) : Finset (ExplicitConstantsFormImpl n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.encodableEncode ≤ ∑ x ∈ o', 2 ^ x.encodableEncode}.biUnion id

def ackCondition_6 (b n S k : ℕ) : ℕ :=
  let B := AckCondition.factorialTowerConst_2 b n S (framesInProof b k)
  let D := framesInProof_2 b n k B + n * B * (2 * framesInProof b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def explicitConstantsForm_8 (E b : ℕ) : Finset (ExplicitConstantsFormImpl n) :=
  let S := towerConstFactorial (b + n) (factorialNatAbs T δ b) E
  let q := (factorialInProof_12 (b + n) S).factorial
  let d := 4 ^ factorialInProof_86 (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (denseInProof_5 g q d).factorial
    let H := ackCondition_6 (b + n) (factorialNatAbs T δ b) S k + 2 * denseInProof_2 g k ^ 2
    explicitConstantsForm_2 (explicitConstantsForm_5 T δ g k q d H (blockSizeLamIdentity T H))

def explicitConstantsForm_3 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (ExplicitConstantsFormImpl n) :=
  explicitConstantsForm_8 T δ (factorialRange e C (b + n)) b

open GaloisIsCommMonObjOfIsProperOfTheory

def NumberFieldBasisCondition_2 : Prop := ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ (K : snocLast) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodableEncode β δ) →
      (∀ x ∈ explicitConstantsForm_3 T δ e C b, ∃ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧ XIdentityGetCondition (x.subInProof_8 β) A) ∧
        (∀ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ x ∈ explicitConstantsForm_3 T δ e C b, XIdentityGetCondition (x.subInProof_8 β) A) ∧
          ∀ x ∈ explicitConstantsForm_3 T δ e C b, ∀ y ∈ explicitConstantsForm_3 T δ e C b, ∀ A B : OverSpecGrpGaloisData K,
            XIdentityGetCondition (x.subInProof_8 β) A → XIdentityGetCondition (y.subInProof_8 β) B → IsomorphicImpl A B → x = y

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
