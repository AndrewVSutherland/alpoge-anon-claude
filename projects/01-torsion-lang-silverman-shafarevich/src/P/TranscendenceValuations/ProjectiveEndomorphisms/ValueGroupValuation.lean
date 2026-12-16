import P.TranscendenceValuations.ProjectiveEndomorphisms.UniformCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.Small
import P.TranscendenceValuations.ProjectiveEndomorphisms.ContainsSpecialLinear3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.B
open MvPolynomial IntermediateField Module ValuationHeightToolkit FunctionFieldHeights ProjectiveDynamics DynamicalSmallPoints.ContainsSpecialLinearImpl Arithmetic.V.EffectiveForm Arithmetic.PolynomialElimination Height
open Arithmetic.V (PointImpl)
open Fintype (card)
noncomputable section

def MvPolynomialCardCondition : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), AevalElimCondition Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ Bounded (arithmeticInProof_13 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), AevalElimCondition Y c → aeval c μ = 0
def MonotoneCharZeroCondition : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] (c : ι → F)
  (k₀ : ℕ), 1 ≤ k₀ → ∃ (k : ℕ) (S : Finset ι), k₀ ≤ k ∧ k ≤ G^[card ι] k₀ ∧ ¬ Exceptional (G k) (fun t : S => c t) ∧
    ∀ i, AlgOfSize k (fun t : S => c t) (c i)
def CharZeroExceptionalCondition : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ Exceptional k t → AlgOfSize k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, Bounded (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def MvPolynomialBoundedDegreeCondition_8 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | Bounded e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def ExceptionalGeneralPositionCondition : Prop := ∀ (K τ : Type) [Field K] [Fintype τ] (ν n e : ℕ) (t : τ → K) (X : Set (MvPolynomialCarrier K ν)), ¬ Exceptional e t →
  GeneralPositionImpl (T 12 (e + card τ + n * ν)) X → ∃ y : Fin n → MvPolynomialCarrier K ν, (∀ i, y i ∈ X ∧ y i 0 ≠ 0) ∧
    ¬ Exceptional e (Sum.elim t fun p : Fin n × Fin ν => y p.1 p.2.succ / y p.1 0)

def FamImpl {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, AlgOfSize g y (w l)
def CharZeroFamCondition : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  FamImpl g y w → QuotOfSize g w a → AlgOfSize (T 8 g) y a
def CharZeroFamCondition_2 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), FamImpl g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, Bounded (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

structure AlgebraicNumbersMatrixIntermediate {F ι π : Type} [Field F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F) (k G : ℕ) : Type 1 where
  L : Type
  [detIdentity_2 : Field L]
  [charPIsLocalRing : CharZero L]
  [proveClosedDistanceConstraints : IsAlgClosed L]
  ξ : ι → L
  η : π → L
  z : PointImpl L F
  evalEqZero_3 : FamImpl k (Sum.elim (fun t : S => ξ t) η) (Sum.elim ξ η)
  alg : ∀ i, AlgOfSize k (fun t : S => ξ t) (ξ i)
  val : (∀ i, z.val (ξ i) = c i) ∧ ∀ p, z.val (η p) = y p
  aMembership_2 : ∀ a, QuotOfSize G (Sum.elim ξ η) a → a ∈ z.A
attribute [instance] AlgebraicNumbersMatrixIntermediate.detIdentity_2 AlgebraicNumbersMatrixIntermediate.charPIsLocalRing AlgebraicNumbersMatrixIntermediate.proveClosedDistanceConstraints
def CharZeroCardCondition : Prop := ∀ (F ι π : Type) [Field F] [CharZero F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F)
  (k G : ℕ), 2 * (card ι + card π) ≤ k → T 2 k ≤ G → (∀ i, AlgOfSize k (fun t : S => c t) (c i)) →
  ¬ Exceptional (T 10 G) (Sum.elim (fun t : S => c t) y) → Nonempty (AlgebraicNumbersMatrixIntermediate c S y (T 2 k) G)
def CharZeroNumberFieldCondition_2 : Prop := ∀ (L F τ κ ι ι' B κ' : Type) [Field L] [CharZero L] [Field F] [NumberField F] [Fintype τ] [Fintype κ]
  [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ'] (g r : ℕ) (y : τ → L) (w : κ → L) (z : PointImpl L F) (a : ι → L) (b : ι' → L)
  (g₀ : L) (j : B → L) (u : B → κ' → L) (C : ℝ), FamImpl g y w → r ≤ g → (∀ x, QuotOfSize (T 2 g) w x → x ∈ z.A) → a ≠ 0 → g₀ ≠ 0 →
  (∀ x ∈ insert g₀ (Set.range a ∪ Set.range b), QuotOfSize g w x) →
  (∀ β, j β ≠ 0 ∧ QuotOfSize g w (j β) ∧ ∀ i, u β i ≠ 0 ∧ QuotOfSize g w (u β i)) →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ β, (∀ i, O.valuation (u β i) = 1) ∧
    O.valuation g₀ * valueGroupInProof O a ≤ O.valuation (j β) ^ r * valueGroupInProof O b) →
  (∀ α β, sumIdentity_5 (fun v => Real.log (idealEqLog v)) (fun β => z.val (j β)) (fun β i => z.val (u β i)) α β ≤ C) →
  logHeight (fun i => z.val (a i)) ≤ logHeight (fun i => z.val (b i)) + r * C + finrank ℚ F * (T 50 g : ℕ)
def IsAlgClosedCharZeroCondition_8 : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [CharZero L] (ξ : ι → L) (κ : Subfield L) (ν s b₀ : ℕ)
  (Φ : Fin (ν + 1) → ModelEmbZetaZetaData L ν) (A : Fin (ν + 1) → Fin (ν + 1) → ModelEmbZetaZetaData L ν) (x : MvPolynomialCarrier L ν) (K j : ℕ), (∀ i, ξ i ∈ κ) →
  (∀ a, (Φ a).IsHomogeneous s) → (∀ a α, (Φ a).coeff α ∈ insert 0 (Set.range ξ)) → (∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) → x 0 = 1 →
  (AlgebraicIndependent κ fun a : Fin ν => x a.succ) → 0 < j → 2 * (j + ν) ≤ K →
  ∃ (D : Fin ν → Derivation κ (adjoin κ (Set.range fun a : Fin ν => x a.succ)) (adjoin κ (Set.range fun a : Fin ν => x a.succ)))
    (U : Finset (Fin ν → adjoin κ (Set.range fun a : Fin ν => x a.succ))),
    (∀ a b, D a ⟨x b.succ, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) ∧
    (∀ u ∈ U, aevalInProof_3 D u ≠ 0 ∧ ∀ b, QuotOfSize (T 12 (s + K)) (Sum.elim ξ fun a : Fin ν => x a.succ) (u b : L)) ∧
    ∀ (O : ValuationSubring L) (e : O.ValueGroup), (∀ q : ℚ, (q : L) ∈ O) → 1 ≤ e → (∀ a, subgroupInProof_8 O (Φ a) e) →
      (∀ a b, subgroupInProof_8 O (A a b) e) → ∃ u ∈ U, (∀ b, O.valuation (u b : L) = 1) ∧ ∃ ζ β, ValuationAlgebraMapNatTraceDualData O Φ K (j + ν) (e ^ 2) ζ β ∧
        O.valuation β * valueGroupInProof O x ^ s = valueGroupInProof O (fun a => eval x (Φ a)) ∧ 1 ≤ O.valuation (evalEqDerivation ζ).det ^ (j * j) * e ^ (2 * ν * j) *
          (O.valuation (aevalInProof_3 D u).1 * valueGroupInProof O x ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))
def TotalDegreeValuationSubringCondition {L F κ : Type} [Field L] [Field F] [NumberField F] (w : κ → L) (z : PointImpl L F) (g : ℕ)
    (f : ∀ O : ValuationSubring L, O.ValueGroup) (h : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  (∀ i, QuotOfSize g w (b i) ∧ b i ∈ z.A) ∧ (fun i => z.val (b i)) ≠ 0 ∧ (∀ O, valueGroupInProof O b = f O) ∧ varLocalHeight (fun i => z.val (b i)) = h
def NumberFieldPointCondition_8 : Prop := ∀ (L F κ : Type) [Field L] [Field F] [NumberField F] (w : κ → L) (z : PointImpl L F),
  (∀ g g' f h, g ≤ g' → TotalDegreeValuationSubringCondition w z g f h → TotalDegreeValuationSubringCondition w z g' f h) ∧
  (∀ g g' f f' h h', TotalDegreeValuationSubringCondition w z g f h → TotalDegreeValuationSubringCondition w z g' f' h' → TotalDegreeValuationSubringCondition w z (g + g') (fun O => f O * f' O) (h + h')) ∧
  (∀ g f h (n : ℕ), TotalDegreeValuationSubringCondition w z g f h → TotalDegreeValuationSubringCondition w z (n * g) (fun O => f O ^ n) (n * h)) ∧
  ∀ (ι : Type) [Fintype ι] g (f : ι → ∀ O : ValuationSubring L, O.ValueGroup) (h : ι → ℝ), (∀ i, TotalDegreeValuationSubringCondition w z g (f i) (h i)) →
    TotalDegreeValuationSubringCondition w z (card ι * g) (fun O => ∏ i, f i O) (∑ i, h i)
def NumberFieldSubfieldCondition : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (n ν k g r : ℕ) (c : ι → F) (S : Finset ι)
  (y : Fin n × Fin ν → F) (M : AlgebraicNumbersMatrixIntermediate c S y k (T 10 g)) (κ : Subfield M.L) (H : ℝ), k ≤ g → r ≤ g → n ≤ g → 0 ≤ H → (∀ i, M.ξ i ∈ κ) →
  ¬ Exceptional (T 30 g) (Sum.elim (fun t : S => c t) y) → (∀ l, varLocalHeight ![1, Sum.elim c y l] ≤ H) →
  ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range fun a => M.η (i, a))) (adjoin κ (Set.range fun a => M.η (i, a))))
    (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range fun a => M.η (i, a)))),
  (∀ i a b, D i a ⟨M.η (i, b), subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) →
  (∀ i, ∀ u ∈ U i, aevalInProof_3 (D i) u ≠ 0 ∧ ∀ b, QuotOfSize g (Sum.elim M.ξ fun a => M.η (i, a)) (u b : M.L)) →
  ∀ (g₀ : M.L) (a : ∀ O : ValuationSubring M.L, O.ValueGroup) (f : Fin n → ∀ O : ValuationSubring M.L, O.ValueGroup) (h h' : ℝ),
  g₀ ≠ 0 → QuotOfSize g (Sum.elim M.ξ M.η) g₀ → TotalDegreeValuationSubringCondition (Sum.elim M.ξ M.η) M.z g a h →
  (∀ i, ∃ h₁ ≤ h', TotalDegreeValuationSubringCondition (Sum.elim M.ξ M.η) M.z g (f i) h₁) →
  (∀ O : ValuationSubring M.L, (∀ q : ℚ, (q : M.L) ∈ O) → ∀ i, ∃ u ∈ U i, (∀ b, O.valuation (u b : M.L) = 1) ∧
    O.valuation g₀ * a O ≤ O.valuation (aevalInProof_3 (D i) u).1 ^ r * f i O) →
  n * h ≤ n * h' + r * (2 * (card ι : ℝ) ^ 2 + 1) * H + (T 70 g : ℕ) * (finrank ℚ F + logNumberField F)
def NumberFieldMulVecCondition : Prop := ∀ ν s, 2 ≤ s → ∃ b₀ c : ℕ, b₀ + c ≤ T 12 (ν + s) ∧ ∀ (K : Type) [Field K] [NumberField K] (Φ : ProjectiveDynamics.EncPrimrecCondition K ν s)
  (X Y : Set (MvPolynomialCarrier K ν)) (U η : ℝ) (m : ℕ), 1 ≤ U → Φ.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y →
  (∀ u : GL (Fin (ν + 1)) K, ¬ subalgebraMvPolynomial (c + m) X fun x => ht (u.1.mulVec x) ≤ η * U) →
  ∃ (r : K) (A : Fin (ν + 1) → Fin (ν + 1) → ModelEmbZetaZetaData K ν) (z : submoduleSubmoduleZMod ν m → Fin (ν + 1) ⊕ Fin (ν + 1) → MvPolynomialCarrier K ν), r ≠ 0 ∧
    (∀ a, MvPolynomial.X a ^ b₀ = ∑ i, A a i * (C r * Φ.F i)) ∧ (∀ a b, (A a b).IsHomogeneous (b₀ - s)) ∧
    (∀ a α, varLocalHeight ![1, r * (Φ.F a).coeff α] ≤ c * U ∧ ∀ b, varLocalHeight ![1, (A a b).coeff α] ≤ c * U) ∧
    (∀ i t, z i t 0 = 1 ∧ ∃ e : K, e • z i t ∈ X) ∧ (∀ i, η * U < varLocalHeight (detEqFromCols (z i))) ∧
    ∀ t (G : ModelEmbZetaZetaData K ν), G.IsHomogeneous m → (∀ i, eval (z i t) G = 0) → G = 0
def ValueGroupCondition : Prop := MonotoneCharZeroCondition → ExceptionalGeneralPositionCondition → CharZeroCardCondition → IsAlgClosedCharZeroCondition_8 → NumberFieldPointCondition_8 → NumberFieldSubfieldCondition → NumberFieldMulVecCondition → ∀ N, 1 ≤ N → NumberFieldFinrankCondition_247 N

end
end EffectiveElimination.B
