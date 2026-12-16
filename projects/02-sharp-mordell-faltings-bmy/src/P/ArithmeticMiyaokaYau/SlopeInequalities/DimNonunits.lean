import P.ArithmeticMiyaokaYau.WronskianConditions.GenusConditionCondition
import P.ArithmeticMiyaokaYau.SlopeInequalities.NumberFieldFinrankCondition

noncomputable section

namespace Arithmetic.Parshin

open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree
open scoped Classical

abbrev IntMetricSpaceMulActionDepClass (g J : ℕ) : Type := Fin (dim g 2 + 1) × (Fin (dim g 2) → Fin (J + 1)) × Fin (J + 2)

namespace IntMetricSpaceMulActionDepClass

variable {g J : ℕ} (κ : IntMetricSpaceMulActionDepClass g J)

def ν : ℕ := κ.1

def m (j : ℕ) : ℕ := if h : j < dim g 2 then κ.2.1 ⟨j, h⟩ + 1 else 1

def α : ℝ := (κ.2.2 : ℕ) / (J + 1)

def z : ℝ := κ.α ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ)

def addBound_20 : ℝ := (2 * g - 2) * (1 - κ.α) + 3 * κ.z

theorem dimBound_7 : κ.ν ≤ dim g 2 := Nat.le_of_lt_succ κ.1.2

theorem matrixPos_2 (j : ℕ) : 0 < κ.m j := by unfold m; split_ifs <;> omega

theorem natAbsLeSubgroup (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold m; split_ifs with h
  exacts [(κ.2.1 ⟨j, h⟩).2, by omega]

theorem valueNonneg_90 : 0 ≤ κ.α := by unfold α; positivity

theorem oneBound_32 : κ.α ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ κ.2.2.2)

theorem valueNonneg_102 : 0 ≤ κ.z := by unfold z; positivity

end IntMetricSpaceMulActionDepClass

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r g : ℕ} (b : Fin s → k)
  (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k)

def MonicConditionMaxCondition (J : ℕ) (u : Fin r → Fin s → k) (y : ℝ) : Prop := ∃ (κ : IntMetricSpaceMulActionDepClass g J) (θ : ℝ), 0 ≤ θ ∧
  MonicCondition v X b n₀ n₁ G q κ.ν u 0 θ ∧ SecNilIsNilpotentSecData v X n₀ n₁ G q κ.ν κ.m 0 ∧
    (2 * g - 2) * (max θ (valuationEqOne_2 v b u 1 - κ.α * rankLeMinpoly v q) + valuationEqOne_2 v b u r - valuationEqOne_2 v b u 1) + 3 * κ.z * rankLeMinpoly v q ≤ y

structure DisjointSubgroupEquivCondition (ν : ℕ) (m : ℕ → ℕ) : Prop where
  wr : ∀ i i' l, ArithmeticRelativeFormCarrier v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) (fun j => if j < ν then v q ^ m j else 1)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, ArithmeticRelativeFormCarrier v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1))
    (fun j => if ν ≤ i ∧ j < ν then v q else 1) (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

variable {F K : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ} (C : ComputableIrreducibleCondition F K n)

def DimSubmoduleCondition_2 (g n₀ n₁ N₀ J m : ℕ) (X : Frame AlgebraicClosureCarrier K) {s : ℕ} (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K) {r : ℕ}
    (u : Fin r → Fin s → AlgebraicClosureCarrier) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span AlgebraicClosureCarrier (.range f) = X.R m 0 → ∃ Z : Finset AlgebraicClosureCarrier, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E AlgebraicClosureCarrier] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ), (∀ a ∈ Z, subalgebraInProof E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → PlaceImpl AlgebraicClosureCarrier K, (∀ j, (Q j).oneLeFinrank 0 X.x) →
    Real.exp (l v) * natDegreeEqDet v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * valuationEqOne_2 (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * valuationEqOne_2 (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : AlgebraicClosureCarrier) = 1 ∧ ∃ ν : Fin g,
    MonicConditionMaxCondition (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) J u (y (T.fin v))) →
    T.disjointUnionImpl l ≤ m * (m - 1) / 2 * T.disjointUnionImpl y + finrank ℚ E * (A + ε * h)

def OddMvPolynomialCondition_2 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : ComputableIrreducibleCondition F K n), genusImpl AlgebraicClosureCarrier K = g →
    ∃ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      MatrixDerivationCondition C g n₀ n₁ N₀ X b e A₀ ∧ ConeFintypeDecEqLabelData X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → AlgebraicClosureCarrier), IndexMatrixCondition p b u → ∀ ε > 0,
        DimSubmoduleCondition_2 g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + A J m s n' p ε)

section

variable [NumberField F] (X : Frame AlgebraicClosureCarrier K) (g : ℕ) (l : FinitePlace F) (ν : ℕ)

def SubmoduleSpanCondition_41 (G : ∀ w, Fin (dim g w) → K) : Prop := ∃ T : Finset (Set K),
  (∀ w ≥ 2, Submodule.span AlgebraicClosureCarrier (.range (G w)) = X.R w 0 ∧ ∀ j, C.RationalPointInProof F (G w j)) ∧
  ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → AlgebraicClosureCarrier) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, AlgebraMapIntermediateFieldCondition V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, AlgebraMapIntermediateFieldCondition V v → ∃ θ, θ ≠ 0 ∧ ArithmeticCondition_73 X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.RationalPointInProof F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap AlgebraicClosureCarrier K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → ArithmeticCondition_73 X V.nonunits 2 (G 2 j))

theorem iffIff_24 : DimSubmoduleCondition C X g l ν ↔ ∃ G, SubmoduleSpanCondition_41 C X g l ν G := Iff.rfl

def OddAbsoluteValueCondition (m : ℕ → ℕ) : Prop := ∃ G, SubmoduleSpanCondition_41 C X g l ν G ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
  ∀ (q : F) (v : AbsoluteValue AlgebraicClosureCarrier ℝ), PluricanonicalDegree.HermiteCondition v l → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
    DisjointSubgroupEquivCondition v X n₀ n₁ G (up q) ν m

def IntegralCondition (J : ℕ) (y : ℝ) : Prop := 2 * g - 2 ≤ y ∨ ∃ κ : IntMetricSpaceMulActionDepClass g J, OddAbsoluteValueCondition C X g l κ.ν κ.m ∧ κ.addBound_20 ≤ y

end

def NumberFieldFinrankCondition_100 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
    (C : ComputableIrreducibleCondition F K n), finrank ℚ F ≤ d → genusImpl AlgebraicClosureCarrier K = g → ∃ (Y : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V : ℝ),
      BranchPointsPointsDimData C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ ConeFintypeDecEqLabelData Y b g ((N₀ + 1) ^ 2) V ∧ NumberFieldCondition_2 fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          subalgebraInProof F ≤ subalgebraInProof E → (∀ l, IntegralCondition C Y g l J (R l)) →
          LinearIndependent AlgebraicClosureCarrier f → Submodule.span AlgebraicClosureCarrier (.range f) = Y.R m 0 → InfDetFinDimData C Y m f γ γ' →
            integralIdentity γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * dNotMemAdjoin l) + (2 * g - 2 + ε) * valuationLtOne_5 F) / finrank ℚ F + ε * C.H) + A)

end Arithmetic.Parshin
