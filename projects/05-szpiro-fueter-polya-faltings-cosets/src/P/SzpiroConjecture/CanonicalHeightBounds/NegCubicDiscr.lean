module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter Topology WeierstrassCurve

def shortWeierstrass (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def negCubicDiscr (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

noncomputable def logCurveHeight (A B : ℤ) : ℝ :=
  Real.log (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2)

abbrev ShortWeierstrassPoint (A B : ℤ) : Type := (shortWeierstrass A B).toAffine.Point

noncomputable def filterLimUnder {A B : ℤ} (P : ShortWeierstrassPoint A B) : ℝ :=
  limUnder atTop (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m)

def IsIntegralPoint {A B : ℤ} : ShortWeierstrassPoint A B → Prop
  | .zero => False
  | .some x _ _ => ∃ n : ℤ, x = n

def PrimeConditionIsOfFinAddOrder : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → c * logCurveHeight A B ≤ filterLimUnder P

def PrimeConditionIsOfFinAddOrder_9 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(negCubicDiscr A B : ℝ)| ≤ filterLimUnder P

def IsOfFinAddOrderAddOrderOfCondition_2 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortWeierstrassPoint A B, IsOfFinAddOrder P →
    addOrderOf P ≤ N

def IsOfFinAddOrderCardCondition_2 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ s : Finset (ShortWeierstrassPoint A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def PrimeConditionAddSubgroupCondition_2 : Prop :=
  ∃ C : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    ∀ G : AddSubgroup (ShortWeierstrassPoint A B), G.FG → ∀ s : Finset (ShortWeierstrassPoint A B),
      (∀ P ∈ s, P ∈ G ∧ IsIntegralPoint P) → s.card ≤ C ^ (1 + Module.finrank ℤ G)

def CorollariesCondition_98 : Prop := PrimeConditionMaxCondition_2 → PrimeConditionIsOfFinAddOrder

def CorollariesCondition_463 : Prop := PrimeConditionMaxCondition_2 → PrimeConditionIsOfFinAddOrder_9

def CorollariesCondition_398 : Prop := PrimeConditionMaxCondition_2 → IsOfFinAddOrderAddOrderOfCondition_2

def CorollariesCondition_439 : Prop := PrimeConditionMaxCondition_2 → IsOfFinAddOrderCardCondition_2

def CorollariesCondition_386 : Prop := PrimeConditionMaxCondition_2 → LogMaxCondition_2 → PrimeConditionAddSubgroupCondition_2

def TendstoNaiveHeightCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortWeierstrassPoint A B,
    Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (filterLimUnder P))

def CorollariesCondition_29 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (P : ShortWeierstrassPoint A B) (n : ℤ),
    filterLimUnder (n • P) = (n : ℝ) ^ 2 * filterLimUnder P

def CorollariesCondition_25 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P Q : ShortWeierstrassPoint A B,
    filterLimUnder (P + Q) + filterLimUnder (P - Q) = 2 * filterLimUnder P + 2 * filterLimUnder Q

def NaiveHeightLogMaxCondition : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortWeierstrassPoint A B,
    |filterLimUnder P - P.naiveHeight| ≤ C * logCurveHeight A B

def IsOfFinAddOrderCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortWeierstrassPoint A B, filterLimUnder P = 0 ↔ IsOfFinAddOrder P

def CorollariesCondition_24 : Prop :=
  TendstoNaiveHeightCondition ∧ CorollariesCondition_29 ∧ CorollariesCondition_25 ∧ IsOfFinAddOrderCondition

def corollariesInProof_6 {R : Type} [CommRing R] (A B : ℤ) (v : Fin 2 → R) : Fin 2 → R :=
  ![v 0 ^ 4 - 2 * A * v 0 ^ 2 * v 1 ^ 2 - 8 * B * v 0 * v 1 ^ 3 + A ^ 2 * v 1 ^ 4,
    4 * v 1 * (v 0 ^ 3 + A * v 0 * v 1 ^ 2 + B * v 1 ^ 3)]

def XRepCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ P : ShortWeierstrassPoint A B,
    ∃ t : ℚ, t ≠ 0 ∧ (2 • P).xRep = t • corollariesInProof_6 A B P.xRep

def IsCoprimeGcdCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ a b : ℤ, IsCoprime a b →
    (Int.gcd (corollariesInProof_6 A B ![a, b] 0) (corollariesInProof_6 A B ![a, b] 1) : ℤ) ∣ 4 * negCubicDiscr A B

def LogLogMaxCondition : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖corollariesInProof_6 A B v‖ - 4 * Real.log ‖v‖| ≤ C * logCurveHeight A B

noncomputable def mvPolynomialInProof_137 (A B : ℤ) : ℕ → Fin 2 → MvPolynomial (Fin 2) ℤ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | i + 1 => corollariesInProof_6 A B (mvPolynomialInProof_137 A B i)

noncomputable def mvPolynomialInProof_126 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin j, mvPolynomialInProof_137 A B i 0 ^ (a i : ℕ) * mvPolynomialInProof_137 A B i 1 ^ (3 - (a i : ℕ))

def LinearIndependentMvPolynomial_2 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ j : ℕ,
    LinearIndependent ℚ (fun a : Fin j → Fin 4 => MvPolynomial.map (Int.castRingHom ℚ) (mvPolynomialInProof_126 A B j a))

noncomputable def matrixInProof_161 (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ) :
    Matrix (Fin j → Fin 4) (Fin j → Fin 4) ℤ :=
  Matrix.of fun a b => MvPolynomial.eval (v b) (mvPolynomialInProof_126 A B j a)

def MatrixDetCondition_17 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    (∀ b, v b ≠ 0) → (∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1) →
      (matrixInProof_161 A B j v).det ≠ 0

def CorollariesCondition_57 : Prop := LinearIndependentMvPolynomial_2 → MatrixDetCondition_17

def PadicValRatCondition_2 (p : ℕ) (q : ℚ) : Prop := 0 ≤ padicValRat p q

def PadicValRatCondition (p : ℕ) (q : ℚ) : Prop := q = 0 ∨ 0 < padicValRat p q

def corollariesInProof_30 {A B : ℤ} (p : ℕ) : ShortWeierstrassPoint A B → Prop
  | .zero => False
  | .some x y _ => PadicValRatCondition_2 p x ∧ PadicValRatCondition p y ∧ PadicValRatCondition p (3 * x ^ 2 + A)

def PrimeMatrixCondition_9 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ negCubicDiscr A B →
    ∀ (j : ℕ), 1 ≤ j → ∀ v : (Fin j → Fin 4) → Fin 2 → ℤ,
      (p : ℤ) ^ (4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2) ∣ (matrixInProof_161 A B j v).det

def PrimeIsCoprimeCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : ShortWeierstrassPoint A B,
    ¬ corollariesInProof_30 p P → ∀ a b : ℤ, IsCoprime a b → (∃ t : ℚ, ![(a : ℚ), b] = t • P.xRep) →
      ¬ (p : ℤ) ∣ (Int.gcd (corollariesInProof_6 A B ![a, b] 0) (corollariesInProof_6 A B ![a, b] 1) : ℤ)

def InjectiveXRepCondition_2 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → ShortWeierstrassPoint A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b => (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
          ∀ b (i : ℕ), ¬ corollariesInProof_30 p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, filterLimUnder (P b) + C * 4 ^ j * j * logCurveHeight A B

def XRepConditionCondition_5 : Prop :=
  TendstoNaiveHeightCondition → XRepCondition → IsCoprimeGcdCondition → LogLogMaxCondition → MatrixDetCondition_17 →
    PrimeMatrixCondition_9 → PrimeIsCoprimeCondition → InjectiveXRepCondition_2

def PrimeCondition_10 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P Q : ShortWeierstrassPoint A B,
    ¬ corollariesInProof_30 p P → ¬ corollariesInProof_30 p Q → ¬ corollariesInProof_30 p (P - Q)

def PrimePadicValIntCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ negCubicDiscr A B →
    ¬ (p : ℤ) ∣ A → ∀ P : ShortWeierstrassPoint A B,
      ¬ corollariesInProof_30 p ((padicValInt p (negCubicDiscr A B) + 2).factorial • P)

def PrimeCondition_7 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ negCubicDiscr A B →
    (p : ℤ) ∣ A → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) → ∀ P : ShortWeierstrassPoint A B,
      ¬ corollariesInProof_30 p (12 • P)

def natAbsPrimeFactors_3 (A B : ℤ) : Finset ℕ :=
  (negCubicDiscr A B).natAbs.primeFactors.filter fun p => 5 ≤ p ∧ padicValInt p (negCubicDiscr A B) ≤ 56

def PrimeConditionLogMaxCondition_2 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    logCurveHeight A B / 20 - C ≤ ∑ p ∈ natAbsPrimeFactors_3 A B, Real.log p

def CorollariesCondition_236 : Prop := PrimeConditionMaxCondition_2 → PrimeConditionLogMaxCondition_2

def PrimeConditionLogMaxCondition : Prop :=
  ∃ c J₀ : ℝ, 0 < c ∧ ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → J₀ ≤ logCurveHeight A B →
    ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → c * logCurveHeight A B ≤ filterLimUnder P

def PrimeConditionCondition_16 : Prop :=
  CorollariesCondition_29 → InjectiveXRepCondition_2 → PrimeCondition_10 → PrimePadicValIntCondition → PrimeCondition_7 →
    PrimeConditionLogMaxCondition_2 → PrimeConditionLogMaxCondition

def CorollariesCondition_111 : Prop :=
  NaiveHeightLogMaxCondition → IsOfFinAddOrderCondition → PrimeConditionLogMaxCondition → PrimeConditionIsOfFinAddOrder

def CorollariesCondition_164 : Prop := PrimeConditionIsOfFinAddOrder → PrimeConditionIsOfFinAddOrder_9

def PrimeConditionIsOfFinAddOrder_11 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B →
    ∀ P : ShortWeierstrassPoint A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def PrimeConditionCondition_22 : Prop :=
  IsOfFinAddOrderCondition → InjectiveXRepCondition_2 → PrimeCondition_10 → PrimePadicValIntCondition → PrimeCondition_7 →
    PrimeConditionLogMaxCondition_2 → NaiveHeightLogMaxCondition → PrimeConditionIsOfFinAddOrder_11

def CorollariesCondition_49 : Prop :=
  ∀ A B u : ℤ, u ≠ 0 → negCubicDiscr A B ≠ 0 →
    Nonempty (ShortWeierstrassPoint A B ≃+ ShortWeierstrassPoint (u ^ 4 * A) (u ^ 6 * B))

def PrimeConditionCondition_12 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∃ A' B' u : ℤ, u ≠ 0 ∧ IsScalingMinimal A' B' ∧
    A = u ^ 4 * A' ∧ B = u ^ 6 * B'

def CorollariesCondition_214 : Prop :=
  CorollariesCondition_49 → PrimeConditionCondition_12 → PrimeConditionIsOfFinAddOrder_11 → IsOfFinAddOrderAddOrderOfCondition_2

def XRepConditionCondition : Prop :=
  XRepCondition → IsOfFinAddOrderAddOrderOfCondition_2 → IsOfFinAddOrderCardCondition_2

def CorollariesCondition_180 : Prop :=
  LogMaxCondition_2 → PrimeConditionIsOfFinAddOrder → NaiveHeightLogMaxCondition → CorollariesCondition_25 → CorollariesCondition_29 →
    IsOfFinAddOrderCardCondition_2 → PrimeConditionAddSubgroupCondition_2

theorem frameInProof_77 (hH : CorollariesCondition_24) (hF : XRepCondition) (hC : IsCoprimeGcdCondition)
    (hA : LogLogMaxCondition) (hI : LinearIndependentMvPolynomial_2) (hD2Impl : CorollariesCondition_57)
    (frameInProof_9 : PrimeMatrixCondition_9) (hN : PrimeIsCoprimeCondition) (hDBound_2 : XRepConditionCondition_5) : InjectiveXRepCondition_2 :=
  hDBound_2 hH.1 hF hC hA (hD2Impl hI) frameInProof_9 hN

theorem hEInProof_4 (hH : CorollariesCondition_24) (argumentInProof_21 : NaiveHeightLogMaxCondition) (corollariesInProof_537 : InjectiveXRepCondition_2)
    (hL0Impl : PrimeCondition_10) (hL1Impl : PrimePadicValIntCondition) (hL2 : PrimeCondition_7)
    (hS : CorollariesCondition_236) (hE : PrimeConditionCondition_16) (hEImpl : CorollariesCondition_111) :
    CorollariesCondition_98 :=
  fun hCoeffInProof_8 => hEImpl argumentInProof_21 hH.2.2.2 (hE hH.2.1 corollariesInProof_537 hL0Impl hL1Impl hL2 (hS hCoeffInProof_8))

theorem corollariesInProof_256 (hL : CorollariesCondition_98) (hD : CorollariesCondition_164) :
    CorollariesCondition_463 :=
  fun hCoeffInProof_8 => hD (hL hCoeffInProof_8)

theorem corollariesInProof_342 (hH : CorollariesCondition_24) (argumentInProof_21 : NaiveHeightLogMaxCondition)
    (corollariesInProof_537 : InjectiveXRepCondition_2) (hL0Impl : PrimeCondition_10) (hL1Impl : PrimePadicValIntCondition)
    (hL2 : PrimeCondition_7) (hS : CorollariesCondition_236) (hT : PrimeConditionCondition_22)
    (rpowNonneg_2 : CorollariesCondition_49) (hRed : PrimeConditionCondition_12) (univInvFun : CorollariesCondition_214) :
    CorollariesCondition_398 :=
  fun hCoeffInProof_8 => univInvFun rpowNonneg_2 hRed (hT hH.2.2.2 corollariesInProof_537 hL0Impl hL1Impl hL2 (hS hCoeffInProof_8) argumentInProof_21)

theorem corollariesInProof_273 (hO : CorollariesCondition_398) (hF : XRepCondition)
    (hC : XRepConditionCondition) : CorollariesCondition_439 :=
  fun hCoeffInProof_8 => hC hF (hO hCoeffInProof_8)

theorem corollariesInProof_183 (hH : CorollariesCondition_24) (argumentInProof_21 : NaiveHeightLogMaxCondition)
    (hL : CorollariesCondition_98) (hT : CorollariesCondition_439) (hI : CorollariesCondition_180) :
    CorollariesCondition_386 :=
  fun hCoeffInProof_8 hHL => hI hHL (hL hCoeffInProof_8) argumentInProof_21 hH.2.2.1 hH.2.1 (hT hCoeffInProof_8)

end Corollaries
