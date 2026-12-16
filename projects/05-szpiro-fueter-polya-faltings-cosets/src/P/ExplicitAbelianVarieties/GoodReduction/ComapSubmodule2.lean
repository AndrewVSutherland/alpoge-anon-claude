import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import P.ExplicitAbelianVarieties.GoodReduction.LogBound
import P.ExplicitAbelianVarieties.ThetaHeightBounds.QuotientAddGroupAddCircle
import P.ExplicitAbelianVarieties.GoodReduction.XIdentityAlgebraicNumbersCondition
import P.ExplicitAbelianVarieties.ThetaHeightBounds.TorsionBound
import P.ExplicitAbelianVarieties.ThetaHeightBounds.MvPolynomialIsHomogeneousCondition
import P.ExplicitAbelianVarieties.Polarizations.TorsionCondition

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Height

def NumberFieldLogHeightCondition_3 (B : ℝ) (z : ℂ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure UniformlyEncardCondition (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : FinInProof (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  pNeEval : IsSymmPosDefCondition Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = explicitBounds_2 l
  exponent : ∀ l, map (k • explicitBounds_2 l) = 0
  conjugate : ∀ σ : Γ, ∃ F, DifferentiableExpCondition Ω 1 F ∧
    (∀ l, map l = 0 → expDifferentiable 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 →
      action σ (map a) = map (U a) ∧
      σ.1 (expInProof_6 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (expInProof_3 (16 * explicitBounds a b)) = expInProof_3 (16 * explicitBounds
          (U a) (U b))

namespace UniformlyEncardCondition

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : UniformlyEncardCondition g k C Γ)

def AddSubmonoidModelCondition (F : FinInProof (Fin g) → ℂ) : Prop :=
  DifferentiableExpCondition X.Ω 1 F ∧ ∀ l, X.map l = 0 → expDifferentiable 1 (16 • l) F = F

def ComplexCondition_3 (σ : Γ) (F F' : FinInProof (Fin g) → ℂ) : Prop :=
  ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def evalIdentity_10 (b : FactorialCarrier (Fin g) (16 * k)) : FinInProof (Fin g) → ℂ :=
  if DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 b) then expDifferentiable 1 (explicitBounds_4 b)
    (expInProof_6 X.Ω) else 0

structure LowOrbitRangeActionData (M B : ℕ) (ω : ℂ) : Prop where
  low : NumberFieldLogHeightCondition_3 B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure IsAlgebraicLowActionData (M B : ℕ) (F : FinInProof (Fin g) → ℂ) : Prop where
  isAlgebraicAdjoin : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → NumberFieldLogHeightCondition_3 B (F x)

structure IsThetaGenEvalIdentityActionData {ι : Type} (ψ : ι → FinInProof (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.AddSubmonoidModelCondition (ψ i)
  subsingletonElimInProof : ∀ σ i, X.ComplexCondition_3 σ (ψ i) (ψ i)
  genInProof : ∀ b, X.evalIdentity_10 b ∈ Submodule.span ℂ (Set.range ψ)

structure IdealMvPolynomialCutMoveData {ι : Type} [Fintype ι] (ψ : ι → FinInProof (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : AddSubgroupDifferentiableData f Λ
  mem_iff : ∀ a, explicitBounds_3 X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (explicitBounds_3 X.Ω a) = c • fun i => ψ i (16 • a)

end UniformlyEncardCondition

def AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g k : ℕ}
    (F : AlgebraicNumbersChartOpensComplex A e g)
    (X : UniformlyEncardCondition g k (AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier))) (subgroupRingAut_2 (e '' K))) :
      Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ explicitBounds_3 X.Ω a)) ∧
    ∀ σ P, (X.action σ P).specInProof_2 = CategoryTheory.CategoryStruct.comp
      (specInProof_5 (σ.1 : ℂ →+* ℂ)) P.specInProof_2

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open AbcStatement Arithmetic.GoodReductionImpl in
private theorem logHeightIff {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem letIInProof_3 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* ℂ)
    (j : L →+* ℂ) :
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y =>
      (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem NumberFieldLogHeightCondition_3.algebraMapEqMatrixDependent (h : NumberFieldLogHeightCondition_3 B z) (h' : NumberFieldLogHeightCondition_3 B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := letIInProof_3 i j
  rw [logHeightIff] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y,
    logHeightIff.2 ((Arithmetic.GoodReductionImpl.toAlgebraFinrankEq φ x).trans_le hx),
    logHeightIff.2 ((Arithmetic.GoodReductionImpl.toAlgebraFinrankEq ψ y).trans_le hy)⟩

theorem NumberFieldLogHeightCondition_3.mono (h : NumberFieldLogHeightCondition_3 B z) (hB : B ≤ B') : NumberFieldLogHeightCondition_3 B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem NumberFieldLogHeightCondition_3.map (h : NumberFieldLogHeightCondition_3 B z) (σ : RingAut ℂ) : NumberFieldLogHeightCondition_3 B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem NumberFieldLogHeightCondition_3.isAlgebraicAdjoin_4 (h : NumberFieldLogHeightCondition_3 B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem NumberFieldLogHeightCondition_3.logHeightLeFinrank_5 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K}
    (h : NumberFieldLogHeightCondition_3 B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := letIInProof_3 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [logHeightIff] at hy ⊢
  rwa [← Arithmetic.GoodReductionImpl.toAlgebraFinrankEq φ, hxy, Arithmetic.GoodReductionImpl.toAlgebraFinrankEq]

theorem NumberFieldLogHeightCondition_3.mul (h : NumberFieldLogHeightCondition_3 B z) (h' : NumberFieldLogHeightCondition_3 B' w) : NumberFieldLogHeightCondition_3 (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.algebraMapEqMatrixDependent h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem NumberFieldLogHeightCondition_3.add (h : NumberFieldLogHeightCondition_3 B z) (h' : NumberFieldLogHeightCondition_3 B' w) : NumberFieldLogHeightCondition_3 (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.algebraMapEqMatrixDependent h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem algebraMapMapNatCast (t : ℕ) : NumberFieldLogHeightCondition_3 t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t,
    logHeightIff.2 (Arithmetic.GoodReductionImpl.logBound_29 t)⟩

theorem NumberFieldLogHeightCondition_3.inlMemInr {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, NumberFieldLogHeightCondition_3 B (z j)) : NumberFieldLogHeightCondition_3 (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem NumberFieldLogHeightCondition_3.mprInProof {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, NumberFieldLogHeightCondition_3 B (z j)) :
    NumberFieldLogHeightCondition_3 (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using algebraMapMapNatCast 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem NumberFieldLogHeightCondition_3.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j,
    NumberFieldLogHeightCondition_3 B (ω j))
    (h' : ∀ j, NumberFieldLogHeightCondition_3 B' (z j)) : NumberFieldLogHeightCondition_3 (actionInProof_2 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : NumberFieldLogHeightCondition_3 (B * B + B') (ω j ^ i * z j) := by
    have p := NumberFieldLogHeightCondition_3.inlMemInr (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (NumberFieldLogHeightCondition_3.mprInProof term).mono ?_
  rw [actionInProof_2]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem logHeightLeCard_2 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ}
    {x : ι → K}
    (h : ∀ l, NumberFieldLogHeightCondition_3 B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := ModelTranscendentalCondition.logHeightBound_26 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (logHeight₁_eq_logHeight _).symm.trans_le (h l).logHeightLeFinrank_5

end ExplicitAbelianVarieties

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open CategoryTheory

variable {K : intermediateFieldInProof_5} [NumberField K] {A A' : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g k : ℕ}
    {ι : Type}

section
open Matrix

omit [NumberField K] in
theorem AlgebraicNumbersChartOpensComplex.coeffEqMvPolynomial (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : ComplexCarrier g =>
    (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

theorem BijectiveCondition.cEqOne {P : Matrix (Fin g) (ComplexCarrier g) ℂ} {j : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ}
    (p : BijectiveCondition P j)
    {c : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i =>
    ((1 : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
theorem AlgebraicNumbersChartOpensComplex.isOfFinAddOrderGt (F : AlgebraicNumbersChartOpensComplex A e g) (N : ℕ+) (m : ComplexCarrier g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (AdditiveOverSpecCarrier.toFunAdditive A e rfl : AlgebraMapCarrier_2 A →+ _) :=
    injectiveInProof_10 (IsAlgClosedValuationPrimesCondition.grpProper A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem NumberFieldAlgebraicNumbersCondition.isomorphicInProof_2 (h : NumberFieldAlgebraicNumbersCondition) (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : explicitBoundsDimCondition K) (P : AlgebraMapCarrier_2 A) (P' : AlgebraMapCarrier_2 A') z w,
      IsOfFinAddOrder P → AdditiveOverSpecCarrier.toFunAdditive A e rfl P = F.exp z →
      AdditiveOverSpecCarrier.toFunAdditive A' e rfl P' = F'.exp (T z) →
        AdditiveOverSpecCarrier.toFunAdditive A e rfl (s • P) = F.exp w →
        AdditiveOverSpecCarrier.toFunAdditive A' e rfl (s • P') = F'.exp (T w)) :
    IsomorphicImpl A A' := by
  obtain ⟨a, ha⟩ := F.coeffEqMvPolynomial F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.coeffEqMvPolynomial F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.periodComplex.cEqOne ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul
      (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc,
        ← LinearMap.toMatrix'_comp]
    simp
  have linear := (iffMatrix F.periodComplex F'.periodComplex).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.existsTorsionCondition F' linear
  have value : ∀ q, AdditiveOverSpecCarrier.toFunAdditive A' e rfl (φ (F.torsion q)) = F'.exp
    (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) :=
          (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (AdditiveOverSpecCarrier.toFunAdditive A' e rfl : AlgebraMapCarrier_2 A' →+ _) :=
    injectiveInProof_10 (IsAlgClosedValuationPrimesCondition.grpProper A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (AlgebraicNumbersChartOpensComplex.torsionIdentity hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
        (m i : ZMod N)) i)
      have hs := (F.complexCarrier s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.isOfFinAddOrderGt N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

theorem subalgebraMetricIdentity_4 {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X)
    (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : subalgebraMetric P (f ⁻¹ᵁ U) (f.app U s) = subalgebraMetric (P ≫ f) U s := by
  unfold subalgebraMetric
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : MatrixLinearIndependentCondition Y ι) (f : X ≅ Y)

instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

noncomputable def MatrixLinearIndependentCondition.comapSubmodule : MatrixLinearIndependentCondition X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  matrixIdentityEqOne j := by rw [c.matrixIdentityEqOne, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [subalgebraMetricIdentity_4, subalgebraMetricIdentity_4, subalgebraMetricIdentity_4]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [subalgebraMetricIdentity_4]
    exact hp R e (P ≫ f.hom) hP

theorem MatrixLinearIndependentCondition.comapSubmoduleIff_5 {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι →
    R) :
    (c.comapSubmodule f).AevalIdentityCondition P x ↔ c.AevalIdentityCondition (P ≫ f.hom.left) x := by
  simp only [MatrixLinearIndependentCondition.AevalIdentityCondition, MatrixLinearIndependentCondition.comapSubmodule, subalgebraMetricIdentity_4]
  rfl

end

omit [NumberField K] in
theorem XIdentityAlgebraicNumbersCondition.originPoints {H : ℕ} {p : K → Prop} (h : XIdentityAlgebraicNumbersCondition H p A')
    (i : IsomorphicImpl A A') :
    XIdentityAlgebraicNumbersCondition H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : AlgebraMapCarrier_2 A, (φ P).specInProof_2 = P.specInProof_2 ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.comapSubmodule f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.comapSubmoduleIff_5, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.comapSubmoduleIff_5 f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.overSpec_3 ≫ f.inv), (c.comapSubmoduleIff_5 f _ y).2 ?_⟩
    have : P.specInProof_2 = ((P.overSpec_3 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.TorusAlgebraization ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry

variable {K : intermediateFieldInProof_5} [NumberField K] {A A' : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g k : ℕ}
    {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : UniformlyEncardCondition g k C Γ}
  {ψ : ι → FinInProof (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.tor (h : X.IdealMvPolynomialCutMoveData ψ f Λ)
    (isAlgebraicAdjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
      SiegelAlgebraMapCondition e Λ f := by
  obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => GroundNumberFieldCondition.xIdentity_10 e
    (isAlgebraicAdjoin i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.symIdentity_5 (h : X.IdealMvPolynomialCutMoveData ψ f Λ) (s : X.IsThetaGenEvalIdentityActionData ψ) {σ : Γ} {n : ℕ}
    (n₀ : n ≠ 0) {a a' : FinInProof (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
      ExplicitBoundsCondition_8 f σ.1 (explicitBounds_3 X.Ω a) (explicitBounds_3 X.Ω a') := by
  obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (explicitBounds_3 X.Ω (n • b')) (explicitBounds_3 X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul,
      sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.subsingletonElimInProof σ i n b b' n₀ (by
      rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.existsToRingHomPre (h : X.IdealMvPolynomialCutMoveData ψ f Λ) (s : X.IsThetaGenEvalIdentityActionData ψ)
    (tor : SiegelAlgebraMapCondition e Λ f) (σ : Γ) :
    ∃ φ, ExplicitBoundsCondition_6 (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
  obtain ⟨γ, hγ⟩ := existsRingAutAlgebraicClosure e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧
    X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine IsAlgClosedValuationPrimesCondition.existsZeroSmulEval_2 tor (fun x => (hγ x).symm) (fun z n n₀ m =>
    ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.symIdentity_5 s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.symIdentity_5 s n₀ ha ha', h.symIdentity_5 s n₀ hb hb', h.symIdentity_5 s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem flatLeCard [Fintype ι] (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition)
    {F : AlgebraicNumbersChartOpensComplex A e g}
    {X : UniformlyEncardCondition g k _ _} (cover : F.ChartMvPolynomialChartAtSourceData X) {ψ : ι → FinInProof (Fin g) →
      ℂ} {f Λ} (s : X.IsThetaGenEvalIdentityActionData ψ) (h : X.IdealMvPolynomialCutMoveData ψ f Λ)
    (isAlgebraicAdjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : OverSpecGrpData K) (c : MatrixLinearIndependentCondition A'.X ι), IsomorphicImpl A A' ∧
      (∀ y : ι → AlgebraicClosureCarrier, (e ∘ y = fun i => ψ i 0) →
        c.AevalIdentityCondition (0 : AlgebraMapCarrier_2 A').specInProof_2 y) ∧
      ∀ y : ι → AlgebraicClosureCarrier, (∃ P : AlgebraMapCarrier_2 A', c.AevalIdentityCondition P.specInProof_2 y) ↔ y ≠ 0 ∧ ∃ z,
        ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) isAlgebraicAdjoin
  obtain ⟨B, c, u, hu⟩ := tor.existsAlgebraMapAlgebraicNumbers K fun σ hσ =>
    h.existsToRingHomPre s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : topologicalKrullDimUnbotD ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrankIdentity_6 tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.existsExpAlgebraMap tor (w := F'.exp) ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (explicitBounds_3 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → AlgebraicClosureCarrier) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : AlgebraMapCarrier B, c.PrimeValCondition Q.specInProof_2 y ∧ AdditiveOverSpecCarrier_2.toFunAdditive B e rfl Q = u z :=
        fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ :=
      OverSpecOpensFromSpecData.PrimeValCondition.sizeBound c (algebraMap K AlgebraicClosureCarrier) e (P := (u z).overSpec_3)
      ((hu.co z).iffChartSmulApply.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, AdditiveOverSpecCarrier_2.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    linear.isomorphicInProof_2 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z =>
      ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := existsRingAut e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.iffSpecIdentityCategory (g := γ) hσ (hQ'.trans ha') _).2 (h.symIdentity_5 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (AdditiveOverSpecCarrier.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specInProof_5 (σ : ℂ →+* ℂ) ≫ specInProof_5 e ≫ Q.specInProof_2 = specInProof_5 e ≫ specInProof_5
      (γ.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ Q.specInProof_2
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specInProof_5 · ≫ Q.specInProof_2) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 :=
      injectiveGt_4 B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (AdditiveOverSpecCarrier_2.toFunAdditive B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).iffChartSmulApply.1 (OverSpecOpensFromSpecData.PrimeValCondition.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by
      simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end ExplicitAbelianVarieties

end
