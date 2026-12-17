import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps NumberFieldAbc.FinalStage
open Fintype (card)

namespace ArithmeticVariantsCondition

theorem derivationEqAeval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvPolynomialInProof_13 c x P = aeval (Sum.elim c x) P := by
  rw [mvPolynomialInProof_13, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aevalIdentity_15 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add q q' hq hq' => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderivEqAeval_2 {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c q) = JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (pderiv (Sum.inr l)
        q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add q q' hq hq' => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aevalIdentity_44 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l)
        q) := by
  rw [pderivEqAeval_2, aevalIdentity_15]

theorem quotOfSize (hB : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : QuotOfSize g w y) : QuotOfSize g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem boundedDegreeMvPolynomial_3 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem boundedDegreeMvPolynomial_5 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded g P) (i : τ) :
    Bounded (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem boundedDegreeRename (hB : MvPolynomialBoundedDegreeCondition) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded g P)
    (f : τ → τ') : Bounded g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem boundedDegreeMvPolynomial_17 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact boundedDegreeMvPolynomial_3 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)

def matrixMvPolynomial_16 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvPolynomialInProof_341 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def matrixMvPolynomial_15 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvPolynomialInProof_366 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem uEqZero_2 {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (isIntegralInProof_181 : 𝓛.EtalePointTangentFrames x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hJImpl
  have hdetImpl : J.det ≠ 0 := by
    have h := isIntegralInProof_181.hAevalNeZero
    rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hJImpl, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aevalIdentity_44]
  have hvImpl : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, hJImpl, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hvImpl
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}

omit [Fintype σ] in
theorem boundedDegree_41 (hB : MvPolynomialBoundedDegreeCondition) {g : ℕ} (hS : 𝓛.CardNatAbsCondition g) (a l : σ ⊕ Fin r) :
    Bounded (2 * g) (matrixMvPolynomial_16 𝓛 a l) := by
  rcases a with j | i
  · simp only [matrixMvPolynomial_16, Matrix.of_apply, Sum.elim_inl]
    exact boundedDegreeMvPolynomial_17 hB _ _
  · exact boundedDegreeMvPolynomial_5 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem boundedDegreeMvPolynomial_27 (hB : MvPolynomialBoundedDegreeCondition) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded (2 * g) (mvPolynomialInProof_341 𝓛 i a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPolynomial_17 hB _ _
  · exact boundedDegreeMvPolynomial_3 hB _

omit [Fintype σ] in
theorem boundedDegree_37 (hB : MvPolynomialBoundedDegreeCondition) {g : ℕ} (hS : 𝓛.CardNatAbsCondition g) (a l : σ ⊕ Fin r) :
    Bounded (2 * g) (matrixMvPolynomial_15 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact boundedDegreeMvPolynomial_17 hB _ _
    · simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact boundedDegreeRename hB (boundedDegreeMvPolynomial_5 hB (hS.2.1 j) (.inr l')) _
      · exact boundedDegreeMvPolynomial_3 hB _
  · exact boundedDegreeMvPolynomial_5 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem boundedDegreeMvPolynomial_30 (hB : MvPolynomialBoundedDegreeCondition) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded (2 * g) (mvPolynomialInProof_366 𝓛 k a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPolynomial_17 hB _ _
  · exact boundedDegreeMvPolynomial_3 hB _

theorem aevalIdentity_133 (isIntegralInProof_181 : 𝓛.EtalePointTangentFrames x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (matrixMvPolynomial_16 𝓛 a l) * V i l =
        aeval (Sum.elim 𝓛.c x) (mvPolynomialInProof_341 𝓛 i a) := by
  rcases a with j | i'
  · simp [matrixMvPolynomial_16, mvPolynomialInProof_341, apply_ite, isIntegralInProof_181.dual i j]
  · simpa [matrixMvPolynomial_16, mvPolynomialInProof_341, derivationEqAeval] using isIntegralInProof_181.tangent i i'

theorem uEqZero_4 (isIntegralInProof_181 : 𝓛.EtalePointTangentFrames x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (matrixMvPolynomial_16 𝓛 a l) * u l = 0) : u = 0 := by
  refine uEqZero_2 𝓛 isIntegralInProof_181 u (fun j => ?_) (fun i => ?_)
  · simpa [matrixMvPolynomial_16, apply_ite] using hu (.inl j)
  · simpa only [matrixMvPolynomial_16, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem aevalIdentity_126 (isIntegralInProof_181 : 𝓛.EtalePointTangentFrames x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (matrixMvPolynomial_15 𝓛 a l) * A k l =
        aeval (Sum.elim 𝓛.c x) (mvPolynomialInProof_366 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [matrixMvPolynomial_15, mvPolynomialInProof_366, apply_ite, isIntegralInProof_181.existsSubmoduleSpan k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have hNeInProof : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (isIntegralInProof_181.cInProof k).2 j hj
      simp only [derivationEqAeval] at h
      simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [mvPolynomialInProof_366, hNeInProof, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [matrixMvPolynomial_15, mvPolynomialInProof_366, derivationEqAeval] using (isIntegralInProof_181.cInProof k).1 i'

theorem uEqZero_5 (isIntegralInProof_181 : 𝓛.EtalePointTangentFrames x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (matrixMvPolynomial_15 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine isIntegralInProof_181.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
        aeval_rename, Sum.elim_comp_map] at h
      simp only [aevalIdentity_44, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact uEqZero_2 𝓛 isIntegralInProof_181 u (fun j => congrFun hσ j)
    (fun i => by simpa only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end ArithmeticVariantsCondition

open ArithmeticVariantsCondition in
theorem hsizeCard : ArithmeticVariantsCondition := by
  intro hB hC σ _ _ r g 𝓛 x V A hS isIntegralInProof_181 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      arithmeticVariants_2 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, arithmeticVariants_2]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (matrixMvPolynomial_16 𝓛)
      (mvPolynomialInProof_341 𝓛 i) (V i) (boundedDegree_41 hB hS) (boundedDegreeMvPolynomial_27 hB g i) (uEqZero_4 isIntegralInProof_181)
          (aevalIdentity_133 isIntegralInProof_181 i) l)
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (matrixMvPolynomial_15 𝓛)
      (mvPolynomialInProof_366 𝓛 k) (A k) (boundedDegree_37 hB hS) (boundedDegreeMvPolynomial_30 hB g k) (uEqZero_5 isIntegralInProof_181)
          (aevalIdentity_126 isIntegralInProof_181 k) l)

end ExplicitBounds.NumberFieldAbc.ChartSizes
