import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt
import P.MixedShimuraVarieties.MixedShimuraData.IsSymmZeroIsSymm
import P.MixedShimuraVarieties.MixedShimuraData.ReLmImLm
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel.NumberFieldFinrankCondition_4
open Matrix Complex PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.arithmeticActionSubring
open PureShimura.L (idealIdentity idealIdentityIdentity_2 idealIdentityIdentity)
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData derivationInProof toR)
open SiegelModularVarieties.colIdentityMemValuationSubring (mulIdentity_12 oneIdentity_5)
open OptimalSubvarieties (analyticAtIdentity bkImpl mulMembership detEqFromCols e3Impl subringInProof_9 subalgebraInProof_3 LowLieCondition SubringSubalgebraCondition CharZeroSymplecticGroupCondition DetMatrixCondition low baseVarInProof submatrixIdentity_2 coeffMembership detEqUniv toC)
variable {n g r : ℕ}

def EvalElimCondition {ι κ : Type} (A : Matrix ι κ ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
section
variable {ι κ κ' : Type} {A : Matrix ι κ ℚ} {B : Matrix κ κ' ℚ} {c : ℚ}
theorem EvalElimCondition.mul [Fintype κ] (a : EvalElimCondition A) (b : EvalElimCondition B) : EvalElimCondition (A * B) := fun i j => Subring.sum_mem _ fun k _ => mul_mem (a i k) (b k j)
theorem EvalElimCondition.smul (a : EvalElimCondition A) (h : c ∈ (Int.castRingHom ℚ).range) : EvalElimCondition (c • A) := fun i j => mul_mem h (a i j)
theorem EvalElimCondition.existsCharZeroIsAlgClosed (a : EvalElimCondition A) : EvalElimCondition (-A) := fun i j => neg_mem (a i j)
theorem EvalElimCondition.algebraicIndependentEqZero (a : EvalElimCondition A) : EvalElimCondition Aᵀ := fun i j => a j i
theorem evalEqZero_11 : EvalElimCondition (0 : Matrix ι κ ℚ) := fun _ _ => zero_mem _
theorem z1Impl [DecidableEq ι] : EvalElimCondition (1 : Matrix ι ι ℚ) := fun i j => by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem derivationIff_6 {A : matrixSymplecticGroup g ℚ} : EvalElimCondition A ↔ ∃ B, A = derivationInProof B := ⟨fun h => by
  choose B e using fun i j => RingHom.mem_range.1 (h i j)
  exact ⟨of B, Matrix.ext fun i j => (e i j).symm⟩, fun ⟨B, e⟩ i j => ⟨B i j, by rw [e]; rfl⟩⟩
theorem castRingHomIdentity_4 (K : Type) [Field K] : (J (Fin g) ℤ).map (Int.castRingHom K) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem hvSurjective : EvalElimCondition (J (Fin g) ℚ) := derivationIff_6.2 ⟨_, (castRingHomIdentity_4 ℚ).symm⟩
theorem surjectiveReindexApply {a v v' S c d} (ha : EvalElimCondition a) (hvImpl : EvalElimCondition v) (hv' : EvalElimCondition v') (hS : EvalElimCondition S) (hc : EvalElimCondition c) (hd : EvalElimCondition d) :
    EvalElimCondition (detEqFromCols a v v' S c d : matrixSymplecticGroup (g + r) ℚ) := fun i j => by
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
  simp only [detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j
  exacts [ha _ _, zero_mem _, hvImpl _ _, hv' _ _, hc _ _, hS _ _, zero_mem _, zero_mem _, hd _ _]
theorem subringIdentity_34 {c : ℚ} {v : subringInProof_9 g r ℚ} (h : c ∈ (Int.castRingHom ℚ).range) (hvImpl : EvalElimCondition v) : EvalElimCondition (analyticAtIdentity c 0 v 0) :=
  surjectiveReindexApply evalEqZero_11 hvImpl (hvImpl.algebraicIndependentEqZero.mul hvSurjective).existsCharZeroIsAlgClosed evalEqZero_11 (z1Impl.smul (neg_mem h)) (z1Impl.smul h)
section
variable (K : Type) [Field K] [CharZero K]
theorem lowIdentity_17 {β : submoduleAddSubmonoid (g + r)} : baseVarInProof β ↔ ∀ j, β.1.map (Int.cast : ℤ → K) *ᵥ low K g j = low K g j :=
  forall_congr' fun j => by
    simp only [low, mulVec_single_one, funext_iff, col_apply, map_apply, Pi.single_apply]
    refine forall_congr' fun i => ?_
    split_ifs <;> norm_cast
theorem symplecticGroupMembership {B : matrixSymplecticGroup g ℤ} : B ∈ symplecticGroup (Fin g) ℤ ↔ B.map (Int.cast : ℤ → K) ∈ symplecticGroup (Fin g) K := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff', ← castRingHomIdentity_4 K, ← (Matrix.map_injective (f := Int.castRingHom K) Int.cast_injective).eq_iff]
  simp only [Matrix.map_mul]
  rfl
end

theorem conj (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (M : SubringSubalgebraCondition) (M2 : CharZeroSymplecticGroupCondition) (NumberFieldValuationCondition : DetMatrixCondition) {φ : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} (h : MvPolynomialIsHomogeneousCondition φ)
    (i0 : ∀ A, LowLieCondition A → φ A = 0 → A = 0) (existsEqNegOfNatSmul : ∀ A, LowLieCondition A → EvalElimCondition A → EvalElimCondition (φ A)) (w2Impl : ∃ B, EvalElimCondition B ∧ φ (submatrixIdentity_2 g r) = submatrixIdentity_2 g r + (2 : ℚ) • B)
    (zilberPinkConjectureEqToL : ∀ T ∈ detEqUniv g r, ∀ A, LowLieCondition A → OptimalSubvarieties.grImpl T = toC A → ∃ T' ∈ detEqUniv g r, OptimalSubvarieties.grImpl T' = toC (φ A)) :
    ∃ β : submoduleAddSubmonoid (g + r), baseVarInProof β ∧ ∀ A, LowLieCondition A → φ A * derivationInProof β.1 = derivationInProof β.1 * A := by
  rcases r with _ | r
  · have matrixInProof : ∀ A : matrixSymplecticGroup (g + 0) ℚ, SubringIsHomogeneousOneData A → LowLieCondition A := fun A a => ⟨a, 0, fun j => j.elim0⟩
    have pu : ∀ A : matrixSymplecticGroup (g + 0) ℂ, coeffMembership A = A := fun A => by ext (i | i) (j | j) <;> rfl
    have gc : ∀ T ∈ detEqUniv g 0, OptimalSubvarieties.grImpl T = OptimalSubvarieties.matrixInProof_12 (SiegelModularVarieties.ofRealIdentity T) := fun T t => (pu _).symm.trans
      ((congrArg coeffMembership (NumberFieldValuationCondition g 0 T t).2.2.1).trans ((M g 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
    have rtImpl : ∀ A : matrixSymplecticGroup (g + 0) ℚ, OptimalSubvarieties.matrixInProof_12 (toR A) = toC A := fun A => by ext; simp [OptimalSubvarieties.matrixInProof_12, toR, toC]
    obtain ⟨β, e⟩ := arithmeticActionSubring.valuationBound_6 l1 l2Impl φ (fun A a => (h.par A (matrixInProof A a)).1) (fun A B a b => h.colIdentity A B (matrixInProof A a) (matrixInProof B b))
      (fun B b => (h.surjectiveMulVec B (matrixInProof B b)).imp fun A a => ⟨a.1.1, a.2⟩) (fun A a => i0 A (matrixInProof A a)) (fun Y ⟨y, τ, t, e⟩ => by
        obtain ⟨T, t', e'⟩ := zilberPinkConjectureEqToL τ ⟨t.1, t⟩ Y (matrixInProof Y y) (by rw [gc τ ⟨t.1, t⟩, e, rtImpl])
        rw [gc T t', ← rtImpl] at e'
        exact ⟨(h.par Y (matrixInProof Y y)).1, T, t'.2, Matrix.map_injective ofReal_injective e'⟩)
      fun A a => derivationIff_6.1 (existsEqNegOfNatSmul _ (matrixInProof _ (mapMatrixIdentity_5 (Int.castRingHom ℚ) a)) (derivationIff_6.2 ⟨A, rfl⟩))
    exact ⟨β, fun j => j.elim0, fun A a => e A a.1⟩
  obtain ⟨γ, s, b, S, q, e, hvImpl, H⟩ := factorialBound M 0 h M2
  obtain ⟨B, onePoint_3, eB⟩ := w2Impl
  have hReflIdentity : EvalElimCondition γ := fun i k => by
    have := congrFun₂ (hvImpl (single k 0 1)) i 0
    rw [mul_single_apply_same, mul_one] at this
    exact this ▸ existsEqNegOfNatSmul _ (P M 0 _ submoduleInProof_50 isSymm_zero) (subringIdentity_34 (zero_mem _) fun i j => by
      rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) _ _
  obtain rfl : b = (2 : ℚ) • idealSpan B := by simpa [submatrixIdentity_2, idealSpanEqV] using congrArg idealSpan (e.symm.trans eB)
  obtain rfl : S = (2 : ℚ) • pS B := by simpa [submatrixIdentity_2, sIdentity_55] using congrArg pS (e.symm.trans eB)
  have toSubmoduleInProof : EvalElimCondition (idealSpan B) := fun _ _ => onePoint_3 _ _
  have subringInProof_19 := toSubmoduleInProof.smul (c := 2) ⟨2, rfl⟩
  obtain ⟨β, eβ⟩ := derivationIff_6.1 (show EvalElimCondition (mulMembership γ ((2 : ℚ) • idealSpan B) ((2 : ℚ)⁻¹ • (2 : ℚ) • pS B)) from
    surjectiveReindexApply hReflIdentity subringInProof_19 ((subringInProof_19.algebraicIndependentEqZero.mul hvSurjective).mul hReflIdentity).existsCharZeroIsAlgClosed (by
      rw [Matrix.mul_smul, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
      exact fun i j => sub_mem (onePoint_3 _ _) ((subringInProof_19.algebraicIndependentEqZero.mul hvSurjective).mul toSubmoduleInProof i j)) z1Impl z1Impl)
  obtain ⟨p1, p2⟩ := (((M2 g (r + 1)).1 ℚ).1 _).2 ⟨γ, s, _, _, q.smul _, eβ.symm⟩
  exact ⟨⟨β, (symplecticGroupMembership ℚ).2 p1⟩, (lowIdentity_17 ℚ).2 p2, eβ ▸ H⟩

variable {𝔲 : OptimalSubvarieties.Sub r} {D : Datum n} {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} {β β' : submoduleAddSubmonoid (g + r)} {a a' : FlipCondition n ℤ}
section
variable (K : Type) [Field K] [CharZero K]
theorem castIdentity_11 (x : MatrixMvPolynomialCondition n ℚ) : finrankLeMinpoly ρ K (ofRealIdentity_3 K x) = (ρ x).map Rat.cast := by
  have : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul]
  rw [this]
  ext i j
  simp [finrankLeMinpoly, Fintype.linearCombination_apply, Matrix.sum_apply, ofRealIdentity_3]
theorem castInProof_22 (a : FlipCondition n ℤ) (x : MatrixMvPolynomialCondition n ℚ) : ofRealIdentity_3 K (a.map Int.cast *ᵥ x) = a.map Int.cast *ᵥ ofRealIdentity_3 K x :=
  funext fun i => by simp [ofRealIdentity_3, mulVec, dotProduct]
theorem castHomMapMulVecEq (x y : MatrixMvPolynomialCondition n ℚ) : ofRealIdentity_3 K (ad D.L ℚ x *ᵥ y) = ad D.L K (ofRealIdentity_3 K x) *ᵥ ofRealIdentity_3 K y :=
  funext fun i => ((Rat.castHom K).map_mulVec _ y i).trans (by rw [S.algebraMapIdentity_2]; rfl)
theorem ofRealEqOne : Function.Injective (ofRealIdentity_3 K : MatrixMvPolynomialCondition n ℚ → _) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
omit [CharZero K] in
theorem linearIndependentMemSubmodule {f : MatrixMvPolynomialCondition n K →ₗ[K] matrixSymplecticGroup g K} {a : FlipCondition n K} {p : matrixSymplecticGroup g K} (h : ∀ i, f (a *ᵥ Pi.single i 1) * p = p * f (Pi.single i 1))
    (x : MatrixMvPolynomialCondition n K) : f (a *ᵥ x) * p = p * f x := by
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]
end
theorem castIdentity_59 (a : FlipCondition n ℤ) (b : MatrixMvPolynomialCondition n ℤ) : zeroLocusGt (a *ᵥ b) = a.map Int.cast *ᵥ zeroLocusGt b := funext fun i => by simp [zeroLocusGt, mulVec, dotProduct]
variable (ρ) in
def subalgebraInProof_9 (β : submoduleAddSubmonoid (g + r)) (a : FlipCondition n ℤ) : Prop := ∀ x, ρ (a.map Int.cast *ᵥ x) * derivationInProof β.1 = derivationInProof β.1 * ρ x
theorem subalgebraInProof_9.mul (h : subalgebraInProof_9 ρ β a) (h' : subalgebraInProof_9 ρ β' a') : subalgebraInProof_9 ρ (β * β') (a * a') := fun x => by
  rw [show (a * a').map (Int.cast : ℤ → ℚ) = a.map Int.cast * a'.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℚ),
    ← mulVec_mulVec, show derivationInProof (β * β').1 = derivationInProof β.1 * derivationInProof β'.1 from mulIdentity_12 _ _, ← mul_assoc, h, mul_assoc, h', mul_assoc]
theorem lieLeNorm (β : submoduleAddSubmonoid g) : derivationInProof β.1 * derivationInProof (β⁻¹).1 = 1 ∧ derivationInProof (β⁻¹).1 * derivationInProof β.1 = 1 :=
  ⟨(mulIdentity_12 _ _).symm.trans ((congrArg (derivationInProof ·.1) (mul_inv_cancel β)).trans oneIdentity_5),
    (mulIdentity_12 _ _).symm.trans ((congrArg (derivationInProof ·.1) (inv_mul_cancel β)).trans oneIdentity_5)⟩
theorem subalgebraInProof_9.fderivIdentity {γ : memPts n} (h : subalgebraInProof_9 ρ β γ.1) : subalgebraInProof_9 ρ β⁻¹ (γ⁻¹).1 := fun x => by
  have := h (idealIdentity ℚ γ⁻¹ *ᵥ x)
  rw [mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec] at this
  rw [← one_mul (ρ _ * _), ← (lieLeNorm β).2, mul_assoc, ← mul_assoc (derivationInProof β.1), ← this, mul_assoc, (lieLeNorm β).1, mul_one]
theorem subalgebraIffCast : subalgebraInProof_9 ρ 1 a ↔ ∀ x, ρ (a.map Int.cast *ᵥ x) = ρ x := forall_congr' fun x => by
  rw [show derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 from oneIdentity_5, mul_one, one_mul]
theorem subalgebraInProof_9.ad (K : Type) [Field K] [CharZero K] (p : baseVarInProof β) (h : subalgebraInProof_9 ρ β a) : AdImpl ρ K (β.1.map Int.cast) (a.map Int.cast) :=
  ⟨(symplecticGroupMembership K).1 β.2, (lowIdentity_17 K).1 p, linearIndependentMemSubmodule K fun i => by
    have := congrArg (·.map (Rat.castHom K)) (h (Pi.single i 1))
    simp only [Matrix.map_mul] at this
    rw [show (Pi.single i 1 : MatrixMvPolynomialCondition n K) = ofRealIdentity_3 K (Pi.single i 1) from funext fun j => by by_cases e : j = i <;> simp [ofRealIdentity_3, e],
      ← castInProof_22, castIdentity_11, castIdentity_11, show β.1.map (Int.cast : ℤ → K) = (derivationInProof β.1).map (Rat.castHom K) by ext; simp [derivationInProof]]
    exact this⟩
theorem existsSubalgebra_13 (Q : PbImpl 𝔲 D ρ) (p : baseVarInProof β) (p' : baseVarInProof β⁻¹) : ∃ a, subalgebraInProof_9 ρ β a := by
  have s : (derivationInProof (β⁻¹).1)ᵀ * J _ ℚ * derivationInProof (β⁻¹).1 = J _ ℚ := SymplecticGroup.mem_iff'.1 ((symplecticGroupMembership ℚ).1 (β⁻¹).2)
  have s1 : J _ ℚ * derivationInProof β.1 = (derivationInProof (β⁻¹).1)ᵀ * J _ ℚ := by rw [← s, mul_assoc, (lieLeNorm β).2, mul_one, s]
  have s2 : (derivationInProof β.1)ᵀ * J _ ℚ = J _ ℚ * derivationInProof (β⁻¹).1 := by
    have := congrArg transpose s1
    rwa [transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg, neg_mul, neg_inj] at this
  have : ∀ i, ∃ b, ρ (zeroLocusGt b) = derivationInProof β.1 * ρ (Pi.single i 1) * derivationInProof (β⁻¹).1 := fun i => by
    obtain ⟨B, eB⟩ := (Q.int (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [zeroLocusGt, e]⟩
    obtain ⟨u, c, v⟩ := (Q.mulMemLinearMap _).2 ⟨Pi.single i 1, rfl⟩
    obtain ⟨x, e⟩ := (Q.mulMemLinearMap (derivationInProof β.1 * ρ (Pi.single i 1) * derivationInProof (β⁻¹).1)).1 ⟨by
      rw [SubringIsHomogeneousOneData, transpose_mul, transpose_mul, mul_assoc, mul_assoc, s2, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), s1,
        ← mul_assoc _ (J _ ℚ), mul_assoc _ (J _ ℚ) (ρ _), mul_assoc _ (J _ ℚ * _), ← mul_add, ← add_mul, u, zero_mul, mul_zero], c, fun j => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show derivationInProof (β⁻¹).1 *ᵥ _ = _ from (lowIdentity_17 ℚ).1 p' j, v, mulVec_smul,
        show derivationInProof β.1 *ᵥ _ = _ from (lowIdentity_17 ℚ).1 p j]⟩
    obtain ⟨b, rfl⟩ := (Q.int x).2 ⟨β.1 * B * (β⁻¹).1, by rw [e, eB, mulIdentity_12, mulIdentity_12]⟩
    exact ⟨b, e⟩
  choose b hb using this
  refine ⟨(of b)ᵀ, linearIndependentMemSubmodule ℚ fun i => ?_⟩
  rw [mulVec_single_one]
  change ρ (zeroLocusGt (b i)) * _ = _
  rw [hb, mul_assoc, (lieLeNorm β).2, mul_one]
theorem existsMemPtsSubalgebra (M2 : CharZeroSymplecticGroupCondition) (Q : PbImpl 𝔲 D ρ) (β : submoduleAddSubmonoid (g + r)) (p : baseVarInProof β) : ∃ γ : memPts n, subalgebraInProof_9 ρ β γ.1 := by
  obtain ⟨G, hG⟩ := (M2 g r).2.1
  have p' := (hG _).1 (G.inv_mem ((hG β).2 p))
  obtain ⟨a, h⟩ := existsSubalgebra_13 Q p p'
  obtain ⟨a', h'⟩ := existsSubalgebra_13 Q p' (by rwa [inv_inv])
  have e : a * a' = 1 := Matrix.map_injective (Int.cast_injective (α := ℚ)) (normIdentity_5 fun x => by
    have := h.mul h'
    rw [mul_inv_cancel, subalgebraIffCast] at this
    simpa using Q.inj (this x))
  exact ⟨⟨a, a', e, mul_eq_one_comm.1 e⟩, h⟩
theorem existsBaseVarSubalgebra (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (M : SubringSubalgebraCondition) (M2 : CharZeroSymplecticGroupCondition) (NumberFieldValuationCondition : DetMatrixCondition) (Q : PbImpl 𝔲 D ρ) {μ₀} (pt : ∀ μ, μ ∈ hermitianDomain D μ₀ ↔ ∃ T, ComplexStructureMatchesParam ρ T μ)
    {δ : memPts n} (h : ArithmeticActionCondition_2 D μ₀ (idealIdentity ℝ δ)) {z} (hz : idealIdentity ℚ δ *ᵥ D.w = D.w + (2 : ℚ) • zeroLocusGt z) : ∃ β, baseVarInProof β ∧ subalgebraInProof_9 ρ β δ.1 := by
  obtain ⟨l, hl⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.inj)
  obtain ⟨φ, e⟩ : ∃ φ : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ, ∀ x, φ (ρ x) = ρ (idealIdentity ℚ δ *ᵥ x) :=
    ⟨ρ ∘ₗ (idealIdentity ℚ δ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => ρ (idealIdentity ℚ δ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  have pr : ∀ x, LowLieCondition (ρ x) := fun x => (Q.mulMemLinearMap _).2 ⟨x, rfl⟩
  have i2Impl : (2 * I : ℂ) ≠ 0 := by simp
  refine (conj l1 l2Impl M M2 NumberFieldValuationCondition (φ := φ) ⟨fun A s => ?_, fun A B s s' => ?_, fun A s => ?_, fun S q => ?fx⟩ (fun A s z => ?_) (fun A s z => ?_)
    ⟨-ρ (zeroLocusGt z), (derivationIff_6.2 ((Q.int _).1 ⟨z, rfl⟩)).existsCharZeroIsAlgClosed, by
      rw [← neg_neg (submatrixIdentity_2 g r), ← Q.w, map_neg, e, hz, map_add, map_smul, neg_add, smul_neg]⟩
    fun T t A s c => ?_).imp fun β q => ⟨q.1, fun x => (congrArg (· * _) (e x).symm).trans (q.2 _ (pr x))⟩
  case fx =>
    obtain ⟨x, ex⟩ := (Q.mulMemLinearMap _).1 (P M 0 0 submoduleInProof_50 q)
    have : ad D.L ℚ D.w *ᵥ x = (2 : ℚ) • x := Q.inj (by
      rw [Q.colIdentity, Q.w, map_smul, ex, neg_mul, mul_neg, neg_sub_neg, submatrixIdentity_2, b2Impl M submoduleInProof_50, smul M]; simp [valueEqZero_104])
    rw [← ex, e, ofRealEqOne ℝ ((castInProof_22 ℝ _ x).trans (h.2.2.1 _ (show ad D.L ℝ _ *ᵥ _ = _ by
      rw [← castHomMapMulVecEq, this]; ext; simp [ofRealIdentity_3])))]
  all_goals obtain ⟨x, rfl⟩ := (Q.mulMemLinearMap _).1 s
  · exact e x ▸ pr _
  · obtain ⟨y, rfl⟩ := (Q.mulMemLinearMap _).1 s'
    rw [← Q.colIdentity, e, e, e, ← Q.colIdentity]
    refine congrArg ρ (ofRealEqOne ℝ ?_)
    rw [castInProof_22, castHomMapMulVecEq, castHomMapMulVecEq, castInProof_22, castInProof_22, mulVec_mulVec, h.2.1, mulVec_mulVec]
  · exact ⟨_, pr (idealIdentity ℚ δ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (idealIdentityIdentity δ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (idealIdentityIdentity δ).2, ← mulVec_mulVec, Q.inj ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero, map_zero]
  · obtain ⟨b, rfl⟩ := (Q.int x).2 (derivationIff_6.1 z)
    exact e _ ▸ derivationIff_6.2 ((Q.int _).1 ⟨_, (castIdentity_59 _ b).symm⟩)
  · obtain ⟨T', t', c'⟩ := (pt _).1 (h.2.2.2.le ⟨(2 * I : ℂ)⁻¹ • ofRealIdentity_3 ℂ x, (pt _).2 ⟨T, t, by
      rw [map_smul, smul_inv_smul₀ i2Impl, castIdentity_11]; exact c⟩, rfl⟩)
    refine ⟨T', t', ?_⟩
    beta_reduce at c'
    rw [c', e, mulVec_smul, map_smul, smul_inv_smul₀ i2Impl, show (idealIdentity ℝ δ).map ofReal = δ.1.map Int.cast by ext; simp, ← castInProof_22, castIdentity_11]
    rfl

theorem intDerivationIff (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (M : SubringSubalgebraCondition) (M2 : CharZeroSymplecticGroupCondition) (NumberFieldValuationCondition : DetMatrixCondition) (pts : FamIsAlgClosedCondition) (subringCoefficientNormMap : ValuationSubringMvPolynomial_6) : SubringCharZeroCondition_4 := by
  rintro n g r 𝔲 D ρ T₀ μ₀ Q h₀ Λ hΛ ⟨G, hG⟩
  choose! A hA using existsMemPtsSubalgebra M2 Q
  obtain ⟨w, vAddRingChar⟩ := (Q.int D.w).2 (derivationIff_6.1 (Q.w ▸ (subringIdentity_34 (one_mem _) evalEqZero_11).existsCharZeroIsAlgClosed))
  let t := fun k : Fin n → ZMod 2 => Classical.epsilon fun γ : memPts n => γ ∈ S.subringInProof_15 D μ₀ ∧ (fun i => ((γ.1 *ᵥ w) i : ZMod 2)) = k
  refine ⟨⟨⟨⟨{γ | ∃ β ∈ Λ, subalgebraInProof_9 ρ β γ.1}, fun ⟨β, b, h⟩ ⟨β', b', h'⟩ => ⟨_, Λ.mul_mem b b', h.mul h'⟩⟩,
    1, Λ.one_mem, subalgebraIffCast.2 fun x => by simp⟩, fun ⟨β, b, h⟩ => ⟨_, Λ.inv_mem b, h.fderivIdentity⟩⟩,
    ⟨fun γ ⟨β, b, h⟩ => (subringCoefficientNormMap n g r 𝔲 D ρ T₀ μ₀ Q h₀).1 _ _ (h.ad ℝ (hΛ β b)), Set.image2 (fun k β => t k * A β) Set.univ G,
      Set.finite_univ.image2 _ G.finite_toSet, fun γ h => ?_⟩,
    fun γ ⟨β, b, h⟩ => ⟨β, b, h.ad ℚ (hΛ β b)⟩, fun β b => ⟨A β, ⟨β, b, hA β (hΛ β b)⟩, (hA β (hΛ β b)).ad ℚ (hΛ β b)⟩⟩
  obtain ⟨k, h1, h2⟩ : ∃ k, t k ∈ S.subringInProof_15 D μ₀ ∧ (fun i => (((t k).1 *ᵥ w) i : ZMod 2)) = fun i => ((γ.1 *ᵥ w) i : ZMod 2) :=
    ⟨_, Classical.epsilon_spec (p := fun γ' : memPts n => γ' ∈ S.subringInProof_15 D μ₀ ∧ (fun i => ((γ'.1 *ᵥ w) i : ZMod 2)) = _) ⟨γ, h, rfl⟩⟩
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun h2 i)
  have e : idealIdentity ℚ γ *ᵥ zeroLocusGt w = idealIdentity ℚ (t k) *ᵥ zeroLocusGt w + (2 : ℚ) • zeroLocusGt z := by
    rw [← castIdentity_59, ← castIdentity_59]
    funext i
    simp only [zeroLocusGt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast eq_add_of_sub_eq' (hz i)
  obtain ⟨β, p, q⟩ := existsBaseVarSubalgebra l1 l2Impl M M2 NumberFieldValuationCondition Q (pts n g r 𝔲 D ρ T₀ μ₀ Q h₀).2 ((S.subringInProof_15 D μ₀).mul_mem ((S.subringInProof_15 D μ₀).inv_mem h1) h)
    (z := ((t k)⁻¹).1 *ᵥ z) (by
      rw [vAddRingChar, idealIdentityIdentity_2, ← mulVec_mulVec, e, mulVec_add, mulVec_mulVec, (idealIdentityIdentity _).2, one_mulVec, mulVec_smul, castIdentity_59])
  obtain ⟨β', b, p', m⟩ := hG β p
  refine ⟨_, ⟨k, trivial, β', b, rfl⟩, _, m, ?_⟩
  rw [_root_.mul_inv_rev, mul_assoc]
  exact (hA β' p').fderivIdentity.mul q
theorem isIntegralDistinct (a : SubmoduleFrameSubalgebraEmbGraphData) : FamIsAlgClosedCondition → ValuationSubringMvPolynomial_6 → SubringCharZeroCondition_4 := intDerivationIff a.G.f.coefficientNormInProof_4 a.G.f.coeffX a.l.extInProof_7 a.l.extInProof_10 a.l.extInProof_9
end MixedShimura.SiegelModel.NumberFieldFinrankCondition_4
