import P.SiegelModularVarieties.ThetaCharacteristicMaps.SubMembershipMatrixCondition
import P.SiegelModularVarieties.ThetaCharacteristicMaps.SizeGtPosOfNeZero

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.N
open SiegelModularVarieties.SchemeSettingImpl Arithmetic.AbelianHeights Matrix Complex

section
open ExplicitAbelianVarieties NumberField Module

def factorialBound_15 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  factorialInProof g * (transcendentalEqFinrank G (denseInProof_4 g (factorialInProof g)) g (factorialInProof g)).factorial
def finiteDimensionalLeDegree (G : ℕ → ℕ) (g : ℕ) : ℕ := IsLeftHeightTheory.bound G (size (denseInProof_4 g (factorialInProof g)) g (factorialInProof g))
def rangeFactorial_8 (G : ℕ → ℕ) (g : ℕ) : ℕ := ∑ n ∈ Finset.range (finiteDimensionalLeDegree G g), G n + 1
def factorialRange_4 (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  finiteDimensionalLeDegree G g * (QExpansionSystems.systemInProof_2 (factorialInProof_20 g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (finiteDimensionalLeDegree G g), G n

theorem factorialBoundPos_2 (G : ℕ → ℕ) (g : ℕ) : 0 < factorialBound_15 G g := by unfold factorialBound_15 factorialInProof; positivity

theorem factorialRangeGt {G : ℕ → ℕ} (h : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 G fun n d => G n * d ^ (G n + 1)) (g M : ℕ) (M0 : M ≠ 0)
    (hM : factorialBound_15 G g ∣ M) : NumberFieldLogHeightCondition_4 g M fun d => factorialRange_4 G g M * d ^ rangeFactorial_8 G g := by
  have inlInr_2 : factorialInProof g ≠ 0 := by unfold factorialInProof; positivity
  have AlgebraicNumbersIsCMCondition_2 : 4 ∣ factorialInProof g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have k := boundGt h leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval
    (leAddLeftFree leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval) (even_iff_two_dvd.2 (dvd_trans (by norm_num) AlgebraicNumbersIsCMCondition_2))
    ((factorialMatrix g).mulNeZeroProdNeZeroIff addCommInProof reflTail inlInr_2) M0 hM
    ((factorialMatrix g).factorialInProof_78 addCommInProof reflTail neIffEvenTwo matrixCondition_15 keyElim (by positivity) M0 AlgebraicNumbersIsCMCondition_2
      ((dvd_mul_right _ _).trans hM))
  refine fun L _ _ z => (k L z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))
  beta_reduce
  rw [factorialRange_4, rangeFactorial_8, ← finiteDimensionalLeDegree, add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

end

theorem subMembership_38 {subMembership B' : ℕ → ℕ} {A' : ℕ → ℕ → ℕ} (h0 : ∀ g, 0 < subMembership g)
    (h : ∀ g M, M ≠ 0 → subMembership g ∣ M → ExplicitAbelianVarieties.NumberFieldLogHeightCondition_4 g M fun d => A' g M * d ^ B' g) : SubMembershipSubIffCondition subMembership A' B' := by
  refine fun g => ⟨h0 g, fun M hM hd τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := h g M hM.ne' hd
  choose n hn using fun i => spanBoundEqIntermediateField (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← powEqMul_4]
    refine Eq.trans ?_ (mulEqPow 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (subMemSubmodule.symm c) / ζ ^ n (subMemSubmodule.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ThetaCharacteristics.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, spanBound M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := subMemSubmodule.surjective c
      have h1 : algebraMap k ℂ (y i) = spanBound M τ i / spanBound M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := valueNeZero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : CharZeroDerivationRankGermData g M => y (subMemSubmodule.symm c) / ζ ^ n (subMemSubmodule.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (subMemSubmodule (g := g) (M := M)).symm y]
    refine ExplicitAbelianVarieties.logHeightIdentity_2 fun v c => ?_
    have hvImpl : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, hvImpl, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

theorem factorialBoundSize : SubMembershipSubIffCondition (factorialBound_15 PosDefIsUnitTheory.size) (factorialRange_4 PosDefIsUnitTheory.size) (rangeFactorial_8 PosDefIsUnitTheory.size) :=
  subMembership_38 (factorialBoundPos_2 _) (factorialRangeGt PosDefIsUnitTheory.sizeGt)

end SiegelModularVarieties.N
