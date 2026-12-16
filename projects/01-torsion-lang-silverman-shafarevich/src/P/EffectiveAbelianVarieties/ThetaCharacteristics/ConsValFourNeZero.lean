import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FourNeZeroDenNz
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SmulSndSmulFst
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : ZmultiplesCarrier n → k} {a a' b b' : ZmultiplesCarrier n}
open ChartsAndUniformization.AddSubAssocZsmulOneTheory

theorem mulIdentity_381 (E : ℚ → k) {β : ZmultiplesCarrier n} (h : 4 • β ∈ submoduleInProof_19 n) : ∃ (i : toLexInProof n 4) (t : ℚ),
    ∀ θ, EvenSubmoduleCardZmultiplesData 2 E θ → ∀ A, T E θ A β = E t * T E θ A (natDegreeEqEval i) := by
  obtain ⟨z, hz⟩ := isIntegralIff_2.1 h
  obtain ⟨i, hl, -⟩ := subIdentity_37 four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = natDegreeEqEval i + l := ⟨β - natDegreeEqEval i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + subIsSymm (natDegreeEqEval i) l, fun θ h A => ?_⟩
  rw [T, T, ← add_assoc, h.mapsToIdentity _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [smulSndEq, map_add, LinearMap.add_apply, dotProductCommEq_3 l A]
  congr 2
  ring

theorem submoduleMembership_72 {β : ZmultiplesCarrier n} (h : 2 • β ∈ submoduleInProof_19 n) : 4 • β ∈ submoduleInProof_19 n := evalMemPow h

theorem mulIdentity_1404 (h : EvenSubmoduleCardZmultiplesData 2 E θ) (h' : EvenSubmoduleCardZmultiplesData 2 E θ') {c : k} (p : subIffIdeal 4 E θ a = c • subIffIdeal 4 E θ' a')
    {β : ZmultiplesCarrier n} (m : 4 • β ∈ submoduleInProof_19 n) : T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  obtain ⟨i, t, e⟩ := mulIdentity_381 E m
  rw [e θ h, e θ' h', show T E θ (4 • a) (natDegreeEqEval i) = c * T E θ' (4 • a') (natDegreeEqEval i) from congrFun p i]
  ring

theorem submoduleAddComm (d : algebraMapIdentity_8 a) (d' : algebraMapIdentity_8 b) : algebraMapIdentity_8 (a + b) ∧ algebraMapIdentity_8 (a - b) ∧ algebraMapIdentity_8 (4 • a) := by
  obtain ⟨i, p⟩ := d
  obtain ⟨j, q⟩ := d'
  have p' : 2 ^ (i + j) • a ∈ submoduleInProof_19 n := by rw [add_comm, pow_add, mul_smul]; exact nsmul_mem p _
  have q' : 2 ^ (i + j) • b ∈ submoduleInProof_19 n := by rw [pow_add, mul_smul]; exact nsmul_mem q _
  exact ⟨⟨_, by rw [smul_add]; exact add_mem p' q'⟩, ⟨_, by rw [smul_sub]; exact sub_mem p' q'⟩,
    i, by rw [smul_comm]; exact nsmul_mem p 4⟩

theorem valueNeZero_466 (h : EvenSubmoduleCardZmultiplesData 2 E θ) (s : submoduleAddSubmonoid θ) (d : algebraMapIdentity_8 a) : ∃ i, subIffIdeal 4 E θ a i ≠ 0 := by
  obtain ⟨b, b₁, b₂⟩ := s _ (submoduleAddComm d d).2.2
  obtain ⟨i, t, e⟩ := mulIdentity_381 E (submoduleMembership_72 b₁)
  exact ⟨i, right_ne_zero_of_mul ((e θ h (4 • a)).symm.trans_ne (mul_ne_zero (algebraMapNeZero_2 h _) b₂))⟩

theorem cardEqSum (E : ℚ → k) (β : Fin 4 → ZmultiplesCarrier n) (h₁ : ∀ j, 4 • β j ∈ submoduleInProof_19 n) (h₂ : 2 • ∑ j, β j ∈ submoduleInProof_19 n) :
    ∃ (κ : toLexInProof n 2 → k) (ι : toLexInProof n 2 → Fin 4 → toLexInProof n 4), ∀ θ, ratFuncSubmodule E θ → ∀ (A : Fin 4 → ZmultiplesCarrier n) (B : ZmultiplesCarrier n),
      ∑ j, A j = 2 • B → 2 ^ Fintype.card n * ∏ j, T E θ (A j) (β j) =
        ∑ b, κ b * ∏ j, T E θ (A j - B) (natDegreeEqEval (ι b j)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = 2 • δ := ⟨(2 : ℚ)⁻¹ • ∑ j, β j, by module⟩
  choose ι u hu using fun (b : toLexInProof n 2) j => mulIdentity_381 E (β := β j - δ + natDegreeEqEval b) (by
    rw [smul_add, smul_sub]
    exact add_mem (sub_mem (h₁ j) (by rwa [show 4 • δ = 2 • 2 • δ by module, ← hδ]))
      (submoduleMembership_72 (castNeZeroFieldSimpMem two_ne_zero b)))
  refine ⟨fun b => E (-subIsSymm (natDegreeEqEval b) (2 • δ)) * ∏ j, E (u b j), ι, fun θ R A B hA => ?_⟩
  have h := R.matrixInProof_21
  have s1 : ∀ (A : Fin 4 → ZmultiplesCarrier n) B, ∑ j, A j = 2 • B → ∑ j, (A j - B) = -(2 • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(2 • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := R.prodLeSum fun i => A i - B + (β i - δ)
  rw [s2] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (2 : ℚ)⁻¹ • -(2 • (B + δ)) = A j + β j := fun j => by module
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib]
  rw [mul_left_comm, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e3Impl := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin 4)) = _)
    fun j _ => hu b j θ h (A j - B)
  simp only [T, Finset.prod_mul_distrib, ← add_assoc] at e3Impl
  simp only [← add_assoc, add_sub_assoc'] at e3Impl ⊢
  rw [mul_assoc _ (∏ j, E (u b j)), ← e3Impl]
  have e4 : ∑ j, subIsSymm (β j) (A j) + subIsSymm (natDegreeEqEval b) (-(2 • (B + δ))) =
      -subIsSymm (natDegreeEqEval b) (2 • δ) + ∑ j, subIsSymm (β j - δ + natDegreeEqEval b) (A j - B) := by
    simp only [smulSndEq, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [iccEqW_2 h, iccEqW_2 h, ← mul_assoc, ← h.add, e4, h.add]
  ring

variable (h : ratFuncSubmodule E θ) (h' : ratFuncSubmodule E θ') (t : (2 : k) ≠ 0) (s : submoduleAddSubmonoid θ) (s' : submoduleAddSubmonoid θ') (o : PrImpl E θ θ' 0 0)
include h h'

theorem PrImpl.existsCharZeroIsAlgClosed (p : PrImpl E θ θ' a a') : PrImpl E θ θ' (-a) (-a') := by
  obtain ⟨c, c₀, p⟩ := p
  refine ⟨c, c₀, funext fun i => ?_⟩
  change T E θ (4 • -a) (natDegreeEqEval i) = c * T E θ' (4 • -a') (natDegreeEqEval i)
  rw [smul_neg, smul_neg, ← neg_neg (natDegreeEqEval i), negAddEvenEq h.matrixInProof_21, negAddEvenEq h'.matrixInProof_21]
  exact mulIdentity_1404 h.matrixInProof_21 h'.matrixInProof_21 p (smul_neg 4 (natDegreeEqEval i) ▸ neg_mem (castNeZeroFieldSimpMem four_ne_zero i))

theorem PrImpl.mapsToIdentity (p : PrImpl E θ θ' a a') (l : b - a ∈ submoduleInProof_19 n) (l' : b' - a' ∈ submoduleInProof_19 n) : PrImpl E θ θ' b b' := by
  obtain ⟨c, c₀, p⟩ := p
  have e := addEqPow_14 h.matrixInProof_21 a l
  have e' := addEqPow_14 h'.matrixInProof_21 a' l'
  rw [add_sub_cancel] at e e'
  exact ⟨_, mul_ne_zero (mul_ne_zero (algebraMapNeZero_2 h.matrixInProof_21 _) c₀) (inv_ne_zero (algebraMapNeZero_2 h.matrixInProof_21 _)), by
    rw [e, e', p, smul_smul, smul_smul]
    exact congrArg (· • _) (inv_mul_cancel_right₀ (algebraMapNeZero_2 h.matrixInProof_21 _) _).symm⟩

include t s s' o

theorem PrImpl.add (d : algebraMapIdentity_8 a) (d' : algebraMapIdentity_8 b) (p : PrImpl E θ θ' a a') (q : PrImpl E θ θ' b b') :
    PrImpl E θ θ' (a + b) (a' + b') := by
  obtain ⟨c₁, n₁, p₁⟩ := p.existsCharZeroIsAlgClosed h h'
  obtain ⟨c₂, n₂, p₂⟩ := q.existsCharZeroIsAlgClosed h h'
  obtain ⟨c₃, n₃, p₃⟩ := q
  obtain ⟨c₀, n₀, p₀⟩ := o
  obtain ⟨j, hj⟩ := valueNeZero_466 h.matrixInProof_21 s (submoduleAddComm d d').2.1
  obtain ⟨i₀, hi⟩ := valueNeZero_466 h.matrixInProof_21 s (submoduleAddComm d d').1
  have m := fun i : toLexInProof n 4 => castNeZeroFieldSimpMem four_ne_zero i
  have key : ∀ i, subIffIdeal 4 E θ (a + b) i * (c₀ ^ 2 * subIffIdeal 4 E θ (a - b) j) =
      c₃ * c₂ * c₁ ^ 2 * subIffIdeal 4 E θ' (a' - b') j * subIffIdeal 4 E θ' (a' + b') i := fun i => by
    obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
    have hSubmoduleEqBy_57 : 4 • -(natDegreeEqEval i + natDegreeEqEval j) ∈ submoduleInProof_19 n := by
      rw [smul_neg, smul_add]; exact neg_mem (add_mem (m i) (m j))
    obtain ⟨y, y₁, y₂⟩ := s (-(natDegreeEqEval i + natDegreeEqEval j)) ⟨2, hSubmoduleEqBy_57⟩
    rw [zero_add] at x₂
    have my : 4 • (-(natDegreeEqEval i + natDegreeEqEval j) + y) ∈ submoduleInProof_19 n := smul_add 4 _ y ▸ add_mem hSubmoduleEqBy_57 (submoduleMembership_72 y₁)
    obtain ⟨κ, ι, H⟩ := cardEqSum E ![natDegreeEqEval i, natDegreeEqEval j, -(natDegreeEqEval i + natDegreeEqEval j) + y, x]
      (by
        intro l
        fin_cases l
        exacts [m i, m j, my, submoduleMembership_72 x₁])
      (by
        convert add_mem x₁ y₁ using 1
        simp only [Fin.sum_univ_four, cons_val]
        module)
    have R : ∀ θ, ratFuncSubmodule E θ → ∀ a b : ZmultiplesCarrier n, 2 ^ Fintype.card n * (subIffIdeal 4 E θ (a + b) i *
        subIffIdeal 4 E θ (a - b) j * T E θ (4 • 0) (-(natDegreeEqEval i + natDegreeEqEval j) + y) * T E θ (4 • 0) x) =
        ∑ l, κ l * (subIffIdeal 4 E θ b (ι l 0) * subIffIdeal 4 E θ (-b) (ι l 1) * subIffIdeal 4 E θ (-a) (ι l 2) *
          subIffIdeal 4 E θ (-a) (ι l 3)) := fun θ h a b => by
      have := H θ h ![4 • (a + b), 4 • (a - b), 4 • 0, 4 • 0] (4 • a) (by
        simp only [Fin.sum_univ_four, cons_val]
        module)
      simp only [Fin.prod_univ_four, cons_val, show 4 • (a + b) - 4 • a = 4 • b by module,
        show 4 • (a - b) - 4 • a = 4 • -b by module,
        show 4 • (0 : ZmultiplesCarrier n) - 4 • a = 4 • -a by module] at this
      exact this
    have e := R θ h a b
    have e' := R θ' h' a' b'
    have z₁ := mulIdentity_1404 h.matrixInProof_21 h'.matrixInProof_21 p₀ my
    have z₂ := mulIdentity_1404 h.matrixInProof_21 h'.matrixInProof_21 p₀ (submoduleMembership_72 x₁)
    have w₁ : T E θ' (4 • 0) (-(natDegreeEqEval i + natDegreeEqEval j) + y) ≠ 0 :=
      right_ne_zero_of_mul (z₁.symm.trans_ne (by rwa [smul_zero, minIdentity h.matrixInProof_21]))
    have w₂ : T E θ' (4 • 0) x ≠ 0 :=
      right_ne_zero_of_mul (z₂.symm.trans_ne (by rwa [smul_zero, minIdentity h.matrixInProof_21]))
    rw [z₁, z₂, p₁, p₂, p₃] at e
    have e₂ := congrArg (c₃ * c₂ * c₁ ^ 2 * ·) e'
    simp only [Finset.mul_sum] at e₂
    have e₃ := e.trans ((Finset.sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring).trans e₂.symm)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card n) t) (mul_ne_zero w₁ w₂)) ?_
    linear_combination e₃
  have w := mul_ne_zero (pow_ne_zero 2 n₀) hj
  refine ⟨c₃ * c₂ * c₁ ^ 2 * subIffIdeal 4 E θ' (a' - b') j / (c₀ ^ 2 * subIffIdeal 4 E θ (a - b) j),
    div_ne_zero (left_ne_zero_of_mul ((key i₀).symm.trans_ne (mul_ne_zero hi w))) w,
    funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ w]

end ThetaConstants.K

end
