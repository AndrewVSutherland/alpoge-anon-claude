import P.SpecialClosureComplexity.AdicRootDecompositions.Subalgebra2
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
theorem subalgebraInProof_167 [PureShimuraBounds.T.Sc] (hG : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) (hE : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) (hU : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_4) : PureShimura.AdicIndexBounds.T.subalgebraInProof_13 := by
  intro c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := hG c
  obtain ⟨etaleCoordinates, hCE⟩ := hE c
  obtain ⟨prodMapInProof, hCUImpl⟩ := hU c
  refine ⟨2 * prodMapInProof + 2 * RangeStepCondition_2 + 2, ?_⟩
  intro n L K _ _ v b hok V h r Q I hz hh hV hDistLeMul h0 hsmImpl finjInProof hQ
  have hb := oneLeB_2 L v hok
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hle : ∀ k ≤ 2 * prodMapInProof + 2 * RangeStepCondition_2 + 2, b ^ k * r < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0) hsmImpl
  have hAdjoinMembership_4 := inclInProof_2 n L K v b hok h hz hh
  obtain ⟨hIdealIdentityNotMem, -, -⟩ := hCE n L K v b hok
  have hNegMemIdentity : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h hDistLeMul x hx
  obtain ⟨hAlgebraMapNeZero_2, hIic_7, hIic_3, hIic_5⟩ := hAdjoinMembership_4 (Set.Iic 0)
  obtain ⟨hFinj, -, hFinj_2, hFrameIdentity_5⟩ := hQ 0 finjInProof
  let f : Q 0 →ₗ[K] (V ⊓ lo L h 0 : Submodule K (MatrixMvPolynomialCondition n K)) :=
    { toFun := fun x => ⟨hAlgebraMapNeZero_2 *ᵥ x.1, vMembership_10 hNegMemIdentity hIic_7 (hFinj x.2), keySubmoduleMem L hIic_5 hz _⟩
      map_add' := fun x y => by ext1; simp [mulVec_add]
      map_smul' := fun a x => by ext1; simp [mulVec_smul] }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : hAlgebraMapNeZero_2 *ᵥ x.1 = 0 := congrArg Subtype.val hx
    have : x.1 = 0 := zEqZero_6 L v hIic_5 hIic_3 (hp RangeStepCondition_2) hx' h0 (hle RangeStepCondition_2 (by omega))
      (fun s s0 hs => by obtain ⟨y, hy, -, hy2⟩ := hFinj_2 x.1 x.2 s s0 hs; exact ⟨y, hy, hy2⟩)
    exact Subtype.ext this
  have hInjectiveIffSurjectiveIdentity : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective finj) hFrameIdentity_5)).1 finj
  have listHeightLog : h ∈ V ⊓ lo L h 0 := ⟨hDistLeMul, leISupOfLeLe_3 L h 0 ((iffEndMemEigenspaceIff_2 L).2 (by rw [PureShimura.L.valueEqZero_5]; simp))⟩
  obtain ⟨q0, hq0Impl⟩ := hInjectiveIffSurjectiveIdentity ⟨h, listHeightLog⟩
  have hConstantCoeffEqZero_2 : hAlgebraMapNeZero_2 *ᵥ q0.1 = h := congrArg Subtype.val hq0Impl
  set m := q0.1 - h with hm
  have hSupportSubsetV : m ∈ V := V.sub_mem (hFinj q0.2) hDistLeMul
  have hmpos : m ∈ lo L (-h) (-1) := by
    have := subMembership_28 L hIic_5 hz q0.1; rw [hConstantCoeffEqZero_2] at this; simpa using this
  have hmb : subringInProof v (b ^ (RangeStepCondition_2 + 1) * r) m := by
    obtain ⟨s, s0, hs, hminImpl⟩ := sLeT_4 v q0.1
    obtain ⟨y, hy, -, hy2⟩ := hFinj_2 q0.1 q0.2 s s0 hs
    have subringIdentity_57 : m = (1 - hAlgebraMapNeZero_2) *ᵥ (q0.1 - y) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, hConstantCoeffEqZero_2, yIdentity_36 L hIic_5 hy, hm]; abel
    have hm1 : subringInProof v (b ^ RangeStepCondition_2 * (r * s)) m := by
      rw [subringIdentity_57]; exact (matrixInProof_607 v hIic_3 (hp RangeStepCondition_2)).inlIdentity hy2 (hp0 _) (mul_nonneg h0 s0)
    have hsbImpl : s ≤ b := by
      have hq : subringInProof v (max b (b ^ RangeStepCondition_2 * (r * s))) q0.1 := by
        have : q0.1 = h + m := by rw [hm]; abel
        rw [this]
        exact subringInProof.add (subringInProof_126 v hh (le_max_left _ _)) (subringInProof_126 v hm1 (le_max_right _ _))
      have := hminImpl _ (le_trans (by linarith) (le_max_left _ _)) hq
      rcases le_total b (b ^ RangeStepCondition_2 * (r * s)) with hc | hc
      · rw [max_eq_right hc] at this
        have hlt := hle RangeStepCondition_2 (by omega)
        nlinarith
      · rw [max_eq_left hc] at this; exact this
    refine subringInProof_126 v hm1 ?_
    calc b ^ RangeStepCondition_2 * (r * s) ≤ b ^ RangeStepCondition_2 * (r * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsbImpl h0) (hp0 RangeStepCondition_2)
      _ = b ^ (RangeStepCondition_2 + 1) * r := by ring
  set zMod_10 := b ^ (RangeStepCondition_2 + 1) * r with hrm
  have hPowEqPowNonneg_2 : 0 ≤ zMod_10 := mul_nonneg (hp0 _) h0
  have hZModEqBy_5 : ∀ k ≤ 2 * prodMapInProof + RangeStepCondition_2 + 1, b ^ k * zMod_10 ≤ b := by
    intro k hk
    have : b ^ k * zMod_10 = b ^ (k + RangeStepCondition_2 + 1) * r := by rw [hrm]; ring
    rw [this]; linarith [hle (k + RangeStepCondition_2 + 1) (by omega)]
  obtain ⟨hA, -⟩ := hCUImpl n L K v b hok V h zMod_10 hz hh hV hDistLeMul hPowEqPowNonneg_2 (by simpa using hZModEqBy_5 0 (by omega))
  obtain ⟨u, hu1, hu2⟩ := hA m ⟨hSupportSubsetV, hmpos⟩ hmb
  have hB := (hCUImpl n L K v b hok V h (b ^ prodMapInProof * zMod_10) hz hh hV hDistLeMul (mul_nonneg (hp0 _) hPowEqPowNonneg_2) (hZModEqBy_5 prodMapInProof (by omega))).2
  obtain ⟨huG, hubImpl, hUnitsIdentity, -, -, -⟩ := hB u hu1
  obtain ⟨-, hContinuousAtDistinct, -, hMemUnionLeft_10, -, -⟩ := hB u⁻¹ hUnitsIdentity
  set δ := b ^ prodMapInProof * (b ^ prodMapInProof * zMod_10) with hδ
  have hEvalIdentity_3 : δ = b ^ (2 * prodMapInProof + RangeStepCondition_2 + 1) * r := by rw [hδ, hrm]; ring
  have hValueNonneg : 0 ≤ δ := by rw [hEvalIdentity_3]; exact mul_nonneg (hp0 _) h0
  have hδ1 : δ ≤ 1 := by rw [hEvalIdentity_3]; linarith [hle (2 * prodMapInProof + RangeStepCondition_2 + 1) (by omega)]
  have hAevalEqNeZero : r ≤ δ := by rw [hEvalIdentity_3]; nlinarith [hp (2 * prodMapInProof + RangeStepCondition_2 + 1)]
  have hPowEqInvMulCancel : b ^ RangeStepCondition_2 * δ < 1 := by
    rw [hEvalIdentity_3, ← mul_assoc, ← pow_add]; exact hle _ (by omega)
  have hMatrixIdentity_80 : matrixInProof_25 v 1 u.1 := matrixInProof_346 v hubImpl hδ1
  have hMatrixIdentity_43 : matrixInProof_25 v 1 (u⁻¹).1 := matrixInProof_346 v hContinuousAtDistinct hδ1
  have hmuImpl : PureShimura.L.MvPolynomialIsHomogeneousCondition L (u⁻¹).1 := ((Submonoid.mem_units_iff _ _).1 (hIdealIdentityNotMem ((subgroupInProof_27 L K).inv_mem huG)).1).1
  refine ⟨u, subfieldInProof_63 L v hu1 ?_, fun i hi => ?_⟩
  · have : b ^ prodMapInProof * zMod_10 = b ^ (prodMapInProof + RangeStepCondition_2 + 1) * r := by rw [hrm]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀        hb (by omega)) h0
  obtain ⟨hQV, hFinj_3, hNatDegreeEqLeAntisymm, hNatDegreeLeN_2⟩ := hQ i hi
  obtain ⟨πi, hIic_6, hIic_4, hIic_8⟩ := hAdjoinMembership_4 (Set.Iic i)
  set W := (Q i).map (u⁻¹).1.mulVecLin with hW
  have hWmem : ∀ x, x ∈ W ↔ u.1 *ᵥ x ∈ Q i := by
    intro x; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [mulVec_mulVec] using hq
    · intro hx; exact ⟨u.1 *ᵥ x, hx, by simp [mulVec_mulVec]⟩
  have hWV : W ≤ V := by
    intro x hx
    rw [hWmem] at hx
    have : x = (u⁻¹).1 *ᵥ (u.1 *ᵥ x) := by simp [mulVec_mulVec]
    rw [this, ← hMemUnionLeft_10]
    exact Submodule.mem_map_of_mem (hQV hx)
  have hUpperRightHomIdentity : (u⁻¹).1 *ᵥ q0.1 = h := by
    have : q0.1 = u.1 *ᵥ h := by rw [hu2, hm]; abel
    rw [this, mulVec_mulVec]; simp
  have hByIdentity_247 : ∀ x ∈ W, ad L K h *ᵥ x ∈ W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨ad L K q0.1 *ᵥ q, hFinj_3 q0.1 q0.2 q hq, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← hUpperRightHomIdentity, mulVec_mulVec, hmuImpl q0.1, ← mulVec_mulVec]
  have hToRealEqBy : W ≤ lo L h i := by
    intro x hx
    have hpx : πi *ᵥ x ∈ W := vMembership_10 hByIdentity_247 hIic_6 hx
    have hzWImpl : x - πi *ᵥ x ∈ W := W.sub_mem hx hpx
    have hz0Impl : πi *ᵥ (x - πi *ᵥ x) = 0 := by rw [mulVec_sub, yIdentityEq_3 L hIic_8 hz, sub_self]
    have hzzImpl : x - πi *ᵥ x = 0 := by
      refine zEqZero_6 L v hIic_8 hIic_4 (hp RangeStepCondition_2) hz0Impl hValueNonneg hPowEqInvMulCancel (fun s s0 hs => ?_)
      have hq := (hWmem _).1 hzWImpl
      have hsq : subringInProof v s (u.1 *ᵥ (x - πi *ᵥ x)) := by simpa using hMatrixIdentity_80.inlIdentity hs zero_le_one s0
      obtain ⟨y, hy, hysImpl, hy2⟩ := hNatDegreeEqLeAntisymm _ hq s s0 hsq
      refine ⟨y, hy, ?_⟩
      have e : x - πi *ᵥ x - y = (u⁻¹).1 *ᵥ (u.1 *ᵥ (x - πi *ᵥ x) - y) + ((u⁻¹).1 - 1) *ᵥ y := by
        rw [mulVec_sub, mulVec_mulVec, sub_mulVec, one_mulVec]
        simp only [Units.inv_mul, one_mulVec]; abel
      rw [e]
      refine subringInProof.add (subringInProof_126 v (hMatrixIdentity_43.inlIdentity hy2 zero_le_one (mul_nonneg h0 s0)) ?_) (hContinuousAtDistinct.inlIdentity hysImpl hValueNonneg s0)
      nlinarith
    have : x = πi *ᵥ x := by rw [← sub_eq_zero]; exact hzzImpl
    rw [this]; exact keySubmoduleMem L hIic_8 hz _
  have hinj : Function.Injective (u⁻¹).1.mulVecLin := fun a b hab => by
    have := congrArg (u.1 *ᵥ ·) hab
    simpa [mulVec_mulVec] using this
  have hfin : Module.finrank K W = Module.finrank K (Q i) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (Q i))).symm
  have hWeq : W = V ⊓ lo L h i := Submodule.eq_of_le_of_finrank_le (le_inf hWV hToRealEqBy) (hNatDegreeLeN_2.trans hfin.ge)
  rw [← hWeq, hW, ← Submodule.map_comp]
  have : u.1.mulVecLin ∘ₗ (u⁻¹).1.mulVecLin = LinearMap.id := LinearMap.ext fun x => by simp [mulVec_mulVec]
  rw [this, Submodule.map_id]
end PureShimura.AdicIndexBounds
