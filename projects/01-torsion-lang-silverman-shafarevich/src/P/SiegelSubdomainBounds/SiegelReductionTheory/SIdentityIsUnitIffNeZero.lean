import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2

set_option autoImplicit false
namespace SiegelModularVarieties

open Matrix Complex
open scoped ComplexOrder

section FilterCondition

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
private theorem ofRealIffPosDef_2 {A : Matrix n n ℝ} :
    (A.map ofReal).PosDef ↔ A.PosDef := by
  have algebraMapInProof_175 : Function.Semiconj (ofReal : ℝ → ℂ) star star := fun r => by simp
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have h1 := h.isHermitian
      unfold IsHermitian at h1 ⊢
      rw [← conjTranspose_map _ algebraMapInProof_175] at h1
      exact Matrix.map_injective ofReal_injective h1
    · intro x hx
      have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 => hx (funext fun i => by
        simpa using congrFun h0 i)
      have := h.dotProduct_mulVec_pos hx'
      have e : star (fun i => (x i : ℂ)) ⬝ᵥ (A.map ofReal *ᵥ fun i => (x i : ℂ)) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
        simp [dotProduct, mulVec]
      rw [e] at this
      simpa using this
  · intro h
    have hA : 0 ≤ A := by
      rw [Matrix.nonneg_iff_posSemidef]; exact h.posSemidef
    have extInProof_4 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
    have hIsRatBound : (CFC.sqrt A)ᴴ = CFC.sqrt A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
    have hmapImpl : A.map ofReal = ((CFC.sqrt A).map ofReal)ᴴ * (CFC.sqrt A).map ofReal := by
      rw [← conjTranspose_map _ algebraMapInProof_175, hIsRatBound]
      conv_lhs => rw [← extInProof_4]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    have matrixInProof_957 : (A.map ofReal).PosSemidef := by
      rw [hmapImpl]; exact posSemidef_conjTranspose_mul_self _
    rw [matrixInProof_957.posDef_iff_det_ne_zero]
    have : (A.map ofReal).det = ((A.det : ℝ) : ℂ) := by
      exact (RingHom.map_det Complex.ofRealHom A).symm
    rw [this, ofReal_ne_zero]
    exact h.det_pos.ne'

omit [DecidableEq n] in
private theorem isOpenPosDef {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ}
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1 *ᵥ p.2)).re := by
    fun_prop
  rw [isOpen_iff_eventually]
  intro x₀ hx₀
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have logHeightLeFinrank : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : n → ℂ) 1,
      0 < (star v ⬝ᵥ (f x *ᵥ v)).re := by
    refine hK.eventually_forall_of_forall_eventually fun v hvImpl => ?_
    have hv0Impl : v ≠ 0 := by
      rintro rfl
      simp at hvImpl
    have hpos : 0 < (star v ⬝ᵥ (f x₀ *ᵥ v)).re :=
      (Complex.pos_iff.mp (hx₀.dotProduct_mulVec_pos hv0Impl)).1
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  refine logHeightLeFinrank.mono fun x hx => posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v hvImpl => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hvImpl
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr.ne']
  have h1 := hx _ hw
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at h1
  have hreImpl : 0 < (star v ⬝ᵥ (f x *ᵥ v)).re := pos_of_mul_pos_right h1 (by positivity)
  refine Complex.pos_iff.mpr ⟨hreImpl, ?_⟩
  have himImpl := (hH x).im_star_dotProduct_mulVec_self v
  simpa using himImpl.symm

omit [DecidableEq n] in
private theorem starIdentity_44 (z : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (zᴴ *ᵥ w) = star (z *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem isUnitInProof_115 {z P : Matrix n n ℂ} (hP : P.PosDef)
    (h : ∀ v, z *ᵥ v = 0 → star v ⬝ᵥ (P *ᵥ v) = 0) : IsUnit z := by
  refine mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  by_contra hNeInProof
  have hz : z *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr hNeInProof)
  rw [h _ hz] at hpos
  exact lt_irrefl _ hpos

omit [Fintype n] [DecidableEq n] in
private theorem ofRealIsHermitian {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply i j]

private theorem ofRealIdentity_37 {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (A⁻¹).map ofReal * A.map ofReal = 1 ∧ A.map ofReal * (A⁻¹).map ofReal = 1 := by
  constructor
  · have e : (A⁻¹ * A).map ofReal = (A⁻¹).map ofReal * A.map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, nonsing_inv_mul A hA]
    simp
  · have e : (A * A⁻¹).map ofReal = A.map ofReal * (A⁻¹).map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, mul_nonsing_inv A hA]
    simp

end FilterCondition

variable {g : ℕ}

private theorem grpOverEqDet (τ : Pt g) : τ - grpOver τ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [grpOver, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_conj]
  push_cast
  ring

private theorem grpOverIdentity_38 {τ : Pt g} (hτ : τ.IsSymm) : τᴴ = grpOver τ := by
  ext i j
  simp [grpOver, conjTranspose_apply, hτ.apply i j]

private theorem grpOverIsSymm {τ : Pt g} (hτ : τ.IsSymm) : (grpOver τ).IsSymm := by
  ext i j
  simp [grpOver, hτ.apply i j]

private theorem grpOverIdentity_46 {τ : Pt g} (hτ : τ.IsSymm) : (grpOver τ)ᴴ = τ := by
  ext i j
  simp [grpOver, conjTranspose_apply, hτ.apply i j]

private theorem isSymmInProof_19 {τ : Pt g} (hτ : τ.IsSymm) : (τ.map im).IsSymm := by
  ext i j
  simp [hτ.apply i j]

private theorem grpOverEqOfReal {τ₀ : Pt g} (h₀ : τ₀ ∈ pNeEval g) :
    (τ₀ - grpOver τ₀)⁻¹ = (-(I / 2)) • ((τ₀.map im)⁻¹).map ofReal := by
  have hdetImpl : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  rw [grpOverEqDet]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, (ofRealIdentity_37 hdetImpl).1]
  have hI : -(I / 2) * (2 * I) = 1 := by
    rw [show -(I / 2) * (2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [hI, one_smul]

private theorem ofRealEqGrpOver_2 {τ₀ : Pt g} (h₀ : τ₀ ∈ pNeEval g) (s : Pt g) :
    (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s =
      (I / 2) • (((τ₀ - grpOver τ₀)⁻¹ + s) - ((τ₀ - grpOver τ₀)⁻¹ + s)ᴴ) -
        ((τ₀ - grpOver τ₀)⁻¹ + s)ᴴ * (τ₀.map im).map ofReal * ((τ₀ - grpOver τ₀)⁻¹ + s) := by
  have hdetImpl : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  have hinv := ofRealIdentity_37 hdetImpl
  have hIsHermitianEqMatrix : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    ofRealIsHermitian (isSymmInProof_19 h₀.1).inv
  have hleft : ∀ M : Pt g, ((τ₀.map im)⁻¹).map ofReal * ((τ₀.map im).map ofReal * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul]
  rw [grpOverEqOfReal h₀]
  simp only [conjTranspose_add, conjTranspose_smul, hIsHermitianEqMatrix, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hinv.2, Matrix.mul_one, hleft]
  simp only [star_neg, star_div₀, star_def, conj_I, map_ofNat]
  match_scalars <;> first
    | ring1
    | (ring_nf; simp [I_sq]; ring1)

private theorem ofRealEqGrpOver {τ₀ τ : Pt g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm) :
    (τ.map im).map ofReal + (τ₀.map im).map ofReal =
      (I / 2) • ((τ - grpOver τ₀)ᴴ - (τ - grpOver τ₀)) := by
  rw [conjTranspose_sub, grpOverIdentity_38 hτ, grpOverIdentity_46 h₀]
  have e : grpOver τ - τ₀ - (τ - grpOver τ₀) = -((τ - grpOver τ) + (τ₀ - grpOver τ₀)) := by abel
  rw [e, grpOverEqDet, grpOverEqDet, ← smul_add, smul_neg, smul_smul]
  have hI : I / 2 * (2 * I) = -1 := by
    rw [show I / 2 * (2 * I) = I * I by ring, I_mul_I]
  rw [hI, neg_one_smul, neg_neg]

private theorem grpOverIdentity_47 {τ₀ τ : Pt g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm)
    (hu : IsUnit (τ - grpOver τ₀).det) :
    (I / 2) • ((τ - grpOver τ₀)⁻¹ - ((τ - grpOver τ₀)⁻¹)ᴴ) -
        ((τ - grpOver τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - grpOver τ₀)⁻¹ =
      ((τ - grpOver τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - grpOver τ₀)⁻¹ := by
  have hDistLeO : (τ - grpOver τ₀) * (τ - grpOver τ₀)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hzu : ((τ - grpOver τ₀)⁻¹)ᴴ * (τ - grpOver τ₀)ᴴ = 1 := by
    rw [← conjTranspose_mul, hDistLeO, conjTranspose_one]
  have hsum : ((τ - grpOver τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - grpOver τ₀)⁻¹ +
      ((τ - grpOver τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - grpOver τ₀)⁻¹ =
      (I / 2) • ((τ - grpOver τ₀)⁻¹ - ((τ - grpOver τ₀)⁻¹)ᴴ) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, ofRealEqGrpOver h₀ hτ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hzu, Matrix.one_mul, Matrix.mul_assoc, hDistLeO, Matrix.mul_one]
  rw [← hsum]
  abel

private theorem ofRealPosDef_3 {τ : Pt g} (hτ : τ ∈ pNeEval g) : ((τ.map im).map ofReal).PosDef :=
  ofRealIffPosDef_2.mpr hτ.2

private theorem isUnitGrpOver_2 {τ₀ τ : Pt g} (h₀ : τ₀ ∈ pNeEval g) (hτ : τ ∈ pNeEval g) :
    IsUnit (τ - grpOver τ₀).det := by
  rw [← isUnit_iff_isUnit_det]
  refine isUnitInProof_115 ((ofRealPosDef_3 hτ).add (ofRealPosDef_3 h₀)) fun v hvImpl => ?_
  rw [ofRealEqGrpOver h₀.1 hτ.1, smul_mulVec, sub_mulVec, hvImpl, sub_zero, dotProduct_smul,
    starIdentity_44, hvImpl, star_zero, zero_dotProduct, smul_zero]

private theorem isUnitGrpOver {τ₀ s : Pt g} (h₀ : τ₀ ∈ pNeEval g) (hs : s ∈ metricStrictBound τ₀) :
    IsUnit ((τ₀ - grpOver τ₀)⁻¹ + s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hP := hs.2
  rw [ofRealEqGrpOver_2 h₀] at hP
  refine isUnitInProof_115 hP fun v hvImpl => ?_
  rw [sub_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hvImpl,
    mulVec_zero, mulVec_zero, dotProduct_sub, dotProduct_smul, dotProduct_sub,
    starIdentity_44, hvImpl]
  simp

private theorem hsymmIsSymmMem {τ₀ τ : Pt g} (h₀ : τ₀ ∈ pNeEval g) (hτ : τ ∈ pNeEval g) :
    co τ₀ τ ∈ metricStrictBound τ₀ ∧ grpOverComplexOrder τ₀ (co τ₀ τ) = τ := by
  have hu := isUnitGrpOver_2 h₀ hτ
  have hsymm : (co τ₀ τ).IsSymm :=
    (hτ.1.sub (grpOverIsSymm h₀.1)).inv.sub (h₀.1.sub (grpOverIsSymm h₀.1)).inv
  have hz : (τ₀ - grpOver τ₀)⁻¹ + co τ₀ τ = (τ - grpOver τ₀)⁻¹ := by
    simp [co]
  refine ⟨⟨hsymm, ?_⟩, ?_⟩
  · rw [ofRealEqGrpOver_2 h₀, hz, grpOverIdentity_47 h₀.1 hτ.1 hu]
    have hzu : IsUnit (τ - grpOver τ₀)⁻¹ :=
      isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
    exact (IsUnit.posDef_star_left_conjugate_iff hzu).mpr (ofRealPosDef_3 hτ)
  · rw [grpOverComplexOrder, hz, nonsing_inv_nonsing_inv _ hu]
    abel

private theorem sIdentity_77 {τ₀ s : Pt g} (h₀ : τ₀ ∈ pNeEval g) (hs : s ∈ metricStrictBound τ₀) :
    grpOverComplexOrder τ₀ s ∈ pNeEval g ∧ co τ₀ (grpOverComplexOrder τ₀ s) = s := by
  have hz := isUnitGrpOver h₀ hs
  have hsub : grpOverComplexOrder τ₀ s - grpOver τ₀ = ((τ₀ - grpOver τ₀)⁻¹ + s)⁻¹ := by
    rw [grpOverComplexOrder]
    abel
  have hGrpOverIdentity_17 : ((τ₀ - grpOver τ₀)⁻¹ + s).IsSymm := (h₀.1.sub (grpOverIsSymm h₀.1)).inv.add hs.1
  have hIsSymmIdentity_3 : (grpOverComplexOrder τ₀ s).IsSymm := (grpOverIsSymm h₀.1).add hGrpOverIdentity_17.inv
  have hu : IsUnit (grpOverComplexOrder τ₀ s - grpOver τ₀).det := by
    rw [hsub]
    exact isUnit_nonsing_inv_det _ hz
  have key := grpOverIdentity_47 h₀.1 hIsSymmIdentity_3 hu
  rw [hsub, nonsing_inv_nonsing_inv _ hz] at key
  have hM := hs.2
  rw [ofRealEqGrpOver_2 h₀, key] at hM
  refine ⟨⟨hIsSymmIdentity_3, ofRealIffPosDef_2.mp
    ((IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).mpr hz)).mp hM)⟩, ?_⟩
  rw [co, hsub, nonsing_inv_nonsing_inv _ hz]
  abel

private theorem convexInProof_6 {τ₀ : Pt g} (h₀ : τ₀ ∈ pNeEval g) : Convex ℝ (metricStrictBound τ₀) := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  refine ⟨(hs.1.smul a).add (ht.1.smul b), ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hidImpl : (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
        (a • s + (1 - a) • t)ᴴ * (τ₀.map im).map ofReal * (a • s + (1 - a) • t) =
      (a : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s) +
        ((1 - a : ℝ) : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - tᴴ * (τ₀.map im).map ofReal * t) +
        ((a * (1 - a) : ℝ) : ℂ) • ((s - t)ᴴ * (τ₀.map im).map ofReal * (s - t)) := by
    rw [← Complex.coe_smul a s, ← Complex.coe_smul (1 - a) t]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_def, conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    push_cast
    match_scalars <;> ring
  rw [hidImpl]
  have hY : ((τ₀.map im).map ofReal).PosSemidef := (ofRealPosDef_3 h₀).posSemidef
  refine ((hs.2.smul (a := (a : ℂ)) ?_).add (ht.2.smul (a := ((1 - a : ℝ) : ℂ)) ?_)).add_posSemidef
    ((hY.conjTranspose_mul_mul_same (s - t)).smul (a := ((a * (1 - a) : ℝ) : ℂ)) ?_)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast (mul_pos ha hb).le

private theorem isOpenEqIsSymm {τ₀ : Pt g} (h₀ : τ₀ ∈ pNeEval g) :
    ∃ O, IsOpen O ∧ metricStrictBound τ₀ = O ∩ {s | s.IsSymm} := by
  have hIsHermitianEqMatrix : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    ofRealIsHermitian (isSymmInProof_19 h₀.1).inv
  refine ⟨{s | ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
      sᴴ * (τ₀.map im).map ofReal * s).PosDef}, isOpenPosDef ?_ fun s => ?_, ?_⟩
  · exact continuous_const.sub
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_mul s (ofRealPosDef_3 h₀).isHermitian)
    rw [IsHermitian, conjTranspose_smul, hIsHermitianEqMatrix]
    norm_num
  · ext s
    simp only [metricStrictBound, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_comm

private theorem continuousOnInProof_10 {τ₀ : Pt g} (h₀ : τ₀ ∈ pNeEval g) :
    ContinuousOn (co τ₀) (pNeEval g) := by
  intro τ hτ
  have hdetImpl := isUnitGrpOver_2 h₀ hτ
  have hinv : ContinuousAt Inv.inv (τ - grpOver τ₀) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdetImpl.ne_zero
  have hsub : ContinuousAt (fun x : Pt g => x - grpOver τ₀) τ :=
    (continuous_id.sub continuous_const).continuousAt
  exact ((ContinuousAt.comp (f := fun x : Pt g => x - grpOver τ₀) hinv hsub).sub
    continuousAt_const).continuousWithinAt

private theorem continuousOnInProof_9 {τ₀ : Pt g} (h₀ : τ₀ ∈ pNeEval g) :
    ContinuousOn (grpOverComplexOrder τ₀) (metricStrictBound τ₀) := by
  intro s hs
  have hdetImpl := isUnitGrpOver h₀ hs
  have hinv : ContinuousAt Inv.inv ((τ₀ - grpOver τ₀)⁻¹ + s) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdetImpl.ne_zero
  have haddImpl : ContinuousAt (fun x : Pt g => (τ₀ - grpOver τ₀)⁻¹ + x) s :=
    (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.add
    (ContinuousAt.comp (f := fun x : Pt g => (τ₀ - grpOver τ₀)⁻¹ + x) hinv haddImpl)).continuousWithinAt

theorem sIdentityIsUnitIffNeZero : GrpOverDetCondition := by
  intro g τ₀ h₀
  exact ⟨fun τ hτ => hsymmIsSymmMem h₀ hτ,
    fun s hs => ⟨(sIdentity_77 h₀ hs).1, (sIdentity_77 h₀ hs).2,
      (isUnit_iff_ne_zero.mp (isUnitGrpOver h₀ hs))⟩,
    sub_self _, convexInProof_6 h₀, isOpenEqIsSymm h₀, continuousOnInProof_10 h₀, continuousOnInProof_9 h₀⟩

end SiegelModularVarieties
