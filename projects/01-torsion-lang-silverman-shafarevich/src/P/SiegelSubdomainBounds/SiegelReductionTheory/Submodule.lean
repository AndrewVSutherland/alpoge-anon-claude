import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma toRMemSubmodule_3 {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} (h : A ∈ 𝔩) : toR A ∈ submoduleInProof_2 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma castInProof_55 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
  unfold Matrix.J
  rw [Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]

private lemma toRInProof {A : matrixSymplecticGroup g ℚ} (h : SubringIsHomogeneousOneData A) : SubringIsHomogeneousOneData (toR A) := by
  have e := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at e
  unfold SubringIsHomogeneousOneData toR
  rw [← castInProof_55]
  exact e

private lemma submoduleSpanInduction_4 {𝔩 : Lie g} (h : MatrixMatrixCondition 𝔩) : ∀ Y ∈ submoduleInProof_2 𝔩, SubringIsHomogeneousOneData Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact toRInProof (h A hA)
  | zero => simp [SubringIsHomogeneousOneData]
  | add x y _ _ hx hy =>
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma mulMemSubmodule_29 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) :
    ∀ Y ∈ submoduleInProof_2 𝔩, ofRealIdentity τ * Y - Y * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

private lemma mulMemSubmodule_51 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) :
    ∀ Y ∈ submoduleInProof_2 𝔩, ofRealIdentity τ * Y * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 := by
  intro Y hY
  have hJImpl : ofRealIdentity τ * ofRealIdentity τ = -1 := ((coefficientNormInProof_2 g).1 τ h.1).1
  have e : ofRealIdentity τ * Y * ofRealIdentity τ = -Y - (1 / 2 : ℝ) •
      (ofRealIdentity τ * (ofRealIdentity τ * Y - Y * ofRealIdentity τ) - (ofRealIdentity τ * Y - Y * ofRealIdentity τ) * ofRealIdentity τ) := by
    have e1 : ofRealIdentity τ * (ofRealIdentity τ * Y - Y * ofRealIdentity τ) - (ofRealIdentity τ * Y - Y * ofRealIdentity τ) * ofRealIdentity τ =
        (ofRealIdentity τ * ofRealIdentity τ) * Y - (2 : ℝ) • (ofRealIdentity τ * Y * ofRealIdentity τ) + Y * (ofRealIdentity τ * ofRealIdentity τ) := by
      simp only [mul_sub, sub_mul, mul_assoc, two_smul]
      abel
    rw [e1, hJImpl, neg_one_mul, mul_neg_one]
    module
  rw [e]
  exact sub_mem (neg_mem hY) (Submodule.smul_mem _ _ (mulMemSubmodule_29 h _ (mulMemSubmodule_29 h Y hY)))

private lemma tracePos_12 {n : Type} [Fintype n] [DecidableEq n]
    {P Q Y : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hY : Y ≠ 0) :
    0 < (Y * P * Yᵀ * Q).trace := by
  obtain ⟨C, hC, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.isStrictlyPositive
  have hX : B * Y * star C ≠ 0 := by
    intro h0
    rw [hC.star.mul_left_eq_zero, hB.mul_right_eq_zero] at h0
    exact hY h0
  have e : (Y * (star C * C) * Yᵀ * (star B * B)).trace =
      ((B * Y * star C) * (B * Y * star C)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, star_eq_conjTranspose Y,
      conjTranspose_eq_transpose_of_trivial]
    rw [show Y * (star C * C) * Yᵀ * (star B * B) = (Y * star C * C * Yᵀ * star B) * B by
      simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  exact lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg
    (Ne.symm fun h0 => hX (trace_mul_conjTranspose_self_eq_zero_iff.mp h0))

private lemma tracePos_11 {τ : Pt g} (hτ : τ ∈ pNeEval g) {Y : matrixSymplecticGroup g ℝ} (hY : SubringIsHomogeneousOneData Y)
    (h0 : Y ≠ 0) : 0 < (Y * (ofRealIdentity τ * Y * ofRealIdentity τ)).trace := by
  obtain ⟨hJJ, -, hq, -⟩ := (coefficientNormInProof_2 g).1 τ hτ
  have hJ0Impl : J (Fin g) ℝ * J (Fin g) ℝ = -1 := J_squared _ _
  have hsym : J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ) = Y := by
    rw [eq_neg_of_add_eq_zero_left hY, mul_neg, ← mul_assoc, hJ0Impl]
    simp
  have hqPImpl : matrixInProof_17 τ * (-(ofRealIdentity τ * J (Fin g) ℝ)) = 1 := by
    rw [matrixInProof_17, neg_mul_neg, mul_assoc, ← mul_assoc (ofRealIdentity τ), hJJ, neg_one_mul, mul_neg, hJ0Impl, neg_neg]
  have hP : (matrixInProof_17 τ)⁻¹ = -(ofRealIdentity τ * J (Fin g) ℝ) := inv_eq_right_inv hqPImpl
  have hPosOfMulPosRightIdentity := hq.inv
  rw [hP] at hPosOfMulPosRightIdentity
  have e : Y * (-(ofRealIdentity τ * J (Fin g) ℝ)) * Yᵀ * matrixInProof_17 τ =
      Y * (ofRealIdentity τ * (J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ)) * ofRealIdentity τ) := by
    simp only [matrixInProof_17, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [hsym] at e
  rw [← e]
  exact tracePos_12 hPosOfMulPosRightIdentity hq h0

private lemma yEqZero_30 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) :
    ∀ Y ∈ submoduleInProof_2 𝔩, (∀ Z ∈ submoduleInProof_2 𝔩, (Y * Z).trace = 0) → Y = 0 := by
  intro Y hY hZImpl
  by_contra h0
  have hpos := tracePos_11 h.1 (submoduleSpanInduction_4 h.2.1 Y hY) h0
  rw [hZImpl _ (mulMemSubmodule_51 h Y hY)] at hpos
  exact lt_irrefl _ hpos

private lemma toREqTrace_4 (M : matrixSymplecticGroup g ℚ) : (toR M).trace = (M.trace : ℝ) := by
  simp [toR, trace, Rat.cast_sum]

private lemma aEqZero_56 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) :
    ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0 := by
  intro A hA hB
  have hZImpl : ∀ Z ∈ submoduleInProof_2 𝔩, (toR A * Z).trace = 0 := by
    intro Z hZImpl
    induction hZImpl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB', rfl⟩ := hx
      have e : toR A * toR B = toR (A * B) := (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      show (toR A * toR B).trace = 0
      rw [e, toREqTrace_4, hB B hB', Rat.cast_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  have h0 := yEqZero_30 h _ (toRMemSubmodule_3 hA) hZImpl
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private def toSubmoduleDual (𝔩 : Lie g) : 𝔩.toSubmodule →ₗ[ℚ] Module.Dual ℚ 𝔩.toSubmodule :=
  LinearMap.mk₂ ℚ (fun A B : 𝔩.toSubmodule => ((A : matrixSymplecticGroup g ℚ) * B).trace)
    (fun A A' B => by simp [add_mul, trace_add]) (fun c A B => by simp [trace_smul])
    (fun A B B' => by simp [mul_add, trace_add]) (fun c A B => by simp [trace_smul])

private lemma traceEqZero_14 {𝔩 : Lie g} (hnd : ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0)
    (X : matrixSymplecticGroup g ℚ) : ∃ P ∈ 𝔩, ∀ Y ∈ 𝔩, ((X - P) * Y).trace = 0 := by
  have hinj : Function.Injective (toSubmoduleDual 𝔩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    exact Subtype.ext (hnd A A.2 fun B hB => by
      simpa [toSubmoduleDual] using LinearMap.congr_fun hA ⟨B, hB⟩)
  have hsurj : Function.Surjective (toSubmoduleDual 𝔩) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  let f : Module.Dual ℚ 𝔩.toSubmodule :=
    { toFun := fun B => (X * B).trace
      map_add' := fun B B' => by simp [mul_add, trace_add]
      map_smul' := fun c B => by simp [trace_smul] }
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, P.2, fun Y hY => ?_⟩
  have h := LinearMap.congr_fun hP ⟨Y, hY⟩
  simp only [toSubmoduleDual, LinearMap.mk₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [sub_mul, trace_sub, h, sub_self]

private lemma oneLeLog_10 {ι : Type} [Fintype ι] (P : ι → matrixSymplecticGroup g ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ B : matrixSymplecticGroup g ℤ, derivationInProof B = (N : ℚ) • P k := by
  classical
  refine ⟨∏ k, ∏ i, ∏ j, (P k i j).den,
    Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (P k i j).den_pos, fun k => ?_⟩
  set N := ∏ k, ∏ i, ∏ j, (P k i j).den
  have hd : ∀ i j, (P k i j).den ∣ N := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (P k i j).den) (Finset.mem_univ j)).trans
      ((Finset.dvd_prod_of_mem (fun i => ∏ j, (P k i j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ i, ∏ j, (P k i j).den) (Finset.mem_univ k)))
  refine ⟨Matrix.of fun i j => ((N / (P k i j).den : ℕ) : ℤ) * (P k i j).num, ?_⟩
  ext i j
  simp only [derivationInProof, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  rw [Nat.cast_div (hd i j) (by exact_mod_cast (P k i j).den_nz)]
  conv_rhs => rw [← Rat.num_div_den (P k i j)]
  ring

private lemma derivationMatrixGt_2 {𝔩 : Lie g} {N : ℕ} (hN : 0 < N) (B : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → matrixSymplecticGroup g ℤ)
    (hB : ∀ q, derivationInProof (B q) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩,
      (((N : ℚ) • derivationInProof (single q.1 q.2 1) - derivationInProof (B q)) * Y).trace = 0) :
    AddSubmonoidFormIsHomogeneousData 𝔩 N (fun p q => B q p.1 p.2) := by
  classical
  refine ⟨hN, fun A => ?_⟩
  have happ : derivationInProof (eNNRealIdentity (fun p q => B q p.1 p.2) A) = ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, (A q.1 q.2 : ℚ) • derivationInProof (B q) := by
    ext i j
    simp [eNNRealIdentity, derivationInProof, Matrix.sum_apply, mul_comm]
  have hA : derivationInProof A = ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, (A q.1 q.2 : ℚ) • derivationInProof (single q.1 q.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [derivationInProof]
    · rintro q - hq
      have hNeInProof : ¬(q.1 = i ∧ q.2 = j) := fun h => hq (Prod.ext h.1 h.2)
      simp [derivationInProof, hNeInProof]
    · simp
  refine ⟨happ ▸ sum_mem fun q _ => 𝔩.smul_mem _ (hB q).1, fun Y hY => ?_⟩
  have e : (N : ℚ) • derivationInProof A - derivationInProof (eNNRealIdentity (fun p q => B q p.1 p.2) A) =
      ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, (A q.1 q.2 : ℚ) • ((N : ℚ) • derivationInProof (single q.1 q.2 1) - derivationInProof (B q)) := by
    rw [happ, hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, smul_comm]
  rw [e, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [smul_mul_assoc, trace_smul, (hB q).2 Y hY, smul_zero]

private lemma matrixIdentity_884 {R : Type} [CommRing R] (w : DerivationConstLinOrdCases g R) (Y : matrixSymplecticGroup g R) :
    eNNRealIdentity w Y = ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, Y q.1 q.2 • Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp [eNNRealIdentity, Matrix.sum_apply, mul_comm]

private lemma singleEqMatrix {R : Type} [CommRing R] (w : DerivationConstLinOrdCases g R) (q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) :
    eNNRealIdentity w (single q.1 q.2 1) = Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp only [eNNRealIdentity, of_apply, single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
  · simp

private lemma yEqSingle_2 {R : Type} [CommRing R] (Y : matrixSymplecticGroup g R) :
    Y = ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, Y q.1 q.2 • single q.1 q.2 (1 : R) := by
  ext i j
  simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]

private lemma toRCast (M : matrixSymplecticGroup g ℤ) : toR (derivationInProof M) = M.map (Int.cast : ℤ → ℝ) := by
  ext
  simp [toR, derivationInProof]

private lemma toRIdentity_2 (M M' : matrixSymplecticGroup g ℚ) : toR (M * M') = toR M * toR M' :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma submoduleMembership_177 {𝔩 : Lie g} {N : ℕ} {v : DerivationConstLinOrdCases g ℤ} (hvImpl : AddSubmonoidFormIsHomogeneousData 𝔩 N v) (Y : matrixSymplecticGroup g ℝ) :
    eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) Y ∈ submoduleInProof_2 𝔩 := by
  rw [matrixIdentity_884]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  have h := toRMemSubmodule_3 (hvImpl.2 (single q.1 q.2 1)).1
  rw [toRCast, singleEqMatrix] at h
  convert h using 1
  ext i j
  simp

private lemma traceEqZero_24 {𝔩 : Lie g} {N : ℕ} {v : DerivationConstLinOrdCases g ℤ} (hvImpl : AddSubmonoidFormIsHomogeneousData 𝔩 N v) (Y : matrixSymplecticGroup g ℝ) :
    ∀ Z ∈ submoduleInProof_2 𝔩, (((N : ℝ) • Y - eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) Y) * Z).trace = 0 := by
  intro Z hZImpl
  induction hZImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    show (((N : ℝ) • Y - eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) Y) * toR B).trace = 0
    have hRMembership : ∀ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g,
        toR ((N : ℚ) • derivationInProof (single q.1 q.2 1) - derivationInProof (eNNRealIdentity v (single q.1 q.2 1))) =
          (N : ℝ) • single q.1 q.2 1 - Matrix.of fun i j => (v.map (Int.cast : ℤ → ℝ)) (i, j) q := by
      intro q
      rw [singleEqMatrix]
      ext i j
      simp only [toR, derivationInProof, map_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, of_apply]
      split_ifs <;> simp
    have key : (N : ℝ) • Y - eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) Y = ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, Y q.1 q.2 •
        toR ((N : ℚ) • derivationInProof (single q.1 q.2 1) - derivationInProof (eNNRealIdentity v (single q.1 q.2 1))) := by
      rw [matrixIdentity_884]
      conv_lhs => arg 1; arg 2; rw [yEqSingle_2 Y]
      simp only [hRMembership, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_comm]
    rw [key, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_mul_assoc, trace_smul, ← toRIdentity_2, toREqTrace_4, (hvImpl.2 (single q.1 q.2 1)).2 B hB]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

private lemma traceIdentity_102 (A B C : matrixSymplecticGroup g ℝ) :
    ((A * B - B * A) * C).trace = -(B * (A * C - C * A)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B C A]
  ring

private lemma traceIdentity_70 (A B C : matrixSymplecticGroup g ℝ) :
    ((A * B - B * A) * C).trace = (A * (B * C - C * B)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle A C B]

section Abstract
variable {R : Submodule ℝ (matrixSymplecticGroup g ℝ)} (hnd : ∀ Y ∈ R, (∀ Z ∈ R, (Y * Z).trace = 0) → Y = 0)
  {N : ℝ} {e : matrixSymplecticGroup g ℝ → matrixSymplecticGroup g ℝ} (hmem : ∀ Y, e Y ∈ R)
  (hYIdentity_2 : ∀ Y, ∀ Z ∈ R, ((N • Y - e Y) * Z).trace = 0)
include hnd hmem hYIdentity_2

private lemma subEqZeroSubMemEq (Y : matrixSymplecticGroup g ℝ) (hY : Y ∈ R) : e Y = N • Y :=
  (sub_eq_zero.mp (hnd _ (R.sub_mem (R.smul_mem N hY) (hmem Y)) (hYIdentity_2 Y))).symm

omit hnd in
private lemma traceIdentity_113 (hN : N ≠ 0) (Y Z : matrixSymplecticGroup g ℝ) : (e Y * Z).trace = (Y * e Z).trace := by
  have h1 := hYIdentity_2 Z (e Y) (hmem Y)
  have h2 := hYIdentity_2 Y (e Z) (hmem Z)
  rw [trace_mul_comm] at h1 h2
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  apply mul_left_cancel₀ hN
  rw [h1, trace_mul_comm Y, h2, trace_mul_comm]

private lemma mulIdentity_1245 {J : matrixSymplecticGroup g ℝ} (hJImpl : ∀ Y ∈ R, J * Y - Y * J ∈ R) (Y : matrixSymplecticGroup g ℝ) :
    e (J * Y - Y * J) = J * e Y - e Y * J := by
  have hD : e (J * Y - Y * J) - (J * e Y - e Y * J) ∈ R := R.sub_mem (hmem _) (hJImpl _ (hmem Y))
  refine sub_eq_zero.mp (hnd _ hD fun Z hZImpl => ?_)
  have a1 := hYIdentity_2 (J * Y - Y * J) Z hZImpl
  have a2 := hYIdentity_2 Y _ (hJImpl Z hZImpl)
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, smul_eq_mul, sub_eq_zero] at a1 a2
  rw [sub_mul, trace_sub, ← a1, traceIdentity_102 J Y Z, traceIdentity_102 J (e Y) Z, ← a2]
  ring

private lemma mulEqTrace_4 (hN : N ≠ 0) (hbrImpl : ∀ Y ∈ R, ∀ Z ∈ R, Y * Z - Z * Y ∈ R)
    {J : matrixSymplecticGroup g ℝ} (hJImpl : ∀ Y ∈ R, J * Y - Y * J ∈ R) :
    ∀ Y ∈ R, (J - N⁻¹ • e J) * Y = Y * (J - N⁻¹ • e J) ∧ ((J - N⁻¹ • e J) * Y).trace = 0 := by
  have hW : J - N⁻¹ • e J = N⁻¹ • (N • J - e J) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have hTraceIdentity_13 : ∀ Z ∈ R, ((J - N⁻¹ • e J) * Z).trace = 0 := by
    intro Z hZImpl
    rw [hW, smul_mul_assoc, trace_smul, hYIdentity_2 J Z hZImpl, smul_zero]
  have hA : N⁻¹ • e J ∈ R := R.smul_mem _ (hmem J)
  intro Y hY
  refine ⟨sub_eq_zero.mp (hnd _ ?_ fun Z hZImpl => ?_), hTraceIdentity_13 Y hY⟩
  · have : (J - N⁻¹ • e J) * Y - Y * (J - N⁻¹ • e J) =
        (J * Y - Y * J) - (N⁻¹ • e J * Y - Y * (N⁻¹ • e J)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [this]
    exact R.sub_mem (hJImpl Y hY) (hbrImpl _ hA Y hY)
  · rw [traceIdentity_70]
    exact hTraceIdentity_13 _ (hbrImpl Y hY Z hZImpl)

end Abstract

theorem submoduleInProof_102 : LieSubmoduleCondition := by
  intro g 𝔩 τ h
  have hnd := yEqZero_30 h
  have hbrImpl : ∀ Y ∈ submoduleInProof_2 𝔩, ∀ Z ∈ submoduleInProof_2 𝔩, Y * Z - Z * Y ∈ submoduleInProof_2 𝔩 := ((analyticAtValuationSubring g).2.2 𝔩).2.2.1
  have hiff : ∀ N, MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N ↔ ∃ v, AddSubmonoidFormIsHomogeneousData 𝔩 N v := by
    intro N
    constructor
    · rintro ⟨hN, hD⟩
      choose B hB using fun q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => hD (single q.1 q.2 1)
      exact ⟨_, derivationMatrixGt_2 hN B fun q => ⟨(hB q).1, (hB q).2⟩⟩
    · rintro ⟨v, hN, hvImpl⟩
      exact ⟨hN, fun A => ⟨eNNRealIdentity v A, hvImpl A⟩⟩
  have hex : ∃ N, MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N := by
    choose P hP hXDistinct using fun q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => traceEqZero_14 (aEqZero_56 h) (single q.1 q.2 1)
    obtain ⟨N, hN, hB⟩ := oneLeLog_10 P
    choose B hB using hB
    refine ⟨N, (hiff N).2 ⟨_, derivationMatrixGt_2 hN B fun q => ⟨?_, fun Y hY => ?_⟩⟩⟩
    · rw [hB q]
      exact Submodule.smul_mem _ _ (hP q)
    · have e1 : derivationInProof (single q.1 q.2 (1 : ℤ)) = single q.1 q.2 1 := by
        ext i j
        simp only [derivationInProof, map_apply, single_apply]
        split_ifs <;> simp
      rw [hB q, e1, ← smul_sub, smul_mul_assoc, trace_smul, hXDistinct q Y hY, smul_zero]
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨v₀, hv₀⟩ := (hiff N₀).1 hN₀
  have hNeDistinct_9 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀.1.ne'
  refine ⟨mulMemSubmodule_51 h, hnd, ⟨N₀, hN₀⟩, hiff,
    ⟨(N₀ : ℝ)⁻¹ • eNNRealIdentity (v₀.map (Int.cast : ℤ → ℝ)) (ofRealIdentity τ),
      Submodule.smul_mem _ _ (submoduleMembership_177 hv₀ _),
      mulEqTrace_4 hnd (submoduleMembership_177 hv₀) (traceEqZero_24 hv₀) hNeDistinct_9 hbrImpl (mulMemSubmodule_29 h)⟩, ?_⟩
  intro N v hvImpl
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hvImpl.1.ne'
  exact ⟨submoduleMembership_177 hvImpl, subEqZeroSubMemEq hnd (submoduleMembership_177 hvImpl) (traceEqZero_24 hvImpl),
    traceIdentity_113 (submoduleMembership_177 hvImpl) (traceEqZero_24 hvImpl) hN,
    mulIdentity_1245 hnd (submoduleMembership_177 hvImpl) (traceEqZero_24 hvImpl) (mulMemSubmodule_29 h)⟩

end SiegelModularVarieties
