import Mathlib
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)

open Metric

def castInProof_81 {m : ℕ} (Q : FlipCondition m ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ Q *ᵥ v
def castInProof_60 {m : ℕ} (a : Fin m → ℤ) : Fin m → ℝ := fun k => (a k : ℝ)
def castInProof_71 {m : ℕ} (P : FlipCondition m ℤ) (i : Fin m) : Fin m → ℤ := fun k => P k i
def castInProof_63 {m : ℕ} (P : FlipCondition m ℤ) : FlipCondition m ℝ := P.map (Int.cast : ℤ → ℝ)

theorem castIdentity_37 {m : ℕ} (P : FlipCondition m ℤ) (a : Fin m → ℤ) :
    castInProof_60 (P *ᵥ a) = castInProof_63 P *ᵥ castInProof_60 a := by
  ext k
  simp [castInProof_60, castInProof_63, Matrix.mulVec, dotProduct]

theorem castIdentity_58 {m : ℕ} (Q A : FlipCondition m ℝ) (v : Fin m → ℝ) :
    castInProof_81 (Aᵀ * Q * A) v = castInProof_81 Q (A *ᵥ v) := by
  simp only [castInProof_81, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem castIdentity_51 {m : ℕ} (A B : FlipCondition m ℤ) (j : Fin m) : castInProof_71 (A * B) j = A *ᵥ castInProof_71 B j := by
  ext k
  simp [castInProof_71, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem isUnitDet_15 {m : ℕ} (P : memPts m) : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit

theorem castEqDet {m : ℕ} (P : FlipCondition m ℤ) : (castInProof_63 P).det = ((P.det : ℤ) : ℝ) := by
  have h := (Int.castRingHom ℝ).map_det P
  simpa [castInProof_63] using h.symm

theorem castEqOne_3 {m : ℕ} (P : memPts m) : (castInProof_63 P.1).det ^ 2 = 1 := by
  rw [castEqDet]
  rcases Int.isUnit_iff.mp (isUnitDet_15 P) with h1 | h1 <;> simp [h1]

theorem detEqSubmatrix_4 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h : ∀ i : Fin m, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

theorem castEqSum {m : ℕ} (Q : FlipCondition m ℝ) : castInProof_81 Q = fun v => ∑ i, v i * ∑ j, Q i j * v j := by
  funext v
  simp [castInProof_81, dotProduct, Matrix.mulVec]

theorem normLeCast {m : ℕ} (Q : FlipCondition m ℝ) (hQ : Q.PosDef) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ‖v‖ ^ 2 ≤ castInProof_81 Q v := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    simp [this, castInProof_81]
  · have hcont : Continuous (castInProof_81 Q) := by
      rw [castEqSum]
      fun_prop
    have hsne : (sphere (0 : Fin m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, hminImpl⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hsne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp at hu
    have hpos : 0 < castInProof_81 Q u := by
      have := hQ.dotProduct_mulVec_pos hu0
      simpa [castInProof_81] using this
    refine ⟨castInProof_81 Q u, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hvImpl
    · simp [castInProof_81]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hvImpl
      set w := ‖v‖⁻¹ • v with algebraMapInProof_188
      have hw : w ∈ sphere (0 : Fin m → ℝ) 1 := by
        simp [w, norm_smul, hn.ne']
      have h1 : castInProof_81 Q u ≤ castInProof_81 Q w := hminImpl hw
      have hvw : v = ‖v‖ • w := by simp [w, smul_smul, hn.ne']
      have h2 : castInProof_81 Q v = ‖v‖ ^ 2 * castInProof_81 Q w := by
        conv_lhs => rw [hvw]
        simp only [castInProof_81, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)]

theorem castBound_2 {m : ℕ} (Q : FlipCondition m ℝ) (hQ : Q.PosDef) (R : ℝ) :
    {a : Fin m → ℤ | castInProof_81 Q (castInProof_60 a) ≤ R}.Finite := by
  obtain ⟨c, hc, hcoImpl⟩ := normLeCast Q hQ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (|R| / c))
  apply (Set.finite_Icc (fun _ : Fin m => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro a ha
  have ha' : castInProof_81 Q (castInProof_60 a) ≤ R := ha
  have hn : ‖castInProof_60 a‖ ≤ N := by
    have h1 : c * ‖castInProof_60 a‖ ^ 2 ≤ |R| := (hcoImpl _).trans (ha'.trans (le_abs_self R))
    have h2 : ‖castInProof_60 a‖ ^ 2 ≤ |R| / c := by
      rw [le_div_iff₀ hc]
      linarith
    have h3 : ‖castInProof_60 a‖ ≤ Real.sqrt (|R| / c) := Real.le_sqrt_of_sq_le h2
    linarith
  have hk : ∀ k, |(a k : ℝ)| ≤ N := fun k => by
    have := (norm_le_pi_norm (castInProof_60 a) k).trans hn
    simpa [castInProof_60, Real.norm_eq_abs] using this
  rw [Set.mem_Icc]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := (abs_le.mp (hk k)).1
    exact_mod_cast this
  · have := (abs_le.mp (hk k)).2
    exact_mod_cast this

theorem memPtsLeCast {m : ℕ} (Q : FlipCondition (m + 1) ℝ) (hQ : Q.PosDef) : ∃ P₀ : memPts (m + 1), ∀ P : memPts (m + 1), ∀ i,
    castInProof_81 Q (castInProof_60 (castInProof_71 P₀.1 0)) ≤ castInProof_81 Q (castInProof_60 (castInProof_71 P.1 i)) := by
  let f : (Fin (m + 1) → ℤ) → ℝ := fun a => castInProof_81 Q (castInProof_60 a)
  let R := f (castInProof_71 (1 : memPts (m + 1)).1 0)
  let T : Set (Fin (m + 1) → ℤ) := {a | f a ≤ R} ∩ {a | ∃ P : memPts (m + 1), ∃ i, castInProof_71 P.1 i = a}
  have hT : T.Finite := (castBound_2 Q hQ R).subset Set.inter_subset_left
  have hNeInProof : T.Nonempty := ⟨castInProof_71 (1 : memPts (m + 1)).1 0, show f _ ≤ R from le_refl _, 1, 0, rfl⟩
  obtain ⟨a, ⟨haR, P₁, i₁, hP₁⟩, hminImpl⟩ := Set.exists_min_image T f hT hNeInProof
  let σ := Equiv.swap (0 : Fin (m + 1)) i₁
  have hd : IsUnit (P₁.1.submatrix id σ).det := by
    rw [Matrix.det_permute']
    exact (Units.isUnit _).mul (isUnitDet_15 P₁)
  refine ⟨Matrix.nonsingInvUnit _ hd, fun P i => ?_⟩
  have hc : castInProof_71 (Matrix.nonsingInvUnit _ hd).1 0 = a := by
    rw [← hP₁]
    ext k
    simp [castInProof_71, Matrix.nonsingInvUnit, σ]
  rw [hc]
  by_cases h : f (castInProof_71 P.1 i) ≤ R
  · exact hminImpl _ ⟨h, P, i, rfl⟩
  · push_neg at h
    exact haR.trans h.le

theorem posDefLeDet : ∀ m : ℕ, ∀ Q : FlipCondition m ℝ, Q.PosDef →
    ∃ P : memPts m, ∏ i, castInProof_81 Q (castInProof_60 (castInProof_71 P.1 i)) ≤ 2 ^ (m * m) * Q.det := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨1, by simp⟩
  | succ m ih =>
    intro Q hQ
    obtain ⟨P₀, hP₀⟩ := memPtsLeCast Q hQ
    set A := castInProof_63 P₀.1 with hA
    have hYMembership : IsUnit A.det := by
      rw [hA, castEqDet]
      rcases Int.isUnit_iff.mp (isUnitDet_15 P₀) with h1 | h1 <;> simp [h1]
    have injectiveAlgebraMap_28 : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hYMembership)
    set Q₁ := Aᵀ * Q * A with hQ₁
    have hPosDefEqBy_7 : Q₁.PosDef := by
      have := hQ.conjTranspose_mul_mul_same injectiveAlgebraMap_28
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hsym : ∀ i j, Q₁ i j = Q₁ j i := fun i j => by
      have := hPosDefEqBy_7.isHermitian.apply i j
      simpa using this.symm
    have hCastIdentity_3 : ∀ v, v ≠ 0 → 0 < castInProof_81 Q₁ v := fun v hvImpl => by
      have := hPosDefEqBy_7.dotProduct_mulVec_pos hvImpl
      simpa [castInProof_81] using this
    have hCastIdentity_6 : ∀ v, 0 ≤ castInProof_81 Q₁ v := fun v => by
      have := hPosDefEqBy_7.posSemidef.dotProduct_mulVec_nonneg v
      simpa [castInProof_81] using this
    set l := Q₁ 0 0 with hl
    have hMulEqCard : l = castInProof_81 Q (castInProof_60 (castInProof_71 P₀.1 0)) := by
      have e0 : castInProof_60 (castInProof_71 P₀.1 0) = A *ᵥ Pi.single 0 1 := by
        ext k
        simp [castInProof_60, castInProof_71, A, castInProof_63]
      rw [e0, ← castIdentity_58]
      simp [castInProof_81, Q₁, l]
    have hLogEqMulPos : 0 < l := hPosDefEqBy_7.diag_pos
    set Q' : FlipCondition m ℝ := Matrix.of fun i j => Q₁ i.succ j.succ - Q₁ i.succ 0 * Q₁ 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q₁ 0 j.succ * w j) / l with hβ
    have hidImpl : ∀ (t : ℝ) (w : Fin m → ℝ), castInProof_81 Q₁ (Fin.cons t w) = l * (t + β w) ^ 2 + castInProof_81 Q' w := by
      intro t w
      set S := ∑ j, Q₁ 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q₁ i.succ 0 * t + ∑ j, Q₁ i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j - S * S / l := by
        have hinImpl : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q₁ i.succ j.succ * w j - (Q₁ 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q₁ i.succ j.succ * w j - Q₁ i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [hinImpl, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [castInProof_81, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have hIsHermitianEqBy_4 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have hPosDefEqBy_6 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hIsHermitianEqBy_4 fun w hw => ?_
      have hNeInProof : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := hCastIdentity_3 _ hNeInProof
      rw [hidImpl] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [castInProof_81] using h1
    have hCastIdentity_7 : ∀ v, 0 ≤ castInProof_81 Q' v := fun v => by
      have := hPosDefEqBy_6.posSemidef.dotProduct_mulVec_nonneg v
      simpa [castInProof_81] using this
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    have hdetImpl : Q.det = l * Q'.det := by
      have hDetIdentity_23 : Q₁.det = Q.det := by
        have hsq := castEqOne_3 P₀
        rw [← hA] at hsq
        rw [hQ₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        calc A.det * Q.det * A.det = Q.det * A.det ^ 2 := by ring
          _ = Q.det := by rw [hsq, mul_one]
      let E : FlipCondition (m + 1) ℝ := Matrix.of fun i j =>
        if j = 0 then (if i = 0 then 1 else -(Q₁ i 0 / l)) else (if i = j then 1 else 0)
      have hE : E.det = 1 := by
        rw [← Matrix.det_transpose, detEqSubmatrix_4 _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
        have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
          ext i j
          simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
        rw [hsub]
        simp [E]
      have hGt_9 : (E * Q₁).det = l * Q'.det := by
        rw [detEqSubmatrix_4]
        · congr 1
          · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
          · congr 1
            ext i j
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
            ring
        · intro i
          simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
          field_simp
          ring
      rw [← hDetIdentity_23, ← hGt_9, Matrix.det_mul E Q₁, hE, one_mul]
    obtain ⟨P', hP'⟩ := ih Q' hPosDefEqBy_6
    set r : Fin m → ℤ := fun j => round (-(β (castInProof_60 (castInProof_71 P'.1 j)))) with hr
    let B : FlipCondition (m + 1) ℤ := Matrix.of (Fin.cons (Fin.cons 1 r) (fun i => Fin.cons 0 (P'.1 i)))
    have hBd : IsUnit B.det := by
      rw [detEqSubmatrix_4 B (fun i => by simp [B])]
      have hsub : B.submatrix Fin.succ Fin.succ = P'.1 := by
        ext i j
        simp [B]
      rw [hsub]
      simpa [B] using isUnitDet_15 P'
    let IntermediateFieldUnfoldInlCondition : memPts (m + 1) := Matrix.nonsingInvUnit B hBd
    refine ⟨P₀ * IntermediateFieldUnfoldInlCondition, ?_⟩
    have hcol : ∀ j, castInProof_81 Q (castInProof_60 (castInProof_71 (P₀ * IntermediateFieldUnfoldInlCondition).1 j)) = castInProof_81 Q₁ (castInProof_60 (castInProof_71 B j)) := by
      intro j
      show castInProof_81 Q (castInProof_60 (castInProof_71 (P₀.1 * B) j)) = _
      rw [castIdentity_51, castIdentity_37, hQ₁, castIdentity_58]
    have hlowImpl : ∀ j, l ≤ castInProof_81 Q₁ (castInProof_60 (castInProof_71 B j)) := fun j => by
      rw [← hcol, hMulEqCard]
      exact hP₀ _ j
    have hc0 : castInProof_81 Q₁ (castInProof_60 (castInProof_71 B 0)) = l := by
      have e : castInProof_60 (castInProof_71 B 0) = Fin.cons (1 : ℝ) 0 := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, castInProof_60, castInProof_71]
      rw [e, hidImpl]
      simp [hβ, castInProof_81]
    have hcs : ∀ j, castInProof_81 Q₁ (castInProof_60 (castInProof_71 B j.succ)) =
        l * ((r j : ℝ) + β (castInProof_60 (castInProof_71 P'.1 j))) ^ 2 + castInProof_81 Q' (castInProof_60 (castInProof_71 P'.1 j)) := by
      intro j
      have e : castInProof_60 (castInProof_71 B j.succ) = Fin.cons (r j : ℝ) (castInProof_60 (castInProof_71 P'.1 j)) := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, castInProof_60, castInProof_71]
      rw [e, hidImpl]
    have hb : ∀ j, castInProof_81 Q₁ (castInProof_60 (castInProof_71 B j.succ)) ≤ 2 * castInProof_81 Q' (castInProof_60 (castInProof_71 P'.1 j)) := by
      intro j
      have hs : |(r j : ℝ) + β (castInProof_60 (castInProof_71 P'.1 j))| ≤ 1 / 2 := by
        have := abs_sub_round (-(β (castInProof_60 (castInProof_71 P'.1 j))))
        rw [abs_sub_comm] at this
        simpa [hr, sub_neg_eq_add] using this
      have hSBound_4 : ((r j : ℝ) + β (castInProof_60 (castInProof_71 P'.1 j))) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hs
        nlinarith
      have h1 := hlowImpl j.succ
      have h2 := hcs j
      have h3 := mul_le_mul_of_nonneg_left hSBound_4 hLogEqMulPos.le
      have h4 := hCastIdentity_7 (castInProof_60 (castInProof_71 P'.1 j))
      linarith
    rw [Fin.prod_univ_succ]
    simp only [hcol]
    rw [hc0]
    have hpowImpl : (2 : ℝ) ^ m * 2 ^ (m * m) ≤ 2 ^ ((m + 1) * (m + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hDerivativeMvPolynomial := hPosDefEqBy_6.det_pos
    calc l * ∏ j : Fin m, castInProof_81 Q₁ (castInProof_60 (castInProof_71 B j.succ))
        ≤ l * ∏ j : Fin m, (2 * castInProof_81 Q' (castInProof_60 (castInProof_71 P'.1 j))) := by
          apply mul_le_mul_of_nonneg_left _ hLogEqMulPos.le
          exact Finset.prod_le_prod₀ (fun j _ => hCastIdentity_6 _) (fun j _ => hb j)
      _ = l * (2 ^ m * ∏ j : Fin m, castInProof_81 Q' (castInProof_60 (castInProof_71 P'.1 j))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ l * (2 ^ m * (2 ^ (m * m) * Q'.det)) := by gcongr
      _ = (2 ^ m * 2 ^ (m * m)) * (l * Q'.det) := by ring
      _ ≤ 2 ^ ((m + 1) * (m + 1)) * (l * Q'.det) := by gcongr
      _ = 2 ^ ((m + 1) * (m + 1)) * Q.det := by rw [hdetImpl]

theorem valuePos_235 (D : Dt) (hS : IsStarProjectionCondition D) : 0 < D.n := by
  rcases Nat.eq_zero_or_pos D.n with h | h
  · exfalso
    apply hS.1
    funext i
    have := i.2
    exact absurd this (by omega)
  · exact h

theorem posDefInProof_25 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : (D.summableGtExp y).PosDef := by
  have h1 : y ∈ pts D.L := connectedComponentIn_subset (pts D.L) D.y₀ hy
  simp only [pts, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem detIdentity_100 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    (D.summableGtExp y).det = |(((isKillingDistinct D.L ℤ).det : ℤ) : ℝ)| := by
  have hpos := (posDefInProof_25 D hy).det_pos
  have h1 : y ∈ pts D.L := connectedComponentIn_subset (pts D.L) D.y₀ hy
  simp only [pts, Set.mem_ofPred_eq] at h1
  obtain ⟨h3, -⟩ := h1
  set A := ad D.L ℝ y with hA
  have frameInProof_4 : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  have hT : (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 := by
    calc (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
          module
      _ = 1 := by rw [frameInProof_4, add_neg_cancel, smul_zero, add_zero]
  have hdT : (1 + (2 : ℝ) • A ^ 2).det * (1 + (2 : ℝ) • A ^ 2).det = 1 := by
    rw [← Matrix.det_mul, hT, Matrix.det_one]
  have hDetIdentity_30 : |(1 + (2 : ℝ) • A ^ 2).det| = 1 := by
    have h := abs_mul_abs_self (1 + (2 : ℝ) • A ^ 2).det
    rw [hdT] at h
    rcases mul_self_eq_one_iff.mp h with h' | h'
    · exact h'
    · have := abs_nonneg (1 + (2 : ℝ) • A ^ 2).det
      linarith
  have hK : isKillingDistinct D.L ℝ = castInProof_63 (isKillingDistinct D.L ℤ) := by
    ext i j
    simp [isKillingDistinct, castInProof_63]
  rw [← abs_of_pos hpos]
  show |(-(isKillingDistinct D.L ℝ * (1 + (2 : ℝ) • A ^ 2))).det| = _
  rw [Matrix.det_neg, Matrix.det_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hDetIdentity_30,
    mul_one, hK, castEqDet]

theorem powLeProd_4 {n : ℕ} (f : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : ∀ i, μ ≤ f i) (j : Fin n) :
    f j * μ ^ (n - 1) ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (hμ.le.trans (hf j))
  have hc : (Finset.univ.erase j).card = n - 1 := by simp [Finset.card_erase_of_mem]
  calc μ ^ (n - 1) = ∏ _i ∈ Finset.univ.erase j, μ := by rw [Finset.prod_const, hc]
    _ ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.prod_le_prod₀ (fun i _ => hμ.le) (fun i _ => hf i)

theorem castIdentity_42 {m : ℕ} (a : Fin m → ℤ) : isAdicCompleteIdeal (zeroLocusGt a) = castInProof_60 a := by
  ext k
  simp [isAdicCompleteIdeal, zeroLocusGt, castInProof_60]

theorem powBoundInProof_751 (N : ℕ) (D : Dt) (X : ℕ) (hn : D.n ≤ N) (hS : IsStarProjectionCondition D) (hX : |(isKillingDistinct D.L ℤ).det| ≤ X)
    (Z : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) (hT : SecNilIsNilpotentSecData D Z y) :
      ∃ P : memPts D.n, ∀ i, instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt (P.1ᵀ i))) ≤ (X + Z + 2) ^ (N * N + N + 1) := by
  obtain ⟨hy, intermediateFieldAdjoin_53⟩ := hT
  have hQ := posDefInProof_25 D hy
  obtain ⟨P, hP⟩ := posDefLeDet D.n (D.summableGtExp y) hQ
  refine ⟨P, fun i => ?_⟩
  have hnpos := valuePos_235 D hS
  have e : ∀ i, instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt (P.1ᵀ i))) = castInProof_81 (D.summableGtExp y) (castInProof_60 (castInProof_71 P.1 i)) := by
    intro i
    rw [castIdentity_42]
    rfl
  have hPolynomialIdentity_8 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * castInProof_81 (D.summableGtExp y) (castInProof_60 a) := by
    intro a ha
    have := intermediateFieldAdjoin_53 a ha
    rw [castIdentity_42] at this
    exact this
  have hZImpl : (1 : ℝ) ≤ Z := by
    have hNeInProof : (Pi.single (⟨0, hnpos⟩ : Fin D.n) (1 : ℤ) : Fin D.n → ℤ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hnpos⟩
      simp at this
    have h1 := hPolynomialIdentity_8 _ hNeInProof
    rcases Nat.eq_zero_or_pos Z with hz | hz
    · rw [hz] at h1
      simp at h1
      linarith
    · exact_mod_cast hz
  have hAlgebraMapEqBy_3 : (0 : ℝ) < Z := by linarith
  have hcol : ∀ i, castInProof_71 P.1 i ≠ 0 := by
    intro i h
    have hc : castInProof_71 P.1 i = P.1 *ᵥ Pi.single i 1 := by
      ext k
      simp [castInProof_71, Matrix.mulVec_single_one]
    have h2 : (P⁻¹).1 *ᵥ (P.1 *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hc, h, Matrix.mulVec_zero] at h2
    have := congrFun h2 i
    simp at this
  have hlowImpl : ∀ i, 1 / (Z : ℝ) ≤ castInProof_81 (D.summableGtExp y) (castInProof_60 (castInProof_71 P.1 i)) := by
    intro i
    rw [div_le_iff₀ hAlgebraMapEqBy_3]
    have := hPolynomialIdentity_8 _ (hcol i)
    linarith
  have hdetImpl : (D.summableGtExp y).det ≤ X := by
    rw [detIdentity_100 D hy]
    have : |(((isKillingDistinct D.L ℤ).det : ℤ) : ℝ)| = ((|(isKillingDistinct D.L ℤ).det| : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hX
  have hb := (powLeProd_4 _ (by positivity) hlowImpl i).trans
    (hP.trans (mul_le_mul_of_nonneg_left hdetImpl (by positivity)))
  rw [e]
  set q := castInProof_81 (D.summableGtExp y) (castInProof_60 (castInProof_71 P.1 i))
  set n := D.n
  have hq : q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := by
    have hPowEqPolynomial_2 : (0 : ℝ) < (Z : ℝ) ^ (n - 1) := by positivity
    rw [one_div, inv_pow] at hb
    have := mul_le_mul_of_nonneg_right hb hPowEqPolynomial_2.le
    rwa [mul_assoc, inv_mul_cancel₀ hPowEqPolynomial_2.ne', mul_one] at this
  set b : ℝ := X + Z + 2
  have hClosedBallMembership : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have eqnsInProof_3 : (X : ℝ) ≤ b := by show (X : ℝ) ≤ X + Z + 2; linarith
  have insertOnePoint : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  calc q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := hq
    _ ≤ b ^ (n * n) * b ^ 1 * b ^ (n - 1) := by gcongr; rw [pow_one]; exact eqnsInProof_3
    _ = b ^ (n * n + 1 + (n - 1)) := by rw [pow_add, pow_add]
    _ ≤ b ^ (N * N + N + 1) := by
        apply pow_le_pow_right₀ h1b
        have : n * n ≤ N * N := Nat.mul_le_mul hn hn
        omega

theorem detLeMemPts (N : ℕ) : ∃ c : ℕ, ∀ (D : Dt) (X : ℕ), D.n ≤ N → IsStarProjectionCondition D → |(isKillingDistinct D.L ℤ).det| ≤ X →
    ∀ (Z : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ), SecNilIsNilpotentSecData D Z y →
      ∃ P : memPts D.n, ∀ i, instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt (P.1ᵀ i))) ≤ (X + Z + 2) ^ c :=
  ⟨N * N + N + 1, fun D X hn hS hX Z y hT => powBoundInProof_751 N D X hn hS hX Z y hT⟩

def castInProof_49 (D : Dt) (i : Fin D.n) : FlipCondition D.n ℝ := (D.L.c i).map (Int.cast : ℤ → ℝ)
def nonsingInvUnitInProof (D : Dt) (a b : MatrixMvPolynomialCondition D.n ℝ) : ℝ := a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ b

theorem castIdentity_53 (D : Dt) (x : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ x = ∑ i, x i • castInProof_49 D i := rfl

theorem castIdentity_52 (D : Dt) (i j : Fin D.n) :
    castInProof_49 D i * castInProof_49 D j - castInProof_49 D j * castInProof_49 D i = ∑ k, ((D.L.c i k j : ℤ) : ℝ) • castInProof_49 D k := by
  ext p q
  have h := congrFun (congrFun (D.L.jac i j) p) q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [castInProof_49, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact_mod_cast h

theorem mulIdentity_995 (D : Dt) (v w : MatrixMvPolynomialCondition D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ v *ᵥ w) = ad D.L ℝ v * ad D.L ℝ w - ad D.L ℝ w * ad D.L ℝ v := by
  have e1 : ad D.L ℝ v * ad D.L ℝ w = ∑ i, ∑ j, (v i * w j) • (castInProof_49 D i * castInProof_49 D j) := by
    rw [castIdentity_53, castIdentity_53, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have e2 : ad D.L ℝ w * ad D.L ℝ v = ∑ i, ∑ j, (v i * w j) • (castInProof_49 D j * castInProof_49 D i) := by
    rw [castIdentity_53, castIdentity_53, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _) (v _)]
  have e3Impl : ∑ i, ∑ j, (v i * w j) • (castInProof_49 D i * castInProof_49 D j - castInProof_49 D j * castInProof_49 D i) =
      ∑ k, (∑ i, ∑ j, v i * w j * (D.L.c i k j : ℝ)) • castInProof_49 D k := by
    simp only [castIdentity_52, Finset.smul_sum, smul_smul, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [e3Impl, castIdentity_53]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, castIdentity_53, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, castInProof_49,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem traceIdentity_109 (D : Dt) (a b : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof D a b = (ad D.L ℝ a * ad D.L ℝ b).trace := by
  rw [castIdentity_53, castIdentity_53, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [nonsingInvUnitInProof, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (isKillingDistinct D.L ℝ) i j = (castInProof_49 D i * castInProof_49 D j).trace := by
    simp only [isKillingDistinct, Matrix.of_apply, castInProof_49, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [this]
  ring

theorem traceIdentityMatrixEq_3 (D : Dt) (a b : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof D a b = nonsingInvUnitInProof D b a := by
  rw [traceIdentity_109, traceIdentity_109, Matrix.trace_mul_comm]

theorem traceIdentityMulIdentityEq_3 (D : Dt) (v a b : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof D (ad D.L ℝ v *ᵥ a) b = -nonsingInvUnitInProof D a (ad D.L ℝ v *ᵥ b) := by
  rw [traceIdentity_109, traceIdentity_109, mulIdentity_995, mulIdentity_995]
  simp only [sub_mul, mul_sub, Matrix.trace_sub]
  have h1 := Matrix.trace_mul_cycle (ad D.L ℝ a) (ad D.L ℝ b) (ad D.L ℝ v)
  simp only [mul_assoc] at h1 ⊢
  rw [← h1]
  ring

theorem addIdentity_953 (D : Dt) (x z : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ (x + z) = ad D.L ℝ x + ad D.L ℝ z := by
  simp only [castIdentity_53, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem subIdentity_253 (D : Dt) (x z : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ (x - z) = ad D.L ℝ x - ad D.L ℝ z := by
  simp only [castIdentity_53, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem castIdentityMatrixEq (D : Dt) (x z : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ x *ᵥ z = -(ad D.L ℝ z *ᵥ x) := by
  ext k
  simp only [castIdentity_53, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, castInProof_49, Matrix.map_apply,
    smul_eq_mul, Pi.neg_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.L.alt j i k]
  push_cast
  ring

theorem addIdentity_857 (D : Dt) (y u w : MatrixMvPolynomialCondition D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ w + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ w) := by
  rw [mulIdentity_995, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

def flipCondition_8 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2

theorem powIdentity_739 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := by
  have h1 : y ∈ pts D.L := connectedComponentIn_subset (pts D.L) D.y₀ hy
  simp only [pts, Set.mem_ofPred_eq] at h1
  exact h1.1

theorem mulEqOne_95 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : flipCondition_8 D y * flipCondition_8 D y = 1 := by
  have h3 := powIdentity_739 D hy
  set A := ad D.L ℝ y
  have frameInProof_4 : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  calc flipCondition_8 D y * flipCondition_8 D y = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
        simp only [flipCondition_8, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
        module
    _ = 1 := by rw [frameInProof_4, add_neg_cancel, smul_zero, add_zero]

theorem flipConditionIdentity (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : D.summableGtExp y = -(isKillingDistinct D.L ℝ * flipCondition_8 D y) := rfl

theorem matrixMulVecMulVecEq (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ v)) = -(ad D.L ℝ y *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← powIdentity_739 D hy]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem castIdentityNegApplyEq (D : Dt) (x : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ (-x) = -ad D.L ℝ x := by
  simp only [castIdentity_53, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem castIdentitySmulApplyEq (D : Dt) (t : ℝ) (x : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ (t • x) = t • ad D.L ℝ x := by
  simp only [castIdentity_53, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem valueEqZero_1346 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (u w : MatrixMvPolynomialCondition D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) = 0 := by
  have d : ∀ a b, ad D.L ℝ y *ᵥ (ad D.L ℝ a *ᵥ b) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ a) *ᵥ b + ad D.L ℝ a *ᵥ (ad D.L ℝ y *ᵥ b) := fun a b => addIdentity_857 D y a b
  have c3Impl := matrixMulVecMulVecEq D hy
  have e1 := d u w
  have e2 := d (ad D.L ℝ y *ᵥ u) w
  have e3Impl := d u (ad D.L ℝ y *ᵥ w)
  have e4 := d (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) w
  have e5 := d (ad D.L ℝ y *ᵥ u) (ad D.L ℝ y *ᵥ w)
  have e6 := d u (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  have hIntegrableGtMul_2 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [e1, Matrix.mulVec_add, e2, e3Impl]
    module
  have hNonsingInvUnit : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w))) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u))) *ᵥ w
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w))
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) := by
    rw [hIntegrableGtMul_2, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, e4, e5, e6]
    module
  have h := c3Impl (ad D.L ℝ u *ᵥ w)
  rw [hNonsingInvUnit, e1, c3Impl u, c3Impl w, castIdentityNegApplyEq, Matrix.neg_mulVec, Matrix.mulVec_neg] at h
  have h3 : (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) = 0 := by
    linear_combination (norm := module) h
  have h3Impl := congrArg (fun z => (3 : ℝ)⁻¹ • z) h3
  simpa [smul_smul] using h3Impl

theorem matrixNegMulVecEq_4 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (u w : MatrixMvPolynomialCondition D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  have h := valueEqZero_1346 D hy (ad D.L ℝ y *ᵥ u) w
  rw [matrixMulVecMulVecEq D hy, castIdentityNegApplyEq, Matrix.neg_mulVec] at h
  linear_combination (norm := module) -h

theorem matrixMulVecEq_6 {m : ℕ} (t : ℝ) (M : FlipCondition m ℝ) (v : Fin m → ℝ) : (t • M) *ᵥ v = t • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem addIdentity_1255 (D : Dt) (y z : MatrixMvPolynomialCondition D.n ℝ) :
    flipCondition_8 D y *ᵥ z = z + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ z)) := by
  rw [flipCondition_8, Matrix.add_mulVec, Matrix.one_mulVec, matrixMulVecEq_6, pow_two, ← Matrix.mulVec_mulVec]

theorem addIdentity_760 (D : Dt) (y u w : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
      + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  rw [addIdentity_857 D y u w, Matrix.mulVec_add, addIdentity_857 D y (ad D.L ℝ y *ᵥ u) w, addIdentity_857 D y u (ad D.L ℝ y *ᵥ w)]
  module

theorem addIdentityMatrixEq (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (u w : MatrixMvPolynomialCondition D.n ℝ) :
    flipCondition_8 D y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (flipCondition_8 D y *ᵥ u) *ᵥ (flipCondition_8 D y *ᵥ w) := by
  rw [addIdentity_1255, addIdentity_1255, addIdentity_1255, addIdentity_760, addIdentity_953, castIdentitySmulApplyEq, Matrix.add_mulVec, matrixMulVecEq_6, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← matrixNegMulVecEq_4 D hy]
  module

theorem mulIdentity_1328 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) :
    ad D.L ℝ (flipCondition_8 D y *ᵥ v) = flipCondition_8 D y * ad D.L ℝ v * flipCondition_8 D y := by
  have H : ∀ w, (flipCondition_8 D y * ad D.L ℝ v * flipCondition_8 D y) *ᵥ w = ad D.L ℝ (flipCondition_8 D y *ᵥ v) *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, addIdentityMatrixEq D hy, Matrix.mulVec_mulVec w (flipCondition_8 D y) (flipCondition_8 D y),
      mulEqOne_95 D hy, Matrix.one_mulVec]
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this.symm

theorem traceIdentityMulIdentityEq_2 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (a b : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof D (flipCondition_8 D y *ᵥ a) (flipCondition_8 D y *ᵥ b) = nonsingInvUnitInProof D a b := by
  rw [traceIdentity_109, traceIdentity_109, mulIdentity_1328 D hy, mulIdentity_1328 D hy]
  have hθ := mulEqOne_95 D hy
  set θ := flipCondition_8 D y
  have e : θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by
    calc θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * ad D.L ℝ a * (θ * θ) * ad D.L ℝ b * θ := by
          simp only [mul_assoc]
      _ = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by rw [hθ, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hθ, one_mul]

def nonsingInvUnitInProof_2 (D : Dt) (y a b : MatrixMvPolynomialCondition D.n ℝ) : ℝ := a ⬝ᵥ D.summableGtExp y *ᵥ b

theorem matrixNegMulVecEq_3 (D : Dt) (y a b : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof_2 D y a b = -nonsingInvUnitInProof D a (flipCondition_8 D y *ᵥ b) := by
  simp only [nonsingInvUnitInProof_2, flipConditionIdentity, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, nonsingInvUnitInProof]

theorem matrixMulVecMulVecEq_2 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (a b : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D y a b = nonsingInvUnitInProof_2 D y b a := by
  rw [matrixNegMulVecEq_3, matrixNegMulVecEq_3, ← traceIdentityMulIdentityEq_2 D hy a, Matrix.mulVec_mulVec, mulEqOne_95 D hy, Matrix.one_mulVec,
    traceIdentityMatrixEq_3]

theorem mulIdentityMatrixEq_6 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (v a b : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D y (ad D.L ℝ v *ᵥ a) b = -nonsingInvUnitInProof_2 D y a (ad D.L ℝ (flipCondition_8 D y *ᵥ v) *ᵥ b) := by
  rw [matrixNegMulVecEq_3, matrixNegMulVecEq_3, traceIdentityMulIdentityEq_3, mulIdentity_1328 D hy]
  have e : flipCondition_8 D y *ᵥ ((flipCondition_8 D y * ad D.L ℝ v * flipCondition_8 D y) *ᵥ b) = ad D.L ℝ v *ᵥ (flipCondition_8 D y *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, mulEqOne_95 D hy, one_mul, ← Matrix.mulVec_mulVec]
  rw [e]

theorem powLeMul_62 {m : ℕ} (M : FlipCondition m ℝ) (hs : ∀ a b, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a) (hp : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v)
    (a b : Fin m → ℝ) : (a ⬝ᵥ M *ᵥ b) ^ 2 ≤ (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) := by
  set A := a ⬝ᵥ M *ᵥ a
  set B := a ⬝ᵥ M *ᵥ b
  set C := b ⬝ᵥ M *ᵥ b
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h := hp (a + t • b)
    have e : (a + t • b) ⬝ᵥ M *ᵥ (a + t • b) = A + 2 * t * B + t ^ 2 * C := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, A, B, C, hs b a]
      ring
    linarith
  have hC : 0 ≤ C := hp b
  rcases eq_or_lt_of_le hC with hC0Impl | hAddIdentity_11
  · by_cases hB : B = 0
    · rw [hB, ← hC0Impl]; simp
    · exfalso
      have h := hq (-(A + 1) / (2 * B))
      have e : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← hC0Impl]; field_simp; ring
      linarith
  · have h := hq (-B / C)
    have e : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e] at h
    have : B ^ 2 / C ≤ A := by linarith
    rw [div_le_iff₀ hAddIdentity_11] at this
    linarith

theorem valueNonneg_268 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ nonsingInvUnitInProof_2 D y v v := by
  have := (posDefInProof_25 D hy).posSemidef.dotProduct_mulVec_nonneg v
  simpa [nonsingInvUnitInProof_2] using this

theorem powLeMul_48 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (a b : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof D a b ^ 2 ≤ nonsingInvUnitInProof_2 D y a a * nonsingInvUnitInProof_2 D y b b := by
  have h := powLeMul_62 (D.summableGtExp y) (fun a b => matrixMulVecMulVecEq_2 D hy a b) (fun v => valueNonneg_268 D hy v) a (flipCondition_8 D y *ᵥ b)
  have e1 : a ⬝ᵥ D.summableGtExp y *ᵥ (flipCondition_8 D y *ᵥ b) = -nonsingInvUnitInProof D a b := by
    rw [← nonsingInvUnitInProof_2, matrixNegMulVecEq_3, Matrix.mulVec_mulVec, mulEqOne_95 D hy, Matrix.one_mulVec]
  have e2 : (flipCondition_8 D y *ᵥ b) ⬝ᵥ D.summableGtExp y *ᵥ (flipCondition_8 D y *ᵥ b) = nonsingInvUnitInProof_2 D y b b := by
    rw [← nonsingInvUnitInProof_2, matrixNegMulVecEq_3, matrixNegMulVecEq_3, Matrix.mulVec_mulVec, mulEqOne_95 D hy, Matrix.one_mulVec, traceIdentityMatrixEq_3]
  rw [e1, e2, neg_sq] at h
  simpa [nonsingInvUnitInProof_2] using h

theorem qEqMul_2 : ∀ m : ℕ, ∀ Q : FlipCondition m ℝ, Q.PosDef → ∃ R : FlipCondition m ℝ, Q = Rᵀ * R := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨0, by ext i; exact i.elim0⟩
  | succ m ih =>
    intro Q hQ
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have hQPos : ∀ v, v ≠ 0 → 0 < castInProof_81 Q v := fun v hvImpl => by
      have := hQ.dotProduct_mulVec_pos hvImpl
      simpa [castInProof_81] using this
    set l := Q 0 0 with hl
    have hLogEqMulPos : 0 < l := hQ.diag_pos
    set Q' : FlipCondition m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have hidImpl : ∀ (t : ℝ) (w : Fin m → ℝ), castInProof_81 Q (Fin.cons t w) = l * (t + β w) ^ 2 + castInProof_81 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have hinImpl : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [hinImpl, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [castInProof_81, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have hIsHermitianEqBy_4 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have hPosDefEqBy_6 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hIsHermitianEqBy_4 fun w hw => ?_
      have hNeInProof : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := hQPos _ hNeInProof
      rw [hidImpl] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [castInProof_81] using h1
    obtain ⟨S, hS⟩ := ih Q' hPosDefEqBy_6
    have hslImpl : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hLogEqMulPos.le
    have hSideEqMulNonneg : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hLogEqMulPos).ne'
    let R : FlipCondition (m + 1) ℝ := Matrix.of (Fin.cons (Fin.cons (Real.sqrt l) (fun j => Q 0 j.succ / Real.sqrt l))
      (fun i => Fin.cons 0 (S i)))
    refine ⟨R, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [R, hslImpl, l]
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hsym i.succ 0]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have h2 : Q' i j = ∑ k, S k i * S k j := by
        rw [hS]; simp [Matrix.mul_apply]
      rw [← h2]
      simp only [hQ', Matrix.of_apply]
      rw [hsym i.succ 0]
      field_simp
      rw [Real.sq_sqrt hLogEqMulPos.le]
      ring

theorem traceBound_7 {m : ℕ} (N : FlipCondition m ℝ) (z : Fin m → ℝ) :
    (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ (Nᵀ * N).trace * (z ⬝ᵥ z) := by
  have e : (Nᵀ * N).trace = ∑ i, ∑ j, N i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [sq]
  rw [e, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N i) z
  simpa [sq] using h

theorem mulIdentity_919 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) :
    (ad D.L ℝ v)ᵀ * D.summableGtExp y = -(D.summableGtExp y * ad D.L ℝ (flipCondition_8 D y *ᵥ v)) := by
  ext i j
  have h := mulIdentityMatrixEq_6 D hy v (Pi.single i 1) (Pi.single j 1)
  simp only [nonsingInvUnitInProof_2, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have e1 : ((ad D.L ℝ v)ᵀ * D.summableGtExp y) i j = (ad D.L ℝ v).col i ⬝ᵥ (D.summableGtExp y).col j := by
    simp [Matrix.mul_apply, dotProduct]
  have e2 : (D.summableGtExp y * ad D.L ℝ (flipCondition_8 D y *ᵥ v)) i j =
      Pi.single i 1 ⬝ᵥ D.summableGtExp y *ᵥ (ad D.L ℝ (flipCondition_8 D y *ᵥ v)).col j := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.neg_apply, e1, e2]
  exact h

theorem mulBoundInProof_329 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (v w : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D y (ad D.L ℝ v *ᵥ w) (ad D.L ℝ v *ᵥ w) ≤ nonsingInvUnitInProof_2 D y v v * nonsingInvUnitInProof_2 D y w w := by
  have hpd := posDefInProof_25 D hy
  obtain ⟨R, hR⟩ := qEqMul_2 D.n (D.summableGtExp y) hpd
  have hdetImpl : IsUnit R.det := by
    have h := hpd.det_pos
    rw [hR, Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdetImpl
  have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdetImpl
  set T := ad D.L ℝ v
  set N := R * T * R⁻¹
  have hnq : ∀ z, nonsingInvUnitInProof_2 D y z z = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
    intro z
    have := castIdentity_58 1 R z
    simp only [Matrix.mul_one] at this
    rw [nonsingInvUnitInProof_2, hR]
    simpa [castInProof_81] using this
  have hN : N *ᵥ (R *ᵥ w) = R *ᵥ (T *ᵥ w) := by
    simp only [N, Matrix.mulVec_mulVec, mul_assoc, h2, mul_one]
  have hF := traceBound_7 N (R *ᵥ w)
  rw [hN, ← hnq, ← hnq] at hF
  have htrImpl : (Nᵀ * N).trace = nonsingInvUnitInProof_2 D y v v := by
    have hadj := mulIdentity_919 D hy v
    have e : Nᵀ * N = (R⁻¹)ᵀ * (Tᵀ * D.summableGtExp y * T) * R⁻¹ := by
      simp only [N, Matrix.transpose_mul, hR, mul_assoc]
    have hIntermediateFieldEqTop_5 : Tᵀ * D.summableGtExp y * T = -(D.summableGtExp y * ad D.L ℝ (flipCondition_8 D y *ᵥ v) * T) := by
      rw [hadj, Matrix.neg_mul]
    have hValuationEqBy : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have e3Impl : (R⁻¹)ᵀ * (Tᵀ * D.summableGtExp y * T) * R⁻¹ = -(R * (ad D.L ℝ (flipCondition_8 D y *ᵥ v) * T) * R⁻¹) := by
      rw [hIntermediateFieldEqTop_5, hR]
      calc (R⁻¹)ᵀ * -(Rᵀ * R * ad D.L ℝ (flipCondition_8 D y *ᵥ v) * T) * R⁻¹
          = -(((R⁻¹)ᵀ * Rᵀ) * R * (ad D.L ℝ (flipCondition_8 D y *ᵥ v) * T) * R⁻¹) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
        _ = -(R * (ad D.L ℝ (flipCondition_8 D y *ᵥ v) * T) * R⁻¹) := by rw [hValuationEqBy, one_mul]
    rw [e, e3Impl, Matrix.trace_neg, Matrix.trace_mul_cycle, h2, one_mul, ← traceIdentity_109, traceIdentityMatrixEq_3, matrixNegMulVecEq_3]
  rw [htrImpl] at hF
  exact hF

theorem addIdentity_746 (D : Dt) (a b c : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof D a (b + c) = nonsingInvUnitInProof D a b + nonsingInvUnitInProof D a c := by
  simp [nonsingInvUnitInProof, Matrix.mulVec_add, dotProduct_add]
theorem mulIdentity_1200 (D : Dt) (a b : MatrixMvPolynomialCondition D.n ℝ) (t : ℝ) : nonsingInvUnitInProof D a (t • b) = t * nonsingInvUnitInProof D a b := by
  simp [nonsingInvUnitInProof, Matrix.mulVec_smul, dotProduct_smul]
theorem addIdentity_1253 (D : Dt) (a b c : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof D (a + b) c = nonsingInvUnitInProof D a c + nonsingInvUnitInProof D b c := by
  simp [nonsingInvUnitInProof, add_dotProduct]

theorem addIdentity_853 (D : Dt) (x w : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D x w w = -nonsingInvUnitInProof D w w + 2 * nonsingInvUnitInProof D (ad D.L ℝ x *ᵥ w) (ad D.L ℝ x *ᵥ w) := by
  rw [matrixNegMulVecEq_3, addIdentity_1255, addIdentity_746, mulIdentity_1200, traceIdentityMatrixEq_3 D w (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w)),
    traceIdentityMulIdentityEq_3]
  ring

theorem valueEqZero_965 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ y *ᵥ y = 0 := by
  have h := castIdentityMatrixEq D y y
  have : (2 : ℝ) • (ad D.L ℝ y *ᵥ y) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h2 := congrArg (fun z => (2 : ℝ)⁻¹ • z) this
  simpa [smul_smul] using h2

theorem yIdentity_89 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : flipCondition_8 D y *ᵥ y = y := by
  rw [addIdentity_1255, valueEqZero_965, Matrix.mulVec_zero, smul_zero, add_zero]

theorem addIdentity_665 (D : Dt) (y a b c : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof_2 D y (a + b) c = nonsingInvUnitInProof_2 D y a c + nonsingInvUnitInProof_2 D y b c := by
  simp [nonsingInvUnitInProof_2, add_dotProduct]
theorem addIdentity_727 (D : Dt) (y a b c : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof_2 D y a (b + c) = nonsingInvUnitInProof_2 D y a b + nonsingInvUnitInProof_2 D y a c := by
  simp [nonsingInvUnitInProof_2, Matrix.mulVec_add, dotProduct_add]
theorem subIdentity_267 (D : Dt) (y a b c : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof_2 D y (a - b) c = nonsingInvUnitInProof_2 D y a c - nonsingInvUnitInProof_2 D y b c := by
  simp [nonsingInvUnitInProof_2, sub_dotProduct]
theorem subIdentity_210 (D : Dt) (y a b c : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof_2 D y a (b - c) = nonsingInvUnitInProof_2 D y a b - nonsingInvUnitInProof_2 D y a c := by
  simp [nonsingInvUnitInProof_2, Matrix.mulVec_sub, dotProduct_sub]

theorem yIdentityMatrixLe (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (w : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) ≤ nonsingInvUnitInProof_2 D y w w := by
  have hadj : ∀ a b, nonsingInvUnitInProof_2 D y (ad D.L ℝ y *ᵥ a) b = -nonsingInvUnitInProof_2 D y a (ad D.L ℝ y *ᵥ b) := by
    intro a b
    have := mulIdentityMatrixEq_6 D hy y a b
    rwa [yIdentity_89] at this
  have c3Impl := matrixMulVecMulVecEq D hy w
  have hneg : ∀ a b, nonsingInvUnitInProof_2 D y a (-b) = -nonsingInvUnitInProof_2 D y a b := fun a b => by simp [nonsingInvUnitInProof_2, Matrix.mulVec_neg]
  have h1 : nonsingInvUnitInProof_2 D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) =
      -nonsingInvUnitInProof_2 D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := hadj w (ad D.L ℝ y *ᵥ w)
  have h2 : nonsingInvUnitInProof_2 D y (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) =
      -nonsingInvUnitInProof_2 D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [hadj (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)), c3Impl, hneg, neg_neg, h1]
  have h3 := valueNonneg_268 D hy (w + ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  rw [addIdentity_665, addIdentity_727, addIdentity_727, h2,
    matrixMulVecMulVecEq_2 D hy (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) w] at h3
  rw [h1]
  linarith

theorem sBound_25 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (a b : MatrixMvPolynomialCondition D.n ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : nonsingInvUnitInProof_2 D y a a * nonsingInvUnitInProof_2 D y b b ≤ s ^ 2) : nonsingInvUnitInProof D a b ≤ s := by
  have h1 := (powLeMul_48 D hy a b).trans h
  nlinarith

theorem addBound_491 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (x w : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D x w w ≤ (1 + 4 * √(nonsingInvUnitInProof_2 D y (x - y) (x - y)) + 2 * nonsingInvUnitInProof_2 D y (x - y) (x - y)) * nonsingInvUnitInProof_2 D y w w := by
  set d := nonsingInvUnitInProof_2 D y (x - y) (x - y)
  set s := nonsingInvUnitInProof_2 D y w w
  have hd : 0 ≤ d := valueNonneg_268 D hy _
  have hs : 0 ≤ s := valueNonneg_268 D hy _
  have hx : ad D.L ℝ x = ad D.L ℝ y + ad D.L ℝ (x - y) := by rw [← addIdentity_953]; congr 1; abel
  set a := ad D.L ℝ y *ᵥ w
  set b := ad D.L ℝ (x - y) *ᵥ w
  have hxw : ad D.L ℝ x *ᵥ w = a + b := by rw [hx, Matrix.add_mulVec]
  have ha : nonsingInvUnitInProof_2 D y a a ≤ s := yIdentityMatrixLe D hy w
  have hb : nonsingInvUnitInProof_2 D y b b ≤ d * s := mulBoundInProof_329 D hy (x - y) w
  have ha0 : 0 ≤ nonsingInvUnitInProof_2 D y a a := valueNonneg_268 D hy _
  have hb0Impl : 0 ≤ nonsingInvUnitInProof_2 D y b b := valueNonneg_268 D hy _
  have hsdImpl : 0 ≤ √d := Real.sqrt_nonneg d
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  have hab : nonsingInvUnitInProof D a b ≤ s * √d := by
    apply sBound_25 D hy a b (by positivity)
    calc nonsingInvUnitInProof_2 D y a a * nonsingInvUnitInProof_2 D y b b ≤ s * (d * s) := mul_le_mul ha hb hb0Impl hs
      _ = (s * √d) ^ 2 := by rw [mul_pow, hsq]; ring
  have hbbImpl : nonsingInvUnitInProof D b b ≤ d * s := by
    apply sBound_25 D hy b b (by positivity)
    calc nonsingInvUnitInProof_2 D y b b * nonsingInvUnitInProof_2 D y b b ≤ (d * s) * (d * s) := mul_le_mul hb hb hb0Impl (by positivity)
      _ = (d * s) ^ 2 := by ring
  have hy' := addIdentity_853 D y w
  have hx' := addIdentity_853 D x w
  rw [hxw, addIdentity_1253, addIdentity_746, addIdentity_746, traceIdentityMatrixEq_3 D b a] at hx'
  have : nonsingInvUnitInProof_2 D x w w = s + 2 * (2 * nonsingInvUnitInProof D a b + nonsingInvUnitInProof D b b) := by
    rw [hx']
    have : s = -nonsingInvUnitInProof D w w + 2 * nonsingInvUnitInProof D a a := hy'
    rw [this]
    ring
  rw [this]
  nlinarith

theorem castIdentity_57 (D : Dt) (v : MatrixMvPolynomialCondition D.n ℤ) : ad D.L ℝ (castInProof_60 v) = castInProof_63 (ad D.L ℤ v) := by
  ext p q
  simp only [ad, castInProof_60, castInProof_63, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

theorem castIdentity_32 {m : ℕ} (A B : FlipCondition m ℤ) : castInProof_63 (A * B) = castInProof_63 A * castInProof_63 B := by
  ext i j
  simp only [castInProof_63, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem mulIdentity_876 (D : Dt) (g : FlipCondition D.n ℝ) (h : ∀ i, g * castInProof_49 D i = ad D.L ℝ (g *ᵥ Pi.single i 1) * g)
    (x : MatrixMvPolynomialCondition D.n ℝ) : g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g := by
  have hx : g *ᵥ x = ∑ i, x i • (g *ᵥ Pi.single i 1) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hsum : ∀ (f : Fin D.n → MatrixMvPolynomialCondition D.n ℝ), ad D.L ℝ (∑ i, f i) = ∑ i, ad D.L ℝ (f i) := by
    intro f
    simp only [castIdentity_53, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [hx, hsum, castIdentity_53 D x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, h i, castIdentitySmulApplyEq, smul_mul_assoc]

theorem castIdentity_36 (D : Dt) (γ : memPts D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (x : MatrixMvPolynomialCondition D.n ℝ) :
    castInProof_63 γ.1 * ad D.L ℝ x = ad D.L ℝ (castInProof_63 γ.1 *ᵥ x) * castInProof_63 γ.1 := by
  apply mulIdentity_876
  intro i
  have hi := congrArg castInProof_63 (h (Pi.single i 1))
  have e1 : castInProof_49 D i = ad D.L ℝ (castInProof_60 (Pi.single i 1)) := by
    rw [castIdentity_57]
    ext p q
    simp [castInProof_49, castInProof_63, ad, Pi.single_apply, Matrix.sum_apply]
  have e2 : castInProof_63 γ.1 *ᵥ Pi.single i 1 = castInProof_60 (γ.1 *ᵥ Pi.single i 1) := by
    rw [castIdentity_37]
    congr 1
    ext k
    simp [castInProof_60, Pi.single_apply]
  rw [e1, e2, castIdentity_57, castIdentity_57]
  rw [← castIdentity_32, ← castIdentity_32, hi]

theorem castIdentity_38 {m : ℕ} (γ : memPts m) : castInProof_63 γ.1 * castInProof_63 (γ⁻¹).1 = 1 ∧ castInProof_63 (γ⁻¹).1 * castInProof_63 γ.1 = 1 := by
  constructor
  · rw [← castIdentity_32, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp [castInProof_63]
  · rw [← castIdentity_32, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp [castInProof_63]

theorem castIdentity_33 (D : Dt) (γ : memPts D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (a b : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof D (castInProof_63 γ.1 *ᵥ a) (castInProof_63 γ.1 *ᵥ b) = nonsingInvUnitInProof D a b := by
  obtain ⟨h1, h2⟩ := castIdentity_38 γ
  set g := castInProof_63 γ.1
  set g' := castInProof_63 (γ⁻¹).1
  have hc : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g' := by
    intro x
    rw [castIdentity_36 D γ h x, mul_assoc, h1, mul_one]
  rw [traceIdentity_109, traceIdentity_109, hc, hc]
  have e : g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by
    calc g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * ad D.L ℝ a * (g' * g) * ad D.L ℝ b * g' := by
          simp only [mul_assoc]
      _ = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, h2, one_mul]

theorem castIdentity_49 (D : Dt) (γ : memPts D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (y v : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D (castInProof_63 γ.1 *ᵥ y) (castInProof_63 γ.1 *ᵥ v) (castInProof_63 γ.1 *ᵥ v) = nonsingInvUnitInProof_2 D y v v := by
  rw [addIdentity_853, addIdentity_853]
  have e : ad D.L ℝ (castInProof_63 γ.1 *ᵥ y) *ᵥ (castInProof_63 γ.1 *ᵥ v) = castInProof_63 γ.1 *ᵥ (ad D.L ℝ y *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, castIdentity_36 D γ h y]
  rw [e, castIdentity_33 D γ h, castIdentity_33 D γ h]

theorem castBound_3 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (γ : memPts D.n)
    (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (v : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D y v v ≤ (1 + 4 * √(nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ y - y) (castInProof_63 γ.1 *ᵥ y - y)) +
      2 * nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ y - y) (castInProof_63 γ.1 *ᵥ y - y)) * nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ v) (castInProof_63 γ.1 *ᵥ v) := by
  have := addBound_491 D hy (castInProof_63 γ.1 *ᵥ y) (castInProof_63 γ.1 *ᵥ v)
  rwa [castIdentity_49 D γ h] at this

theorem mulEqExpSym (D : Dt) {M : ℕ} {γ : memPts D.n} (hγ : γ ∈ D.subMembership M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ expSym M γ.1 1 := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg => exact ⟨hg.1.1, hg.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul g k _ _ hg hk =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, mul_assoc, hk.1 x, ← mul_assoc, hg.1, mul_assoc, Matrix.mulVec_mulVec]
    · have e : (g * k).1 - 1 = g.1 * (k.1 - 1) + (g.1 - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e, Matrix.add_apply, Matrix.mul_apply]
      exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hk.2 l j) _) (hg.2 i j)
  | inv g _ hg =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · have h1 : g.1 * (g⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hx := hg.1 ((g⁻¹).1 *ᵥ x)
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hx
      calc (g⁻¹).1 * ad D.L ℤ x = (g⁻¹).1 * (ad D.L ℤ x * g.1) * (g⁻¹).1 := by
            rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = (g⁻¹).1 * (g.1 * ad D.L ℤ ((g⁻¹).1 *ᵥ x)) * (g⁻¹).1 := by rw [hx]
        _ = ad D.L ℤ ((g⁻¹).1 *ᵥ x) * (g⁻¹).1 := by simp only [← mul_assoc]; rw [h2, one_mul]
    · have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have e : (g⁻¹).1 - 1 = -((g⁻¹).1 * (g.1 - 1)) := by rw [mul_sub, h2, mul_one]; abel
      rw [e, Matrix.neg_apply, Matrix.mul_apply, dvd_neg]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hg.2 l j) _

theorem powIdentity_995 (D : Dt) (y v : MatrixMvPolynomialCondition D.n ℝ) (t : ℝ) : nonsingInvUnitInProof_2 D y (t • v) (t • v) = t ^ 2 * nonsingInvUnitInProof_2 D y v v := by
  simp [nonsingInvUnitInProof_2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem matrixMulVecNegEq_2 (D : Dt) (y v : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof_2 D y (-v) (-v) = nonsingInvUnitInProof_2 D y v v := by
  simp [nonsingInvUnitInProof_2, Matrix.mulVec_neg]

theorem subLeAdd_19 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (a b : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D y (a - b) (a - b) ≤ 2 * nonsingInvUnitInProof_2 D y a a + 2 * nonsingInvUnitInProof_2 D y b b := by
  have h := valueNonneg_268 D hy (a + b)
  have e1 : nonsingInvUnitInProof_2 D y (a + b) (a + b) = nonsingInvUnitInProof_2 D y a a + 2 * nonsingInvUnitInProof_2 D y a b + nonsingInvUnitInProof_2 D y b b := by
    rw [addIdentity_665, addIdentity_727, addIdentity_727, matrixMulVecMulVecEq_2 D hy b a]; ring
  have e2 : nonsingInvUnitInProof_2 D y (a - b) (a - b) = nonsingInvUnitInProof_2 D y a a - 2 * nonsingInvUnitInProof_2 D y a b + nonsingInvUnitInProof_2 D y b b := by
    rw [subIdentity_267, subIdentity_210, subIdentity_210, matrixMulVecMulVecEq_2 D hy b a]; ring
  rw [e2]
  rw [e1] at h
  have := valueNonneg_268 D hy a
  have := valueNonneg_268 D hy b
  linarith

theorem addBound_744 (d : ℝ) (hd : 0 ≤ d) : 1 + 4 * √d + 2 * d ≤ 3 + 4 * d := by
  have h := Real.sq_sqrt hd
  have h0 := Real.sqrt_nonneg d
  nlinarith [sq_nonneg (√d - 1)]

theorem castBound_5 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : memPts D.n} (hγ : γ ∈ D.subMembership M)
    (u : MatrixMvPolynomialCondition D.n ℝ) : nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ u) (castInProof_63 γ.1 *ᵥ u) ≤
      16 * (1 + nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ y - y) (castInProof_63 γ.1 *ᵥ y - y)) ^ 2 * nonsingInvUnitInProof_2 D y u u := by
  set d := nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ y - y) (castInProof_63 γ.1 *ᵥ y - y)
  have hd : 0 ≤ d := valueNonneg_268 D hy _
  have hA := (mulEqExpSym D hγ).1
  have hA' := (mulEqExpSym D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := castIdentity_38 γ
  set d' := nonsingInvUnitInProof_2 D y (castInProof_63 (γ⁻¹).1 *ᵥ y - y) (castInProof_63 (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := valueNonneg_268 D hy _
  have hinv := castBound_3 D hy γ hA (castInProof_63 (γ⁻¹).1 *ᵥ y - y)
  have e : castInProof_63 γ.1 *ᵥ (castInProof_63 (γ⁻¹).1 *ᵥ y - y) = -(castInProof_63 γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, matrixMulVecNegEq_2] at hinv
  have hF := addBound_744 d hd
  have hMulEqLtSuccIff : d' ≤ (3 + 4 * d) * d := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have hinv2 := castBound_3 D hy γ⁻¹ hA' (castInProof_63 γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at hinv2
  have hF' := addBound_744 d' hd'
  have hu := valueNonneg_268 D hy u
  have hstepImpl : nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ u) (castInProof_63 γ.1 *ᵥ u) ≤ (3 + 4 * d') * nonsingInvUnitInProof_2 D y u u :=
    hinv2.trans (mul_le_mul_of_nonneg_right hF' hu)
  have : 3 + 4 * d' ≤ 16 * (1 + d) ^ 2 := by nlinarith
  exact hstepImpl.trans (mul_le_mul_of_nonneg_right this hu)

theorem castIdentity_43 {m : ℕ} (A : FlipCondition m ℤ) : castInProof_63 (A - 1) = castInProof_63 A - 1 := by
  ext i j
  simp [castInProof_63, Matrix.one_apply]

theorem arithmeticActionBound (N : ℕ) (D : Dt) (X : ℕ) (hn : D.n ≤ N) (hS : IsStarProjectionCondition D) (hX : |(isKillingDistinct D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) (hT : SecNilIsNilpotentSecData D Z y) (γ : memPts D.n) (hγ : γ ∈ D.subMembership M) (hNeInProof : γ ≠ 1) :
    (M : ℝ) ≤ (X + Z + 2) ^ (N * N + N + 8) * (1 + derivLogDeriv D y (arithmeticAction γ y)) ^ (N * N + N + 8) := by
  obtain ⟨P, hP⟩ := powBoundInProof_751 N D X hn hS hX Z y hT
  have hy := hT.1
  have hPolynomialIdentity_8 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * nonsingInvUnitInProof_2 D y (castInProof_60 a) (castInProof_60 a) := by
    intro a ha
    have := hT.2 a ha
    rw [castIdentity_42] at this
    exact this
  set b : ℝ := X + Z + 2
  set d := derivLogDeriv D y (arithmeticAction γ y)
  have hdd : d = nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ y - y) (castInProof_63 γ.1 *ᵥ y - y) := rfl
  have hd : 0 ≤ d := valueNonneg_268 D hy _
  have hClosedBallMembership : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  have insertOnePoint : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  rcases Nat.eq_zero_or_pos M with hM0Impl | hMPos
  · rw [hM0Impl, Nat.cast_zero]; positivity
  have hExpSymNonneg := (mulEqExpSym D hγ).2
  set G : FlipCondition D.n ℤ := γ.1 - 1
  obtain ⟨i, hi⟩ : ∃ i, G *ᵥ castInProof_71 P.1 i ≠ 0 := by
    by_contra hallImpl
    push_neg at hallImpl
    apply hNeInProof
    have errInProof_16 : G * P.1 = 0 := by
      ext k i
      have := congrFun (hallImpl i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, castInProof_71] using this
    have hG : G = 0 := by
      have : G = G * P.1 * (P⁻¹).1 := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [this, errInProof_16, zero_mul]
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp hG
  set v := castInProof_71 P.1 i
  set w := G *ᵥ v
  have hdivImpl : ∀ k, (M : ℤ) ∣ w k := by
    intro k
    simp only [w, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hExpSymNonneg k j) _
  set a : Fin D.n → ℤ := fun k => w k / M
  have hwa : castInProof_60 w = (M : ℝ) • castInProof_60 a := by
    ext k
    simp only [castInProof_60, Pi.smul_apply, smul_eq_mul, a]
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' (hdivImpl k)]
  have ha0 : a ≠ 0 := by
    intro h
    apply hi
    ext k
    have := Int.mul_ediv_cancel' (hdivImpl k)
    have hk := congrFun h k
    simp only [a, Pi.zero_apply] at hk
    rw [hk, mul_zero] at this
    simp [w, ← this]
  have hw1 := hPolynomialIdentity_8 a ha0
  have hwv : castInProof_60 w = castInProof_63 γ.1 *ᵥ castInProof_60 v - castInProof_60 v := by
    rw [castIdentity_37, castIdentity_43, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hvImpl : nonsingInvUnitInProof_2 D y (castInProof_60 v) (castInProof_60 v) ≤ b ^ (N * N + N + 1) := by
    have := hP i
    rw [castIdentity_42] at this
    exact this
  have hv0Impl := valueNonneg_268 D hy (castInProof_60 v)
  have hupImpl := castBound_5 D hy hγ (castInProof_60 v)
  rw [← hdd] at hupImpl
  have hparImpl := subLeAdd_19 D hy (castInProof_63 γ.1 *ᵥ castInProof_60 v) (castInProof_60 v)
  rw [← hwv, hwa, powIdentity_995] at hparImpl
  set q := nonsingInvUnitInProof_2 D y (castInProof_60 a) (castInProof_60 a)
  have hq0Impl : 0 ≤ q := valueNonneg_268 D hy _
  have hLeMaxLeftIdentity_2 : (1 : ℝ) ≤ M := by exact_mod_cast hMPos
  have hbe : (0 : ℝ) ≤ b ^ (N * N + N + 1) := by positivity
  have hDistLeLam : (1 : ℝ) ≤ (1 + d) ^ 2 := by nlinarith
  have hM2 : (M : ℝ) ^ 2 * q ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) := by
    have h1 : nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ castInProof_60 v) (castInProof_63 γ.1 *ᵥ castInProof_60 v) ≤ 16 * (1 + d) ^ 2 * b ^ (N * N + N + 1) :=
      hupImpl.trans (mul_le_mul_of_nonneg_left hvImpl (by positivity))
    nlinarith
  have hM3 : (M : ℝ) ^ 2 ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := by
    have : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (Z * q) := le_mul_of_one_le_right (by positivity) hw1
    nlinarith
  have hMulEqOne_2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have ltTransPolynomialIdentityLt : (34 : ℝ) ≤ b ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) h2b 6
    norm_num at this
    linarith
  have hfin : (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := by
    calc (M : ℝ) ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := hMulEqOne_2.trans hM3
      _ ≤ b ^ 6 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * b := by gcongr
      _ = b ^ (N * N + N + 8) * (1 + d) ^ 2 := by ring
  calc (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := hfin
    _ ≤ b ^ (N * N + N + 8) * (1 + d) ^ (N * N + N + 8) := by
        gcongr
        · linarith
        · omega

def NonsingInvUnitCondition {m : ℕ} (d : ℤ) (A : FlipCondition m ℤ) : Prop := ∀ i j, d ∣ A i j

theorem matrixAddApply_3 {m : ℕ} {d : ℤ} {A B : FlipCondition m ℤ} (hA : NonsingInvUnitCondition d A) (hB : NonsingInvUnitCondition d B) : NonsingInvUnitCondition d (A + B) :=
  fun i j => by rw [Matrix.add_apply]; exact dvd_add (hA i j) (hB i j)
theorem matrixNegApply {m : ℕ} {d : ℤ} {A : FlipCondition m ℤ} (hA : NonsingInvUnitCondition d A) : NonsingInvUnitCondition d (-A) :=
  fun i j => by rw [Matrix.neg_apply]; exact (hA i j).neg_right
theorem matrixMulApply_18 {m : ℕ} {d e : ℤ} {A B : FlipCondition m ℤ} (hA : NonsingInvUnitCondition d A) (hB : NonsingInvUnitCondition e B) : NonsingInvUnitCondition (d * e) (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => mul_dvd_mul (hA i k) (hB k j)
theorem matrixSmulApply_5 {m : ℕ} {d e : ℤ} {A : FlipCondition m ℤ} (h : d ∣ e) (hA : NonsingInvUnitCondition e A) : NonsingInvUnitCondition d A :=
  fun i j => h.trans (hA i j)
theorem matrixSmulApply_6 {m : ℕ} {d : ℤ} {A : FlipCondition m ℤ} (c : ℤ) (hA : NonsingInvUnitCondition d A) : NonsingInvUnitCondition d (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hA i j) c

theorem succPowSucc_20 {m : ℕ} {d : ℤ} {X : FlipCondition m ℤ} (hX : NonsingInvUnitCondition d X) (q : ℕ) :
    NonsingInvUnitCondition (d ^ 2) ((1 + X) ^ q - 1 - (q : ℤ) • X) := by
  induction q with
  | zero => intro i j; simp
  | succ q ih =>
    have e : (1 + X) ^ (q + 1) - 1 - ((q + 1 : ℕ) : ℤ) • X =
        (1 + X) * ((1 + X) ^ q - 1 - (q : ℤ) • X) + (q : ℤ) • (X * X) := by
      rw [pow_succ']
      push_cast
      simp only [add_smul, one_smul, mul_sub, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_add]
      abel
    rw [e]
    refine matrixAddApply_3 ?_ (matrixSmulApply_6 _ (by rw [sq]; exact matrixMulApply_18 hX hX))
    have h1 : NonsingInvUnitCondition (1 : ℤ) (1 + X) := fun i j => one_dvd _
    simpa using matrixMulApply_18 h1 ih

theorem xEqZero_59 {m : ℕ} {X : FlipCondition m ℤ} (h : ∀ t : ℕ, NonsingInvUnitCondition (3 ^ t) X) : X = 0 := by
  ext i j
  have hd := h (X i j).natAbs i j
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by norm_num)

theorem dvdPowSelfPowNeZero {m : ℕ} {X : FlipCondition m ℤ} {t : ℕ} (ht : 1 ≤ t) (hX : NonsingInvUnitCondition (3 ^ t) X) (q : ℕ)
    (hq : (1 + X) ^ q = 1) (hq3 : q.Coprime 3 ∨ q = 3) : NonsingInvUnitCondition (3 ^ (t + 1)) X := by
  intro i j
  obtain ⟨h, hh⟩ := hX i j
  have hDivEqMulInvIdentity : (3 : ℤ) ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  have hNeZeroIffDistinct_3 : (3 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  suffices (3 : ℤ) ∣ h by
    obtain ⟨k, hk⟩ := this
    rw [hh, hk, pow_succ]
    exact ⟨k, by ring⟩
  rcases hq3 with hcoImpl | rfl
  · have hR := succPowSucc_20 hX q i j
    rw [hq] at hR
    have e : ((1 : FlipCondition m ℤ) - 1 - (q : ℤ) • X) i j = -(q * X i j) := by
      rw [sub_self, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e, dvd_neg, hh, ← pow_mul, show t * 2 = t + t by ring, pow_add,
      show (q : ℤ) * (3 ^ t * h) = 3 ^ t * (q * h) by ring] at hR
    have h2 := (mul_dvd_mul_iff_left hNeZeroIffDistinct_3).mp hR
    have h3 : (3 : ℤ) ∣ q * h := hDivEqMulInvIdentity.trans h2
    rcases Int.prime_three.dvd_or_dvd h3 with h4 | h4
    · exfalso
      have h5 : (3 : ℕ) ∣ q := by exact_mod_cast h4
      have h6Impl := Nat.Coprime.coprime_dvd_left h5 hcoImpl
      norm_num at h6Impl
    · exact h4
  · have e3Impl : (1 + X) ^ 3 = 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one]
      module
    rw [e3Impl] at hq
    have hq' : (3 : ℤ) • X = -((3 : ℤ) • (X * X) + X * X * X) := by
      rw [← sub_eq_zero]
      have : 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X - 1 = 0 := by rw [hq, sub_self]
      rw [← this]
      abel
    have ecInProof_2 : NonsingInvUnitCondition (3 ^ (t + t)) (X * X) := by rw [pow_add]; exact matrixMulApply_18 hX hX
    have hd1Impl : NonsingInvUnitCondition (3 ^ (t + 2)) ((3 : ℤ) • (X * X)) := by
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      have : (3 : ℤ) ^ (t + 2) ∣ 3 * 3 ^ (t + t) := by
        rw [← pow_succ']
        exact pow_dvd_pow 3 (by omega)
      exact this.trans (mul_dvd_mul_left 3 (ecInProof_2 a b))
    have hd2Impl : NonsingInvUnitCondition (3 ^ (t + 2)) (X * X * X) := by
      have := matrixMulApply_18 ecInProof_2 hX
      refine matrixSmulApply_5 ?_ this
      rw [← pow_add]
      exact pow_dvd_pow 3 (by omega)
    have hsum := (matrixNegApply (matrixAddApply_3 hd1Impl hd2Impl)) i j
    rw [← hq', Matrix.smul_apply, smul_eq_mul, hh, pow_succ, pow_succ,
      show (3 : ℤ) * (3 ^ t * h) = (3 ^ t * 3) * h by ring] at hsum
    exact (mul_dvd_mul_iff_left (mul_ne_zero hNeZeroIffDistinct_3 (by norm_num))).mp hsum

theorem xEqZero_69 {m : ℕ} {X : FlipCondition m ℤ} (hX : NonsingInvUnitCondition 3 X) (q : ℕ) (hq : (1 + X) ^ q = 1)
    (hq3 : q.Coprime 3 ∨ q = 3) : X = 0 := by
  apply xEqZero_59
  intro t
  induction t with
  | zero => intro i j; simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simpa using hX
    · exact dvdPowSelfPowNeZero h ih q hq hq3

theorem abelDvdPowSelf {m : ℕ} {X : FlipCondition m ℤ} (hX : NonsingInvUnitCondition 3 X) (k : ℕ) : NonsingInvUnitCondition 3 ((1 + X) ^ k - 1) := by
  have h := succPowSucc_20 hX k
  have : (1 + X) ^ k - 1 = ((1 + X) ^ k - 1 - (k : ℤ) • X) + (k : ℤ) • X := by abel
  rw [this]
  exact matrixAddApply_3 (matrixSmulApply_5 (dvd_pow_self 3 (by norm_num)) h) (matrixSmulApply_6 _ hX)

theorem gEqOne_4 {m : ℕ} (g : FlipCondition m ℤ) (hg : NonsingInvUnitCondition 3 (g - 1)) (k : ℕ) (hk : 0 < k) (hgk : g ^ k = 1) : g = 1 := by
  have hX : ∀ j, NonsingInvUnitCondition 3 ((1 + (g ^ j - 1)) - 1) := by
    intro j
    have e : g ^ j = (1 + (g - 1)) ^ j := by abel_nf
    rw [add_sub_cancel, e]
    exact abelDvdPowSelf hg j
  have hX' : ∀ j, NonsingInvUnitCondition 3 (g ^ j - 1) := fun j => by simpa using hX j
  obtain ⟨s, r, hr, hMulNonneg⟩ : ∃ s r, r.Coprime 3 ∧ k = 3 ^ s * r :=
    ⟨k.factorization 3, k / 3 ^ k.factorization 3,
      Nat.coprime_ordCompl Nat.prime_three hk.ne' |>.symm, (Nat.ordProj_mul_ordCompl_eq_self k 3).symm⟩
  subst hMulNonneg
  have h1 : g ^ (3 ^ s) = 1 := by
    have hm := xEqZero_69 (hX' (3 ^ s)) r (by rw [add_sub_cancel, ← pow_mul, hgk]) (Or.inl hr)
    exact sub_eq_zero.mp hm
  clear hgk hk
  induction s with
  | zero => simpa using h1
  | succ s ih =>
    apply ih
    have hm := xEqZero_69 (hX' (3 ^ s)) 3 (by rw [add_sub_cancel, ← pow_mul, ← pow_succ, h1]) (Or.inr rfl)
    exact sub_eq_zero.mp hm

theorem matrixIdentity_1041 {m : ℕ} (Q : FlipCondition (m + 1) ℝ) (hQ : Q.PosDef) :
    (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).PosDef ∧
    Q.det = Q 0 0 * (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).det := by
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have hQPos : ∀ v, v ≠ 0 → 0 < castInProof_81 Q v := fun v hvImpl => by
      have := hQ.dotProduct_mulVec_pos hvImpl
      simpa [castInProof_81] using this
    set l := Q 0 0 with hl
    have hLogEqMulPos : 0 < l := hQ.diag_pos
    set Q' : FlipCondition m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have hidImpl : ∀ (t : ℝ) (w : Fin m → ℝ), castInProof_81 Q (Fin.cons t w) = l * (t + β w) ^ 2 + castInProof_81 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have hinImpl : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [hinImpl, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [castInProof_81, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have hIsHermitianEqBy_4 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have hPosDefEqBy_6 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hIsHermitianEqBy_4 fun w hw => ?_
      have hNeInProof : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := hQPos _ hNeInProof
      rw [hidImpl] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [castInProof_81] using h1
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    refine ⟨hPosDefEqBy_6, ?_⟩
    have hdetImpl : Q.det = l * Q'.det := by
        let E : FlipCondition (m + 1) ℝ := Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else -(Q i 0 / l)) else (if i = j then 1 else 0)
        have hE : E.det = 1 := by
          rw [← Matrix.det_transpose, detEqSubmatrix_4 _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
          have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
            ext i j
            simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
          rw [hsub]
          simp [E]
        have hGt_9 : (E * Q).det = l * Q'.det := by
          rw [detEqSubmatrix_4]
          · congr 1
            · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
            · congr 1
              ext i j
              simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
              ring
          · intro i
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
            field_simp
            ring
        rw [← hGt_9, Matrix.det_mul E Q, hE, one_mul]
    exact hdetImpl

theorem detLeProd_9 : ∀ m : ℕ, ∀ G : FlipCondition m ℝ, G.PosDef → G.det ≤ ∏ i, G i i := by
  intro m
  induction m with
  | zero => intro G _; simp
  | succ m ih =>
    intro G hG
    obtain ⟨hpd, hdetImpl⟩ := matrixIdentity_1041 G hG
    have hsym : ∀ i j, G i j = G j i := fun i j => by
      have := hG.isHermitian.apply i j
      simpa using this.symm
    have hl : 0 < G 0 0 := hG.diag_pos
    rw [hdetImpl, Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_left _ hl.le
    refine (ih _ hpd).trans (Finset.prod_le_prod₀ (fun i _ => hpd.diag_pos.le) (fun i _ => ?_))
    simp only [Matrix.of_apply]
    rw [hsym i.succ 0]
    have : 0 ≤ G 0 i.succ * G 0 i.succ / G 0 0 := div_nonneg (mul_self_nonneg _) hl.le
    linarith

theorem matrixMulVecMulVec (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (hdet1 : 1 ≤ (D.summableGtExp y).det) (P : memPts D.n) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hP : ∀ j, nonsingInvUnitInProof_2 D y (castInProof_60 (castInProof_71 P.1 j)) (castInProof_60 (castInProof_71 P.1 j)) ≤ T)
    (v : Fin D.n → ℤ) (hvImpl : nonsingInvUnitInProof_2 D y (castInProof_60 v) (castInProof_60 v) ≤ R) (i : Fin D.n) :
    |((((P⁻¹).1 *ᵥ v) i : ℤ) : ℝ)| ≤ (R + T) ^ D.n := by
  set a := (P⁻¹).1 *ᵥ v with ha
  have hPa : P.1 *ᵥ a = v := by
    rw [ha, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  set U := P.1.updateCol i v with hUdef
  have hU : U.det = P.1.det * a i := by
    rw [hUdef, ← Matrix.cramer_apply, ← hPa, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul]
    have : (P.1.det • (1 : FlipCondition D.n ℤ)) *ᵥ a = P.1.det • a := by
      ext k
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [this, Pi.smul_apply, smul_eq_mul]
  have hdP : P.1.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnitDet_15 P) with h1 | h1 <;> simp [h1]
  have hai : a i ^ 2 = U.det ^ 2 := by rw [hU, mul_pow, hdP, one_mul]
  have hRT : 0 ≤ R + T := by linarith
  have hbound : ((U.det : ℤ) : ℝ) ^ 2 ≤ (R + T) ^ D.n := by
    by_cases h0 : U.det = 0
    · rw [h0]; simp; positivity
    · set PrimeAlgebraicNumbersCondition := castInProof_63 U
      have hdU : PrimeAlgebraicNumbersCondition.det = (U.det : ℝ) := castEqDet U
      have hinj : Function.Injective PrimeAlgebraicNumbersCondition.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det PrimeAlgebraicNumbersCondition).mpr (isUnit_iff_ne_zero.mpr (by rw [hdU]; exact_mod_cast h0)))
      have hG := (posDefInProof_25 D hy).conjTranspose_mul_mul_same hinj
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hG
      have hH := detLeProd_9 D.n _ hG
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdU] at hH
      have hdiag : ∀ j, (PrimeAlgebraicNumbersConditionᵀ * D.summableGtExp y * PrimeAlgebraicNumbersCondition) j j ≤ R + T := by
        intro j
        have e : (PrimeAlgebraicNumbersConditionᵀ * D.summableGtExp y * PrimeAlgebraicNumbersCondition) j j = nonsingInvUnitInProof_2 D y (PrimeAlgebraicNumbersCondition *ᵥ Pi.single j 1) (PrimeAlgebraicNumbersCondition *ᵥ Pi.single j 1) := by
          rw [nonsingInvUnitInProof_2, ← castInProof_81, ← castIdentity_58]
          simp [castInProof_81, Matrix.mulVec_single_one]
        have e2 : PrimeAlgebraicNumbersCondition *ᵥ Pi.single j 1 = if j = i then castInProof_60 v else castInProof_60 (castInProof_71 P.1 j) := by
          ext k
          simp only [PrimeAlgebraicNumbersCondition, Matrix.mulVec_single_one, Matrix.col_apply, castInProof_63, Matrix.map_apply, hUdef,
            Matrix.updateCol_apply]
          split_ifs <;> simp [castInProof_60, castInProof_71]
        rw [e, e2]
        split_ifs
        · linarith
        · linarith [hP j]
      have hprodImpl : ∏ j, (PrimeAlgebraicNumbersConditionᵀ * D.summableGtExp y * PrimeAlgebraicNumbersCondition) j j ≤ (R + T) ^ D.n := by
        calc ∏ j, (PrimeAlgebraicNumbersConditionᵀ * D.summableGtExp y * PrimeAlgebraicNumbersCondition) j j ≤ ∏ _j : Fin D.n, (R + T) :=
              Finset.prod_le_prod₀ (fun j _ => hG.diag_pos.le) (fun j _ => hdiag j)
          _ = (R + T) ^ D.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsq : (0 : ℝ) ≤ (U.det : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  have habs : |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := by
    have h1 : |a i| ≤ |a i| ^ 2 := Int.le_self_sq _
    rw [sq_abs] at h1
    have h2 : ((|a i| : ℤ) : ℝ) ≤ ((a i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  calc |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := habs
    _ = ((U.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast hai
    _ ≤ (R + T) ^ D.n := hbound

theorem castLeAdd (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : memPts D.n} (hγ : γ ∈ D.subMembership M)
    {δ : ℝ} (hValueNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ y - y) (castInProof_63 γ.1 *ᵥ y - y) ≤ δ) (u : MatrixMvPolynomialCondition D.n ℝ) :
    nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ u) (castInProof_63 γ.1 *ᵥ u) ≤ (1 + 26 * √δ) * nonsingInvUnitInProof_2 D y u u := by
  set d := nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ y - y) (castInProof_63 γ.1 *ᵥ y - y)
  have hd0Impl : 0 ≤ d := valueNonneg_268 D hy _
  have hA := (mulEqExpSym D hγ).1
  have hA' := (mulEqExpSym D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := castIdentity_38 γ
  set d' := nonsingInvUnitInProof_2 D y (castInProof_63 (γ⁻¹).1 *ᵥ y - y) (castInProof_63 (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := valueNonneg_268 D hy _
  have hinv := castBound_3 D hy γ hA (castInProof_63 (γ⁻¹).1 *ᵥ y - y)
  have e : castInProof_63 γ.1 *ᵥ (castInProof_63 (γ⁻¹).1 *ᵥ y - y) = -(castInProof_63 γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, matrixMulVecNegEq_2] at hinv
  have hF := addBound_744 d hd0Impl
  have hMulEqLtSuccIff : d' ≤ 7 * δ := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have hinv2 := castBound_3 D hy γ⁻¹ hA' (castInProof_63 γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at hinv2
  have hu := valueNonneg_268 D hy u
  have hs : √d' ≤ 3 * √δ := by
    rw [show (3 : ℝ) * √δ = √(9 * δ) by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hTotalDegreeLeS : δ ≤ √δ := by
    have h := Real.sq_sqrt hValueNonneg
    have h0 := Real.sqrt_nonneg δ
    have : √δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    nlinarith
  have hfac : 1 + 4 * √d' + 2 * d' ≤ 1 + 26 * √δ := by nlinarith
  exact hinv2.trans (mul_le_mul_of_nonneg_right hfac hu)

theorem castBound_4 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : memPts D.n} (hγ : γ ∈ D.subMembership M)
    {δ : ℝ} (hValueNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : nonsingInvUnitInProof_2 D y (castInProof_63 γ.1 *ᵥ y - y) (castInProof_63 γ.1 *ᵥ y - y) ≤ δ) (v : Fin D.n → ℤ) (j : ℕ) :
    nonsingInvUnitInProof_2 D y (castInProof_60 ((γ ^ j).1 *ᵥ v)) (castInProof_60 ((γ ^ j).1 *ᵥ v)) ≤
      (1 + 26 * √δ) ^ j * nonsingInvUnitInProof_2 D y (castInProof_60 v) (castInProof_60 v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : castInProof_60 ((γ ^ (j + 1)).1 *ᵥ v) = castInProof_63 γ.1 *ᵥ castInProof_60 ((γ ^ j).1 *ᵥ v) := by
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, castIdentity_37]
    rw [e]
    have h := castLeAdd D hy hγ hValueNonneg hδ1 hd (castInProof_60 ((γ ^ j).1 *ᵥ v))
    have hpos : 0 ≤ 1 + 26 * √δ := by positivity
    calc _ ≤ (1 + 26 * √δ) * nonsingInvUnitInProof_2 D y (castInProof_60 ((γ ^ j).1 *ᵥ v)) (castInProof_60 ((γ ^ j).1 *ᵥ v)) := h
      _ ≤ (1 + 26 * √δ) * ((1 + 26 * √δ) ^ j * nonsingInvUnitInProof_2 D y (castInProof_60 v) (castInProof_60 v)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ = (1 + 26 * √δ) ^ (j + 1) * nonsingInvUnitInProof_2 D y (castInProof_60 v) (castInProof_60 v) := by ring

theorem powBoundInProof_1495 (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) (hj : ε * j ≤ 1) : (1 + ε) ^ j ≤ 3 := by
  have h1 : (1 + ε) ^ j ≤ Real.exp ε ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp ε
    linarith
  have h2 : Real.exp ε ^ j = Real.exp (j * ε) := (Real.exp_nat_mul ε j).symm
  have h3 : Real.exp (j * ε) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_one_lt_d9
  linarith

theorem castIdentity_29 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (hdet1 : 1 ≤ (D.summableGtExp y).det) (P : memPts D.n) {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ j, nonsingInvUnitInProof_2 D y (castInProof_60 (castInProof_71 P.1 j)) (castInProof_60 (castInProof_71 P.1 j)) ≤ T)
    (γ : memPts D.n) (K J : ℕ) (hK : (4 * T) ^ D.n ≤ K) (hJImpl : J = (2 * K + 1) ^ D.n)
    (hColMembership : ∀ j ≤ J, ∀ i, nonsingInvUnitInProof_2 D y (castInProof_60 ((γ ^ j).1 *ᵥ castInProof_71 P.1 i))
      (castInProof_60 ((γ ^ j).1 *ᵥ castInProof_71 P.1 i)) ≤ 3 * T) (i : Fin D.n) :
    ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ castInProof_71 P.1 i = castInProof_71 P.1 i := by
  set box : Finset (Fin D.n → ℤ) := Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ))
  have hcard : box.card = (2 * K + 1) ^ D.n := by
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  let f : ℕ → Fin D.n → ℤ := fun j => (P⁻¹).1 *ᵥ ((γ ^ j).1 *ᵥ castInProof_71 P.1 i)
  have hmaps : ∀ j ∈ Finset.range (J + 1), f j ∈ box := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_Icc]
    have hc := matrixMulVecMulVec D hy hdet1 P hT (by linarith) (hP) _ (hColMembership j hj' i)
    have hb : ∀ k, |((f j k : ℤ) : ℝ)| ≤ K := fun k => by
      have := hc k
      have e : (3 * T + T) = 4 * T := by ring
      rw [e] at this
      exact this.trans hK
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := (abs_le.mp (hb k)).1; exact_mod_cast this
    · have := (abs_le.mp (hb k)).2; exact_mod_cast this
  have hlt : box.card < (Finset.range (J + 1)).card := by rw [hcard, Finset.card_range, ← hJImpl]; omega
  obtain ⟨j1Impl, hj1, j2Impl, hj2, hNeInProof, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hInjectiveEqBy_2 : ∀ u w : Fin D.n → ℤ, (P⁻¹).1 *ᵥ u = (P⁻¹).1 *ᵥ w → u = w := by
    intro u w h
    have := congrArg (fun z => P.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have hfix : ∀ a b, a < b → (γ ^ a).1 *ᵥ castInProof_71 P.1 i = (γ ^ b).1 *ᵥ castInProof_71 P.1 i →
      (γ ^ (b - a)).1 *ᵥ castInProof_71 P.1 i = castInProof_71 P.1 i := by
    intro a b hab h
    have e : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, Units.val_mul, ← Matrix.mulVec_mulVec] at h
    have := congrArg (fun z => (γ ^ a)⁻¹.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this.symm
  have hJ1 : j1Impl ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
  have hJ2 : j2Impl ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
  have heq' := hInjectiveEqBy_2 _ _ heq
  rcases lt_or_gt_of_ne hNeInProof with h | h
  · exact ⟨j2Impl - j1Impl, by omega, by omega, hfix j1Impl j2Impl h heq'⟩
  · exact ⟨j1Impl - j2Impl, by omega, by omega, hfix j2Impl j1Impl h heq'.symm⟩

theorem oneLeArithmeticAction (N : ℕ) (D : Dt) (X : ℕ) (hn : D.n ≤ N) (hS : IsStarProjectionCondition D) (hX : |(isKillingDistinct D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) (hT : SecNilIsNilpotentSecData D Z y) (γ : memPts D.n) (hγ : γ ∈ D.subMembership M) (hNeInProof : γ ≠ 1) (h3 : 3 ∣ M) :
    1 ≤ (X + Z + 2) ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) * derivLogDeriv D y (arithmeticAction γ y) := by
  obtain ⟨P, hP0⟩ := powBoundInProof_751 N D X hn hS hX Z y hT
  have hy := hT.1
  set b : ℝ := X + Z + 2 with hb
  set T : ℝ := b ^ (N * N + N + 1) with hTdef
  have hP : ∀ j, nonsingInvUnitInProof_2 D y (castInProof_60 (castInProof_71 P.1 j)) (castInProof_60 (castInProof_71 P.1 j)) ≤ T := by
    intro j
    have := hP0 j
    rw [castIdentity_42] at this
    exact this
  have hClosedBallMembership : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by rw [hb]; linarith
  have h2b : (2 : ℝ) ≤ b := by rw [hb]; linarith
  have hT0Impl : 0 ≤ T := by positivity
  have coefficientNormInProof : 1 ≤ T := one_le_pow₀ h1b
  have hdet1 : 1 ≤ (D.summableGtExp y).det := by
    rw [detIdentity_100 D hy]
    have hpos := (posDefInProof_25 D hy).det_pos
    rw [detIdentity_100 D hy] at hpos
    have hne0 : (isKillingDistinct D.L ℤ).det ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := Int.one_le_abs hne0
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(isKillingDistinct D.L ℤ).det| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h'
  set A : ℝ := (4 * T) ^ D.n
  have hA0Impl : 0 ≤ A := by positivity
  set K : ℕ := ⌈A⌉₊
  set J : ℕ := (2 * K + 1) ^ D.n
  have hK : A ≤ K := Nat.le_ceil A
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have hNonsingInvUnit_2 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  set B : ℝ := b ^ ((N * N + N + 1 + 2) * N + 3)
  have hPowEqLeTrans_23 : 4 * T ≤ b ^ (N * N + N + 1 + 2) := by
    rw [pow_add, hTdef]
    have : (4 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [one_le_pow₀ (n := N * N + N + 1) h1b]
  have hA : A ≤ b ^ ((N * N + N + 1 + 2) * N) := by
    calc A = (4 * T) ^ D.n := rfl
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ D.n := pow_le_pow_left₀ (by positivity) hPowEqLeTrans_23 _
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ N := pow_le_pow_right₀ (one_le_pow₀ h1b) hn
      _ = b ^ ((N * N + N + 1 + 2) * N) := by rw [← pow_mul]
  have hKr : (K : ℝ) ≤ 2 * b ^ ((N * N + N + 1 + 2) * N) := by
    have := Nat.ceil_lt_add_one hA0Impl
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    linarith
  have h2K : ((2 * K + 1 : ℕ) : ℝ) ≤ B := by
    push_cast
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    have h8Impl : (8 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2b 3
      norm_num at this; linarith
    calc 2 * (K : ℝ) + 1 ≤ 5 * b ^ ((N * N + N + 1 + 2) * N) := by linarith
      _ ≤ b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) := by nlinarith
      _ = B := by
          show b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) = b ^ ((N * N + N + 1 + 2) * N + 3)
          rw [← pow_add, Nat.add_comm 3]
  have hJB : (J : ℝ) ≤ B ^ N := by
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ h1b
    calc (J : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ D.n := by rw [show J = (2 * K + 1) ^ D.n from rfl]; push_cast; ring
      _ ≤ B ^ D.n := pow_le_pow_left₀ (by positivity) h2K _
      _ ≤ B ^ N := pow_le_pow_right₀ hB1 hn
  have hc : (26 * (J : ℝ)) ^ 2 ≤ b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
    have h10Impl : (676 : ℝ) ≤ b ^ 10 := by
      have : (2 : ℝ) ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (by norm_num) h2b 10
      norm_num at this; linarith
    calc (26 * (J : ℝ)) ^ 2 = 676 * (J : ℝ) ^ 2 := by ring
      _ ≤ b ^ 10 * (B ^ N) ^ 2 := by gcongr
      _ = b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  by_contra hlt
  push_neg at hlt
  set d := derivLogDeriv D y (arithmeticAction γ y)
  have hd0Impl : 0 ≤ d := valueNonneg_268 D hy _
  set δ : ℝ := (1 / (26 * (J : ℝ))) ^ 2
  have hValueNonneg : 0 ≤ δ := by positivity
  have hIdealEqBy : (0 : ℝ) < 26 * J := by positivity
  have hδ1 : δ ≤ 1 := by
    have : 1 / (26 * (J : ℝ)) ≤ 1 := by rw [div_le_one hIdealEqBy]; linarith
    have h0 : 0 ≤ 1 / (26 * (J : ℝ)) := by positivity
    nlinarith
  have hNatDegreeBound_3 : d ≤ δ := by
    have hbc : 0 < b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by positivity
    have h1 : d * (26 * (J : ℝ)) ^ 2 ≤ 1 := by
      calc d * (26 * (J : ℝ)) ^ 2 ≤ d * b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) :=
            mul_le_mul_of_nonneg_left hc hd0Impl
        _ ≤ 1 := by linarith
    rw [show δ = 1 / (26 * (J : ℝ)) ^ 2 by show (1 / (26 * (J : ℝ))) ^ 2 = 1 / (26 * (J : ℝ)) ^ 2; rw [div_pow, one_pow]]
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have hsq : √δ = 1 / (26 * (J : ℝ)) := Real.sqrt_sq (by positivity)
  have hColMembership : ∀ j ≤ J, ∀ i, nonsingInvUnitInProof_2 D y (castInProof_60 ((γ ^ j).1 *ᵥ castInProof_71 P.1 i))
      (castInProof_60 ((γ ^ j).1 *ᵥ castInProof_71 P.1 i)) ≤ 3 * T := by
    intro j hj i
    have h := castBound_4 D hy hγ hValueNonneg hδ1 hNatDegreeBound_3 (castInProof_71 P.1 i) j
    have hε : 26 * √δ * j ≤ 1 := by
      rw [hsq]
      have : (j : ℝ) ≤ J := by exact_mod_cast hj
      rw [show 26 * (1 / (26 * (J : ℝ))) * j = j / J by field_simp]
      rw [div_le_one (by linarith)]
      exact this
    have h3Impl := powBoundInProof_1495 (26 * √δ) (by positivity) j hε
    have hi0Impl := valueNonneg_268 D hy (castInProof_60 (castInProof_71 P.1 i))
    calc _ ≤ (1 + 26 * √δ) ^ j * nonsingInvUnitInProof_2 D y (castInProof_60 (castInProof_71 P.1 i)) (castInProof_60 (castInProof_71 P.1 i)) := h
      _ ≤ 3 * T := mul_le_mul h3Impl (hP i) hi0Impl (by norm_num)
  have hfix : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ castInProof_71 P.1 i = castInProof_71 P.1 i :=
    fun i => castIdentity_29 D hy hdet1 P hT0Impl hP γ K J hK rfl hColMembership i
  have hFactorialEqCast : ∀ i, (γ ^ J.factorial).1 *ᵥ castInProof_71 P.1 i = castInProof_71 P.1 i := by
    intro i
    obtain ⟨k, hk1Impl, hKLeJ, hk⟩ := hfix i
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hk1Impl hKLeJ
    rw [hm, pow_mul]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, hk, ih]
  have hL : (γ ^ J.factorial).1 = 1 := by
    have h1 : (γ ^ J.factorial).1 * P.1 = P.1 := by
      ext k i
      have := congrFun (hFactorialEqCast i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, castInProof_71] using this
    calc (γ ^ J.factorial).1 = (γ ^ J.factorial).1 * P.1 * (P⁻¹).1 := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 1 := by rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hExpSymNonneg := (mulEqExpSym D hγ).2
  have hRangeNotMem : NonsingInvUnitCondition 3 (γ.1 - 1) := by
    intro i j
    have := hExpSymNonneg i j
    exact (Int.natCast_dvd_natCast.mpr h3).trans this
  have hg := gEqOne_4 γ.1 hRangeNotMem J.factorial (Nat.factorial_pos J) (by rw [← Units.val_pow_eq_pow_val, hL])
  exact hNeInProof (Units.ext (by rw [hg, Units.val_one]))

theorem unfoldCastNonneg : MemPtsSubMembershipCondition := by
  unfold MemPtsSubMembershipCondition ValuationSubringIsTranscendenc
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have hClosedBallMembership : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := powBoundInProof_751 N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ hNeInProof h3
    have hd0Impl : 0 ≤ derivLogDeriv D y (arithmeticAction γ y) := valueNonneg_268 D hT.1 _
    constructor
    · have h := oneLeArithmeticAction N D X hn hS hX M Z y hT γ hγ hNeInProof h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) hd0Impl)
    · have h := arithmeticActionBound N D X hn hS hX M Z y hT γ hγ hNeInProof
      refine h.trans ?_
      have lamInProof_83 : (1 : ℝ) ≤ 1 + derivLogDeriv D y (arithmeticAction γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ lamInProof_83 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)

end PureShimura.InvariantKernel
