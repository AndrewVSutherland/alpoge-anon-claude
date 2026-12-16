module
public import P.VarietiesOverNumberFields.LogWronskianCovers.Model

@[expose] public section

noncomputable section
namespace Arithmetic.V.PairForm
open AbcStatement NumberField Height Real Module

def pointInProof_14 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) : PointImpl K F where
  A := A.toSubring
  φ :=
    { toFun := fun y => φ ⟨y.1, y.2⟩
      map_one' := by first | exact map_one φ | (convert map_one φ using 2)
      map_mul' := fun y y' => by first | exact map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2)
      map_zero' := by first | exact map_zero φ | (convert map_zero φ using 2)
      map_add' := fun y y' => by first | exact map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2) }

theorem pointIdentity_13 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) {y : K} (hy : y ∈ A) : (pointInProof_14 φ).val y = φ ⟨y, hy⟩ := by
  unfold PointImpl.val
  split_ifs with h
  · rfl
  · exact absurd hy h

theorem hcoverHbounds : PairConditionCondition_2 := by
  intro hcover hbounds hSummableNormMulPowIdentity hcountImpl 𝒟 err frame P m k N f hf rEqZero ε hε
  classical
  obtain ⟨evalEqFderiv⟩ := hcover P m k N f hf
  obtain ⟨n, R, u, G, hR, hu, hJImpl, hb⟩ := hbounds P m k N f rEqZero evalEqFderiv
  have hε' : 0 < ε / (m + 1) := by positivity
  obtain ⟨G', hG'⟩ := frame P (Fin n) u hu hJImpl (ε / (m + 1)) hε'
  let t : Finset P.K := Finset.univ.image P.x ∪ Finset.univ.image f ∪ G ∪ G'
  let U : P.SubalgebraPairData f :=
    { A := Algebra.adjoin ℚ (t : Set P.K)
      fg := ⟨t, rfl⟩
      singleMemAntidiagonalTupleMem := fun i => Algebra.subset_adjoin (by simp [t])
      fMembership_4 := fun i => Algebra.subset_adjoin (by simp [t]) }
  refine ⟨U, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG' d hd
  refine ⟨C, (m + 2) * Real.log R, ?_⟩
  intro F _ _ hF φ
  let z : PointImpl P.K F := pointInProof_14 φ
  have hvalImpl : ∀ (y : P.K) (hy : y ∈ U.A), z.val y = φ ⟨y, hy⟩ := fun y hy => pointIdentity_13 φ hy
  have hzAImpl : ∀ y ∈ t, y ∈ z.A := fun y hy =>
    (Algebra.subset_adjoin (Finset.mem_coe.2 hy) : y ∈ Algebra.adjoin ℚ (t : Set P.K))
  have hG : ∀ g ∈ G, g ∈ z.A := fun g hg => hzAImpl g (by simp [t, hg])
  have hErr_5 : ∀ g ∈ G', g ∈ z.A := fun g hg => hzAImpl g (by simp [t, hg])
  have hQ : ∀ q : ℚ, (q : P.K) ∈ z.A := fun q => by
    first
      | exact (U.A.algebraMap_mem q : _)
      | simpa using U.A.algebraMap_mem q
      | exact (by simpa [algebraMapMem] using U.A.algebraMap_mem q : (q : P.K) ∈ U.A)
  obtain ⟨hy0, hJz, hDistLeO, hg, valuationSubringInProof_10, finitePlace_19, hloc⟩ := hb F z hG
  have hfin := (hcountImpl P F (fun b => z.val (P.x b))).2.2 hg
  have htrImpl := (hcountImpl P F (fun b => z.val (P.x b))).1
  have hx0 : (fun b => z.val (P.x b)) ≠ 0 := by
    intro h
    have h0 : z.val (P.x 0) = 0 := congrFun h 0
    have h1 : (⟨P.x 0, U.singleMemAntidiagonalTupleMem 0⟩ : U.A) = 1 := Subtype.ext P.x_zero
    rw [hvalImpl _ (U.singleMemAntidiagonalTupleMem 0), h1, map_one] at h0
    exact one_ne_zero h0
  have hsum := hSummableNormMulPowIdentity F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i))
    (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDet (u a))) (fun a i => z.val (u a i))
    (AevalDegCondition P fun b => z.val (P.x b)) valuationSubringInProof_10 finitePlace_19 hR hy0 hx0 hJz hDistLeO hfin hloc
  have hframe : ∀ l : Fin m, infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i))
      (valuationSubringInProof_10 l) (finitePlace_19 l) ≤ ε / (m + 1) * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|) :=
    fun l => hC F hF z hErr_5 hQ (valuationSubringInProof_10 l) (finitePlace_19 l)
  have hS : ∑ l : Fin m, infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i))
      (valuationSubringInProof_10 l) (finitePlace_19 l) ≤ m * (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
        err C (Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
          err C (Real.log |(discr F : ℝ)|)) := Finset.sum_le_sum fun l _ => hframe l
      _ = _ := by
        first
          | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
          | (simp; ring)
  have hH : 0 ≤ logHeight (fun i => z.val (P.x i)) := by
    first
      | exact logHeight_nonneg _
      | exact Real.log_nonneg (one_le_mulHeight _)
      | (unfold logHeight; positivity)
  have hm : (m : ℝ) * (ε / (m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hCastRingHomNeMapZero : (m : ℝ) * (ε / (m + 1)) * logHeight (fun i => z.val (P.x i)) ≤
      ε * logHeight (fun i => z.val (P.x i)) := mul_le_mul_of_nonneg_right hm hH
  have hD : (0 : ℝ) < d := by
    rw [← hF]
    first
      | exact_mod_cast Module.finrank_pos
      | exact_mod_cast FiniteDimensional.finrank_pos
  have hd0Impl : (d : ℝ) ≠ 0 := hD.ne'
  rw [hF] at htrImpl hsum
  have eyImpl : logHeight (fun i => φ ⟨f i, U.fMembership_4 i⟩) = logHeight (fun i => z.val (f i)) := by
    congr 1; funext i; exact (hvalImpl _ _).symm
  have ex : logHeight (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) = logHeight (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (hvalImpl _ _).symm
  have etaleLam : P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) = P.heightOneSpectrumValuation (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (hvalImpl _ _).symm
  show logHeight (fun i => φ ⟨f i, U.fMembership_4 i⟩) / d ≤ m * P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) +
    (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) / d) +
      (m * (err C (Real.log |(discr F : ℝ)|) / d) + (m + 2) * Real.log R)
  rw [eyImpl, ex, etaleLam, htrImpl, div_le_iff₀ hD]
  calc _ ≤ (m : ℝ) * (∑ᶠ (w) (_ : AevalDegCondition P (fun b => z.val (P.x b)) w), normFinrank w) +
        (k + ε) * logHeight (fun i => z.val (P.x i)) + m * err C (Real.log |(discr F : ℝ)|) +
        (m + 2) * Real.log R * d := by linear_combination hsum + hS + hCastRingHomNeMapZero
    _ = _ := by
      first
        | (field_simp; ring)
        | field_simp
        | (rw [eq_comm]; field_simp; ring)

end Arithmetic.V.PairForm
