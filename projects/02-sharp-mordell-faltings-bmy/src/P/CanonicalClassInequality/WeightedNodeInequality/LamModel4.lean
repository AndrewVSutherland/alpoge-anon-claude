import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.NodeLengthInequality.LamHball
import P.CanonicalClassInequality.NodeLengthInequality.PointsCondition3

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace DimCondition_5

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem singleSumEqSingleEq_2 {ρ : ℕ} {ν : V → ℝ≥0} {e : Fin ρ → V} (he : UnivSupCondition b ν e) (i : Fin ρ) (z : Ω) :
    ν (z • e i) = b z := by
  have h := he (Pi.single i z)
  have hs : ∑ j, (Pi.single i z : Fin ρ → Ω) j • e j = z • e i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [hs] at h
  rw [h]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup_of_le (Finset.mem_univ i) (by simp))
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

end DimCondition_5

theorem lamModel_3 : DimConditionCountConditionCondition := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs
    hd y hy
  classical
  have hpre := hP.model.pre
  have hR := o.prodEqZero.rings L Ω F t hB E.X b S M hpre
  have hcoverAdm := o.k.aevalEqAlgebraMap
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have hAlgebraMapIffValuation_2 : ∀ β (z : Ω), b.1 z ≤ 1 → algebraMap Ω F z ∈ M.idealMvPowerSeries β := fun β z hz =>
    ((hR.2 β).2.2.1 _).2 fun V hV _ => hV z hz
  have hMulEqHa : ∀ β, ∀ a ∈ M.idealMvPowerSeries β, ∀ a' ∈ M.idealMvPowerSeries β, a * a' ∈ M.idealMvPowerSeries β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => mul_mem (hV a ha) (hV a' ha')
  have hOsub : ∀ β, ∀ a ∈ M.idealMvPowerSeries β, ∀ a' ∈ M.idealMvPowerSeries β, a - a' ∈ M.idealMvPowerSeries β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sub_mem (hV a ha) (hV a' ha')
  have hSumIdentity_59 : ∀ β (g : Fin ρ → F), (∀ j, g j ∈ M.idealMvPowerSeries β) → ∑ j, g j ∈ M.idealMvPowerSeries β := fun β g hg =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sum_mem fun j _ => hV _ (hg j)
  have hSpanIdentity_5 : ∀ j, η j ∈ E.X.R 2 0 := fun j => hE.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h0
    have h1 : sSupInProof E.X 2 b.1 ((w i)⁻¹ • η i) = 1 := by simpa using DimCondition_5.singleSumEqSingleEq_2 hA.on i 1
    have h00Impl : sSupInProof E.X 2 b.1 0 = 0 := by simpa using DimCondition_5.singleSumEqSingleEq_2 hA.on i 0
    rw [h0, inv_zero, zero_smul, h00Impl] at h1
    exact zero_ne_one h1
  have hcnImpl : ∀ i (z : Ω), sSupInProof E.X 2 b.1 (z • η i) = b.1 (z * w i) := by
    intro i z
    have h := DimCondition_5.singleSumEqSingleEq_2 hA.on i (z * w i)
    rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one] at h
  have hLamNeZero : ∀ j, la j ≠ 0 := fun j h0 => by
    have := hs.size j
    rw [h0, map_zero] at this
    exact absurd this (by simp)
  have hPowEqMatrix : ∀ β ∈ P, la (io β) * w (io β) = ω := by
    intro β hβ
    have h := hs.node β hβ
    rw [hA.width β hβ, Algebra.smul_def, ← map_mul] at h
    exact (algebraMap Ω F).injective h
  have hcaseImpl : ∀ j, (∃ β ∈ P, io β = j) ∨ (la j = 1 ∧ w j = 1) := by
    intro j
    by_cases h : ∃ β ∈ P, io β = j
    · exact Or.inl h
    · push_neg at h
      exact Or.inr ⟨hs.one j h, hA.one j h⟩
  have hByIdentity_721 : ∀ β ∈ P, b.1 ω ≤ 1 := by
    intro β hβ
    have h := (hk.pow β hβ).2
    have h1 : M.v (S.topInProof β).1 (M.par β) ≤ 1 := (hpre.par β).1.2.2
    have h3 : b.1 ω ^ N ≤ 1 := h ▸ pow_le_one' h1 _
    exact (pow_le_one_iff_of_nonneg zero_le hN.ne').1 h3
  have hMulEqBy_255 : ∀ j, b.1 (la j * w j) ≤ 1 := by
    intro j
    rcases hcaseImpl j with ⟨β, hβ, rfl⟩ | ⟨h1, h1Impl⟩
    · rw [hPowEqMatrix β hβ]; exact hByIdentity_721 β hβ
    · simp [h1, h1Impl]
  set η₂ : Fin ρ → F := fun j => la j • η j with hη₂
  have hind : LinearIndependent Ω η₂ := by
    have := hE.ind.units_smul (fun j => Units.mk0 (la j) (hLamNeZero j))
    convert this using 1
    ext j
    simp [hη₂]
  have hinImpl : ∀ j, η₂ j ∈ sSupGen_2 E.X b.1 M P ω := by
    intro j
    refine ⟨Submodule.smul_mem _ _ (hSpanIdentity_5 j), (hcnImpl j (la j)).le.trans (hMulEqBy_255 j), fun β hβ => ?_⟩
    obtain ⟨a, ha, a', ha', hvImpl⟩ := hA.value β hβ j
    have hw' : algebraMap Ω F (w j) ≠ 0 := (map_ne_zero _).2 (hw0 j)
    refine ⟨if j = io β then la j * w j else 0, ?_, algebraMap Ω F (la j * w j) * a,
      hMulEqHa _ _ (hAlgebraMapIffValuation_2 _ _ (hMulEqBy_255 j)) _ ha, algebraMap Ω F (la j * w j) * a', hMulEqHa _ _ (hAlgebraMapIffValuation_2 _ _ (hMulEqBy_255 j)) _ ha', ?_⟩
    · split_ifs with hj
      · subst hj; rw [hPowEqMatrix β hβ]
      · simp
    · have e1 : η₂ j * M.gen E.X β ^ 2 - algebraMap Ω F (if j = io β then la j * w j else 0) =
          algebraMap Ω F (la j * w j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2 - if j = io β then 1 else 0) := by
        simp only [hη₂, Algebra.smul_def, map_mul, map_inv₀]
        split_ifs <;> simp only [map_mul, map_zero, sub_zero] <;> field_simp <;> ring
      rw [e1, hvImpl]
      ring
  have hcov : ∀ q ∈ sSupGen_2 E.X b.1 M P ω, ∃ ddImpl : Fin ρ → Ω, (∀ i, b.1 (ddImpl i) ≤ 1) ∧ q = ∑ i, ddImpl i • η₂ i := by
    rintro q ⟨hq, hn, evalRenameInProof⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range η)
      by rw [hE.span]; exact hq)
    have hsum : ∑ i, a i • η i = ∑ i, (a i * w i) • ((w i)⁻¹ • η i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one]
    have hb1 : ∀ i, b.1 (a i * w i) ≤ 1 := fun i => by
      have h := hA.on (fun i => a i * w i)
      rw [← hsum] at h
      exact (Finset.le_sup (f := fun i => b.1 (a i * w i)) (Finset.mem_univ i)).trans (h ▸ hn)
    have hai : ∀ i, b.1 (a i) ≤ b.1 (la i) := by
      intro i
      rcases hcaseImpl i with ⟨β, hβ, rfl⟩ | ⟨h1, h1Impl⟩
      ·
        obtain ⟨e, he, a1, ha1Impl, a2, ha2Impl, hqe⟩ := evalRenameInProof β hβ
        choose A1 hA1 A2 hA2 hvImpl using fun j => hA.value β hβ j
        set α : Fin ρ → Ω := fun j => a j * w j with hα
        have hMemLpEqMemLpIndicatorIffRestrict : ∀ j, algebraMap Ω F (α j) ∈ M.idealMvPowerSeries β := fun j => hAlgebraMapIffValuation_2 β _ (hb1 j)
        have hexpImpl : (∑ i, a i • η i) * M.gen E.X β ^ 2 - algebraMap Ω F (α (io β)) =
            M.par β * ∑ j, algebraMap Ω F (α j) * A1 j + M.par (S.topInProof β) * ∑ j, algebraMap Ω F (α j) * A2 j := by
          have e1 : (∑ i, a i • η i) * M.gen E.X β ^ 2 =
              ∑ j, algebraMap Ω F (α j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2) := by
            rw [hsum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hα, Algebra.smul_def, map_mul]
            ring
          have e2 : algebraMap Ω F (α (io β)) = ∑ j, algebraMap Ω F (α j) * (if j = io β then 1 else 0) := by
            simp [mul_ite]
          rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, hvImpl j]
          ring
        have hd : algebraMap Ω F (α (io β) - e) = M.par β * (a1 - ∑ j, algebraMap Ω F (α j) * A1 j) +
            M.par (S.topInProof β) * (a2 - ∑ j, algebraMap Ω F (α j) * A2 j) := by
          rw [map_sub]
          linear_combination hqe - hexpImpl
        have hbe : b.1 (α (io β) - e) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le (hb1 _) (he.trans (hByIdentity_721 β hβ)))
        obtain ⟨y1Impl, y2, -, -, -, -, hiff, -⟩ :=
          o.mean L Ω F t hB E.X b S M hpre β (hP.sub hβ) (w (io β)) (hA.width β hβ)
        have hm := (hiff _ (hAlgebraMapIffValuation_2 β _ hbe)).1 ⟨_, hOsub β _ ha1Impl _ (hSumIdentity_59 β _ fun j => hMulEqHa β _ (hMemLpEqMemLpIndicatorIffRestrict j) _ (hA1 j)),
          _, hOsub β _ ha2Impl _ (hSumIdentity_59 β _ fun j => hMulEqHa β _ (hMemLpEqMemLpIndicatorIffRestrict j) _ (hA2 j)), hd⟩
        rw [y1Impl.algebraMapEqC hcoverAdm.unfoldVAdd hcoverAdm.addValuationWithTop hcoverAdm.ratFunc hcoverAdm.ratFunc_2,
          y2.algebraMapEqC hcoverAdm.unfoldVAdd hcoverAdm.addValuationWithTop hcoverAdm.ratFunc hcoverAdm.ratFunc_2, ← two_mul, map_mul, h2, one_mul] at hm
        have hPart : b.1 (w (io β)) ≤ b.1 ω := by
          rw [← hPowEqMatrix β hβ, map_mul]
          exact le_mul_of_one_le_left zero_le (hs.size _)
        have hByIdentity_806 : b.1 (α (io β)) ≤ b.1 ω := by
          have : α (io β) = (α (io β) - e) + e := by ring
          rw [this]
          exact (Valuation.map_add _ _ _).trans (max_le (hm.trans hPart) he)
        have hPosIffNeZeroIdentity : 0 < b.1 (w (io β)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hw0 _))
        rw [← hPowEqMatrix β hβ, hα] at hByIdentity_806
        simp only [map_mul] at hByIdentity_806
        exact le_of_mul_le_mul_right hByIdentity_806 hPosIffNeZeroIdentity
      · have := hb1 i
        rw [h1Impl, mul_one] at this
        rw [h1, map_one]
        exact this
    refine ⟨fun i => a i / la i, fun i => ?_, ?_⟩
    · rw [map_div₀]
      exact div_le_one_of_le₀ (hai i) zero_le
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hη₂, smul_smul, div_mul_cancel₀ _ (hLamNeZero i)]
  have appendInProof_8 : UnivSupCondition b.1 (expLen b.1 (sSupGen_2 E.X b.1 M P ω)) η₂ :=
    SubmoduleSpanCondition_12.expLen_2 b.1 _ η₂ hind hinImpl hcov
  have hSubmoduleIdentity_119 : Submodule.span Ω (Set.range η₂) = E.X.R 2 0 := by
    rw [← hE.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have : η j = (la j)⁻¹ • η₂ j := by simp [hη₂, smul_smul, inv_mul_cancel₀ (hLamNeZero j)]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set ν := expLen b.1 (sSupGen_2 E.X b.1 M P ω) with hν
  set μ : F → ℝ≥0 := ν ⊔ fun q => Finset.univ.sup fun a => b.1 (ξ a q) with hμ
  have hN := o.k.spanRange_3.norm Ω F Ω b.1
  have h1 : PeriodPairMatrixPrimData b.1 ν (E.X.R 2 0) := ⟨ρ, η₂, hSubmoduleIdentity_119, appendInProof_8⟩
  have h2' : PeriodPairMatrixPrimData b.1 μ (E.X.R 2 0) :=
    TailGtAlgebraMapCondition.univGt_8 (o.k.spanRange_3.norm Ω (F × (Fin r → Ω)) Ω b.1) appendInProof_8 hSubmoduleIdentity_119 ξ
  obtain ⟨r', e, cc, constantZeroNumberField, hAppendIdentity_2, hHdropCommon, hdrop⟩ := hN.common ν μ _ h1 h2'
  obtain rfl : ρ = r' := (PeriodPairMatrixPrimData.finrankIdentity_3 appendInProof_8 hSubmoduleIdentity_119).symm.trans (PeriodPairMatrixPrimData.finrankIdentity_3 hAppendIdentity_2 constantZeroNumberField)
  have hmem : ∀ i, cc i • e i ∈ Submodule.span Ω (Set.range η₂) := fun i => by
    rw [hSubmoduleIdentity_119, ← constantZeroNumberField]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose m hm using fun i => UnivSupCondition.yMemSubmodule_2 (e := η₂) _ (hmem i)
  have hcc : ∀ i, cc i ≠ 0 := fun i h0 => by
    have h3 := hHdropCommon.apply i
    rw [h0, zero_smul, hHdropCommon.toFunEqZero] at h3
    exact zero_ne_one h3
  have hdetImpl : b.1 (Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω)) = ∏ i, b.1 (cc i) := by
    have h3 := hN.integralIdentityEqProd ν ρ η₂ m appendInProof_8
    have h4 := hN.integralIdentityEqProd ν ρ e (Matrix.diagonal cc) hAppendIdentity_2
    have h5 : (fun i => ∑ j, Matrix.diagonal cc i j • e j) = fun i => ∑ j, m i j • η₂ j := by
      funext i
      rw [← hm i]
      simp [Matrix.diagonal_apply, ite_smul]
    rw [← h3, ← h5, h4, Matrix.det_diagonal, map_prod]
  have hdet0 : Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω) ≠ 0 := fun h0 => by
    have h3 : ∏ i, b.1 (cc i) = 0 := by rw [← hdetImpl, h0, map_zero]
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
    exact hcc i ((Valuation.zero_iff _).1 hi)
  have hValueNeZero_26 : Matrix.det (Matrix.diagonal la) ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hLamNeZero j
  obtain ⟨hc1, uniformPoints⟩ := hd.hasFDerivAtIdentity
  have mulLeAdd : Set.range (Matrix.diagonal la) = Set.range fun j : Fin ρ => (Pi.single j (la j) : Fin ρ → Ω) := by
    congr 1
    funext j i
    simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  have hSubmoduleIdentity_78 : Submodule.span b.1.integer (mvPolynomialSubring d : Set (Fin ρ → Ω)) =
      Submodule.span b.1.integer (Set.range (Matrix.diagonal la)) := by
    rw [uniformPoints, Submodule.span_insert_zero, mulLeAdd]
  refine ⟨Matrix.diagonal la, Matrix.of m * Matrix.diagonal la, fun v hvImpl => ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · obtain ⟨i₀, hi₀, -⟩ := Finset.mem_image.1 (show (0 : Fin ρ → Ω) ∈ mvPolynomialSubring d from by
      have : (0 : Fin ρ → Ω) ∈ (mvPolynomialSubring d : Set (Fin ρ → Ω)) := uniformPoints ▸ Set.mem_insert _ _
      exact this)
    have := hvImpl i₀ hi₀
    rw [hc1 i₀ hi₀, one_smul, hSubmoduleIdentity_78] at this
    exact this
  · intro i hi
    rw [hc1 i hi, one_smul, hSubmoduleIdentity_78]
    have hint : ∀ l, b.1 (m j l) ≤ 1 := fun l => by
      have h7 : ν (cc j • e j) ≤ 1 := le_sup_left.trans (hHdropCommon.apply j).le
      have h8Impl : ν (∑ i, m j i • η₂ i) = Finset.univ.sup fun i => b.1 (m j i) := appendInProof_8 (m j)
      rw [hm j, h8Impl] at h7
      exact (Finset.le_sup (f := fun l => b.1 (m j l)) (Finset.mem_univ l)).trans h7
    have hrw : (Matrix.of m * Matrix.diagonal la) j =
        ∑ l, (⟨m j l, hint l⟩ : b.1.integer) • Matrix.diagonal la l := by
      ext x
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply]
      rfl
    rw [hrw]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have h7 : b.1 (ξ a (cc j • e j)) ≤ 1 :=
      (le_sup_of_le_right (Finset.le_sup (f := fun a => b.1 (ξ a (cc j • e j))) (Finset.mem_univ a))).trans
        (hHdropCommon.apply j).le
    convert h7 using 2
    rw [hm j, map_sum]
    simp only [Matrix.mulVec, dotProduct, hE.formsImpl, map_smul, smul_eq_mul, hη₂, Matrix.mul_diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Matrix.det_mul]
    exact mul_ne_zero hdet0 hValueNeZero_26
  · rw [Matrix.det_mul, map_mul, show (Matrix.of m).det = Matrix.det m from rfl,
      mulBoundInProof_5 ((Valuation.ne_zero_iff b.1).2 hdet0) ((Valuation.ne_zero_iff b.1).2 hValueNeZero_26),
      add_sub_cancel_right, hdetImpl, prodEqSum _ _ fun i _ => (Valuation.ne_zero_iff b.1).2 (hcc i), ← hdrop]
    exact hy

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
