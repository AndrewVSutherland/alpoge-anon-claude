import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

namespace Arithmetic.FunctionFieldCurves.IInfCompVTheory

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem sumIdentity_536 {r s : ℕ} {e : Fin r → V} {u : Fin s → V} {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (a : Fin r → Ω) :
    ∑ i, a i • e i = ∑ j, (∑ i, a i * c i j) • u j := by
  simp_rw [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem sumIdentity_572 {r s q : ℕ} {e : Fin r → V} {f : Fin s → V} {u : Fin q → V}
    {M : Matrix (Fin r) (Fin s) Ω} {Q : Matrix (Fin s) (Fin q) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hQ : ∀ j, f j = ∑ k, Q j k • u k) (i : Fin r) :
    e i = ∑ k, (M * Q) i k • u k := by
  rw [hM i, sumIdentity_536 hQ]
  simp [Matrix.mul_apply]

theorem matrixIdentity_1043 {r : ℕ} (e : Fin r → V) (i : Fin r) : ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j = e i := by
  simp [Matrix.one_apply]

theorem aEqB_126 {r s : ℕ} {e : Fin r → V} (he : LinearIndependent Ω e)
    {A B : Matrix (Fin s) (Fin r) Ω} (h : ∀ i, ∑ j, A i j • e j = ∑ j, B i j • e j) : A = B := by
  ext i j
  have h0 := Fintype.linearIndependent_iff.mp he (fun k => A i k - B i k)
    (by simp [sub_smul, Finset.sum_sub_distrib, h i])
  exact sub_eq_zero.mp (h0 j)

theorem sumIdentity_672 {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (h : ∀ i, e i ∈ Submodule.span Ω (Set.range u)) :
    ∃ c : Matrix (Fin r) (Fin s) Ω, ∀ i, e i = ∑ j, c i j • u j := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (h i)
  exact ⟨c, fun i => (hc i).symm⟩

theorem matrixNeZero_4 {r : ℕ} {e f : Fin r → V} (he : LinearIndependent Ω e) {M : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hf : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) : M.det ≠ 0 := by
  obtain ⟨M', hM'⟩ := sumIdentity_672 hf
  have h1 : M * M' = 1 := aEqB_126 he fun i => by rw [← sumIdentity_572 hM hM' i, matrixIdentity_1043]
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem sumIdentityLeAntisymm {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (hu : UnivSupCondition b ν u) {c : Matrix (Fin r) (Fin s) Ω} {d : Matrix (Fin s) (Fin r) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hcd : c * d = 1) (hcb : ∀ i j, b (c i j) ≤ 1)
    (hdb : ∀ i j, b (d i j) ≤ 1) : UnivSupCondition b ν e := by
  intro a
  rw [sumIdentity_536 hc a, hu]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
    rw [map_mul]
    calc b (a i) * b (c i j) ≤ b (a i) * 1 := by gcongr; exact hcb i j
      _ = b (a i) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  · refine Finset.sup_le fun k _ => ?_
    have hk : a k = ∑ j, (∑ i, a i * c i j) * d j k := by
      have h1 : ∑ j, (∑ i, a i * c i j) * d j k = ∑ i, a i * (c * d) i k := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h1, hcd]
      simp [Matrix.one_apply]
    rw [hk]
    refine b.map_sum_le fun j _ => ?_
    rw [map_mul]
    calc b (∑ i, a i * c i j) * b (d j k) ≤ b (∑ i, a i * c i j) * 1 := by gcongr; exact hdb j k
      _ = b (∑ i, a i * c i j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun j => b (∑ i, a i * c i j)) (Finset.mem_univ j)

end Local

section NumberFieldFinrankCondition_13

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem oneNeZeroInProof_6 (x : Ω) : CharZeroIsHomogeneousCondition (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun _ hb => hb.le⟩

theorem keyInductionOnGt (hB : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    {ι : Type} [Fintype ι] (p : ι → FieldPointAbsoluteValueStrictData L t → Prop) (h : ∀ i, CharZeroIsHomogeneousCondition (p i)) :
    CharZeroIsHomogeneousCondition fun b => ∀ i, p i b := by
  classical
  have key : ∀ s : Finset ι, CharZeroIsHomogeneousCondition fun b => ∀ i ∈ s, p i b := by
    intro s
    refine Finset.induction_on s ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩ fun a s _ ih => ?_
    obtain ⟨x, hx, hp⟩ := hB _ _ (h a) ih
    refine ⟨x, hx, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hp b hb).1
    · exact (hp b hb).2 i hi
  obtain ⟨x, hx, hp⟩ := key Finset.univ
  exact ⟨x, hx, fun b hb i => hp b hb i (Finset.mem_univ i)⟩

theorem integralIdentityIdentity_47 {N : GenElimCondition L t} {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : AlgOfSizeQuotOfSizeCondition N ν e) (γ : Ω ≃ₐ[N.1] Ω) {b b' : FieldPointAbsoluteValueStrictData L t} (hm : b.MatrixAlgCondition γ b') :
    integralIdentity Ω (ν b') e = integralIdentity Ω (ν b) e := by
  let σ : Matrix.SpecialLinearGroup (Fin r) Ω ≃ Matrix.SpecialLinearGroup (Fin r) Ω :=
    { toFun := Matrix.SpecialLinearGroup.map (γ.toRingEquiv : Ω →+* Ω)
      invFun := Matrix.SpecialLinearGroup.map (γ.symm.toRingEquiv : Ω →+* Ω)
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }
  let F : Matrix.SpecialLinearGroup (Fin r) Ω → ℝ≥0 := fun g => ∏ i, ν b (∑ j, g.1 i j • e j)
  calc integralIdentity Ω (ν b') e = ⨅ g, F (σ g) := by
        unfold integralIdentity
        congr 1
        funext g
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hr γ b b' hm (fun j => g.1 i j)]
        rfl
    _ = integralIdentity Ω (ν b) e := σ.iInf_comp

theorem toRingEquivCommutes {N N' : GenElimCondition L t} (hle : N.1 ≤ N'.1) {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {r s : ℕ}
    {e : Fin r → V} {u : Fin s → V} (hu : AlgOfSizeQuotOfSizeCondition N ν u) {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (cardInProof_126 : ∀ i j, c i j ∈ N'.1) : AlgOfSizeQuotOfSizeCondition N' ν e := by
  intro γ b b' hm a
  let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hle x.2⟩ }
  have hfix : ∀ i j, γ (c i j) = c i j := fun i j => γ.commutes ⟨c i j, cardInProof_126 i j⟩
  rw [sumIdentity_536 hc, sumIdentity_536 hc, hu γ₀ b b' hm]
  congr 2
  funext j
  congr 1
  show γ (∑ i, a i * c i j) = _
  simp [map_sum, map_mul, hfix]

theorem integralIdentityGt_3 (hN : ∀ b : Valuation Ω ℝ≥0, ContinuousEtaleCoordinatesCondition Ω V V b) (hM : BothOffVData L t)
    {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V} (hA : SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)))
    (he : LinearIndependent Ω e) :
    (∃ N, AlgOfSizeQuotOfSizeCondition N ν e) ∧ (CharZeroIsHomogeneousCondition fun b => UnivSupCondition b.1 (ν b) e) ∧ SubmoduleColIdentityCondition fun b => logLeNatAbs (integralIdentity Ω (ν b) e) := by
  classical
  obtain ⟨-, N, s, u, hs, hr, ha⟩ := hA
  obtain ⟨c, hc⟩ := sumIdentity_672 (u := u) fun i => by rw [hs]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨d, hd⟩ := sumIdentity_672 (u := e) fun j => by rw [← hs]; exact Submodule.subset_span ⟨j, rfl⟩
  have hcd : c * d = 1 := aEqB_126 he fun i => by rw [← sumIdentity_572 hc hd i, matrixIdentity_1043]
  obtain ⟨N', hle, hinImpl, -⟩ := hM.level N (Finset.univ.image fun p : Fin r × Fin s => c p.1 p.2)
  have cardInProof_126 : ∀ i j, c i j ∈ N'.1 := fun i j => hinImpl _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hR : AlgOfSizeQuotOfSizeCondition N' ν e := toRingEquivCommutes hle hr hc cardInProof_126
  have appendInProof_8 : CharZeroIsHomogeneousCondition fun b => UnivSupCondition b.1 (ν b) e := by
    have h1 := keyInductionOnGt hM.both (fun p : Fin r × Fin s => fun b => b.1 (c p.1 p.2) ≤ 1)
      fun p => oneNeZeroInProof_6 _
    have h2 := keyInductionOnGt hM.both (fun p : Fin s × Fin r => fun b => b.1 (d p.1 p.2) ≤ 1)
      fun p => oneNeZeroInProof_6 _
    obtain ⟨x, hx, hp⟩ := hM.both _ _ ha (hM.both _ _ h1 h2)
    refine ⟨x, hx, fun b hb => ?_⟩
    obtain ⟨hu, hc1, hd1Impl⟩ := hp b hb
    exact sumIdentityLeAntisymm hu hc hcd (fun i j => hc1 (i, j)) fun i j => hd1Impl (i, j)
  refine ⟨⟨N', hR⟩, appendInProof_8, ⟨N', fun b b' hValuationIff => ?_⟩, ?_⟩
  · obtain ⟨γ, hm⟩ := hM.conj N' b b' hValuationIff
    show logLeNatAbs (integralIdentity Ω (ν b) e) = logLeNatAbs (integralIdentity Ω (ν b') e)
    rw [integralIdentityIdentity_47 hR γ hm]
  · obtain ⟨x, hx, hp⟩ := appendInProof_8
    refine ⟨x, hx, fun b hb => ?_⟩
    show logLeNatAbs (integralIdentity Ω (ν b) e) = 0
    have h1 := (hN b.1).integralIdentityEqProd (ν b) r e 1 (hp b hb)
    rw [show (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j) = e from funext (matrixIdentity_1043 e)] at h1
    rw [h1, Matrix.det_one, map_one, valueEqZero_15]

theorem xNeIntegralIdentity (hN : ∀ b : Valuation Ω ℝ≥0, ContinuousEtaleCoordinatesCondition Ω V V b) {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0}
    {W : Submodule Ω V} (hl : ∀ b : FieldPointAbsoluteValueStrictData L t, PeriodPairMatrixPrimData b.1 (ν b) W) {r s : ℕ} {e : Fin r → V} {f : Fin s → V}
    (he : LinearIndependent Ω e) (hf : LinearIndependent Ω f) (constantZeroNumberField : Submodule.span Ω (Set.range e) = W)
    (hsfImpl : Submodule.span Ω (Set.range f) = W) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ b : FieldPointAbsoluteValueStrictData L t, logLeNatAbs (integralIdentity Ω (ν b) e) = logLeNatAbs (b.1 x) + logLeNatAbs (integralIdentity Ω (ν b) f) := by
  have hrs : s = r := by
    have h1 := finrank_span_eq_card he
    have h2 := finrank_span_eq_card hf
    rw [constantZeroNumberField] at h1
    rw [hsfImpl] at h2
    simpa using h2.symm.trans h1
  subst hrs
  have hfe : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => by
    rw [constantZeroNumberField, ← hsfImpl]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := sumIdentity_672 (u := f) fun i => by rw [hsfImpl, ← constantZeroNumberField]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨M.det, matrixNeZero_4 he hM hfe, fun b => ?_⟩
  obtain ⟨q, u, hsuImpl, hu⟩ := hl b
  have hq : q = s := by
    have h1 := finrank_span_eq_card hf
    rw [hsfImpl, PeriodPairMatrixPrimData.finrankIdentity_3 hu hsuImpl] at h1
    simpa using h1
  subst hq
  obtain ⟨Q, hQ⟩ := sumIdentity_672 (u := u) fun i => by rw [hsuImpl, ← hsfImpl]; exact Submodule.subset_span ⟨i, rfl⟩
  have hAevalGtElim : Q.det ≠ 0 := matrixNeZero_4 hf hQ fun i => by
    rw [hsfImpl, ← hsuImpl]; exact Submodule.subset_span ⟨i, rfl⟩
  have h1 := (hN b.1).integralIdentityEqProd (ν b) _ u (M * Q) hu
  have h2 := (hN b.1).integralIdentityEqProd (ν b) _ u Q hu
  rw [← funext (sumIdentity_572 hM hQ)] at h1
  rw [← funext hQ] at h2
  rw [h1, h2, Matrix.det_mul, map_mul, mulBoundInProof_5 ((b.1.ne_zero_iff).mpr (matrixNeZero_4 he hM hfe))
    ((b.1.ne_zero_iff).mpr hAevalGtElim)]

end NumberFieldFinrankCondition_13

end Arithmetic.FunctionFieldCurves.IInfCompVTheory

namespace Arithmetic.FunctionFieldCurves

open Module
open scoped NNReal

theorem vValuation : ValuationConditionVSubmodule_6 := by
  intro hN hM _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν r e hA he
  have hNV : ∀ b : Valuation Ω ℝ≥0, ContinuousEtaleCoordinatesCondition Ω V V b := hN Ω V V
  have hML := hM L Ω t hb
  have hfin : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, hspImpl⟩ := linearIndependentEqW (Submodule.span Ω (Set.range e))
  obtain ⟨hEvalGt, hGt_25, hSe⟩ := IInfCompVTheory.integralIdentityGt_3 hNV hML hA he
  obtain ⟨-, -, hSfLeMul⟩ := IInfCompVTheory.integralIdentityGt_3 hNV hML (hspImpl ▸ hA) hi
  obtain ⟨x, hx, hxe⟩ := IInfCompVTheory.xNeIntegralIdentity hNV hA.1 he hi rfl hspImpl
  have hp := hML.product x hx
  have hfunImpl : (fun b => logLeNatAbs (integralIdentity Ω (ν b) e)) =
      (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 x)) + fun b => logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity (Submodule.span Ω (Set.range e)))) :=
    funext hxe
  refine ⟨hSe, ?_, hEvalGt, hGt_25⟩
  unfold integralIdentity_2
  rw [hfunImpl, hML.vInProof.add _ _ hp.1 hSfLeMul, hp.2, zero_add]

end Arithmetic.FunctionFieldCurves
