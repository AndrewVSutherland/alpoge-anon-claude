import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem submoduleIff_87 {M : Type} [AddCommGroup M] [Module k M] (s : Set M)
    (h0 : (0 : M) ∈ s) (haddImpl : ∀ a b, a ∈ s → b ∈ s → a + b ∈ s)
    (hsmulImpl : ∀ (c : k) a, a ∈ s → c • a ∈ s) (x : M) : x ∈ Submodule.span k s ↔ x ∈ s := by
  let p : Submodule k M :=
    { carrier := s
      add_mem' := fun ha hb => haddImpl _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ hx => hsmulImpl c _ hx }
  exact ⟨fun hx => (Submodule.span_le (p := p)).mpr subset_rfl hx,
    fun hx => Submodule.subset_span hx⟩

private theorem placeIff_10 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (α : PlaceImpl k F → F) :
    α ∈ submodulePlace k F ↔ {P : PlaceImpl k F | ¬ P.oneLeFinrank 0 (α P)}.Finite := by
  unfold submodulePlace
  refine submoduleIff_87 _ ?_ ?_ ?_ α
  · exact Set.finite_empty.subset fun P hP => hP (P.inlInProof_5 0)
  · intro a b ha hb
    refine (Set.Finite.union ha hb).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.add_apply] at hP ⊢
    by_contra h
    push Not at h
    exact hP (hA k F P 0 _ _ h.1 h.2)
  · intro c a ha
    refine Set.Finite.subset ha fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def] at hP ⊢
    intro h
    exact hP (by simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) h)

private theorem placeIff_9 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (E : EqnLocallyOpensToBaseData k F)
    (α : PlaceImpl k F → F) : α ∈ submodulePlace_2 E ↔ ∀ P : PlaceImpl k F, P.oneLeFinrank (-(E P)) (α P) := by
  unfold submodulePlace_2
  refine submoduleIff_87 _ ?_ ?_ ?_ α
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    exact fun P => P.inlInProof_5 _
  · intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact fun P => hA k F P _ _ _ (ha P) (hb P)
  · intro c a ha
    simp only [Set.mem_ofPred_eq, Algebra.smul_def] at ha ⊢
    exact fun P => by simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) (ha P)

private theorem placeIffSupportMem (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (D : EqnLocallyOpensToBaseData k F)
    {α : PlaceImpl k F → F} (h : ∀ P : PlaceImpl k F, P.oneLeFinrank (-(D P)) (α P)) : α ∈ submodulePlace k F := by
  rw [placeIff_10 hM hA hC]
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hD
  exact hP (by simpa [hD] using h P)

private theorem mulMembership_41 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (D : EqnLocallyOpensToBaseData k F)
    {q : F} (hq : ∀ P : PlaceImpl k F, P.oneLeFinrank (-(D P)) q) {α : PlaceImpl k F → F} (hα : α ∈ submodulePlace k F) :
    (fun P => q * α P) ∈ submodulePlace k F := by
  rw [placeIff_10 hM hA hC] at hα ⊢
  refine (Set.Finite.union hα D.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
  by_contra h
  push Not at h
  exact hP (by simpa [h.2] using P.algebraMapInProof_3 hM (hq P) h.1)

private theorem valuationEqOne (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) : P.val (1 : F) = 1 := by
  have h : ∃ c : k, P.oneLeFinrank 1 (1 - algebraMap k F c) := ⟨1, Or.inl (by simp)⟩
  unfold PlaceImpl.val
  split_ifs
  have hc := Classical.choose_spec h
  generalize Classical.choose h = c at hc ⊢
  rw [← map_one (algebraMap k F), ← map_sub] at hc
  exact (sub_eq_zero.mp (P.cEqZero_2 hC hc)).symm

private theorem kaehlerDifferentialNeZero_2 (hK : FramePlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (Φ : Frame k F)
    (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) : Φ.D z ≠ 0 := by
  intro hDz
  have hx : Φ.x ≠ 0 := by
    intro h
    have h1 := Φ.hD
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hz0Impl : z ≠ 0 := by
    intro h
    rw [h, P.valuationEqWithZero] at hz
    exact absurd hz (by norm_num)
  obtain ⟨N, hN2, isIntegralInProof_183⟩ : ∃ N : ℕ, 2 ≤ N ∧ 2 ≤ (N : ℤ) + P.valuationIdentity Φ.x :=
    ⟨(2 - P.valuationIdentity Φ.x).toNat + 2, by omega, by omega⟩
  have hw2Impl : 2 ≤ P.valuationIdentity (z ^ N * Φ.x) := by
    rw [hM k F P _ _ (pow_ne_zero _ hz0Impl) hx, P.orderIdentity_3 hM hz0Impl, hz]
    omega
  have hPowDistinct_19 : z + z ^ N * Φ.x ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, P.valuationIdentityIdentity_6 hM] at hz
    omega
  have hzw : P.valuationIdentity (z + z ^ N * Φ.x) = 1 := by
    have h1 : P.oneLeFinrank 1 (z + z ^ N * Φ.x) :=
      hA k F P 1 _ _ (Or.inr hz.ge) (Or.inr (by omega))
    have h1Impl := (P.valuationIdentityIff hPowDistinct_19).mp h1
    by_contra hNeInProof
    have h2 : P.oneLeFinrank 2 (z + z ^ N * Φ.x - z ^ N * Φ.x) :=
      P.subEqAddNeg hM hA (Or.inr (by omega)) (Or.inr hw2Impl)
    rw [add_sub_cancel_right, P.valuationIdentityIff hz0Impl] at h2
    omega
  have hD : Φ.D (z + z ^ N * Φ.x) = z ^ N := by
    rw [map_add, hDz, zero_add, Derivation.leibniz, Derivation.leibniz_pow, hDz, Φ.hD]
    simp
  have e1 := hK k F Φ P z hz
  have e2 := hK k F Φ P _ hzw
  rw [hDz, P.valuationEqWithZero] at e1
  rw [hD, P.orderIdentity_3 hM hz0Impl, hz] at e2
  omega

private theorem placeInProof_28 (hI : PlaceCondition_2) (hLF : FiniteDimensionalCondition) : Nonempty (PlaceImpl k F) := by
  by_contra hNeInProof
  rw [not_nonempty_iff] at hNeInProof
  have htop : pImpl k (0 : EqnLocallyOpensToBaseData k F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hI k F]
    intro P
    exact hNeInProof.elim P
  have hfin : FiniteDimensional k (⊤ : Submodule k F) := htop ▸ hLF k F 0
  have : FiniteDimensional k F := Module.Finite.equiv Submodule.topEquiv
  obtain ⟨x, hx, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := F)
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

private theorem finrankIdentity_84 (hValuationEqOne : AddSubgroupRangeConditionCondition) (flipApply : FiniteDimensionalSubringCondition_2) (schemeInProof_21 : FrameLamCondition_2) (hI : PlaceCondition_2)
    (hLF : FiniteDimensionalCondition) (hRS : FramePlaceCondition_5) (hK : FramePlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hP : PlaceValuationIdentityCondition_5) (Φ : Frame k F) (E : EqnLocallyOpensToBaseData k F) :
    finrankSubring k E = Module.finrank k (pImpl k (Φ.K - E)) := by
  obtain ⟨γ, hγ⟩ := flipApply k F
  have : FiniteDimensional k (subringInProof_12 k E) := (hγ E).1
  have : FiniteDimensional k (pImpl k (Φ.K - E)) := hLF k F _
  obtain ⟨lam, hlam, hdiag⟩ := schemeInProof_21 k F Φ
  have hL : ∀ q : F, q ∈ pImpl k (Φ.K - E) → ∀ P : PlaceImpl k F, P.oneLeFinrank (-((Φ.K - E) P)) q :=
    fun q hq => (hI k F _ q).mp hq
  have isAlgebraicInProof_149 : ∀ q : F, q ∈ pImpl k (Φ.K - E) → ∀ a : PlaceImpl k F → F, ∀ P : PlaceImpl k F,
      P.oneLeFinrank (-(E P)) (a P) → P.oneLeFinrank (-(Φ.K P)) (q * a P) := by
    intro q hq a P ha
    have h := P.algebraMapInProof_3 hM (hL q hq P) ha
    rwa [Finsupp.sub_apply, show -(Φ.K P - E P) + -(E P) = -(Φ.K P) by ring] at h
  let C : pImpl k (Φ.K - E) →ₗ[k] submodulePlace k F →ₗ[k] k :=
    LinearMap.mk₂ k (fun q α => lam (fun P => (q : F) * (α : PlaceImpl k F → F) P))
      (fun q₁ q₂ α => by rw [← map_add]; congr 1; ext P; simp [add_mul])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_assoc])
      (fun q α₁ α₂ => by rw [← map_add]; congr 1; ext P; simp [mul_add])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_left_comm])
  have hLamPlace : ∀ q α, C q α = lam (fun P => (q : F) * (α : PlaceImpl k F → F) P) := fun _ _ => rfl
  have hkerImpl : Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 E ⊔ wittVector_3 k F) ≤ LinearMap.ker C.flip := by
    intro α hα
    rw [LinearMap.mem_ker]
    ext q
    rw [LinearMap.flip_apply, hLamPlace, LinearMap.zero_apply]
    rw [Submodule.mem_comap, Submodule.mem_sup] at hα
    obtain ⟨y, hy, d, hd, distInProof_13⟩ := hα
    have hsplit : (fun P => (q : F) * (α : PlaceImpl k F → F) P) =
        (fun P => (q : F) * y P) + (fun P => (q : F) * d P) := by
      rw [Submodule.subtype_apply] at distInProof_13
      ext P
      rw [← distInProof_13]
      simp [mul_add]
    rw [hsplit, map_add]
    have hy' := (placeIff_9 hM hA hC E y).mp hy
    have h1 : lam (fun P => (q : F) * y P) = 0 := by
      rw [hlam _ (placeIffSupportMem hM hA hC Φ.K fun P => isAlgebraicInProof_149 q q.2 y P (hy' P)) ∅
        (fun P _ => isAlgebraicInProof_149 q q.2 y P (hy' P)), Finset.sum_empty]
    have h2 : lam (fun P => (q : F) * d P) = 0 := by
      apply hdiag
      obtain ⟨f, rfl⟩ := hd
      exact ⟨(q : F) * f, by ext P; simp⟩
    rw [h1, h2, add_zero]
  have hkerImpl_2 : LinearMap.ker C.flip ≤ Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 E ⊔ wittVector_3 k F) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hα0 : ∀ q : pImpl k (Φ.K - E), lam (fun P => (q : F) * (α : PlaceImpl k F → F) P) = 0 :=
      fun q => by rw [← hLamPlace, ← LinearMap.flip_apply, hα, LinearMap.zero_apply]
    set a : PlaceImpl k F → F := (α : PlaceImpl k F → F) with mvPowerSeriesSlice
    have ha : a ∈ submodulePlace k F := α.2
    have hT : {P : PlaceImpl k F | ¬ P.oneLeFinrank (-(E P)) (a P)}.Finite := by
      refine (Set.Finite.union ((placeIff_10 hM hA hC a).mp ha) E.support.finite_toSet).subset
        fun P hP => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
      by_contra h
      push Not at h
      exact hP (by simpa [h.2] using h.1)
    have hout : ∀ P ∉ hT.toFinset, P.oneLeFinrank (-(E P)) (a P) := by
      intro P hP
      by_contra h
      exact hP ((Set.Finite.mem_toFinset hT).mpr h)
    have hRE : Φ.R 1 (-E) = pImpl k (Φ.K - E) := by
      unfold Frame.R
      rw [one_smul, sub_eq_add_neg]
    obtain ⟨f, hfSImpl, hToFinset_2⟩ := (hValuationEqOne k F Φ E hT.toFinset a).mpr (by
      intro q hq
      rw [hRE] at hq
      have h := hlam _ (mulMembership_41 hM hA hC _ (hL q hq) ha) hT.toFinset
        (fun P hP => isAlgebraicInProof_149 q hq a P (hout P hP))
      rw [hα0 ⟨q, hq⟩] at h
      rw [h]
      exact Finset.sum_congr rfl fun P _ => by rw [mul_comm])
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup]
    refine ⟨a - fun _ => f, (placeIff_9 hM hA hC E _).mpr fun P => ?_, fun _ => f, ⟨f, rfl⟩,
      sub_add_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hP : P ∈ hT.toFinset
    · have h := P.unfoldMapNeg hM (hfSImpl P hP)
      rwa [neg_sub] at h
    · exact P.subEqAddNeg hM hA (hout P hP) (hToFinset_2 P hP)
  let Ψ := (Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 E ⊔ wittVector_3 k F)).liftQ C.flip hkerImpl
  have hSubmoduleIdentity_132 : ∀ α q, Ψ (Submodule.Quotient.mk α) q = C q α := fun _ _ => rfl
  have hΨ : Function.Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hkerImpl_2)
  have hB : Function.Injective Ψ.flip := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra hq0Impl
    have hConstantCoeffEqZero_2 : (q : F) ≠ 0 := fun h => hq0Impl (Subtype.ext h)
    obtain ⟨P⟩ := placeInProof_28 (k := k) (F := F) hI hLF
    have hz := P.evalIdentity_6 hP
    have hz0Impl : P.aevalIff_4 ≠ 0 := P.aevalIffNeZero hP
    have hDz := kaehlerDifferentialNeZero_2 hK hM hA Φ P hz
    let α₀ : PlaceImpl k F → F := fun Q => if Q = P then Φ.D P.aevalIff_4 / (P.aevalIff_4 * q) else 0
    have hα₀ : α₀ ∈ submodulePlace k F := by
      rw [placeIff_10 hM hA hC]
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      by_contra hNeInProof
      have hne' : Q ≠ P := Set.mem_singleton_iff.not.mp hNeInProof
      simp only [Set.mem_ofPred_eq, α₀, hne', ↓reduceIte] at hQ
      exact hQ (Q.inlInProof_5 0)
    have hvalImpl := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨α₀, hα₀⟩)
    rw [LinearMap.flip_apply, hSubmoduleIdentity_132, hLamPlace, LinearMap.zero_apply] at hvalImpl
    have hsum := hlam _ (mulMembership_41 hM hA hC _ (hL q q.2) hα₀) {P} (fun Q hQ => by
      rw [Finset.mem_singleton] at hQ
      simp only [α₀, hQ, ↓reduceIte, mul_zero]
      exact Q.inlInProof_5 _)
    rw [Finset.sum_singleton] at hsum
    have hqa : (q : F) * α₀ P = Φ.D P.aevalIff_4 / P.aevalIff_4 := by
      simp only [α₀, ↓reduceIte]
      field_simp
    have hgeImpl : P.oneLeFinrank (-(Φ.K P) - 1) (Φ.D P.aevalIff_4 / P.aevalIff_4) := by
      right
      rw [P.valuationIdentityIdentity_2 hM hDz hz0Impl, hz, hK k F Φ P _ hz]
      omega
    have honeImpl : Φ.D P.aevalIff_4 / P.aevalIff_4 * P.aevalIff_4 / Φ.D P.aevalIff_4 = 1 := by
      field_simp
    rw [hqa, hRS k F Φ P _ _ hz hgeImpl, honeImpl, valuationEqOne hC P] at hsum
    exact one_ne_zero (hsum.symm.trans hvalImpl)
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  have h2 := LinearMap.finrank_le_finrank_of_injective hB
  have e1 : Module.finrank k (pImpl k (Φ.K - E) →ₗ[k] k) = Module.finrank k (pImpl k (Φ.K - E)) :=
    Subspace.dual_finrank_eq
  have e2 : Module.finrank k (subringInProof_12 k E →ₗ[k] k) = Module.finrank k (subringInProof_12 k E) :=
    Subspace.dual_finrank_eq
  unfold finrankSubring
  exact le_antisymm (h1.trans e1.le) (h2.trans e2.le)

theorem finrankIdentity_40 : PlaceConditionCondition_5 := by
  intro hValuationEqOne flipApply schemeInProof_21 hI hLF flipApply_3 flipApply_4 hRS hK flipApply_2 hM hA hC flipApply_5 hP k F _ _ _ _ Φ E
  exact finrankIdentity_84 hValuationEqOne flipApply schemeInProof_21 hI hLF hRS hK hM hA hC hP Φ E

end Arithmetic.FunctionFieldCurves
