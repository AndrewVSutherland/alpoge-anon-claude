import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace unfoldVAddScale

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem valuationIdentityIff_18 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) {a g : F} (hg : g ≠ 0) :
    P.oneLeFinrank 0 (a / g) ↔ P.oneLeFinrank (P.valuationIdentity g) a := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_div]
    exact ⟨fun _ => P.inlInProof_5 _, fun _ => P.inlInProof_5 _⟩
  · rw [P.valuationIdentityIff (div_ne_zero ha hg), P.valuationIdentityIff ha, P.valuationIdentityIdentity_2 hM ha hg]
    constructor <;> intro h <;> linarith

end unfoldVAddScale

theorem unfoldVAddScale : IdealConditionCondition_6 := by
  intro k hR hG1Impl hO L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hT h ihInProof_2 heightLeFinrank hfin
  have cl := k.aevalEqAlgebraMap
  have fixInProof_3 := cl.unfoldVAdd
  have placeCondition_9 := cl.addValuationWithTop
  have submatrixEqMul := k.scaleInProof ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := hG1Impl L Ω F t ht X b S M hM G hG
  obtain ⟨hMkQApply, hon⟩ := hO L Ω F t ht X b S M hM G T hG hT
  have := S.pos
  have hs0 : ∀ i, arithmeticInProof_21 M G i ≠ 0 := g1.2.2.1
  have hSqrtPosIdentity : ∀ i, 0 < arithmeticInProof_21 M G i := fun i => pos_iff_ne_zero.mpr (hs0 i)
  have hGj : ∀ (β : S.endInProof) j, (j = β.1 ∨ j = (S.topInProof β).1) → M.v j (G β) = arithmeticInProof_21 M G j := by
    rintro β j (rfl | rfl)
    · exact ((g1.2.1 β).2.2.1).symm
    · exact ((g1.2.1 β).2.2.2).symm
  have hdx : ∀ x : PlaceImpl Ω F, hdivImpl M G x = -x.valuationIdentity (G (M.sp x)) := fun x =>
    g1.1 x (M.sp x) (Or.inl rfl)
  have hP : ∀ i, Nonempty (PlaceImpl L (S.K i)) := fun i => by
    have := cl.ratFunc_8 L (S.K i)
    infer_instance
  let P0 : ∀ i, PlaceImpl L (S.K i) := fun i => (hP i).some
  obtain ⟨i0⟩ := S.pos
  set m : ℝ≥0 := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ (arithmeticInProof_21 M G) with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => hSqrtPosIdentity i
  obtain ⟨pairIdentity, rEqZero⟩ := k.approx L Ω F b.1 (k.scaleInProof_2 ht b) S.ι M.v hM.inj
    (fun i => submatrixEqMul.offDiagInProof i) (fun i => h ⟨i, P0 i⟩) m hm0
  have hValueEqZero_26 : ∀ i, M.v i (pairIdentity - h ⟨i, P0 i⟩) ≤ arithmeticInProof_21 M G i := fun i =>
    (rEqZero i).le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hB1 : ∀ β : S.endInProof, M.v β.1 (h β - pairIdentity) ≤ arithmeticInProof_21 M G β.1 := by
    intro β
    have e : h β - pairIdentity = (h β - h ⟨β.1, P0 β.1⟩) - (pairIdentity - h ⟨β.1, P0 β.1⟩) := by ring
    rw [e]
    exact ((M.v β.1).map_sub _ _).trans (max_le (heightLeFinrank β.1 β.2 (P0 β.1)) (hValueEqZero_26 β.1))
  have hB : ∀ (β : S.endInProof) j, (j = β.1 ∨ j = (S.topInProof β).1) →
      M.v j (h β - pairIdentity) ≤ arithmeticInProof_21 M G j := by
    rintro β j (rfl | rfl)
    · exact hB1 β
    · have h1 := (ihInProof_2 β).2.2
      have hpos : 0 < M.v (S.topInProof β).1 (G β) := by
        rw [hGj β _ (Or.inr rfl)]
        exact hSqrtPosIdentity _
      rw [map_div₀, div_le_one hpos, hGj β _ (Or.inr rfl)] at h1
      have e : h β - pairIdentity = -(h (S.topInProof β) - h β) + (h (S.topInProof β) - pairIdentity) := by ring
      rw [e]
      refine ((M.v _).map_add _ _).trans (max_le ?_ (hB1 (S.topInProof β)))
      rw [Valuation.map_neg]
      exact h1
  have hZImpl := hfin.union hG.fin
  obtain ⟨f1, hDualToFinset_2, hDualToFinset⟩ := (cl.dualInProof_7 Ω F X (hdivImpl M G) hZImpl.toFinset
      (fun x => h (M.sp x))).mpr (by
    intro q hq
    have hq0Impl : q = 0 := by
      have h' : q ∈ pImpl Ω ((1 : ℤ) • X.K + -hdivImpl M G) := hq
      rw [one_smul, ← sub_eq_add_neg, hMkQApply] at h'
      exact (Submodule.mem_bot Ω).mp h'
    subst hq0Impl
    apply Finset.sum_eq_zero
    intro P _
    have h3 := (cl.ratFunc_13 Ω F X P 0 0 0).1
    simp only [mul_zero, add_zero] at h3 ⊢
    linear_combination -h3)
  have hgood : ∀ x : PlaceImpl Ω F, x.oneLeFinrank (-(hdivImpl M G x)) (f1 - h (M.sp x)) := by
    intro x
    by_cases hx : x ∈ hZImpl.toFinset
    · exact hDualToFinset_2 x hx
    · have hx' := hx
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at hx'
      have h0 : hdivImpl M G x = 0 := by rw [hdx x, hx'.2, neg_zero]
      have h1 := hDualToFinset x hx
      rw [h0, neg_zero] at h1 ⊢
      exact x.subEqAddNeg fixInProof_3 placeCondition_9 h1 hx'.1
  have hlength : ∀ ℓ ∈ pImpl Ω (hdivImpl M G), ∀ x : PlaceImpl Ω F, x.oneLeFinrank (-(hdivImpl M G x)) ℓ :=
    fun ℓ hℓ => (cl.placeCondition Ω F (hdivImpl M G) ℓ).mp hℓ
  set E := pImpl Ω (hdivImpl M G) with hE
  set g := f1 - pairIdentity with hg
  have : FiniteDimensional Ω E := cl.ratFunc_5 Ω F (hdivImpl M G)
  set W : Submodule Ω F := E ⊔ Submodule.span Ω {g} with hW
  have hgW : g ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self g)
  have hOneEqBy := g1.2.2.2.2.2 W inferInstance
  obtain ⟨v, hvW, polynomialAeval_26, submoduleZMod_125⟩ := ((k.spanRange_3.norm Ω F (F ⧸ E) b.1).realInProof_16 (univSup_3 M G) E.mkQ W
    hOneEqBy).2 (E.mkQ g) (Submodule.mem_map_of_mem hgW)
  have hminImpl : ∀ ℓ ∈ E, univSup_3 M G v ≤ univSup_3 M G (g + ℓ) := by
    intro ℓ hℓ
    rw [submoduleZMod_125]
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨g + ℓ, W.add_mem hgW (Submodule.mem_sup_left hℓ), ?_, rfl⟩
    simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hℓ, add_zero]
  have hAlgebraMapNeZero : v - g ∈ E := by
    have := polynomialAeval_26
    simp only [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.eq E).mp this
  have hvm : ∀ (ψ : F) j, M.v j ψ ≤ univSup_3 M G ψ * arithmeticInProof_21 M G j := fun ψ j => by
    have h1 : M.v j ψ / arithmeticInProof_21 M G j ≤ univSup_3 M G ψ :=
      Finset.le_sup (f := fun i => M.v i ψ / arithmeticInProof_21 M G i) (Finset.mem_univ j)
    rwa [div_le_iff₀ (hSqrtPosIdentity j)] at h1
  have hA : ∀ r : Ω, b.1 r ≤ 1 → b.1 r * univSup_3 M G v ≤ 1 → ∀ β : S.endInProof,
      r • ((v + pairIdentity - h β) / G β) ∈ M.idealMvPowerSeries β := by
    intro r hr1 hrm β
    have hvj : ∀ j, (j = β.1 ∨ j = (S.topInProof β).1) →
        M.v j (r • ((v + pairIdentity - h β) / G β)) ≤ 1 := by
      intro j hj
      have hpos : 0 < M.v j (G β) := by
        rw [hGj β j hj]
        exact hSqrtPosIdentity j
      rw [submatrixEqMul.smul, map_div₀, mul_div_assoc', div_le_one hpos, hGj β j hj]
      have e : v + pairIdentity - h β = v + -(h β - pairIdentity) := by ring
      have h1 : M.v j (v + pairIdentity - h β) ≤ max (M.v j v) (M.v j (h β - pairIdentity)) := by
        rw [e]
        exact ((M.v j).map_add _ _).trans (by rw [Valuation.map_neg])
      calc b.1 r * M.v j (v + pairIdentity - h β) ≤ b.1 r * max (M.v j v) (M.v j (h β - pairIdentity)) :=
            mul_le_mul' le_rfl h1
        _ ≤ arithmeticInProof_21 M G j := by
            rcases max_cases (M.v j v) (M.v j (h β - pairIdentity)) with ⟨hmxImpl, -⟩ | ⟨hmxImpl, -⟩ <;>
              rw [hmxImpl]
            · calc b.1 r * M.v j v ≤ b.1 r * (univSup_3 M G v * arithmeticInProof_21 M G j) :=
                    mul_le_mul' le_rfl (hvm v j)
                _ = (b.1 r * univSup_3 M G v) * arithmeticInProof_21 M G j := (mul_assoc _ _ _).symm
                _ ≤ 1 * arithmeticInProof_21 M G j := mul_le_mul' hrm le_rfl
                _ = arithmeticInProof_21 M G j := one_mul _
            · calc b.1 r * M.v j (h β - pairIdentity) ≤ 1 * arithmeticInProof_21 M G j := mul_le_mul' hr1 (hB β j hj)
                _ = arithmeticInProof_21 M G j := one_mul _
    refine ⟨fun x hx => ?_, hvj β.1 (Or.inl rfl), hvj _ (Or.inr rfl)⟩
    have e1 : x.valuationIdentity (G β) = -(hdivImpl M G x) := by rw [g1.1 x β hx, neg_neg]
    have h3 : x.oneLeFinrank (-(hdivImpl M G x)) (h (M.sp x) - h β) := by
      rcases hx with hx | hx
      · rw [hx, sub_self]
        exact x.inlInProof_5 _
      · rw [hx, ← e1]
        exact (unfoldVAddScale.valuationIdentityIff_18 fixInProof_3 x (hG.ne β)).mp ((ihInProof_2 β).1 x (Or.inr hx))
    have e2 : v + pairIdentity - h β = (f1 - h (M.sp x)) + (v - g) + (h (M.sp x) - h β) := by
      rw [hg]
      ring
    have h4 : x.oneLeFinrank (x.valuationIdentity (G β)) (v + pairIdentity - h β) := by
      rw [e2, e1]
      exact placeCondition_9 _ _ x _ _ _ (placeCondition_9 _ _ x _ _ _ (hgood x) (hlength _ hAlgebraMapNeZero x)) h3
    have h5 := x.algebraMapInProof_3 fixInProof_3 (x.algebraMapInProof_4 cl.ratFunc r)
      ((unfoldVAddScale.valuationIdentityIff_18 fixInProof_3 x (hG.ne β)).mpr h4)
    rw [zero_add, ← Algebra.smul_def] at h5
    exact h5
  have hle : univSup_3 M G v ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨i1Impl, -, hi1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => M.v i v / arithmeticInProof_21 M G i)
    have hOneBound_48 : univSup_3 M G v = M.v i1Impl v / arithmeticInProof_21 M G i1Impl := hi1
    obtain ⟨c1, hc1⟩ := (submatrixEqMul.offDiagInProof i1Impl).2 v
    obtain ⟨c2, hc2Impl⟩ := (submatrixEqMul.offDiagInProof i1Impl).2 (G ⟨i1Impl, P0 i1Impl⟩)
    have hs2Impl : arithmeticInProof_21 M G i1Impl = b.1 c2 := by
      rw [← hc2Impl]
      exact (hGj ⟨i1Impl, P0 i1Impl⟩ i1Impl (Or.inl rfl)).symm
    have hb1 : b.1 c1 ≠ 0 := by
      intro h0
      rw [hOneBound_48, hc1, h0, zero_div] at hlt
      simp at hlt
    have hb2 : b.1 c2 ≠ 0 := by
      rw [← hs2Impl]
      exact hs0 i1Impl
    obtain ⟨c, hc⟩ : ∃ c : Ω, c = c2 / c1 := ⟨_, rfl⟩
    have hcmImpl : b.1 c * univSup_3 M G v = 1 := by
      rw [hOneBound_48, hc1, hs2Impl, hc, map_div₀, div_mul_div_comm, mul_comm (b.1 c2),
        div_self (mul_ne_zero hb1 hb2)]
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at hcmImpl
      exact zero_ne_one hcmImpl
    have hclt : b.1 c < 1 := by
      by_contra h0
      push Not at h0
      have := one_lt_mul_of_le_of_lt h0 hlt
      rw [hcmImpl] at this
      exact lt_irrefl _ this
    set u : S.endInProof → F := fun β => c • ((v + pairIdentity - h β) / G β) with hu
    set e : S.endInProof → F := fun β => c • ((h β - pairIdentity) / G β) with he
    have maxInProof_112 : ∀ β, c • v / G β = u β + e β := fun β => by
      simp only [hu, he, Algebra.smul_def, div_eq_mul_inv]
      ring
    have hUMemO : ∀ β, u β ∈ M.idealMvPowerSeries β := fun β => hA c hclt.le hcmImpl.le β
    have logHeightLeFinrank : ∀ (β : S.endInProof) j, (j = β.1 ∨ j = (S.topInProof β).1) → M.v j (e β) < 1 := by
      intro β j hj
      have hpos : 0 < M.v j (G β) := by
        rw [hGj β j hj]
        exact hSqrtPosIdentity j
      simp only [he]
      rw [submatrixEqMul.smul, map_div₀]
      calc b.1 c * (M.v j (h β - pairIdentity) / M.v j (G β)) ≤ b.1 c * 1 :=
            mul_le_mul' le_rfl ((div_le_one hpos).mpr (by rw [hGj β j hj]; exact hB β j hj))
        _ < 1 := by rw [mul_one]; exact hclt
    have huv : ∀ (β : S.endInProof) j, (j = β.1 ∨ j = (S.topInProof β).1) → M.v j (u β) ≤ 1 := by
      rintro β j (rfl | rfl)
      · exact (hUMemO β).2.1
      · exact (hUMemO β).2.2
    have hred : ∀ (β : S.endInProof) j, (j = β.1 ∨ j = (S.topInProof β).1) →
        M.v j (c • v / G β) ≤ 1 ∧ M.red j (c • v / G β) = M.red j (u β) := by
      intro β j hj
      rw [maxInProof_112]
      refine ⟨((M.v j).map_add _ _).trans (max_le (huv β j hj) (logHeightLeFinrank β j hj).le), ?_⟩
      rw [hM.polynomialIdentityIdentity_2 _ _ _ (huv β j hj) (logHeightLeFinrank β j hj).le,
        (hM.polynomialIdentityEqZero _ _ (logHeightLeFinrank β j hj).le).mpr (logHeightLeFinrank β j hj), add_zero]
    have hbrImpl : ∀ β : S.endInProof, (fun _ : S.ι => c • v) β.1 / G β ∈ valuationSubringInProof_17 M β := by
      intro β
      show c • v / G β ∈ valuationSubringInProof_17 M β
      rw [(hRb β).1]
      obtain ⟨h1, h2⟩ := hred β β.1 (Or.inl rfl)
      refine ⟨h1, ?_⟩
      rw [h2]
      exact (((hRb β).1 (u β)).mp ((hRb β).2.2.2 (u β) (hUMemO β)).1).2
    have elimNode : ∀ β ∈ S.rangeBound, M.ev β ((fun _ : S.ι => c • v) β.1 / G β) =
        M.ev (S.topInProof β) ((fun _ : S.ι => c • v) (S.topInProof β).1 / G β) := by
      intro β _
      show β.2.val (M.red β.1 (c • v / G β)) =
        (S.topInProof β).2.val (M.red (S.topInProof β).1 (c • v / G β))
      rw [(hred β β.1 (Or.inl rfl)).2, (hred β _ (Or.inr rfl)).2]
      exact ((hRb β).2.2.2 (u β) (hUMemO β)).2.1.symm
    obtain ⟨φ', hφ', incInProof⟩ := hon (fun _ => c • v) hbrImpl elimNode
    have algebraMapCoordBlowupChartRing : φ' ∈ E := ((g1.2.2.2.1 φ').mp hφ').1
    have hlt2 : univSup_3 M G (c • v - φ') < 1 := by
      show Finset.univ.sup (fun i => M.v i (c • v - φ') / arithmeticInProof_21 M G i) < 1
      rw [Finset.sup_lt_iff (by simp)]
      intro i _
      rw [div_lt_one (hSqrtPosIdentity i), Valuation.map_sub_swap]
      exact incInProof i
    have hm2Impl := hminImpl (v - g - c⁻¹ • φ') (E.sub_mem hAlgebraMapNeZero (E.smul_mem _ algebraMapCoordBlowupChartRing))
    have e3Impl : g + (v - g - c⁻¹ • φ') = c⁻¹ • (c • v - φ') := by
      rw [smul_sub, inv_smul_smul₀ hc0]
      abel
    rw [e3Impl, g1.2.2.2.2.1, map_inv₀, inv_eq_of_mul_eq_one_right hcmImpl] at hm2Impl
    exact lt_irrefl _ (hm2Impl.trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans hlt) hlt2))
  refine ⟨v + pairIdentity, fun β => ?_⟩
  have := hA 1 (by rw [map_one]) (by rw [map_one, one_mul]; exact hle) β
  rwa [one_smul] at this

end Arithmetic.Parshin.NodalReduction
