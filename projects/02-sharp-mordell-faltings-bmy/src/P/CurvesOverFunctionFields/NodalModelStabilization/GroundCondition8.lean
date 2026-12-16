import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem groundCondition_3 : GroundCondition_20 := by
  intro G K hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc l a e e₁ e₂ he he₁ he₂
  have hC := G.aevalEqAlgebraMap
  have hR := G.spanRange_3.mean L Ω t hB
  have hV := hM.toValuationAlgebraMapInjRedData
  have hW := hc.verts
  have matrixVandermondeEq := (K.localInProof_2 L Ω F t hB X b).2
  have g1 := fun i => (matrixVandermondeEq S M.toValuationRedRedData hV i).2.1
  have g2 := (matrixVandermondeEq _ _ hW ()).2.1
  obtain ⟨coeffEqConstantCoeff_2, powBoundInProof_41, hPar, -⟩ := K.coord L Ω F t hB X b S M hM β
  obtain ⟨existsNumberFieldSubalgebra, addPos, -⟩ := K.clear L Ω F t hB X b S M hM β
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using hc.idealMembership.2 hβ
  have hCoeffEqPosOfNeZero : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc0
  have hbc : b.1 c ≠ 0 := (map_ne_zero _).mpr hc0
  have ha : a ≠ 0 := by
    rintro rfl
    simp at he
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at hPar
  obtain ⟨hxO, hx1, hx2⟩ := hM.par β
  obtain ⟨c0, hC0NeDivNeZero, -, hxy⟩ := hx2 hβ
  have hy1 := (K.coord L Ω F t hB X b S M hM (S.topInProof β)).2.2.1
  have hy0 : M.par (S.topInProof β) ≠ 0 := fun h => by simp [h] at hy1
  have hz : ContinuousOnPtsCondition b.1 C.m C.z := hc.coord ▸ hc.mid.1
  have hfr : C.red C.z = C.X.x := (hW.frame ()).2
  let P : PlaceImpl L (C.topPos.K ()) := C.pt l
  let φ : F → ℤ := fun a => degreeLeFinrank (fun x => M.Over x β ∧ C.τ x = l) a - (C.scaleInProof.o Ω () P a +
    (if l = none then M.toValuationRedRedData.o Ω β.1 β.2 a else 0) +
    if l = some 0 then M.toValuationRedRedData.o Ω (S.topInProof β).1 (S.topInProof β).2 a else 0)
  have key : ∀ (ξ : Ω) (r : L), b.1 (ξ / c - algebraMap L Ω r) < 1 →
      C.scaleInProof.o Ω () P (M.par β - algebraMap Ω F ξ) = if l = none then -1 else if l = some r then 1 else 0 := by
    intro ξ r hr
    have hb : b.1 (ξ / c) ≤ 1 := by
      have := b.1.map_add_le hr.le (b.algebraMapLeOne_2 r)
      rwa [sub_add_cancel] at this
    have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = C.z - algebraMap Ω F (ξ / c) := by
      rw [hc.coord, Algebra.smul_def, map_inv₀, map_div₀]
      field_simp
    have e2 : C.m (C.z - algebraMap Ω F (ξ / c)) = 1 := by rw [(hz _).2, max_eq_left hb]
    have e3Impl : C.red (C.z - algebraMap Ω F (ξ / c)) = C.X.x - algebraMap L C.K r := by
      have h1 := hW.redIdentity (i := ()) (f := C.z) (f' := algebraMap Ω F (ξ / c)) hz.oneIdentity_21.le ((hz.algebraMapIdentity_27 _).le.trans hb)
      have h2 := hW.redEqAlgebraMap (i := ()) (b.algebraMapLeOne_2 r) hr
      exact h1.trans (congrArg₂ (· - ·) hfr h2)
    have e4 := hW.valuationIdentityIdentity_15 hC hR P (c := c⁻¹) (a := M.par β - algebraMap Ω F ξ) (by rw [e1]; exact e2)
    rw [e1] at e4
    have e5 : C.scaleInProof.o Ω () P (M.par β - algebraMap Ω F ξ) = (C.pt l).valuationIdentity (C.X.x - algebraMap L C.K r) :=
      e4.trans (congrArg _ e3Impl)
    rw [e5]
    rcases l with _ | l
    · simpa using C.line.inf r
    · simpa using C.line.fin l r
  obtain ⟨e0, k, m, u, he0, -, hm, hu, rfl, -⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have main := prodEqZero_3 φ ?_ he0 hx0 hu.lamNeZero k m ?_ (.inr ?_) ?_ ?_
  · rw [← hV.valuationIdentityIdentity_15 hC hR _ he₁, ← hV.valuationIdentityIdentity_15 hC hR _ he₂]
    have := hW.valuationIdentityIdentity_15 hC hR P he
    exact (sub_eq_zero.mp main).trans (by rw [this])
  · intro a a' ha ha'
    simp only [φ, mulEqAdd_59 hC _ ha ha', hV.mulEqAdd_30 hC hR (g1 _) _ ha ha', hW.mulEqAdd_30 hC hR g2 P ha ha']
    split_ifs <;> ring
  · simp only [φ, hV.algebraMapEqZero_11 hC hR _ he0, hW.algebraMapEqZero_11 hC hR P he0,
      valueEqZero_413 fun x _ => hC.ratFunc _ _ x e0 he0]
    simp
  · have h1 := key 0 0 (by simp)
    rw [map_zero, sub_zero] at h1
    have h2 := hV.mulEqAdd_30 hC hR (g1 _) (S.topInProof β).2 hx0 hy0
    rw [hxy, hV.algebraMapEqZero_11 hC hR _ hC0NeDivNeZero, hV.valuationIdentityIdentity_37 hC hR _ hy1, (hM.par (S.topInProof β)).2.1] at h2
    have z1Impl := valueEqZero_413 (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => addPos hβ x hx.1
    simp only [φ, h1, hV.valuationIdentityIdentity_37 hC hR _ hPar, hx1, z1Impl]
    rcases l with _ | l
    · simp
    · split_ifs <;> first | omega | contradiction
  · have u1 := hu.2 β (.inl rfl)
    have primrecGtUnpair := hu.2 (S.topInProof β) (.inr rfl)
    have h1 := (hI L Ω F t hB X b S M hM β c C.m hc0 hc.idealMembership hc.mid).1 u hu.genMembership_2
    rw [β.2.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (c := 1) (by simpa using u1.2), map_one] at h1
    have h2 := hW.smulSubMulLtMulOfPosLeftEq hC hR g2 P (a := algebraMap Ω F 1) (a' := u) (by simpa [CutOutInWeightImpl.scaleInProof] using h1)
    rw [hW.algebraMapEqZero_11 hC hR P one_ne_zero] at h2
    have z1Impl := valueEqZero_413 (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => (hu.1 x hx.1).1
    simp only [φ, h2, hV.valuationIdentityIdentity_37 hC hR _ u1.1, hV.valuationIdentityIdentity_37 hC hR _ primrecGtUnpair.1, β.2.valuationIdentityEqZero_2 hC u1.2,
      (S.topInProof β).2.valuationIdentityEqZero_2 hC primrecGtUnpair.2, z1Impl]
    simp
  · intro ξ hξ
    have hmid := hm ξ hξ
    obtain ⟨d1, d2, -⟩ := existsNumberFieldSubalgebra ξ hmid
    have hNeInProof : M.par β - algebraMap Ω F ξ ≠ 0 := fun h => by simp [h] at d1
    have hValueNeZero_17 : ξ ≠ 0 := by
      rintro rfl
      simpa using hmid.2 hβ
    refine ⟨hNeInProof, ?_⟩
    obtain ⟨y, ⟨hy, hyv⟩, hyuImpl⟩ := powBoundInProof_41 ξ hmid
    have z1Impl : degreeLeFinrank (fun x => M.Over x β ∧ C.τ x = l) (M.par β - algebraMap Ω F ξ) = if C.τ y = l then 1 else 0 := by
      rw [valuationIdentityIdentity_28 _ _ {y}, Finset.sum_singleton]
      · have := (coeffEqConstantCoeff_2 y hy).2
        rw [hyv] at this
        simp [hy, this]
      · intro x hx h0
        refine Finset.mem_singleton.mpr (hyuImpl x ⟨hx.1, ?_⟩)
        have r1 := hxO.1 x hx.1
        have r2 := x.algebraMapInProof_4 hC.ratFunc ξ
        have addBound := (x.valuationIdentityIff_2 hC hNeInProof (x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop r1 r2)).not.mpr h0
        rw [not_not, x.valuationBound_11 hC r1 r2, x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] at addBound
        exact sub_eq_zero.mp addBound
    have e6 : M.par β - algebraMap Ω F ξ - algebraMap Ω F (-ξ) = M.par β := by simp
    have powBoundInProof := hV.smulSubMulLtMulOfPosLeftEq hC hR (g1 _) (S.topInProof β).2 (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
      (by rw [e6, hV.ext, Valuation.map_neg]; exact hmid.2 hβ)
    rw [hV.algebraMapEqZero_11 hC hR _ (neg_ne_zero.mpr hValueNeZero_17)] at powBoundInProof
    simp only [φ, z1Impl, powBoundInProof, hV.valuationIdentityIdentity_37 hC hR _ d1, d2, hx1]
    rcases hτ : C.τ y with _ | r
    · have hlt := (hc.out y hy).mp hτ
      rw [hyv] at hlt
      have hmxImpl := hc.mid.1.algebraMapEqMax hc0 0
      rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at hmxImpl
      have oneBound := hW.smulSubMulLtMulOfPosLeftEq hC hR g2 P (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
        (by rw [e6, hW.ext, Valuation.map_neg]; exact hmxImpl.le.trans_lt hlt)
      rw [hW.algebraMapEqZero_11 hC hR _ (neg_ne_zero.mpr hValueNeZero_17)] at oneBound
      rw [oneBound]
      rcases l with _ | l <;> simp
    · rw [key ξ r (hyv ▸ (hc.dir y hy r).mp hτ)]
      rcases l with _ | l
      · simp
      · simp [eq_comm]

end Arithmetic.FunctionFieldCurves.SkelParTheory
