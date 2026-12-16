import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem injectiveInj_2 : GroundCountCondition_2 := by
  intro G K hA hI hH L Ω F _ _ _ _ _ _ t hB X b S M hM j hj hinv
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  choose p hp using hinv
  have hInjectiveEqLine : Function.Injective p := fun i i' h => hM.inj (Valuation.ext fun f => by rw [← hp i, ← hp i', h])
  obtain ⟨I, hπ, -, hopImpl, hov, hlen, hbij, hordImpl⟩ := hA L Ω F t hB X b S M hM S M hM j hj.1 hj.2
    (.ofBijective p (Finite.injective_iff_bijective.mp hInjectiveEqLine)) hp
  have hvImpl : ∀ i f, M.v (I.π i) (j.σ f) = M.v i f := by
    rw [hπ]
    exact hp
  obtain ⟨hn, hd⟩ := ((K.skel L S).2.2.2.2.2.2 S I).2 hopImpl
  refine ⟨I.π, .ofBijective _ hbij, fun i => ⟨(hd i).1, hvImpl i⟩, fun β => ⟨rfl, hopImpl β, ?_⟩⟩
  rintro hβ m m' hm ⟨c, hc0, hc, hg, hle⟩ f
  change 2 * logLeNatAbs (b.1 c) = M.lengthInProof (I.colIdentity β) at hc
  change ContinuousOnPtsCondition b.1 m' (M.par (I.colIdentity β) / _) at hg
  change ∀ a ∈ M.idealMvPowerSeries (I.colIdentity β), _ at hle
  have hβ' := (hn β).mpr hβ
  have hv' : ∀ γ f, M.v (I.colIdentity γ).1 (j.σ f) = M.v γ.1 f := fun γ => hvImpl γ.1
  have tr : ∀ x', M.Over x' (I.colIdentity β) → ∃ x, M.Over x β ∧ ∀ a, x'.valuationIdentity (j.σ a) = x.valuationIdentity a := by
    intro x' h
    obtain ⟨x, rfl⟩ := (PlaceImpl.bijectivePlace j).2 x'
    exact ⟨x, (hov x β).mp h, fun a => (hC.ratFunc_12 _ _ _ j x a).1⟩
  have hO : ∀ a ∈ M.idealMvPowerSeries β, j.σ a ∈ M.idealMvPowerSeries (I.colIdentity β) := fun a ha => ⟨fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (ha.1 x hx).imp (fun h => by rw [h, map_zero]) fun h => e a ▸ h,
    hv' β a ▸ ha.2.1, by rw [← hopImpl, hv']; exact ha.2.2⟩
  have x1 := (K.coord L Ω F t hB X b S M hM (I.colIdentity β)).2.2.1
  have x0 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have x2Impl := (hv' β _).trans x0
  have powBoundInProof_2 := (hordImpl β _ x0.le).trans (hM.par β).2.1
  have powBoundInProof_8 : ∀ x', M.Over x' (I.colIdentity β) → x'.valuationIdentity (j.σ (M.par β)) = 0 := fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (e _).trans ((K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx)
  have hlen' := hlen β
  generalize I.colIdentity β = γ at *
  have nz : ∀ {a}, M.v γ.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have u1 : M.v γ.1 (j.σ (M.par β) / M.par γ) = 1 := by rw [map_div₀, x1, x2Impl, div_one]
  have wittVector : γ.2.valuationIdentity (M.red γ.1 (j.σ (M.par β) / M.par γ)) = 0 := by
    rw [hV.redIdentity_3 x2Impl.le x1, γ.2.valuationIdentityIdentity_2 hC.unfoldVAdd ((hV.redIff x2Impl.le).mp x2Impl) ((hV.redIff x1.le).mp x1),
      powBoundInProof_2, (hM.par γ).2.1, sub_self]
  have analyticAtInProof := (γ.2.valuationIdentityIff_2 hC ((hV.redIff u1.le).mp u1) (.inr wittVector.ge)).mpr wittVector
  have l1 := γ.2.algebraMapInProof_11 hC (a := M.red γ.1 (j.σ (M.par β) / M.par γ)) (.inr wittVector.ge)
  generalize γ.2.val (M.red γ.1 (j.σ (M.par β) / M.par γ)) = l at analyticAtInProof l1
  have lb := b.algebraMapEqOne (inv_ne_zero analyticAtInProof)
  have mvPolynomialInProof_15 : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero analyticAtInProof)
  have one := K.unit L Ω F t hB X b S M hM γ (algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ)) (fun x hx => by
    rw [Algebra.smul_def, x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc mvPolynomialInProof_15, x.valuationIdentityIdentity_2 hC.unfoldVAdd (nz x2Impl) (nz x1), powBoundInProof_8 x hx,
      (K.clear L Ω F t hB X b S M hM γ).2.1 hβ' x hx, sub_self])
    (by rw [hV.mulIdentity_27, lb, u1, one_mul]) (by
      have := γ.2.algebraMapInProof_3 hC.unfoldVAdd (γ.2.algebraMapInProof_4 hC.ratFunc l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ analyticAtInProof, map_one, ← hV.redEqAlgebraMap_2 lb.le u1.le] at this)
  have isOpenMemTarget := (hI L Ω F t hB X b S M hM γ c m' hc0 ((hH L Ω F t hB X b S M hM γ hβ').2.1 c hc0 hc) ⟨hg, hle⟩).1 _
    one.genMembership_2
  rw [γ.2.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (c := 1) (by simpa using (one.2 γ (.inl rfl)).2),
    map_one, map_one] at isOpenMemTarget
  have g1 := (hg.rootFilter (z' := algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ) * (M.par γ / algebraMap Ω F c)) (by
    rw [← sub_one_mul, map_mul, hg.oneIdentity_21, mul_one]
    exact isOpenMemTarget)).overSpecCommutesEq (e := (algebraMap L Ω l⁻¹)⁻¹) (by rw [map_inv₀, lb, inv_one])
  rw [smul_mul_assoc, inv_smul_smul₀ mvPolynomialInProof_15, div_mul_div_cancel₀ (nz x1)] at g1
  obtain ⟨c', rfl⟩ := j.τ.surjective c
  rw [(hH L Ω F t hB X b S M hM β hβ).2.2.1 m (m'.comap j.σ.toRingHom) hm
    ⟨c', fun h => hc0 (by rw [h, map_zero]), by rw [← hj.2, hc, hlen'], fun e => ?_, fun a ha => hle _ (hO a ha)⟩]
  · rfl
  · have := g1 (j.τ e)
    rwa [hj.2, ← j.comm, ← j.comm, ← map_div₀, ← map_sub] at this

end Arithmetic.FunctionFieldCurves.SkelParTheory
