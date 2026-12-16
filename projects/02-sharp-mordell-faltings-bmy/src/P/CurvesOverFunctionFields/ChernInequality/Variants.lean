import P.CurvesOverFunctionFields.ChernInequality.GenusConditionCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

noncomputable section

namespace Arithmetic.FunctionFieldCurves.VariantsImpl

open Module
open scoped NNReal Classical

theorem analyticAtEqEval (hC : CardInjectiveSupportMonomialPrimes) {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (E : EqnLocallyOpensToBaseData k K)
    (hE : 2 * (genusImpl k K : ℤ) ≤ E.asIdealEqP) (P Q : PlaceImpl k K) :
    ∃ u ∈ pImpl k E, u ≠ 0 ∧ P.valuationIdentity u = -E P ∧ Q.valuationIdentity u = -E Q := by
  have ex : ∀ R, ∃ u ∈ pImpl k E, u ∉ pImpl k (E - Finsupp.single R 1) := fun R => SetLike.not_le_iff_exists.mp fun h => by
    have := hC.ratFunc_5 k K (E - Finsupp.single R 1)
    have h1 := Submodule.finrank_mono h
    have h2 := hC.ratFunc_14 k K E R hE
    omega
  have primrecSucc : ∀ R, ∀ u ∈ pImpl k E, u ∉ pImpl k (E - Finsupp.single R 1) → u ≠ 0 ∧ R.valuationIdentity u = -E R := fun R u h1 h2 => by
    have u0 : u ≠ 0 := fun h => h2 (h ▸ zero_mem _)
    rw [hC.placeCondition] at h1 h2
    refine ⟨u0, not_not.mp fun h => h2 fun T => .inr ?_⟩
    have := (h1 T).resolve_left u0
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e
      omega
    · omega
  obtain ⟨u, u1, primrecGtUnpair⟩ := ex P
  obtain ⟨v, v1, v2⟩ := ex Q
  by_cases h1 : u ∈ pImpl k (E - Finsupp.single Q 1)
  swap
  · exact ⟨u, u1, (primrecSucc P u u1 primrecGtUnpair).1, (primrecSucc P u u1 primrecGtUnpair).2, (primrecSucc Q u u1 h1).2⟩
  by_cases h2 : v ∈ pImpl k (E - Finsupp.single P 1)
  swap
  · exact ⟨v, v1, (primrecSucc Q v v1 v2).1, (primrecSucc P v v1 h2).2, (primrecSucc Q v v1 v2).2⟩
  have h3 := primrecSucc P _ (add_mem u1 v1) fun h => primrecGtUnpair ((Submodule.add_mem_iff_left _ h2).mp h)
  exact ⟨_, add_mem u1 v1, h3.1, h3.2, (primrecSucc Q _ (add_mem u1 v1) fun h => v2 ((Submodule.add_mem_iff_right _ h1).mp h)).2⟩

theorem rankLeAdjoin (hC : CardInjectiveSupportMonomialPrimes) (hK : GenusRangeBoundCondition_2) (rr : RangeBoundGenusCondition) {L : Type} [Field L] (S : FintFieldAlgRedData L) (conn : S.submonoidMatrix)
    (α : S.endInProof) (hα : α ∉ S.rangeBound) (k : ℤ) (hk : 1 ≤ k) (E₀ : ∀ i, EqnLocallyOpensToBaseData L (S.K i))
    (h0 : ∀ i P, E₀ i P = if α = ⟨i, P⟩ then k else 0) : 2 * (finrank L (S.mvPowerSeries_2 1 E₀) : ℤ) ≤ ∑ i, S.d i + 2 * k := by
  obtain ⟨-, isUnitComap, ge, -, -, mem, -⟩ := hK L S
  obtain ⟨Q, q1Impl, q2Impl⟩ : ∃ Q : ∀ i, PlaceImpl L (S.K i), (∀ i, ⟨i, Q i⟩ ∉ S.rangeBound) ∧ Q α.1 = α.2 := by
    choose Q hQ using fun i => (S.placeNotMemRangeBound hC.ratFunc_8 i).nonempty
    refine ⟨Function.update Q α.1 α.2, fun i => ?_, Function.update_self ..⟩
    rcases eq_or_ne i α.1 with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hQ i
  let E : ∀ i, EqnLocallyOpensToBaseData L (S.K i) := fun i => Finsupp.single (Q i) (if i = α.1 then k else 1)
  have quantitativeInProof_4 : ∀ β ∈ S.rangeBound, β.2 ≠ Q β.1 := fun β hβ h => q1Impl β.1 (h ▸ hβ)
  have e1 : ∀ β ∈ S.rangeBound, E β.1 β.2 = 0 := fun β hβ => Finsupp.single_eq_of_ne (quantitativeInProof_4 β hβ)
  have e0 : ∀ β ∈ S.rangeBound, E₀ β.1 β.2 = 0 := fun β hβ => (h0 _ _).trans (if_neg fun h : α = β => hα (h ▸ hβ))
  have dg : ∀ i, (E i).asIdealEqP = if i = α.1 then k else 1 := fun i => Finsupp.sum_single_index rfl
  obtain ⟨fin, rk⟩ := rr L S 1 E ∅ e1 (fun _ h => h.elim) (fun _ _ h => h.elim) fun i _ => by
    rw [dg]
    split_ifs <;> omega
  have R : ∀ (D : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.wittVectorRangeBound i + D i) ↔
      ∀ P : PlaceImpl L (S.K i), P.oneLeFinrank (-(P.valuationIdentity (S.gen ⟨i, P⟩) + D i P)) f := fun D i f => by
    rw [Frame.R, hC.placeCondition]
    exact forall_congr' fun P => by rw [(ge ⟨i, P⟩).2]; simp [add_assoc]
  let γ : ∀ i, S.K i := fun i => S.gen ⟨i, Q i⟩ * (Q i).aevalIff_4
  have g0Impl : ∀ i, γ i ≠ 0 := fun i => mul_ne_zero (ge ⟨i, Q i⟩).1 ((Q i).aevalIffNeZero hC.ratFunc_3)
  have g1 : ∀ i, (Q i).valuationIdentity (γ i) = (Q i).valuationIdentity (S.gen ⟨i, Q i⟩) + 1 := fun i => by
    rw [hC.unfoldVAdd _ _ _ _ _ (ge ⟨i, Q i⟩).1 ((Q i).aevalIffNeZero hC.ratFunc_3), (Q i).evalIdentity_6 hC.ratFunc_3]
  have reg : ∀ (D : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.wittVectorRangeBound i + D i) →
      (Q i).oneLeFinrank (1 - D i (Q i)) (f * γ i) := fun D i f h => by
    convert (Q i).algebraMapInProof_3 hC.unfoldVAdd ((R D i f).mp h (Q i)) (.inr (g1 i).ge) using 1
    ring
  have hMulIdentity_328 : ∀ (j : {i // i ≠ α.1}) f, f ∈ (S.X j).R 1 ((1 : ℤ) • S.wittVectorRangeBound j + E j) → (Q j).oneLeFinrank 0 (f * γ j) :=
    fun j f h => by simpa [E, j.2] using reg E j f h
  let Φ : S.mvPowerSeries_2 1 E →ₗ[L] ({i // i ≠ α.1} → L) :=
    { toFun := fun q j => (Q j).val (q.1 j * γ j)
      map_add' := fun q q' => funext fun j => (congrArg _ (add_mul _ _ _)).trans
        ((Q j).addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hMulIdentity_328 j _ (((mem 1 E _ e1).mp q.2).1 j))
          (hMulIdentity_328 j _ (((mem 1 E _ e1).mp q'.2).1 j)))
      map_smul' := fun c q => funext fun j => (congrArg _ (smul_mul_assoc _ _ _)).trans
        ((Q j).algebraMapIdentity_12 hC c (hMulIdentity_328 j _ (((mem 1 E _ e1).mp q.2).1 j))) }
  let e : S.ι → {i // i ≠ α.1} → L := fun i j => if j.1 = i then 1 else 0
  have z : ∀ {i} (P : PlaceImpl L (S.K i)), P.val (0 : S.K i) = 0 := fun P =>
    (P.iffAlgebraMap hC (.inl rfl)).mpr (.inl rfl)
  have U : ∀ β ∈ S.rangeBound, ∃ (u : ∀ i, S.K i) (a : L), (∀ i, u i ∈ (S.X i).R 1 ((1 : ℤ) • S.wittVectorRangeBound i + E i)) ∧
      (∀ δ ∈ S.rangeBound, δ.2.val (u δ.1 * S.gen δ) = if δ = β then 1 else 0) ∧ a ≠ 0 ∧
        ∀ j : {i // i ≠ α.1}, (Q j).val (u j * γ j) = a * e β.1 j := by
    rintro ⟨i, P⟩ hβ
    have ne : P ≠ Q i := quantitativeInProof_4 _ hβ
    obtain ⟨u, u1, u0, primrecGtUnpair, wittVector⟩ := analyticAtEqEval hC ((S.X i).K + Finsupp.single P 1 + Finsupp.single (Q i) 1) (by
      rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.mLeAdd, hC.ratFunc_7, EqnLocallyOpensToBaseData.asIdealEqP, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega) P (Q i)
    have u4 := fun T => ((hC.placeCondition _ _ _ _).mp u1 T).resolve_left u0
    have dualNumberModel : ∀ T : PlaceImpl L (S.K i), T.valuationIdentity (S.gen ⟨i, T⟩) = (S.X i).K T + if ⟨i, T⟩ ∈ S.rangeBound then 1 else 0 :=
      fun T => (ge ⟨i, T⟩).2.trans (by rw [isUnitComap])
    have hIsOfFinOrderEqBy := fun T : PlaceImpl L (S.K i) => hC.unfoldVAdd _ _ T _ _ u0 (ge ⟨i, T⟩).1
    simp only [Finsupp.add_apply, Finsupp.single_apply, ne, ne.symm, if_true, if_false] at primrecGtUnpair wittVector u4
    have p0 : P.valuationIdentity (u * S.gen ⟨i, P⟩) = 0 := by rw [hIsOfFinOrderEqBy, dualNumberModel, if_pos hβ]; omega
    have p1 := (P.valuationIdentityIff_2 hC (mul_ne_zero u0 (ge ⟨i, P⟩).1) (.inr p0.ge)).mpr p0
    have tendstoGtAtTop : (Q i).valuationIdentity (u * γ i) = 0 := by rw [hC.unfoldVAdd _ _ _ _ _ u0 (g0Impl i), g1, dualNumberModel, if_neg (q1Impl i)]; omega
    refine ⟨Pi.single i ((P.val (u * S.gen ⟨i, P⟩))⁻¹ • u), _, fun j => ?_, ?_, mul_ne_zero (inv_ne_zero p1)
      (((Q i).valuationIdentityIff_2 hC (mul_ne_zero u0 (g0Impl i)) (.inr tendstoGtAtTop.ge)).mpr tendstoGtAtTop), ?_⟩
    · rcases eq_or_ne j i with rfl | h
      swap
      · exact Pi.single_eq_of_ne (M := S.K) h _ ▸ zero_mem _
      rw [Pi.single_eq_same]
      refine Submodule.smul_mem _ _ ((R E j u).mpr fun T => .inr (le_trans ?_ (u4 T)))
      have : P = T → (⟨j, T⟩ : S.endInProof) ∈ S.rangeBound := fun h => h ▸ hβ
      simp only [dualNumberModel, E, Finsupp.single_apply]
      split_ifs <;> first | omega | tauto
    · rintro ⟨j, T⟩ hδ
      rcases eq_or_ne j i with rfl | h
      swap
      · rw [Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg fun e => h (congrArg Sigma.fst e)]
      rw [Pi.single_eq_same, smul_mul_assoc]
      rcases eq_or_ne P T with rfl | h
      · rw [if_pos rfl, P.algebraMapIdentity_12 hC _ (.inr p0.ge), inv_mul_cancel₀ p1]
      · have t1 := u4 T
        have t2 := hIsOfFinOrderEqBy T
        rw [if_neg h, if_neg (quantitativeInProof_4 _ hδ).symm] at t1
        rw [dualNumberModel, if_pos hδ] at t2
        rw [if_neg fun e : (⟨j, T⟩ : S.endInProof) = ⟨j, P⟩ => h (eq_of_heq (Sigma.mk.inj e).2).symm,
          T.algebraMapIdentity_12 hC _ (.inr (by omega)),
          (T.iffAlgebraMap hC (.inr (by omega))).mpr (.inr (by omega)), mul_zero]
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | h
      · simp only [e, Pi.single_eq_same, if_true, mul_one, smul_mul_assoc]
        exact (Q j).algebraMapIdentity_12 hC _ (.inr tendstoGtAtTop.ge)
      · simp only [e, Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg h, mul_zero]
  have all := conn {i | e i ∈ LinearMap.range Φ}
    ⟨α.1, 0, (map_zero Φ).trans (funext fun j => (if_neg j.2).symm)⟩ fun β h => by
      by_cases hβ : β ∈ S.rangeBound
      swap
      · rwa [S.rangeBoundIffTop.mp hβ]
      obtain ⟨u, a, u1, primrecGtUnpair, -, wittVector⟩ := U β hβ
      obtain ⟨v, c, v1, v2, c0, v3⟩ := U _ (S.topMemRangeBound.mpr hβ)
      have finrankIdentity_2 : ∀ {w : ∀ i, S.K i}, (∀ i, w i ∈ (S.X i).R 1 ((1 : ℤ) • S.wittVectorRangeBound i + E i)) → ∀ δ ∈ S.rangeBound,
          δ.2.oneLeFinrank 0 (w δ.1 * S.gen δ) := fun h δ hδ => by
        simpa [e1 δ hδ] using δ.2.algebraMapInProof_3 hC.unfoldVAdd ((R E _ _).mp (h δ.1) δ.2) (.inr (le_refl (δ.2.valuationIdentity (S.gen δ))))
      have sumLeIsNonarchimedean : ∀ δ ∈ S.rangeBound, δ.2.val ((u - v) δ.1 * S.gen δ ^ (1 : ℤ)) =
          (if δ = β then 1 else 0) - if δ = S.topInProof β then 1 else 0 := fun δ hδ => by
        rw [zpow_one, Pi.sub_apply, sub_mul, δ.2.valuationBound_11 hC (finrankIdentity_2 u1 δ hδ) (finrankIdentity_2 v1 δ hδ), primrecGtUnpair δ hδ, v2 δ hδ]
      have m : u - v ∈ S.mvPowerSeries_2 1 E := (mem 1 E _ e1).mpr ⟨fun i => sub_mem (u1 i) (v1 i), fun δ hδ => by
        rw [sumLeIsNonarchimedean δ hδ, sumLeIsNonarchimedean _ (S.topMemRangeBound.mpr hδ)]
        simp [S.injectiveTop.eq_iff, S.involutiveTop.eq_iff, @eq_comm _ δ (S.topInProof β)]⟩
      refine ((LinearMap.range Φ).smul_mem_iff (x := e (S.topInProof β).1) c0).mp ?_
      convert sub_mem (Submodule.smul_mem _ a h) (LinearMap.mem_range_self Φ ⟨_, m⟩) using 1
      funext j
      change c * _ = a * _ - (Q j).val ((u j - v j) * γ j)
      rw [sub_mul, (Q j).valuationBound_11 hC (hMulIdentity_328 j _ (u1 j)) (hMulIdentity_328 j _ (v1 j)), wittVector, v3, sub_sub_cancel]
  have top : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun f _ => by
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [show Pi.single j 1 = e j.1 from funext fun i => by simp [e, Subtype.val_inj, Pi.single_apply]]
    exact Set.eq_univ_iff_forall.mp all j.1
  have le : S.mvPowerSeries_2 1 E₀ ≤ (LinearMap.ker Φ).map (S.mvPowerSeries_2 1 E).subtype := fun q hq => by
    obtain ⟨h1, h2⟩ := (mem 1 E₀ q e0).mp hq
    have m : q ∈ S.mvPowerSeries_2 1 E := (mem 1 E q e1).mpr ⟨fun i => (R E i _).mpr fun P =>
      P.leTransInProof ?_ ((R E₀ i _).mp (h1 i) P), h2⟩
    · refine ⟨⟨q, m⟩, funext fun j => ?_, rfl⟩
      have := reg E₀ j _ (h1 j)
      rw [h0, if_neg fun h => j.2 (congrArg Sigma.fst h).symm, sub_zero] at this
      exact ((Q j).iffAlgebraMap hC ((Q j).leTransInProof zero_le_one this)).mpr this
    · rw [h0]
      split_ifs with h
      · subst h
        simp [E, show Q i = P from q2Impl]
      · simp only [E, Finsupp.single_apply]
        split_ifs <;> omega
  have f1 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  have f2 := Φ.finrank_range_add_finrank_ker
  rw [top, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_subtype] at f2
  simp only [dg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_one] at rk
  rw [Finset.card_eq_one.mpr ⟨α.1, by ext; simp⟩, one_smul] at rk
  simp only [ne_eq] at f2
  omega

theorem variantsInProof_3 : CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → RangeBoundGenusCondition → MvPolynomialIsPreconnectedCondition → VariantsImpl.RangeBoundPushCondition := by
  intro hC hK hF rr hAnalyticAtLeMax L Ω F _ _ _ _ _ _ t hB hg X b S M hM x hx k hk
  refine ((hF L Ω F t hB hg X b S M hM).2.2.2.2 1 _ fun y hy => ?_).2 ?_
  · rwa [not_not.mp fun h => hy (Finsupp.single_eq_of_ne h)]
  have h1 := rankLeAdjoin hC hK.skel rr S (hAnalyticAtLeMax L Ω F t hB hg X b S M hM) _ hx k hk (M.push (Finsupp.single x k))
    fun i P => (M.pushEqSMembership _ i P).trans (Finsupp.sum_single_index (ite_self _))
  have h2 := hC.saturationInProof Ω F X ((1 : ℤ) • X.K + Finsupp.single x k)
  rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index rfl] at h2
  rw [hK.degree L Ω F t hB X b S M hM.pre] at h1
  rw [Frame.R]
  omega

end Arithmetic.FunctionFieldCurves.VariantsImpl
