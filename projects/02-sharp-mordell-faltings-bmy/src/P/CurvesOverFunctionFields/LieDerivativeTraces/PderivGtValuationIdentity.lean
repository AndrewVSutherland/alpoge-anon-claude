import P.CurvesOverFunctionFields.LieDerivativeTraces.DerivationFrame

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem rangeIdentity_323.rangeIdentity_5 (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) (la : DerivationValuationIdentityCondition) (lo : DerivationPlaceCondition) {k F : Type} [Field k] [Field F]
    [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F) (d : Derivation ℤ k k) {D : Finset (PlaceImpl k F)} (hD : D.Nonempty)
    {z : PlaceImpl k F → F} (hz : ∀ P ∈ D, P.valuationIdentity (z P) = 1) (N₀ : ℕ) : ∃ a, ∃ N ≥ N₀, RedAlgebraMapMapAlgebraMapOnFunData d a ∧ ValuationConditionCondition a D z N := by
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la k F X).1 d 0
  obtain ⟨D₁, N₁, hp⟩ := (lo k F X d a₀ ha₀).1
  obtain ⟨Q, hQ⟩ := hD
  obtain ⟨f, h1, h2⟩ := cl.placeCondition_3 k F ((D₁ ∪ X.K.support).erase Q) Q
    (fun P => -(a₀ P.aevalIff_4 / X.D P.aevalIff_4)) X.K (by simp)
  refine ⟨a₀ + valuationIdentity_11 X f, N₀ + 1 + ∑ x ∈ D, (x.valuationIdentity ((a₀ + valuationIdentity_11 X f) (z x))).natAbs, by omega, valuationIdentity_68 ha₀ f,
    fun P hP => ⟨hz P hP, Or.inr ?_⟩, fun P hP => ?_⟩
  · have := Finset.single_le_sum (f := fun x : PlaceImpl k F => (x.valuationIdentity ((a₀ + valuationIdentity_11 X f) (z x))).natAbs)
      (fun _ _ => Nat.zero_le _) hP
    omega
  · have hp1 := P.evalIdentity_6 cl.ratFunc_3
    have hNeInProof : P ≠ Q := fun h => hP (h ▸ hQ)
    by_cases hS : P ∈ (D₁ ∪ X.K.support).erase Q
    · have h0 := X.valueNeZero_19 cl.ratFunc cl.frameCondition cl.derivationCondition P hp1
      convert (addIffMul (X := X) co hp1 0 _).1 (by simpa using h1 P hS) using 1
      simp only [Derivation.add_apply, valuationIdentityEqMul]
      field_simp
      ring
    · have h3 : P ∉ D₁ ∧ X.K P = 0 := by simpa [hNeInProof] using hS
      exact cl.addValuationWithTop k F P _ _ _ (hp.2 P h3.1) ((addIffMul co hp1 0 f).1 (by simpa [h3.2] using h2 P hS hNeInProof))

theorem pderivGtValuationIdentity : ArithmeticCondition_312 := by
  intro cl co la lo pderivGt rc ratFuncEqTop be fl L Ω F _ _ _ _ _ _ t ht hg X b S M hM d D hd hD
  obtain ⟨N₀, hN₀⟩ := fl L Ω F t ht hg X b S M hM D hD
  have hz : ∀ x ∈ D, x.valuationIdentity (cenImpl M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  obtain ⟨i₁⟩ := S.pos
  obtain ⟨x₁, hx₁, -⟩ := hD.2.2 i₁
  obtain ⟨a₁, N, hN, ha₁, hp₁⟩ := rangeIdentity_323.rangeIdentity_5 cl co la lo X d ⟨x₁, hx₁⟩ hz N₀
  obtain ⟨w₀, hw₀, powMemO⟩ := be L Ω F t ht hg X b S M hM (X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)))
    (fun i => a₁ (M.z i)) (fun i => X.D (M.z i)) (cl.ratFunc_5 _ _ _)
  have hp : ValuationConditionCondition (a₁ + valuationIdentity_11 X (-w₀)) D (cenImpl M) N := hp₁.add cl ((valuationIdentityIffFinsupp cl co hz _).2 (neg_mem hw₀))
  have ha := valuationIdentity_68 (X := X) ha₁ (-w₀)
  have ev : ∀ i, (a₁ + valuationIdentity_11 X (-w₀)) (M.z i) = a₁ (M.z i) - w₀ * X.D (M.z i) := fun i => by
    simp [sub_eq_add_neg]
  refine ⟨_, N, hd, ha, hD, hp, ?_⟩
  generalize a₁ + valuationIdentity_11 X (-w₀) = a at *
  simp only [← ev] at powMemO
  by_contra! hbig
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => M.v i (a (M.z i))
  obtain ⟨c, hc⟩ := hM.group i₀ (a (M.z i₀))
  have le : ∀ i, M.v i (a (M.z i)) ≤ b.1 c := fun i => by
    rw [← hc, ← hi₀]
    exact Finset.le_sup (f := fun i => M.v i (a (M.z i))) (Finset.mem_univ i)
  have c1 : 1 < b.1 c := hbig.elim fun i hi => hi.trans_le (le i)
  have cp : 0 < b.1 c := zero_lt_one.trans c1
  have c0 : c ≠ 0 := by simpa using cp.ne'
  have smImpl : ∀ e, b.1 e ≤ 1 → b.1 (c⁻¹ * e) < 1 := fun e he => by
    rw [map_mul, map_inv₀, inv_mul_lt_iff₀ cp, mul_one]
    exact he.trans_lt c1
  have hI : Integral M b.1 (c⁻¹ • d) (algebraMap Ω F c⁻¹ • a) D N := by
    refine ⟨fun e => ?_, liftIdentity_8 ha _, hD, hp.smul cl _, fun i => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ cp]
      exact (hd e).trans (le_mul_of_one_le_left' c1.le)
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, hM.ext, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact le i
  obtain ⟨hs, -, hn⟩ := ratFuncEqTop L Ω F t ht hg X b S M hM _ _ D N hI fun l => smImpl _ ((hd _).trans (b.algebraMapLeOne_2 l))
  obtain ⟨w, hw, hvImpl, hr⟩ := hN₀ N hN _ hs fun β hβ => by
    obtain ⟨e, e0, -, he⟩ := (hM.par β).2.2 hβ
    refine (pderivGt L Ω F t ht hg X b S M hM).2.1 _ _ _ (hn β hβ e he) ?_
    rw [CondSuccCondition, map_zero, sub_zero, Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    refine smImpl _ ?_
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using e0))]
    exact hd e
  refine absurd (powMemO (w₀ + c • w) (add_mem hw₀ (Submodule.smul_mem _ _ ((valuationIdentityIffFinsupp cl co hz _).1 hw)))) ?_
  rw [not_le, hi₀, hc, Finset.sup_lt_iff cp]
  intro i _
  have h1 := (hM.toValuationAlgebraMapInjRedData.polynomialIdentityIffCoeff (hI.size i) (hvImpl i)).1 (congrFun hr i).symm
  have h2 : a₁ (M.z i) - (w₀ + c • w) * X.D (M.z i) =
      c • ((algebraMap Ω F c⁻¹ • a) (M.z i) - valuationIdentity_11 X w (M.z i)) := by
    have : algebraMap Ω F c ≠ 0 := by simpa using c0
    simp only [Derivation.smul_apply, ev, valuationIdentityEqMul, Algebra.smul_def, map_inv₀, Algebra.algebraMap_self,
      RingHom.id_apply]
    field_simp
    ring
  rw [h2, hM.toValuationAlgebraMapInjRedData.mulIdentity_27]
  exact mul_lt_of_lt_one_right cp h1

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
