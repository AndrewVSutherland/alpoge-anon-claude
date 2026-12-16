import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace rootArithmetic_7
open MvPolynomial IntermediateField Height Filter Module

theorem intermediateFieldEqTop_8 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
    (S : Set M) (h : adjoin K (Subtype.val '' S) = M) : adjoin K S = ⊤ :=
  lift_injective M (by rw [lift_adjoin, IntermediateField.lift_top, h])

theorem evalIdentity_195 {ι R S : Type} [CommRing R] [CommRing S] (P : Polynomial (MvPolynomial ι ℤ))
    (W : ι → R) (f : R →+* S) :
    (P.map (eval₂Hom (Int.castRingHom R) W)).map f =
      P.map (eval₂Hom (Int.castRingHom S) fun i => f (W i)) := by
  rw [Polynomial.map_map, comp_eval₂Hom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem logHeightBound_72 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E)
    (s : Finset (Fin 2 →₀ ℕ)) : ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ supportLogHeight G := by
  classical
  calc ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ ∑ m ∈ s ∪ G.support, logHeight₁ (G.coeff m) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => zero_le_logHeight₁ _)
    _ = supportLogHeight G := by
      unfold supportLogHeight
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro m _ hm
      rw [notMem_support_iff.mp hm, logHeight₁_zero]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

structure notInPrime (g a : A) (w : B) (n k : ℕ) : Type 1 where
  E : Type
  L : Type
  [submoduleZMod : Field E]
  [oneLeMulOfOneLeOfOneLe_2 : NumberField E]
  [fL : Field L]
  [logHeightInProof_32 : Algebra E L]
  t : A →+* E
  ρ : B →+* L
  z : Fin 2 → L
  G : MvPolynomial (Fin 2) E
  tr : Algebra.Transcendental E L
  gen : GeneratesInProof t ρ
  hw : ρ w ≠ 0
  hg : t g ≠ 0
  pl : CoeffConditionCondition n z G
  factorialBound : (k : ℝ) * (supportLogHeight G + finrank ℚ E) < logHeight₁ (t a)

attribute [instance] notInPrime.submoduleZMod notInPrime.oneLeMulOfOneLeOfOneLe_2 notInPrime.fL notInPrime.logHeightInProof_32

theorem rangeEqIdeal (hLE : UltrafilterSurjectiveCondition) (hLP : MvPolynomialTotalDegreeCondition_32) (logHeightInProof_18 : MvPolynomialFiniteTypeCondition) (dualNumber_36 : CoeffFrameCondition)
    (relativeFormAvoidsCenters : AvoidsCenters) (nhdsInProof : NumberFieldPolynomialCondition) (g a : A) (u w : B) (N n : ℕ)
    (hft : Algebra.FiniteType A B) (hdegImpl : SpaceMvPolynomialCondition_2 A u w N) (dualNumber_35 : ProjectiveVarietiesGeneralTypeCase B g)
    (hb : ∀ k, Nonempty (notInPrime g a w n k)) : False := by
  let X : ∀ k, notInPrime g a w n k := fun k => Classical.choice (hb k)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨K, _, e, he⟩ := (hLE 𝒰 (fun k => (X k).E)).1
  obtain ⟨Ω, _, ℓ, hℓ⟩ := (hLE 𝒰 (fun k => (X k).L)).1
  obtain ⟨hK0, ψ, hψ⟩ := (hLE 𝒰 (fun k => (X k).L)).2 (fun k => (X k).E) K Ω e ℓ
    (fun k => algebraMap (X k).E (X k).L) he hℓ
  have : CharZero K := hK0 (fun k => inferInstance)
  let _ : Algebra K Ω := ψ.toAlgebra
  have hcompat : ∀ v, algebraMap K Ω (e v) = ℓ fun k => algebraMap (X k).E (X k).L (v k) := hψ
  obtain ⟨H, hH0, coeffInProof_60, hLogHeight_35, hTypesDim⟩ := hLP 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ
    he hℓ hcompat n (fun k => (X k).G) (fun k => ⟨(X k).pl.2.1, (X k).pl.2.2.2⟩)
  obtain ⟨⟨j, hj⟩, hadj⟩ := logHeightInProof_18 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ he hℓ hcompat
    A B u w N n (fun k => (X k).t) (fun k => (X k).ρ) (fun i k => (X k).z i) (fun k => (X k).G)
    hft hdegImpl (fun k => ⟨(X k).tr, (X k).gen, (X k).hw, (X k).pl⟩)
  let realInProof_142 : B →+* Ω := ℓ.comp (RingHom.pi fun k => (X k).ρ)
  let tiImpl : A →+* K := e.comp (RingHom.pi fun k => (X k).t)
  let M : IntermediateField K Ω := adjoin K (Set.range realInProof_142)
  have hIntermediateFieldEqTop_5 : M = adjoin K (Set.range fun i => ℓ fun k => (X k).z i) := hadj
  have hzMImpl : ∀ i, (ℓ fun k => (X k).z i) ∈ M := fun i => by
    rw [hIntermediateFieldEqTop_5]; exact subset_adjoin _ _ ⟨i, rfl⟩
  let existsEqNegOfNatSmul : Fin 2 → M := fun i => ⟨_, hzMImpl i⟩
  let ρ' : B →+* M := realInProof_142.codRestrict M (fun b => subset_adjoin _ _ ⟨b, rfl⟩)
  have hgen : GeneratesInProof tiImpl ρ' := by
    refine ⟨RingHom.ext fun x => Subtype.ext ?_, intermediateFieldEqTop_8 M _ ?_⟩
    · have hx := fun k => RingHom.congr_fun (X k).gen.1 x
      show (ℓ fun k => (X k).ρ (algebraMap A B x)) = algebraMap K Ω (e fun k => (X k).t x)
      rw [hcompat]
      congr 1
      funext k
      exact hx k
    · rw [← Set.range_comp]
      rfl
  have onePoint_33 : CoeffConditionCondition n existsEqNegOfNatSmul H := by
    refine ⟨intermediateFieldEqTop_8 M _ ?_, hH0, ?_, coeffInProof_60⟩
    · rw [← Set.range_comp]
      exact hIntermediateFieldEqTop_5.symm
    · apply Subtype.val_injective
      have h1 := comp_aeval_apply existsEqNegOfNatSmul M.val H
      have h2 := hTypesDim (fun i k => (X k).z i)
      have h3 : (fun k => aeval (fun i => (X k).z i) (X k).G) = 0 := funext fun k => (X k).pl.2.2.1
      show M.val (aeval existsEqNegOfNatSmul H) = M.val 0
      rw [h1, map_zero]
      exact h2.trans (by rw [h3, map_zero])
  have htrImpl : Algebra.Transcendental K M :=
    ⟨⟨existsEqNegOfNatSmul j, fun h => hj ((isAlgebraic_algHom_iff M.val Subtype.val_injective).mpr h)⟩⟩
  have eqnCutSubIff : tiImpl g ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := ((he.2 _).1 h).exists
    exact (X k).hg hk
  let ι := (↑H.support : Type)
  let W : ι → ∀ k, (X k).E := fun m k => ((X k).G).coeff m.1
  let sigmaInProof : ι → K := fun m => e (W m)
  let kkImpl : Subfield K := Subfield.closure (Set.range sigmaInProof)
  have hcoeff : ∀ m, H.coeff m ∈ kkImpl := by
    intro m
    by_cases hm : m ∈ H.support
    · rw [hLogHeight_35 m]
      exact Subfield.subset_closure ⟨⟨m, hm⟩, rfl⟩
    · rw [notMem_support_iff.mp hm]
      exact zero_mem _
  have halg := dualNumber_36 A B K M g a tiImpl ρ' n existsEqNegOfNatSmul H kkImpl dualNumber_35 htrImpl eqnCutSubIff hgen onePoint_33 hcoeff
  obtain ⟨P, hP0, hRangeIdentity_14⟩ := relativeFormAvoidsCenters ι K sigmaInProof (tiImpl a) halg
  obtain ⟨c, hc⟩ := nhdsInProof ι P
  let Q := P.map (eval₂Hom (Int.castRingHom (∀ k, (X k).E)) W)
  have hQe : P.map (eval₂Hom (Int.castRingHom K) sigmaInProof) = Q.map e := (evalIdentity_195 P W e).symm
  have realInProof_53 : ∀ k, Q.map (Pi.evalRingHom (fun k => (X k).E) k) =
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) := fun k =>
    evalIdentity_195 P W _
  let T : ∀ k, (X k).E := fun k => (X k).t a
  have oneLeExpExp : ∀ᶠ k in (𝒰 : Filter ℕ),
      (P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k)).IsRoot ((X k).t a) := by
    rw [hQe] at hRangeIdentity_14
    have h0 : e (Q.eval T) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hRangeIdentity_14
    filter_upwards [(he.2 _).1 h0] with k hk
    rw [← realInProof_53 k, Polynomial.IsRoot, Polynomial.eval_map]
    show Polynomial.eval₂ (Pi.evalRingHom _ k) (Pi.evalRingHom _ k T) Q = 0
    rw [Polynomial.eval₂_at_apply]
    exact hk
  have hnz : ∀ᶠ k in (𝒰 : Filter ℕ),
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) ≠ 0 := by
    rw [hQe] at hP0
    obtain ⟨i, hi⟩ : ∃ i, (Q.map e).coeff i ≠ 0 := by
      by_contra hh
      apply hP0
      ext i
      rw [Polynomial.coeff_zero]
      by_contra h'
      exact hh ⟨i, h'⟩
    rw [Polynomial.coeff_map] at hi
    have logHeightLeFinrank : ∀ᶠ k in 𝒰, ¬ Q.coeff i k = 0 :=
      Ultrafilter.eventually_not.mpr fun hh => hi ((he.2 _).2 hh)
    filter_upwards [logHeightLeFinrank] with k hk hzeroImpl
    apply hk
    have := congrArg (fun p => Polynomial.coeff p i) ((realInProof_53 k).trans hzeroImpl)
    simpa [Polynomial.coeff_map] using this
  have expInProof_151 : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), |c| < (k : ℝ) :=
    Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop |c|)
  obtain ⟨k, hk1Impl, hk2Impl, hk3⟩ := (oneLeExpExp.and (hnz.and expInProof_151)).exists
  have hb1 := hc (X k).E (fun m => W m k) ((X k).t a) hk2Impl hk1Impl
  have hb2 := (X k).factorialBound
  have hS : ∑ i : ι, logHeight₁ (W i k) ≤ supportLogHeight (X k).G := by
    have := logHeightBound_72 (X k).G H.support
    rwa [← Finset.sum_coe_sort H.support] at this
  have hS0 : 0 ≤ ∑ i : ι, logHeight₁ (W i k) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hd : (1 : ℝ) ≤ finrank ℚ (X k).E := Nat.one_le_cast.mpr finrank_pos
  have e1 : c * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have e2 : |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (supportLogHeight (X k).G + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  have e3Impl : |c| * (supportLogHeight (X k).G + finrank ℚ (X k).E) <
      k * (supportLogHeight (X k).G + finrank ℚ (X k).E) :=
    mul_lt_mul_of_pos_right hk3 (by linarith)
  linarith

end

end rootArithmetic_7

theorem rootArithmetic_7 : AvoidsCentersCondition_6 := by
  intro _ hLE hLP logHeightInProof_18 dualNumber_36 relativeFormAvoidsCenters nhdsInProof A B _ _ _ g a u w N n hft hdegImpl dualNumber_35
  by_contra hNeInProof
  refine _root_.Arithmetic.SmoothCurve.NodalFamilyLemmas.rootArithmetic_7.rangeEqIdeal hLE hLP logHeightInProof_18 dualNumber_36 relativeFormAvoidsCenters nhdsInProof
    g a u w N n hft hdegImpl dualNumber_35 fun k => ?_
  by_contra hk
  apply hNeInProof
  refine ⟨k, fun E L _ _ _ _ t ρ z G htrImpl hgen hw hg hplImpl => ?_⟩
  by_contra hlt
  exact hk ⟨⟨E, L, t, ρ, z, G, htrImpl, hgen, hw, hg, hplImpl, not_le.mp hlt⟩⟩

end Arithmetic.SmoothCurve.NodalFamilyLemmas
