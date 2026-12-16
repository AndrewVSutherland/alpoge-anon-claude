module
public import P.AbcRelativeForms.TaylorHenselLifting.IsAdmissible
public import P.AbcRelativeForms.TaylorHenselLifting.LevelMap

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.WittTaylorExpansion Arithmetic.V.GrowthSteps.IsUnitIffExistsInvProdToListTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section IsUnitIffExistsInvProdToListTheory
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ Unit)
  (c : γ → WittVector p (PrimeFieldClosure p)) (n : ℕ) (hn : 0 < n)

private theorem irreduciblePolynomial_2 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    Fact (Irreducible (polynomialInProof_17 (PrimeFieldClosure p) s n (polynomialMvPolynomial_12 𝓜 c) hn i)) :=
  ⟨irreduciblePolynomial (PrimeFieldClosure p) s n (monicInProof_6 𝓜 c) hn i⟩

private abbrev AdjoinRootPolynomialCarrier (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) : Type :=
  AdjoinRoot (polynomialInProof_17 (PrimeFieldClosure p) s n (polynomialMvPolynomial_12 𝓜 c) hn i)

private def subfieldInProof_82 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    ArithmeticCarrier_8 (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] AdjoinRootPolynomialCarrier 𝓜 c n hn i :=
  ((Algebra.ofId (FractionRingCarrier (PrimeFieldClosure p) s n) (AdjoinRootPolynomialCarrier 𝓜 c n hn i)).restrictScalars (PrimeFieldClosure p)).comp
    (IsScalarTower.toAlgHom (PrimeFieldClosure p) (ArithmeticCarrier_8 (PrimeFieldClosure p) s n) (FractionRingCarrier (PrimeFieldClosure p) s n))

private def wittVectorSubfield_7 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    Pt p (Fin s) (AdjoinRootPolynomialCarrier 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then subfieldInProof_82 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem subfieldIdentity_15 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) (wittVectorSubfield_7 𝓜 c n hn i) = subfieldInProof_82 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, wittVectorSubfield_7, w.2]
    rfl

private theorem injectiveSubfield_2 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    Function.Injective (subfieldInProof_82 𝓜 c n hn i) := by
  have := irreduciblePolynomial_2 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (ArithmeticCarrier_8 (PrimeFieldClosure p) s n) (FractionRingCarrier (PrimeFieldClosure p) s n)
  exact (algebraMap (FractionRingCarrier (PrimeFieldClosure p) s n) (AdjoinRootPolynomialCarrier 𝓜 c n hn i)).injective h

private theorem levelMapEqSubfield (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) = (subfieldInProof_82 𝓜 c n hn i).comp (depthInProof_2 (PrimeFieldClosure p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [levelMapImpl, wittVectorSubfield_7, hn, depthInProof_2, elimInr_2]

private theorem levelMapEqZero (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    ((polynomialMvPolynomial_32 (polynomialMvPolynomial_12 𝓜 c) i).map
      (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
        MvPolynomial (Fin s) (PrimeFieldClosure p) →+* AdjoinRootPolynomialCarrier 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
      MvPolynomial (Fin s) (PrimeFieldClosure p) →+* AdjoinRootPolynomialCarrier 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (mvPolynomialInProof_219 (PrimeFieldClosure p) s n hn) := by
    rw [levelMapEqSubfield]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end IsUnitIffExistsInvProdToListTheory

theorem algebraicClosureIdealMap : ModelIsAdmissibleCondition := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : mvPolynomialSubfield_2 𝓜 c = 0
  · refine ⟨0, fun _ => PrimeFieldClosure p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' carrierInProof v' h _ => ?_⟩
    exfalso
    have h0 : (derivationInProof_2 (wittVector_42 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [derivationEqEval]
      change levelMapImpl T' (mvPolynomialSubfield_2 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := polynomialMvPolynomial_12 𝓜 c with circleMapInProof_6
  have hq : q.Monic := monicInProof_6 𝓜 c
  have inst : ∀ i, Fact (Irreducible (polynomialInProof_17 (PrimeFieldClosure p) s n q hn i)) := irreduciblePolynomial_2 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (AdjoinRootPolynomialCarrier 𝓜 c n hn i))
      (v : Pt p Φ (AdjoinRootPolynomialCarrier 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        IsPointWittVectorCondition 𝓜 p c (wittVectorSubfield_7 𝓜 c n hn i) Θ v := fun i =>
    coeffIdentity_26 𝓜 hM hc _ _
      (by
        rw [levelMapEqSubfield, AlgHom.comp_apply]
        intro h0
        have h1 : depthInProof_2 (PrimeFieldClosure p) s n hn (mvPolynomialSubfield_2 𝓜 c) = 0 :=
          injectiveSubfield_2 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (injectiveDepth (PrimeFieldClosure p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (polynomialMvPolynomial_12 𝓜 c).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
            MvPolynomial (Fin s) (PrimeFieldClosure p) →+* AdjoinRootPolynomialCarrier 𝓜 c n hn i) =
              (polynomialMvPolynomial_32 q i * polynomialMvPolynomial_7 q i).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
                MvPolynomial (Fin s) (PrimeFieldClosure p) →+* AdjoinRootPolynomialCarrier 𝓜 c n hn i) by rw [mulEqQ hq i],
          Polynomial.map_mul, Polynomial.eval_mul, levelMapEqZero, zero_mul])
  choose Θ v hFrameIdentity_4 hptImpl using hex
  let G : Option (Fin s) → MvPolynomial Φ (PrimeFieldClosure p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hAevalConditionIdentity_2 : ∀ i, AevalCondition_2 I (wittVector_42 c (AdjoinRootPolynomialCarrier 𝓜 c n hn i)) := fun i =>
    mvPolynomialAeval_2 (WittVector.map (algebraMap (PrimeFieldClosure p) (AdjoinRootPolynomialCarrier 𝓜 c n hn i))) hc
  have hvalImpl : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (polynomialMvPolynomial_7 q i))) =
        ((polynomialMvPolynomial_7 q i).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn j) :
          MvPolynomial (Fin s) (PrimeFieldClosure p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hAevalConditionIdentity_2 j) (hptImpl j).1 (hptImpl j).2.1 (hptImpl j).2.2
    have arithmeticSubmoduleMatrix_87 := (hCe _ _ _ _ _ (hAevalConditionIdentity_2 j) (hptImpl j).1 (hptImpl j).2.1 (hptImpl j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (wittVectorSubfield_7 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff arithmeticSubmoduleMatrix_87
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aevalIdentity_87]
    rfl
  refine ⟨(polynomialMvPolynomial_26 q).length, AdjoinRootPolynomialCarrier 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, wittVectorSubfield_7 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (polynomialMvPolynomial_7 q i)),
    fun i => ⟨hptImpl i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [subfieldIdentity_15]; exact injectiveSubfield_2 𝓜 c n hn i
  · refine (polynomialLeNatDegree G hG _).trans ?_
    have hsym := optionEquivLeftLeAdd q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [circleMapInProof_6, polynomialMvPolynomial_12, Polynomial.coeff_map]
        exact (mvPolynomialLeTotalDegree_2 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (polynomialMvPolynomial_32 q i) ≠ 0 := fun h =>
      (monicInProof_5 hq i).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (polynomialMvPolynomial_7 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monicInProof_5 hq k).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← mulEqQ hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hvalImpl]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hAevalConditionIdentity_2 i) (hptImpl i).1 (hptImpl i).2.1 (hptImpl i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, wittVectorEqLevelMap, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← mulEqQ hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hFrameIdentity_4 i, levelMapEqZero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [polynomialMvPolynomial_7, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hFrameIdentity_4 j]
      exact levelMapEqZero 𝓜 c n hn j
  · intro Ω' _ _ T' carrierInProof v' h hinj
    have hAevalConditionIdentity : AevalCondition_2 I (wittVector_42 c Ω') :=
      mvPolynomialAeval_2 (WittVector.map (algebraMap (PrimeFieldClosure p) Ω')) hc
    obtain ⟨matrixCarrier_5, v'', h'', hVH, hv''⟩ := pderivEqAeval 𝓜 hM hc hn h
    let μ : FractionRingCarrier (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (ArithmeticCarrier_8 (PrimeFieldClosure p) s n) (FractionRingCarrier (PrimeFieldClosure p) s n) x) =
        ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T').comp (depthInProof_2 (PrimeFieldClosure p) s n hn) = levelMapImpl T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, depthInProof_2, rename_X, levelMapImpl, aeval_X, ev]
        exact aeval_X _ _
    have hPolynomialGtAlgebraMap : (q.map (levelMapImpl T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω')).eval (carrierInProof.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (wittVectorEqLevelMap c T' carrierInProof 𝓜.W).symm
    rw [← prodEqQ hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hPolynomialGtAlgebraMap
    obtain ⟨i, -, hi⟩ := hPolynomialGtAlgebraMap
    have hcomp : (μ : FractionRingCarrier (PrimeFieldClosure p) s n →+* Ω').comp (mvPolynomialInProof_219 (PrimeFieldClosure p) s n hn) =
        (levelMapImpl T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have oneLeExpExp : Polynomial.eval₂ (μ : FractionRingCarrier (PrimeFieldClosure p) s n →+* Ω') (carrierInProof.coeff 0)
        (polynomialInProof_17 (PrimeFieldClosure p) s n q hn i) = 0 := by
      rw [polynomialInProof_17, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (polynomialInProof_17 (PrimeFieldClosure p) s n q hn i) μ (carrierInProof.coeff 0) oneLeExpExp
    have hSubfieldIdentity_17 : ∀ x, χ (subfieldInProof_82 𝓜 c n hn i x) = ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of oneLeExpExp
    have hAdjoinRootEqCoeff : χ (AdjoinRoot.root _) = carrierInProof.coeff 0 := AdjoinRoot.lift_root oneLeExpExp
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω') ∘
        wittVector_42 c (AdjoinRootPolynomialCarrier 𝓜 c n hn i) = wittVector_42 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω') ∘ wittVectorSubfield_7 𝓜 c n hn i =
        wittVectorCoeff_2 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, wittVectorSubfield_7, wittVectorCoeff_2]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, hSubfieldIdentity_17, ev]
        exact aeval_X _ _
      · simp [hk]
    have hpushImpl := isPoint 𝓜 (WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω')) (hptImpl i)
    rw [hP, hT] at hpushImpl
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) Ω').injective p
    have hWittVectorIdentity_11 : WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω') (Θ i) = matrixCarrier_5 := by
      refine bEqA (𝓜.W.map (derivationInProof_2 (wittVector_42 c Ω') (wittVectorCoeff_2 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hpushImpl.2.1
      · rw [WittVector.map_coeff, hFrameIdentity_4 i, hVH]
        exact hAdjoinRootEqCoeff.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hAevalConditionIdentity h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hveq : WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hWittVectorIdentity_11]
      exact hpushImpl.2.2 f
    rw [← hv'' f j hj, ← hveq, WittVector.map_coeff]
    rfl

end Arithmetic.V.GrowthSteps
