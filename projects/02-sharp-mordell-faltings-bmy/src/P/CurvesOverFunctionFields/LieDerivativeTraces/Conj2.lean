import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace AddHomCoeMkTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def conj (j : F ≃+* F) (a : Derivation ℤ F F) : Derivation ℤ F F :=
  Derivation.mk'
    { toFun := fun f => j (a (j.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by simp only [map_zsmul, RingHom.id_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

theorem conjIdentity_3 (j : F ≃+* F) (a : Derivation ℤ F F) (f : F) : conj j a f = j (a (j.symm f)) := rfl

def derivationInProof_76 (j : CommAlgebraMapNeTopData k F F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk'
    { toFun := fun f => j.σ (D (j.σ.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
        simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, j.comm, RingEquiv.apply_symm_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

variable [IrreducibleSubmoduleCondition k F]

theorem injectiveIdentityIff (hT : PlaceInjectiveIdentityCondition) (j : CommAlgebraMapNeTopData k F F) (P : PlaceImpl k F) (n : ℤ) (f : F) :
    (P.injectiveIdentity_2 j).oneLeFinrank n (j.σ f) ↔ P.oneLeFinrank n f := by
  unfold PlaceImpl.oneLeFinrank
  rw [(hT k F F j P f).1, map_eq_zero_iff _ j.σ.injective]

theorem injectiveIdentityIdentity_4 (hT : PlaceInjectiveIdentityCondition) (j : CommAlgebraMapNeTopData k F F) (P : PlaceImpl k F) (z f : F) (m : ℕ) :
    (P.injectiveIdentity_2 j).polynomialMvPolynomial_17 (j.σ z) (j.σ f) m = j.σ (P.polynomialMvPolynomial_17 z f m) := by
  induction m with
  | zero => simp only [PlaceImpl.polynomialMvPolynomial_17, map_mul, map_zpow₀, (hT k F F j P f).1]
  | succ m ih =>
    simp only [PlaceImpl.polynomialMvPolynomial_17, ih, map_div₀, map_sub, j.comm, (hT k F F j P _).2]

theorem injectiveIdentityIdentity_7 (hT : PlaceInjectiveIdentityCondition) (j : CommAlgebraMapNeTopData k F F) (P : PlaceImpl k F) (z f : F) (i : ℤ) :
    (P.injectiveIdentity_2 j).aevalEqZero_4 (j.σ z) i (j.σ f) = j.τ (P.aevalEqZero_4 z i f) := by
  unfold PlaceImpl.aevalEqZero_4
  rw [(hT k F F j P f).1]
  split_ifs
  · simp
  · rw [injectiveIdentityIdentity_4 hT, (hT k F F j P _).2]

end AddHomCoeMkTheory

open AddHomCoeMkTheory

theorem hpreimageSubConj : DerivationConditionEndCondition := by
  intro hC _ hL hS k F _ _ _ _ X j d d' a hdd ha
  have hT := hC.ratFunc_12
  have hpreimageSub := hC.ratFunc_3
  obtain ⟨⟨D, N, hP⟩, hordImpl⟩ := hL k F X d a ha
  set a' := conj j.σ a with updateInProof_22
  have ha' : RedAlgebraMapMapAlgebraMapOnFunData d' a' := fun c => by
    have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
    rw [updateInProof_22, conjIdentity_3, hs, ha, j.comm, ← hdd, RingEquiv.apply_symm_apply]
  have hDj : X.D (j.σ X.x) ≠ 0 ∧ ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := by
    have h1 : derivationInProof_76 j X.D (j.σ X.x) = 1 := by
      simp [derivationInProof_76, X.hD]
    have h2 := hC.derivationCondition k F (derivationInProof_76 j X.D) X.D (j.σ X.x) h1
    have h3 : ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := fun w => by
      conv_lhs => rw [h2]
      simp [derivationInProof_76]
    refine ⟨fun h0 => ?_, h3⟩
    have := congrArg (fun D : Derivation k F F => D X.x) h2
    simp [h0, X.hD] at this
  obtain ⟨hD0, hDw⟩ := hDj
  set D' := D.image (PlaceImpl.injectiveIdentity_2 j) with imagePlace_2
  set z' : PlaceImpl k F → F := fun P' => j.σ (P'.injectiveIdentity_2 j.symm).aevalIff_4 with hSubmoduleMatrixIdentity_3
  have hinj : Set.InjOn (PlaceImpl.injectiveIdentity_2 j) (D : Set (PlaceImpl k F)) :=
    fun P _ Q _ h => (PlaceImpl.bijectivePlace j).1 h
  have hP' : ValuationConditionCondition a' D' z' N := by
    refine ⟨fun P' commInProof => ?_, fun P' commInProof => ?_⟩
    · obtain ⟨P, hdInProof, rfl⟩ := Finset.mem_image.mp commInProof
      simp only [hSubmoduleMatrixIdentity_3, PlaceImpl.injectiveIdentityEqP, updateInProof_22, conjIdentity_3, RingEquiv.symm_apply_apply]
      refine ⟨?_, (injectiveIdentityIff hT j P _ _).2 (hP.1 P hdInProof).2⟩
      rw [(hT k F F j P _).1]
      exact (hP.1 P hdInProof).1
    · set P₀ := P'.injectiveIdentity_2 j.symm with hP₀
      have hMemImageIdentity : P₀ ∉ D := fun h => commInProof (Finset.mem_image.mpr ⟨P₀, h, PlaceImpl.injectiveIdentityEqQ j P'⟩)
      have hw : P₀.valuationIdentity (j.σ.symm P'.aevalIff_4) = 1 := by
        rw [hP₀]
        exact (hT k F F j.symm P' P'.aevalIff_4).1.trans (P'.evalIdentity_6 hpreimageSub)
      have hw0 : P₀.oneLeFinrank 0 (j.σ.symm P'.aevalIff_4) := Or.inr (by rw [hw]; norm_num)
      have hA := ((hordImpl P₀ P₀.aevalIff_4 (P₀.evalIdentity_6 hpreimageSub)).2.1 (hP.2 P₀ hMemImageIdentity) _).1 hw0
      have h := (injectiveIdentityIff hT j P₀ 0 _).2 hA
      rw [hP₀, PlaceImpl.injectiveIdentityEqQ] at h
      exact h
  refine ⟨a', ha', fun q hq hq' => ?_⟩
  rw [hS k F X d' a' D' z' N ha' hP' _ hq', hS k F X d a D (fun P => P.aevalIff_4) N ha hP q hq, map_sum,
    imagePlace_2, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [hSubmoduleMatrixIdentity_3, PlaceImpl.injectiveIdentityEqP, updateInProof_22, conjIdentity_3, RingEquiv.symm_apply_apply]
  rw [hDw P.aevalIff_4, ← injectiveIdentityIdentity_7 hT j P]
  congr 1
  rw [map_mul, map_div₀, map_pow, mul_pow, mul_comm (X.D (j.σ X.x) ^ 2) (j.σ (X.D P.aevalIff_4) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hD0)]

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
