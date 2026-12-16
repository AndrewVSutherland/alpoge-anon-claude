import P.ResidueGeometry.ModuleRealizations.SubmoduleZModCondition3
import P.ResidueGeometry.ModuleRealizations.AevalEqAlgebraMap
import P.ResidueGeometry.ModuleRealizations.SimpAll
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition
import P.ResidueGeometry.ModuleRealizations.ExtIff

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.SubmoduleZModCondition_23

variable {p : ℕ} [Fact p.Prime]

theorem actBound {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Λ : BinaryForms.Frobenius (PrimeFieldClosure p)} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)
    (c : BinaryForms.submonoidEnd Λ M) : (c.hom φ (hφ Unit)).matrixInProof_16 ≤ c.matrixInProof_16 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [BinaryForms.submonoidEnd.hom, L2Filtration.stepIdentity_2]
    exact BinaryForms.submonoidEnd_2.genSubmonoidEndLe _ _ _

theorem wittVectorIdentity_94 (k : ℕ) (u : PrimeFieldClosure p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem wittVectorIdentity_92 (k : ℕ) (t : PrimeFieldClosure p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (subfieldInProof_7 k t)) =
        WittVector.teichmuller p t := by
  rw [wittVectorIdentity_94, subfieldInProof_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem yIdentity_6 (lim : PrimeSubfieldCondition_2) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {x y : M.F}
    (h : AtTopCondition_2 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using CondSuccCondition.reflImpl x le_rfl⟩ h

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.SubmoduleZModCondition_23

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open SubmoduleZModCondition_23 OmegaMulInvOfUnitTheory OmegaSpanSingletonSmulEqTheory AndCongrRightIffToNatFalseTheory

open Classical in
theorem limRule_4 : SubmoduleZModCondition_23 := by
  intro lim fixedFieldMemIcc p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hZImpl
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (submoduleZMod_81 Z α γ)
      (submoduleZModGt_10 hZImpl hαγ)
  set X := b.X ()
  have hX : SubmoduleSubfieldSubfieldCondition_2 X := fixedFieldMemIcc p _ _ _ X hp
  have cardLeMinpoly : ((X.finsuppEqAdd 0).map (b.logLeNatAbs ())).up = isHomogeneousInProof (b.logLeNatAbs ()) (X.ζ (aevalIdentity_2 (basisVec 0))) := by
    simp [MatrixZModCondition.map, SubfieldActSubgroupZModModulesData.algebraMapEqFinrank, PrimePowerModules.isHomogeneousMemAlgebraMap]
  have fibre : ∀ t : PrimeFieldClosure p, isHomogeneousInProof (b.logLeNatAbs ()) (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (t : OnePoint (PrimeFieldClosure p))) =
      ξ Z (matrixInProof_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) := by
    intro t
    rw [submoduleZModIdentity_13 fr hZImpl hαγ, ← isHomogeneousIdentity_5 b fr hZImpl]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : isHomogeneousInProof (b.logLeNatAbs ()) (X.ζ (aevalIdentity_2 (basisVec 0))) =
          ξ (submoduleZMod_81 Z α γ) (matrixInProof_177 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine yIdentity_6 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
        rwa [oneIdentity_35, map_one, one_smul, cardLeMinpoly] at this
      rw [subfieldEqAevalIdentity, isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity, ← isHomogeneousInProof, ← isHomogeneousInProof, h0]
    · obtain ⟨c₁, hc₁⟩ := wittVectorGt_4 X hp hX (Units.mk0 t ht)
      refine (yIdentity_6 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (wittVectorIdentity_92 (D + j) t)).symm.box (CondSuccCondition.reflImpl (isHomogeneousInProof (b.logLeNatAbs ())
        ((b.X ()).ζ (aevalIdentity_2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • basisVec 1)))) le_rfl)
      have e₁ := (isHomogeneousIff (b.logLeNatAbs ())).2 h₁
      rw [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity, ← isHomogeneousInProof, ← isHomogeneousInProof, isHomogeneousIdentity_4, ← cardLeMinpoly] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have submoduleEqZero_3 : matrixInProof_163 α γ (WittVector.teichmuller p (0 : PrimeFieldClosure p)) (1 : Matrix A A (WittVectorSubfieldCarrier p)) = 1 := by
    ext x l
    simp [matrixInProof_163, matrixInProof_83, WittVector.teichmuller_zero]
  have coeffEqEval : isHomogeneousInProof (b.logLeNatAbs ()) (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) =
      ξ Z 1 (arithmeticAllDegreesForm_8 α γ j) := by
    rw [fibre, submoduleEqZero_3]
  have existsToHomUnitsRange : radius (OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X) = radius (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) := by
    rw [← coeffEqEval, isHomogeneousInProof, distEqEq, ← OmegaSpanSingletonSmulEqTheory.starIdentity_7, BinaryForms.submonoidEnd.matrixIdentityMatrixEq]
  have hMatrixIdentity_32 : ∀ x y : (b.Ω ()).F, conePairing x y = conePairing (isHomogeneousInProof (b.logLeNatAbs ()) x) (isHomogeneousInProof (b.logLeNatAbs ()) y) := fun x y =>
    (FiniteMassSubmoduleSystem.matrixIdentity_43 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := matrixIdentity_266 (j := j) fr hZImpl hαγ
  have hsum : conePairing (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      conePairing (X.nlImpl 0).totalDegreeIffEval (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) ≤ κ := by
    have topInProof : conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) (X.nlImpl 0).up + conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞)
        (X.nlImpl 0).totalDegreeIffEval ≤ 0 := by
      have := matrixBound (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) (X.nlImpl 0).up (X.nlImpl 0).totalDegreeIffEval
      rwa [(X.nlImpl 0).topInProof, matrixEqZero] at this
    rw [matrixIdentity (X.nlImpl 0).totalDegreeIffEval, hMatrixIdentity_32, SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2, isHomogeneousEqSingle b fr hZImpl, coeffEqEval, g₁]
    rw [matrixIdentity, hMatrixIdentity_32 (X.nlImpl 0).up, SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2, isHomogeneousEqSingle b fr hZImpl, aevalIdentityIdentity_35, isHomogeneousIdentity_6 b fr hZImpl,
        g₂] at topInProof
    rw [aevalIdentityIdentity_35]
    linarith
  have hgen : ∃ a c : PrimeFieldClosure p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ radius (OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X) ^ 2 - conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (a : PrimeFieldClosure p))
          (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (c : PrimeFieldClosure p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeFieldClosure p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (PrimeFieldClosure p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [hMatrixIdentity_32, fibre, fibre, matrixEqMul_33 fr hZImpl hαγ (Ne.symm hc.2.2), existsToHomUnitsRange, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := OmegaSpanSingletonSmulEqTheory.subfieldBound X (aevalIdentityIdentity_35 X) hsum hgen
  have hCastSuccIdentity := actBound (b.φ ()) (b.logLeNatAbs ()) (OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X)
  refine ⟨(OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X).hom (b.φ ()) (b.logLeNatAbs () Unit), ne_top_of_le_ne_top fin hCastSuccIdentity, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [subIdentity_57 hαγ]
    exact (ENNReal.toReal_mono fin hCastSuccIdentity).trans dg
  · have hf : ((OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X).hom (b.φ ()) (b.logLeNatAbs () Unit)).ringHomBound (t : OnePoint (PrimeFieldClosure p)) =
        ξ Z (matrixInProof_163 α γ t' 1) (arithmeticAllDegreesForm_8 α γ j) := by
      rw [BinaryForms.submonoidEnd.appIdentity_5, OmegaSpanSingletonSmulEqTheory.starIdentity_7, ← isHomogeneousInProof, fibre,
          wittVectorIdentity_47 fr hZImpl hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : radius (OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X) ^ 2 ≤
        ((OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X).hom (b.φ ()) (b.logLeNatAbs () Unit)).isIntegralToSubring t
            (((OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X).hom (b.φ ()) (b.logLeNatAbs () Unit)).ringHomBound t) := by
      rw [BinaryForms.submonoidEnd.appIdentity_5, BinaryForms.submonoidEnd.monotoneZeroLeOneEq]
      exact con t
    rw [hf, existsToHomUnitsRange] at key
    exact key

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace ArithmeticAllDegreesFormCondition_67

variable {n : ℕ} {σ B : Type}

theorem subMembershipIdentity_13 (a : Fin n → ℝ≥0) (i : Fin n) : subMembership a i = a i + subMembership a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvImpl : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMembership, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem subMembershipEqZero_2 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : subMembership a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def subMembershipTop (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  subMembership (fun j => a (top β, j)) l - subMembership (fun j => a (bot β, j)) l

def addEqMin [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem topIdentity_44 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (top β, i) = subMembershipTop top bot a β i := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [arithmeticAllDegreesForm_8]
  · rintro ⟨β', j⟩ _ hNeInProof
    simp only [arithmeticAllDegreesForm_8]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hNeInProof (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem topIdentity_53 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (bot β, i) = subMembershipTop top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have htermImpl : ∀ x : B × Fin n, subMembershipTop top bot a x.1 x.2 * arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then subMembershipTop top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [arithmeticAllDegreesForm_8]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [htermImpl]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hNeInProof
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hNeInProof (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, subMembershipTop, subMembershipEqZero_2 _ (by omega), subMembershipEqZero_2 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem topEqZero_6 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : addEqMin top bot a (r, i) = 0 := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [arithmeticAllDegreesForm_8]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem completionIdentityLeSize {x y : Fin n → ℝ≥0} (hI : SubMembershipCondition x y) (i : Fin n) :
    subMembership x i - subMembership y i ≤ x i ∧ x i - (subMembership x i - subMembership y i) = subMembership y i - subMembership x ((i : ℕ) + 1) ∧
    subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1) ≤ y i ∧
    y i - (subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1)) = subMembership y i - subMembership x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h1Impl, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := subMembershipIdentity_13 x i
  have hy := subMembershipIdentity_13 y i
  have r1 : ((subMembership x i - subMembership y i : ℝ≥0) : ℝ) = subMembership x i - subMembership y i := NNReal.coe_sub h1
  have r2 : ((subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1) :=
    NNReal.coe_sub h1Impl
  have addBound : ((subMembership y i - subMembership x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = subMembership y i - subMembership x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (subMembership x i : ℝ) = x i + subMembership x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (subMembership y i : ℝ) = y i + subMembership y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h3Impl : (subMembership x ((i : ℕ) + 1) : ℝ) ≤ subMembership y i := NNReal.coe_le_coe.mpr h3
  have hSubMembershipEqNNReal : (subMembership y ((i : ℕ) + 1) : ℝ) ≤ subMembership x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h1Impl
  have l1 : subMembership x i - subMembership y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have expLeNorm : subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, expLeNorm, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, addBound]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub expLeNorm, r2, addBound]; linarith

theorem topLeA (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMembershipCondition (fun i => a (top β, i)) fun i => a (bot β, i)) : addEqMin top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [topIdentity_44 top bot hinj]
      exact (completionIdentityLeSize (hI β) i).1
    · rw [topIdentity_53 top bot hinj]
      exact (completionIdentityLeSize (hI β) i).2.2.1
  · push Not at h
    rw [topEqZero_6 top bot a r h]
    simp

theorem topIdentity_45 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMembershipCondition (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - addEqMin top bot a) (top β, i) = (a - addEqMin top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, topIdentity_44 top bot hinj, topIdentity_53 top bot hinj]
  exact (completionIdentityLeSize (hI β) i).2.1.trans (completionIdentityLeSize (hI β) i).2.2.2.symm

end ArithmeticAllDegreesFormCondition_67

open ArithmeticAllDegreesFormCondition_67

theorem topBot_15 : ArithmeticAllDegreesFormCondition_67 := by
  intro botInProof_4 hFW shiftInProof_6 iSupConstZero_3 hOW aevalSubalgebraCoe_3 dvdTrans_2 hCoeffInProof_12 hNlt p _ _ W n ζ ξ κ hn hp2 hEx htraceInProof hTr hSubMemIdeal hAMembership
  refine botInProof_4 p W n ξ κ ζ hSubMemIdeal (hFW p W n ξ κ ζ hSubMemIdeal ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have honeImpl : ∀ x : B × Fin n, ∃ c, SubmoduleZModMatrixBotData ξ κ Z w top bot N s a
      (subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hNeInProof : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := dvdTrans_2 hNlt p W n ζ ξ κ hn hp2 hEx htraceInProof hTr hSubMemIdeal
      (aevalSubalgebraCoe_3 hNlt hCoeffInProof_12 p W n ζ ξ κ hn hp2 hEx htraceInProof hTr hSubMemIdeal hAMembership) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : ResidueGeometry.PrimeFieldClosure p))
          (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResidueGeometry.PrimeFieldClosure p)))
      hNeInProof hU hF
    exact ⟨_, hOW p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using honeImpl
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, SubmoduleZModMatrixBotData ξ κ Z w top bot N s a
      (∑ x ∈ S, subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2 +
          (a - addEqMin top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, iSupConstZero_3 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ hU hF hinj
          (topIdentity_45 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, shiftInProof_6 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← addEqMin, add_tsub_cancel_of_le (topLeA top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_62

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem matrixInProof_297 {A : Type} (t : WittVectorSubfieldCarrier p) {w : Matrix Bool A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) :
    OrthonormalCondition (matrixInProof_190 t w) := by
  unfold OrthonormalCondition at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixInProof_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixInProof_190, matrixInProof_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have bindEqAdd := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := bindEqAdd false
  have h1 := bindEqAdd true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem subMembershipIdentity_24 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMembership (fun i => arithmeticAllDegreesForm_4 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold subMembership arithmeticAllDegreesForm_4
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem subMembershipEqAdd_3 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMembership (fun i => arithmeticAllDegreesForm_4 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold subMembership arithmeticAllDegreesForm_4
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hNeInProof : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hNeInProof]

theorem falseEqTrueGt {n : ℕ} (j : Fin n) :
    SubMembershipCondition (fun i => arithmeticAllDegreesForm_4 j (false, i)) fun i => arithmeticAllDegreesForm_4 j (true, i) := by
  intro l
  rw [subMembershipIdentity_24, subMembershipIdentity_24, subMembershipEqAdd_3]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem subIdentity_169 {n : ℕ} (j : Fin n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ
        (fun i => arithmeticAllDegreesForm_4 j (true, i)) = κ := by
  have hX : Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithmeticAllDegreesForm_4
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (true, i)) = (j : ℕ) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithmeticAllDegreesForm_4
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hNeInProof : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hNeInProof]
  rw [hX, hY]; ring

theorem gramHwEq {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
    {ξ : SubmoduleZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    {w w' : Matrix Bool A (WittVectorSubfieldCarrier p)} (j : Fin n) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w)
    (hw' : OrthonormalCondition w') :
    radius (ξ Z w (arithmeticAllDegreesForm_4 j)) = radius (ξ Z w' (arithmeticAllDegreesForm_4 j)) := by
  have h := hR.gram Z w (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j) hZImpl hw
  have h' := hR.gram Z w' (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j) hZImpl hw'
  rw [ZeroSmulMetricSpaceTheory.matrixEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSmulMetricSpaceTheory.valueNonneg _) (ZeroSmulMetricSpaceTheory.valueNonneg _) two_ne_zero).1 h

theorem distEqMul_4 {X : Type*} [MetricSpace X] [RadialMetricAction X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RadialMetricAction.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RadialMetricAction.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end PrimeNeZeroCondition_62

open PrimeNeZeroCondition_62 in
theorem injInjective_3 : PrimeNeZeroCondition_62 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hZImpl hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (arithmeticAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j)) s hZImpl hw inj
    (fun _ => falseEqTrueGt j) hN hs
  have dualInProof_3 : ∀ t : WittVectorSubfieldCarrier p, radius (ξ Z (matrixInProof_190 t w) (arithmeticAllDegreesForm_4 j)) =
      radius (ξ Z w (arithmeticAllDegreesForm_4 j)) :=
    fun t => gramHwEq hR Z j hZImpl (matrixInProof_297 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, subIdentity_169]
  change _ = ∑ v, radius (ξ Z w (arithmeticAllDegreesForm_4 j)) * (radius (ξ Z w (arithmeticAllDegreesForm_4 j)) -
    dist (c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
        (ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))) - κ
  simp only [distEqMul_4 (hc _), dualInProof_3, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

end

end
