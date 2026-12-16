import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition4
import P.ResidueGeometry.FibreBounds.WittVectorGt
import P.ResidueGeometry.FibreBounds.AevalEqAlgebraMap
import P.ResidueGeometry.FibreBounds.SimpAll

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.SubmoduleZModCondition_23

variable {p : ℕ} [Fact p.Prime]

theorem actBound {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Λ : BinaryForms.Frobenius (PrimeFieldClosure p)} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)
    (c : BinaryForms.submonoidEnd Λ M) : (c.hom φ (hφ Unit)).matrixInProof_16 ≤ c.matrixInProof_16 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [BinaryForms.submonoidEnd.hom, L2Filtration.stepIdentity_2]
    exact BinaryForms.submonoidEnd_2.genSubmonoidEndLe _ _ _

theorem wittVectorIdentity_94 (k : ℕ) (u : PrimeFieldClosure p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem wittVectorIdentity_92 (k : ℕ) (t : PrimeFieldClosure p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (subfieldInProof_7 k t)) = WittVector.teichmuller p t := by
  rw [wittVectorIdentity_94, subfieldInProof_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem yIdentity_6 (lim : PrimeSubfieldCondition_2) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {x y : M.F} (h : AtTopCondition_2 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using CondSuccCondition.reflImpl x le_rfl⟩ h

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.SubmoduleZModCondition_23

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open SubmoduleZModCondition_23 OmegaMulInvOfUnitTheory OmegaSpanSingletonSmulEqTheory AndCongrRightIffToNatFalseTheory

open Classical in
theorem limRule_4 : SubmoduleZModCondition_23 := by
  intro lim fixedFieldMemIcc p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hZImpl
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (submoduleZMod_81 Z α γ) (submoduleZModGt_10 hZImpl hαγ)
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
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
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
  have coeffEqEval : isHomogeneousInProof (b.logLeNatAbs ()) (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) = ξ Z 1 (arithmeticAllDegreesForm_8 α γ j) := by
    rw [fibre, submoduleEqZero_3]
  have existsToHomUnitsRange : radius (OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X) = radius (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) := by
    rw [← coeffEqEval, isHomogeneousInProof, distEqEq, ← OmegaSpanSingletonSmulEqTheory.starIdentity_7, BinaryForms.submonoidEnd.matrixIdentityMatrixEq]
  have hMatrixIdentity_32 : ∀ x y : (b.Ω ()).F, conePairing x y = conePairing (isHomogeneousInProof (b.logLeNatAbs ()) x) (isHomogeneousInProof (b.logLeNatAbs ()) y) := fun x y =>
    (FiniteMassSubmoduleSystem.matrixIdentity_43 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := matrixIdentity_266 (j := j) fr hZImpl hαγ
  have hsum : conePairing (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      conePairing (X.nlImpl 0).totalDegreeIffEval (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) ≤ κ := by
    have topInProof : conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) (X.nlImpl 0).up + conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) (X.nlImpl 0).totalDegreeIffEval ≤ 0 := by
      have := matrixBound (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) (X.nlImpl 0).up (X.nlImpl 0).totalDegreeIffEval
      rwa [(X.nlImpl 0).topInProof, matrixEqZero] at this
    rw [matrixIdentity (X.nlImpl 0).totalDegreeIffEval, hMatrixIdentity_32, SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2, isHomogeneousEqSingle b fr hZImpl, coeffEqEval, g₁]
    rw [matrixIdentity, hMatrixIdentity_32 (X.nlImpl 0).up, SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2, isHomogeneousEqSingle b fr hZImpl, aevalIdentityIdentity_35, isHomogeneousIdentity_6 b fr hZImpl, g₂] at topInProof
    rw [aevalIdentityIdentity_35]
    linarith
  have hgen : ∃ a c : PrimeFieldClosure p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ radius (OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X) ^ 2 - conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (a : PrimeFieldClosure p)) (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (c : PrimeFieldClosure p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeFieldClosure p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (PrimeFieldClosure p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [hMatrixIdentity_32, fibre, fibre, matrixEqMul_33 fr hZImpl hαγ (Ne.symm hc.2.2), existsToHomUnitsRange, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := OmegaSpanSingletonSmulEqTheory.subfieldBound X (aevalIdentityIdentity_35 X) hsum hgen
  have hCastSuccIdentity := actBound (b.φ ()) (b.logLeNatAbs ()) (OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X)
  refine ⟨(OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X).hom (b.φ ()) (b.logLeNatAbs () Unit), ne_top_of_le_ne_top fin hCastSuccIdentity, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [subIdentity_57 hαγ]
    exact (ENNReal.toReal_mono fin hCastSuccIdentity).trans dg
  · have hf : ((OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X).hom (b.φ ()) (b.logLeNatAbs () Unit)).ringHomBound (t : OnePoint (PrimeFieldClosure p)) =
        ξ Z (matrixInProof_163 α γ t' 1) (arithmeticAllDegreesForm_8 α γ j) := by
      rw [BinaryForms.submonoidEnd.appIdentity_5, OmegaSpanSingletonSmulEqTheory.starIdentity_7, ← isHomogeneousInProof, fibre, wittVectorIdentity_47 fr hZImpl hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : radius (OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X) ^ 2 ≤
        ((OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X).hom (b.φ ()) (b.logLeNatAbs () Unit)).isIntegralToSubring t (((OmegaSpanSingletonSmulEqTheory.aevalEqAlgebraMap X).hom (b.φ ()) (b.logLeNatAbs () Unit)).ringHomBound t) := by
      rw [BinaryForms.submonoidEnd.appIdentity_5, BinaryForms.submonoidEnd.monotoneZeroLeOneEq]
      exact con t
    rw [hf, existsToHomUnitsRange] at key
    exact key

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
