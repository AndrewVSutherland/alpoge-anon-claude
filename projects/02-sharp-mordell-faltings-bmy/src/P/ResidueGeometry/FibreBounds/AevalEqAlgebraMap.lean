import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition4
import P.ResidueGeometry.FibreBounds.RelIndexIdentity

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.OmegaSpanSingletonSmulEqTheory

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

abbrev aevalEqAlgebraMap : ResidueGeometry.MonotoneCharZeroCondition p Ω :=
  submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)

theorem starIdentity_7 (s : OnePoint (PrimeFieldClosure p)) : (aevalEqAlgebraMap X).ringHomBound s = ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 s := submoduleIdentity_2 p _ _ s

private theorem cardIdentity_85 : (onePointZMod_3 p).card = 3 := by
  classical
  simp [onePointZMod_3]

private theorem sumEqIdealInclusion (f : OnePoint (PrimeFieldClosure p) → ℝ) :
    ∑ v ∈ onePointZMod_3 p, f v = f ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) + f ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) + f ∞ := by
  classical
  simp [onePointZMod_3, Finset.sum_insert, add_assoc]

theorem powLeSubfield (t : PrimeFieldClosure p) (ht0Impl : t ≠ 0) (ht1Impl : t ≠ 1) :
    radius (aevalEqAlgebraMap X) ^ 2 ≤ (aevalEqAlgebraMap X).isIntegralToSubring (t : PrimeFieldClosure p) ((aevalEqAlgebraMap X).ringHomBound (t : PrimeFieldClosure p)) := by
  have hs : ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ∉ onePointZMod_3 p := by simp [onePointZMod_3, ht0Impl, ht1Impl]
  have := matrixBound_19 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval) (by rw [cardIdentity_85]; norm_num)
    hs 1 (by rw [cardIdentity_85]; norm_num) one_ne_zero (aevalEqAlgebraMap X)
  rw [matrixEqPow, NNReal.coe_one, div_one, inv_one, one_smul, ← submoduleIdentity_2] at this
  exact this


private theorem subfieldEqPow :
    (aevalEqAlgebraMap X).isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.nlImpl 0).up + (aevalEqAlgebraMap X).isIntegralToSubring ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
        (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) + (aevalEqAlgebraMap X).isIntegralToSubring ∞ (X.nlImpl 0).totalDegreeIffEval - (aevalEqAlgebraMap X).ringHomEqSupport = radius (aevalEqAlgebraMap X) ^ 2 := by
  have H := (submoduleInProof_52 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)).eq
  rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition, sumEqIdealInclusion, ValNegFgSpanSingletonTheory.subfieldEqA, ValNegFgSpanSingletonTheory.subfieldEqB, ValNegFgSpanSingletonTheory.onePointEqC] at H
  exact H

private theorem subfieldLePow :
    (aevalEqAlgebraMap X).isIntegralToSubring ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) ≤ radius (aevalEqAlgebraMap X) ^ 2 := by
  have h := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1)
  have fib : (aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1 := by
    rw [starIdentity_7]; exact ValNegFgSpanSingletonTheory.polynomialIdentity_27 X zero_ne_one
  have n := BinaryForms.submonoidEnd.matrixIdentityMatrixEq (aevalEqAlgebraMap X) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  rw [fib] at h n
  rwa [matrixEqPow, n] at h

theorem supportMonomialMatrixBoundLe (hsum : conePairing (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      conePairing (X.nlImpl 0).totalDegreeIffEval (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) ≤ κ) : (aevalEqAlgebraMap X).ringHomEqSupport ≤ κ := by
  have e := subfieldEqPow X
  have h0 := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.nlImpl 0).up
  have hinf := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ∞ (X.nlImpl 0).totalDegreeIffEval
  rw [starIdentity_7] at h0 hinf
  linarith [subfieldLePow X]

theorem finPolynomialLe (hgen : ∃ a b : PrimeFieldClosure p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (aevalEqAlgebraMap X) ^ 2 - conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (a : PrimeFieldClosure p)) (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (b : PrimeFieldClosure p))) :
    κ ≤ (aevalEqAlgebraMap X).ringHomEqSupport := by
  obtain ⟨a, b, hab, ha0, ha1Impl, hb0Impl, hb1, hk⟩ := hgen
  have fin : (aevalEqAlgebraMap X).MatrixSubmonoidEndCondition :=
    (submoduleInProof_52 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)).fin
  rw [← starIdentity_7, ← starIdentity_7] at hk
  have matrixInProof_26 := addLeMatrix p (a := ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (b := ((b : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
    (by simpa using hab) ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p)) fin
  have caImpl := powLeSubfield X a ha0 ha1Impl
  have cbImpl := powLeSubfield X b hb0Impl hb1
  have box := BinaryForms.submonoidEnd.addBound_8 (aevalEqAlgebraMap X) ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) 0
    ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p) ⊞₂ (aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p))
  rw [BinaryForms.submonoidEnd.valueEqZero_29, zero_add, boxMidIdentityEq 0, boxEqTop] at box
  have hSupportMonomialIdentity_12 := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
    ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p) ⊞₂ (aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p))
  have self := ZeroSmulMetricSpaceTheory.matrixIdentity_31 ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p))
  have casesZero : radius ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p)) = radius (aevalEqAlgebraMap X) := BinaryForms.submonoidEnd.matrixIdentityMatrixEq _ _
  have c1 := matrixIdentity (aevalEqAlgebraMap X) (BinaryForms.submonoidEnd.coeffEqSupport (BinaryForms.Frobenius.ofPerfectRing (PrimeFieldClosure p) p)
    ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p) ⊞₂ (aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p)))
  have c2 := matrixIdentity ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p) ⊞₂ (aevalEqAlgebraMap X).ringHomBound (b : PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p))
  have hDivNeZeroDistinct_4 : radius ((aevalEqAlgebraMap X).ringHomBound (a : PrimeFieldClosure p)) ^ 2 = radius (aevalEqAlgebraMap X) ^ 2 := by rw [casesZero]
  linarith

theorem powLeSubfield_2 (hsum : conePairing (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      conePairing (X.nlImpl 0).totalDegreeIffEval (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) ≤ κ) (torsionPoints : κ ≤ (aevalEqAlgebraMap X).ringHomEqSupport) :
    radius (aevalEqAlgebraMap X) ^ 2 ≤
      (aevalEqAlgebraMap X).isIntegralToSubring ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
  have e := subfieldEqPow X
  have h0 := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.nlImpl 0).up
  have hinf := BinaryForms.submonoidEnd.matrixBound_3 (aevalEqAlgebraMap X) ∞ (X.nlImpl 0).totalDegreeIffEval
  rw [starIdentity_7] at h0 hinf
  rw [starIdentity_7, ValNegFgSpanSingletonTheory.polynomialIdentity_27 X zero_ne_one]
  linarith

open Classical in
private def matrixGeneralLinearGroup : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem onePointEqZMod_2 (t : PrimeFieldClosure p) : (matrixGeneralLinearGroup : GL (Fin 2) (PrimeFieldClosure p)) • ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    ((1 - t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [matrixGeneralLinearGroup, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem onePointEqZMod : (matrixGeneralLinearGroup : GL (Fin 2) (PrimeFieldClosure p)) • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by
  simp [matrixGeneralLinearGroup, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem algebraMapEqAct
    (hinf : X.a (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) • ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) :
    (aevalEqAlgebraMap X).algebraMapInProof_7 matrixGeneralLinearGroup =
      (aevalEqAlgebraMap X).hom (X.act.hom (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1)) (X.act.logLeNatAbs (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) Unit) := by
  refine BinaryForms.submonoidEnd.submonoidEndStepEq _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [BinaryForms.submonoidEnd.algebraMapEqAdd, onePointEqZMod, BinaryForms.submonoidEnd.appIdentity_5, starIdentity_7]; exact hinf.symm
  | coe t =>
    rw [BinaryForms.submonoidEnd.algebraMapEqAdd, onePointEqZMod_2, BinaryForms.submonoidEnd.appIdentity_5, starIdentity_7, starIdentity_7]
    exact (ValNegFgSpanSingletonTheory.subIdentity_77 X zero_ne_one t).symm

open Classical in
private theorem subfieldIdentity_33
    (hinf : X.a (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) • ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) :
    (aevalEqAlgebraMap X).isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) =
      (aevalEqAlgebraMap X).isIntegralToSubring ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
  have e := algebraMapEqAct X hinf
  have pairIdentity : (matrixGeneralLinearGroup (p := p)) • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [onePointEqZMod_2, sub_zero]
  have ms := (BinaryForms.submonoidEnd.matrixIdentity_137 (aevalEqAlgebraMap X) (aevalEqAlgebraMap X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
    ((aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (matrixGeneralLinearGroup (p := p))).2.2
  have fib : (aevalEqAlgebraMap X).ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      FiniteMassSubmoduleSystem.mapFiltration (X.act.hom (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1)) (X.act.logLeNatAbs (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) Unit)
        ((aevalEqAlgebraMap X).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
    rw [← BinaryForms.submonoidEnd.appIdentity_5, ← e, BinaryForms.submonoidEnd.algebraMapEqAdd, pairIdentity]
  rw [pairIdentity, e] at ms
  have key : BinaryForms.submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
      (FiniteMassSubmoduleSystem.mapFiltration (X.act.hom (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1)) (X.act.logLeNatAbs (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) Unit)
        ((aevalEqAlgebraMap X).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))))
      ((aevalEqAlgebraMap X).hom (X.act.hom (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1)) (X.act.logLeNatAbs (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) Unit)) =
      (aevalEqAlgebraMap X).isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((aevalEqAlgebraMap X).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) :=
    BinaryForms.submonoidEnd.monotoneZeroLeOneEq _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem aevalIdentityEqBot_3 : aevalIdentity_2 (basisVec 1 : VectorModPow p m) ⊓ aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : VectorModPow p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem aevalIdentityEqBot_4 : aevalIdentity_2 (basisVec 1 : VectorModPow p m) ⊓ aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • (basisVec 0 + basisVec 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : VectorModPow p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem aevalIdentityIdentity_72 : aevalIdentity_2 (basisVec 1 : VectorModPow p m) ⊔ aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • (basisVec 0 + basisVec 1)) =
    aevalIdentity_2 (basisVec 1 : VectorModPow p m) ⊔ aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • basisVec 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • basisVec 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • basisVec 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (basisVec 0 + basisVec 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem submoduleSubfieldInlEq
    (hinf : ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = X.ζ (aevalIdentity_2 (basisVec 1)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0))) :
    X.a (ValNegFgSpanSingletonTheory.subgroupZMod_26 p m 0 1) • ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ := by
  have fg := fun v : VectorModPow p m => (Or.inl (Submodule.fg_span_singleton v) : ModulesCondition (aevalIdentity_2 v))
  rw [hinf, subgroupInProof_17.boxIdentity, X.zModSubfieldEq _ (fg _), X.zModSubfieldEq _ (fg _), aevalIdentityIdentity_3, aevalIdentityIdentity_3, map_smul,
    ValNegFgSpanSingletonTheory.subgroupZModEqSubmoduleSubfield_2 zero_ne_one, ValNegFgSpanSingletonTheory.subgroupZModEqSubmoduleSubfield zero_ne_one]
  have neg : aevalIdentity_2 (-basisVec 1 : VectorModPow p m) = aevalIdentity_2 (basisVec 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (basisVec 1 : VectorModPow p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.bGt.mod _ _ (fg _) (fg _), X.bGt.mod _ _ (fg _) (fg _), aevalIdentityEqBot_3, aevalIdentityEqBot_4, aevalIdentityIdentity_72]

theorem subfieldBound
    (hinf : ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞ = X.ζ (aevalIdentity_2 (basisVec 1)) ⊞₂ X.ζ (aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) • basisVec 0)))
    (hsum : conePairing (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      conePairing (X.nlImpl 0).totalDegreeIffEval (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : PrimeFieldClosure p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (aevalEqAlgebraMap X) ^ 2 - conePairing (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (a : PrimeFieldClosure p)) (ValNegFgSpanSingletonTheory.wfDvdMonoidComap X 0 1 (b : PrimeFieldClosure p))) :
    (aevalEqAlgebraMap X).MatrixSubmonoidEndCondition ∧ (aevalEqAlgebraMap X).ringHomEqSupport ≤ κ ∧
      ∀ t : PrimeFieldClosure p, radius (aevalEqAlgebraMap X) ^ 2 ≤ (aevalEqAlgebraMap X).isIntegralToSubring (t : PrimeFieldClosure p) ((aevalEqAlgebraMap X).ringHomBound (t : PrimeFieldClosure p)) := by
  have torsionPoints := finPolynomialLe X hgen
  refine ⟨(submoduleInProof_52 p (onePointZMod_3 p) (onePointZMod_8 (X.nlImpl 0).up (ValNegFgSpanSingletonTheory.polynomialInProof_2 X 0 1 1) (X.nlImpl 0).totalDegreeIffEval)).fin,
    supportMonomialMatrixBoundLe X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [subfieldIdentity_33 X (submoduleSubfieldInlEq X hinf)]
    exact powLeSubfield_2 X hsum torsionPoints
  by_cases h1 : t = 1
  · subst h1
    exact powLeSubfield_2 X hsum torsionPoints
  exact powLeSubfield X t h0 h1

end Omega
end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds.OmegaSpanSingletonSmulEqTheory
