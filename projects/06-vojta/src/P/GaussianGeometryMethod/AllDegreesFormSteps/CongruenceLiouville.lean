import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 atomSupEq)

namespace StdOrderReductionHypothesesCondition

theorem evalIdentity_133 {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : submoduleInProof_6 α} (hx : x.ForAllDataInProof q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem isUnitInProof_11 {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hNeInProof : q ≠ p) :
    IsUnit ((q : ℕ) : WittVectorSubfieldCarrier p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p q).1 h
  exact hNeInProof ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end StdOrderReductionHypothesesCondition

open StdOrderReductionHypothesesCondition in
theorem congruenceLiouville : DepConditionLiouvilleCondition_7 := by
  intro liouvilleInProof_28 othersInProof liouvilleInProof_25 hPointRepIdentity liouvilleInProof_22 liouvilleInProof_23 liouvilleInProof_27 congruence
    liouville reduction liouvilleInProof_24 A T K s m Q' hK hT hOne hQ hQ' M hM hlpImpl
  have hN : K.LamLowDepData := hK.num
  obtain ⟨hsh, hlen, hcard, -, equivFinInProof_2, hEquivFinIff, hHcardEquivFin_2, hHcardEquivFin⟩ := liouvilleInProof_28 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.subsetAdjoinInlMem
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeIntermediateField : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  have logInProof_165 : normFinrank M ≤ K.Q * K.J :=
    hlpImpl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeIntermediateField) hN.valuePos_3.le)
  obtain ⟨a, haM, rulesInProof_11⟩ := hPointRepIdentity K T.dep T.τ hK hsh (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM logInProof_165
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := othersInProof T a Q' M equivFinInProof_2 y e hK hQ' hEquivFinIff hcard hy
  obtain ⟨V⟩ := liouvilleInProof_22 a hK hsh
  have hslImpl : ∀ r ∈ T.rules, r.z ∈ equivFinInProof_2 ∧ a.IntegralIdentityLogCondition_2 r.ω := fun r hr =>
    ⟨hHcardEquivFin_2 r hr, rulesInProof_11 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := liouvilleInProof_24 T a V s m Q' M m₀ equivFinInProof_2 y e c hN hT hOne hQ hM haM hy hslImpl hc
    (liouvilleInProof_23 a hN hsh V) (liouvilleInProof_27 a hN hsh V) (congruence a hN hsh V) (liouville a hN hsh V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := Arithmetic.E.RuleSystemTransfer.varArithmetic.uniformMordellCountSharpEqRoot T s m hT
  let g : E.AtomRulesTheory.RelativeInequalityAt T → G.DepTightData T.dep (T.ι → K.C → ℤ) :=
    G.DepTightData.map fun v : E.AtomRulesTheory.Pt T => c v.1
  have hok : ∀ x ∈ (E.AtomRulesTheory.uniformMordellCountSharpEqRoot T s).map (fun x => x.map g), x.ForAllDataInProof a.SubringLamCondition := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact submoduleInProof_6.ForAllDataInProof.accCard (q := fun i => a.SubringLamCondition (g i)) (fun i hi => (submoduleInProof_6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have heightLeFinrank : (((E.AtomRulesTheory.uniformMordellCountSharpEqRoot T s).map fun x => x.map g).map subalgebraMvPolynomial_2).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (subalgebraMvPolynomial_2 ∘ fun x : submoduleInProof_6 (E.AtomRulesTheory.RelativeInequalityAt T) => x.map g) = subalgebraMvPolynomial_2 :=
      funext fun x => atomSupEq g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, realInProof_31, hPowBound_76, hSubringGtMvPolynomial, E', hEImpl, hred⟩ :=
    reduction a hN hsh V ((E.AtomRulesTheory.uniformMordellCountSharpEqRoot T s).map fun x => x.map g) M hok heightLeFinrank hM logInProof_165 m₀ hc.ne.1
      hc.ne.2
  have hLogBound_46 : IsUnit (((a.q : ℕ) : ℕ) : WittVectorSubfieldCarrier P.1) :=
    isUnitInProof_11 a.q.2 fun h => realInProof_31 (Subtype.ext h.symm)
  obtain ⟨w, withZeroInProof, hvalImpl⟩ :=
    liouvilleInProof_25 K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : WittVectorSubfieldCarrier P.1) ^ a.PrimrecConstCondition l) hPW hEImpl fun l =>
      hSubringGtMvPolynomial.mul (hLogBound_46.pow _)
  have hσ := hN.lamLeSig
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.finrankBound P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, matrixInProof_2 T.dep × K.C, inferInstance, inferInstance, E', w, fun h => realInProof_31 (Subtype.ext h), hPowBound_76,
    ?_, hEImpl, withZeroInProof, ?_, ?_, ?_⟩
  · rw [RealDepData.LamLowDepData.sigIdentity_2]
    exact K.S.cont P hPW
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeIntermediateField
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.powLeF (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.powBoundInProof_15
    linarith [hσ.1, hN.starPos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sigPosInProof.le (by linarith [hσ.2, hN.lamStrictBound]) 3
      _ ≤ _ := (hN.subInProof P hPW).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ equivFinInProof_2, ∀ l, P.2 m₀ * ((a.q : ℕ) : WittVectorSubfieldCarrier P.1) ^ a.PrimrecConstCondition l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v hvImpl l
      rw [hc.val v hvImpl l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have negYInProof : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have realInProof_44 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.powStrictBound_2 4) (by positivity), negYInProof]
      have e4 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [e4]
      nlinarith [mul_le_mul_of_nonneg_left realInProof_44 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomSupEq] at h1
    have h2 : (x.map g).eval (fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.DepTightData.map fun v : E.AtomRulesTheory.Pt T => y' v.1)).eval
          (subInProof_29 (K.S.ξ P.1) E' w K.sig) := by
      rw [submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17]
      exact evalIdentity_133 (hHcardEquivFin x hx) fun i hi => (hvalImpl (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
