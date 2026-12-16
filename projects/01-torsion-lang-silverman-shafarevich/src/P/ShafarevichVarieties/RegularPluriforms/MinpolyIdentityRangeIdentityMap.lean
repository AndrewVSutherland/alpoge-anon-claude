import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.Val
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial
theorem minpolyIdentityRangeIdentityMap : RingsProductRootAdaptData → DerivationUniformBoundsCondition → IdealIsSmoothCondition_2 := fun o go N n d K R _ _ _ _ O π I x natDegreeBound ir minpolyIdentity smImpl rangeIdentity_3 d' I' x' V V' md' subgroupZMod_6 minpolyIdentityRangeIdentity aevalLeMul gt g g' => by
  obtain ⟨n', z, D, -, -, tb, du, -⟩ := gt.2
  obtain rfl : n' = n := by simpa [aevalLeMul] using tb.cardinalMk_eq_trdeg
  have f : UniformBounds.subringInProof_4 (k := K) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨ρ, tendstoGtAtTop, a, b⟩ := go N n' d K R O π I x natDegreeBound ir minpolyIdentity smImpl rangeIdentity_3 V z D g f
  obtain ⟨ρ', submoduleSubsetSpan, a', b'⟩ := go N n' d' K R O π I' x' natDegreeBound ir md' subgroupZMod_6 minpolyIdentityRangeIdentity V' z D g' f
  have pMemIdeal : ∀ J y W, ContinuousOnPtsCondition (N := N) (R := R) π J y W → ∀ c ∈ O, algebraMap K R c ∈ W := fun J y W k c m => by
    obtain ⟨-, q, -, -, -, s, -⟩ := k.2.2.2 0 W.zero_mem
    obtain ⟨l, -⟩ := not_forall.1 (show ¬ IsSaturated _ q from s)
    simpa using (k.2.2.1 (C ⟨c, m⟩) 0 l (isHomogeneous_C _ _)).1
  have h : ∀ m q, UniformBounds.TwoFamGenSymData D m (fun _ => 1) q → (V.valuation q ≤ V.valuation ρ ^ m ↔ V'.valuation q ≤ V'.valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l V' (pMemIdeal _ _ _ g')).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l V (pMemIdeal _ _ _ g)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have factorialBound := fun y : R => (o.factorialBound K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (ArithmeticActionSpanBoundCondition.le submoduleSubsetSpan g'.1 g'.2.1 factorialBound h) (ArithmeticActionSpanBoundCondition.le tendstoGtAtTop g.1 g.2.1 factorialBound fun m q r => (h m q r).symm)
end ProjectiveVarieties.B
