import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.RangeEqIdeal2
import P.ShafarevichVarieties.DerivationsAtValuations.MatrixEqSpan
import P.ShafarevichVarieties.AlternantForms.LinearIndependentGtSubmodule
import P.ShafarevichVarieties.DerivationsAtValuations.ValuationLeIffCan
set_option autoImplicit false

noncomputable section
open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties.ValuationLeIffCanTheory
variable {N n d a b e e' : ℕ} {L : Type} [Field L] {I I' : Ideal (AddSubmonoidSubmoduleCarrier N L)}

theorem subringInProof_470 {k : Type} [Field k] (h : IdealMvPolynomialCutMoveData n d a b I) {φ : L →+* k} {x : Fin N → k} (o : subringInProof_3 I φ x) {s : k} (z : s ≠ 0) : subringInProof_3 I φ (s • x) := by
  refine ⟨smul_ne_zero z o.1, fun f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  obtain ⟨e, he⟩ := (h.cut f).1 hf l
  have : Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} ≤ RingHom.ker (eval₂Hom φ (s • x)) := Ideal.span_le.2 fun g q => by
    show eval₂ φ (s • x) g = 0
    rw [PrimesIntegralIdentityCondition.submoduleMemSubring φ s x q.2, o.2 g q.1, mul_zero]
  have q : eval₂ φ (s • x) (X l ^ e * f) = 0 := this he
  rw [eval₂_mul, eval₂_pow, eval₂_X] at q
  exact (mul_eq_zero.1 q).resolve_left (pow_ne_zero _ (mul_ne_zero z hl))

theorem resultantIffRoots (vb : MatrixValCondition_2) {O : ValuationSubring L} {γ γ' : singleIdentityLeD N n a L} {D₁ D₂ c₀ : L} {M : Matrix (Fin N) (Fin N) O}
    (can : IsHomogeneousEvalCondition n a b e I γ) (aEqB_15 : IsHomogeneousEvalCondition n a b e' I' γ') (minpolyIdentity : IdealMvPolynomialCutMoveData n d a b I') (hγ : ∀ l S α, (γ l S).coeff α ∈ O)
    (h1 : CondSuccCondition n a b O D₁ I) (h2 : ∀ (L' : Type) [Field L'] (φ : L →+* L') (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → subringInProof_3 I' φ x →
      (∀ i, x i ∈ O') → (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D₂) ≤ O'.valuation (eval₂ φ x (γ' l S)))
    (u : ∃ i j, IsUnit (M i j)) (r : SubringMulVecCondition e e' I I' γ γ' (RingHom.id L) (M.map O.subtype) c₀) :
    O.valuation (D₂ * D₁ ^ (a * (n + 1) + b)) ≤ O.valuation c₀ := by
  obtain ⟨i, j, u⟩ := u
  obtain ⟨k, _, φ, O', x, hO, o, hx, h1⟩ := h1.2 (fun j => M i j) (fun j => (M i j).2) ⟨j, (O.valuation_eq_one_iff _).1 u⟩
  have mem : ∀ z ∈ O, φ z ∈ O' := fun z h => ValuationSubring.mem_comap.1 (by rw [hO]; exact h)
  obtain ⟨w₀, _, li, sp, -⟩ := can.2 k φ x o.1 o.2
  obtain ⟨w, S, hS, hw⟩ := LatticeSubmoduleCondition_2.matrixEqSpan O' li
  obtain ⟨hS', carrierInProof_22⟩ := LatticeSubmoduleCondition_2.matrixEqLinearIndependent O'.subtype hS
  have fr : OrthonormalCondition I φ x fun i j => O'.subtype (w i j) := ⟨carrierInProof_22, by rw [LatticeSubmoduleCondition_2.aevalEqSpan carrierInProof_22 hw]; exact sp⟩
  obtain ⟨c, -, v⟩ := ((vb N n a e L k γ φ x _).2.2 b I can).2 o fr
  replace r := r k φ x fun i j => O'.subtype (w i j)
  rw [RingHom.comp_id] at r
  obtain ⟨oneMemPow, -, v1⟩ := r o fr
  refine comapIffValuation_5 hO ?_
  rw [map_mul φ, map_pow φ]
  refine low vb O' aEqB_15 (v1 c v) (fun i j => ?_) (up vb O' can (fun l S α => mem _ (hγ l S α)) o.1 hx hS' v) oneMemPow.1 i h1
    fun s z => h2 k φ O' _ hO (subringInProof_470 minpolyIdentity oneMemPow z)
  show ∑ t, φ (M j t) * (w i t : k) ∈ O'
  exact sum_mem fun t _ => mul_mem (mem _ (M j t).2) (w i t).2

open ValInvImpTheory in
theorem rangeEqIdeal (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (st : IdealInrBoundCondition) (mv : IdealMoveCondition) (matrixInProof_8 : IdealMoveCondition_2) (vb : MatrixValCondition_2) (aevalMemSubmodule : IdealInrBoundCondition_2) : ValuationSubringIdealCondition_4 := by
  intro N n d a b L _ O D I g b0Impl hD m' n' finrankEqProd
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e, γ, can, hγ, lo⟩ := finrankEqProd.1
  obtain ⟨e', γ', aEqB_15, hγ', lo'⟩ := n'.1
  obtain ⟨t, M, hM, matrixInProof_133⟩ := monicEqAlgebraMap O l g
  obtain ⟨t', M', hM', hHMInProof⟩ := monicEqAlgebraMap O l g⁻¹
  have m : IdealMvPolynomialCutMoveData n d a b (move g I) := (matrixInProof_8 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := aevalMemSubmodule N n d a b e e' L L (RingHom.id L) _ I γ γ' (linearIndependentGtSubmodule t g) can aEqB_15 (by rwa [ringHomEqI st m])
    (by rw [ringHomEqI st m, ringHomEqI st m', moveIdentity_32 constantCoeffEqAdd mv m'])
  obtain ⟨c₁, r'⟩ := aevalMemSubmodule N n d a b e' e L L (RingHom.id L) I _ γ' γ (linearIndependentGtSubmodule t' g⁻¹) aEqB_15 can (by rwa [ringHomEqI st m']) (by
    rw [ringHomEqI st m, ringHomEqI st m', moveIdentity_32 constantCoeffEqAdd mv m, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  have h0 := resultantIffRoots vb can aEqB_15 m' hγ finrankEqProd lo' matrixInProof_133 (hM ▸ r)
  have h1 := resultantIffRoots vb aEqB_15 can m hγ' n' lo hHMInProof (hM' ▸ r')
  have pr : (linearIndependentGtSubmodule t' g⁻¹).val * (linearIndependentGtSubmodule t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [linearIndependentGtSubmodule, smul_smul, mul_comm]
  have la : (t' : L) * t ∈ O := by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := valuationIdentity_4 st m l
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  replace r := r k φ
  replace r' := r' k φ
  rw [RingHom.comp_id] at r r'
  obtain ⟨oneMemPow, f1, v1⟩ := r x w o ⟨li, sp⟩
  obtain ⟨powBoundInProof, f2, v2⟩ := r' _ _ oneMemPow f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((linearIndependentGtSubmodule t' g⁻¹).val.map φ).mulVec (((linearIndependentGtSubmodule t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have gLePow := ((vb N n a e L k γ _ x w).2.2 b _ can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e L k γ φ _ _).2.1 powBoundInProof.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using gLePow)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  replace q := φ.injective q
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b0Impl.ne'
  obtain ⟨z₀, h0⟩ := (O.valuation_le_iff _ _).1 h0
  obtain ⟨z₁, h1⟩ := (O.valuation_le_iff _ _).1 h1
  rw [one_mul] at h0
  rw [one_pow, mul_one] at h1
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t' : L) * (g⁻¹).val i j = M' i j := (congrFun (congrFun hM' i) j).symm
  have e3Impl : D ^ (a * (n + 1) + b.succ + 1) * (t : L)⁻¹ = z₀ * z₁ * ((t' : L) * t) ^ b * t' := by
    rw [mul_inv_eq_iff_eq_mul₀ t.ne_zero, pow_succ, ← h0]
    rw [pow_succ] at q
    linear_combination (z₀ : L) * z₁ * q - (z₀ : L) * c₀ * h1
  rw [e1, e3Impl, mul_assoc, e2]
  exact ⟨(M i j).2, mul_mem (mul_mem (mul_mem z₀.2 z₁.2) (pow_mem la b)) (M' i j).2⟩

end ProjectiveVarieties.ValuationLeIffCanTheory

namespace ProjectiveVarieties

theorem satMoveMap_2 : CramerGeneratesSolutionsGlobalData → ValuationSubringIdealCondition_4 := fun o => ValuationLeIffCanTheory.rangeEqIdeal o.subst o.sat o.move o.smoothHypersurfaces_4 o.globalInProof_10 o.ratio

end ProjectiveVarieties
