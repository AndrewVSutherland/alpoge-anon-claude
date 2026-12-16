import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace FinsumCongrCoeSmulTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F)

theorem aevalIffGt_5 (hP : PlaceValuationIdentityCondition_5) {a : Derivation ℤ F F} {D D' : Finset (PlaceImpl k F)} {N N' : ℕ}
    (h : ValuationConditionCondition a D (fun P => P.aevalIff_4) N) (hD : D ⊆ D') (hN : N ≤ N') (h1 : 1 ≤ N') :
    ValuationConditionCondition a D' (fun P => P.aevalIff_4) N' := by
  refine ⟨fun P _ => ?_, fun P hP' => h.2 P fun hm => hP' (hD hm)⟩
  by_cases hm : P ∈ D
  · exact ⟨(h.1 P hm).1, P.leTransInProof (by omega) (h.1 P hm).2⟩
  · exact ⟨P.evalIdentity_6 hP, P.leTransInProof (by omega) (h.2 P hm)⟩

omit [IrreducibleSubmoduleCondition k F] in
theorem liftIdentity_9 {d d' : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (ha' : RedAlgebraMapMapAlgebraMapOnFunData d' a') :
    RedAlgebraMapMapAlgebraMapOnFunData (d + d') (a + a') := fun c => by
  rw [Derivation.add_apply, Derivation.add_apply, ha c, ha' c, map_add]

omit [IrreducibleSubmoduleCondition k F] in
theorem liftIdentity_8 (c : k) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) :
    RedAlgebraMapMapAlgebraMapOnFunData (c • d) (algebraMap k F c • a) := fun e => by
  rw [Derivation.smul_apply, Derivation.smul_apply, ha e, smul_eq_mul, smul_eq_mul, map_mul]

theorem aevalIffIdentity_23 (hP : PlaceValuationIdentityCondition_5) (coeEvalRingHom : DerivationPlaceCondition) (derivationInProof_134 : DerivationPlaceCondition_3) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) : ∃ (D : Finset (PlaceImpl k F)) (N : ℕ), ∀ D' N', D ⊆ D' → N ≤ N' →
      ∀ q ∈ X.R 2 0, flipCondition X a q = ∑ P ∈ D', P.aevalEqZero_4 P.aevalIff_4 (-1) (q / X.D P.aevalIff_4 ^ 2 * a P.aevalIff_4) := by
  obtain ⟨⟨D, N, h⟩, -⟩ := coeEvalRingHom k F X d a ha
  refine ⟨D, N + 1, fun D' N' hD hN q hq => ?_⟩
  exact derivationInProof_134 k F X d a D' _ N' ha (aevalIffGt_5 hP h hD (by omega) (by omega)) q hq

theorem addIdentity_852 (hL : CardInjectiveSupportMonomialPrimes) (hCf : PlaceValuationIdentityCondition_4) (coeEvalRingHom : DerivationPlaceCondition) (derivationInProof_134 : DerivationPlaceCondition_3) {d d' : Derivation ℤ k k}
    {a a' : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (ha' : RedAlgebraMapMapAlgebraMapOnFunData d' a') (q : F) (hq : q ∈ X.R 2 0) :
    flipCondition X (a + a') q = flipCondition X a q + flipCondition X a' q := by
  obtain ⟨D₁, N₁, e₁⟩ := aevalIffIdentity_23 X hL.ratFunc_3 coeEvalRingHom derivationInProof_134 ha
  obtain ⟨D₂, N₂, e₂⟩ := aevalIffIdentity_23 X hL.ratFunc_3 coeEvalRingHom derivationInProof_134 ha'
  obtain ⟨D₃, N₃, e₃⟩ := aevalIffIdentity_23 X hL.ratFunc_3 coeEvalRingHom derivationInProof_134 (liftIdentity_9 ha ha')
  rw [e₁ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₂ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₃ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Derivation.add_apply, mul_add]
  exact (hCf k F X P _ (P.evalIdentity_6 hL.ratFunc_3)).1 _ _ _

theorem algebraMapEqMul_18 (hL : CardInjectiveSupportMonomialPrimes) (hCf : PlaceValuationIdentityCondition_4) (coeEvalRingHom : DerivationPlaceCondition) (derivationInProof_134 : DerivationPlaceCondition_3) (c : k) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (q : F) (hq : q ∈ X.R 2 0) :
    flipCondition X (algebraMap k F c • a) q = c * flipCondition X a q := by
  obtain ⟨D₁, N₁, e₁⟩ := aevalIffIdentity_23 X hL.ratFunc_3 coeEvalRingHom derivationInProof_134 ha
  obtain ⟨D₂, N₂, e₂⟩ := aevalIffIdentity_23 X hL.ratFunc_3 coeEvalRingHom derivationInProof_134 (liftIdentity_8 c ha)
  rw [e₁ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_left (by omega) q hq,
    e₂ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_right (by omega) q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.evalIdentity_6 hL.ratFunc_3)).2.1, Derivation.smul_apply, smul_eq_mul,
    Algebra.smul_def]
  ring_nf

theorem addIdentity_1238 (hL : CardInjectiveSupportMonomialPrimes) (hCf : PlaceValuationIdentityCondition_4) (coeEvalRingHom : DerivationPlaceCondition) (derivationInProof_134 : DerivationPlaceCondition_3) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (q q' : F) (hq : q ∈ X.R 2 0) (hq' : q' ∈ X.R 2 0) :
    flipCondition X a (q + q') = flipCondition X a q + flipCondition X a q' := by
  obtain ⟨D, N, e⟩ := aevalIffIdentity_23 X hL.ratFunc_3 coeEvalRingHom derivationInProof_134 ha
  rw [e D N le_rfl le_rfl _ (add_mem hq hq'), e D N le_rfl le_rfl q hq, e D N le_rfl le_rfl q' hq',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [add_div, add_mul]
  exact (hCf k F X P _ (P.evalIdentity_6 hL.ratFunc_3)).1 _ _ _

theorem mulIdentity_1053 (hL : CardInjectiveSupportMonomialPrimes) (hCf : PlaceValuationIdentityCondition_4) (coeEvalRingHom : DerivationPlaceCondition) (derivationInProof_134 : DerivationPlaceCondition_3) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (c : k) (q : F) (hq : q ∈ X.R 2 0) :
    flipCondition X a (c • q) = c * flipCondition X a q := by
  obtain ⟨D, N, e⟩ := aevalIffIdentity_23 X hL.ratFunc_3 coeEvalRingHom derivationInProof_134 ha
  rw [e D N le_rfl le_rfl _ (Submodule.smul_mem _ c hq), e D N le_rfl le_rfl q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.evalIdentity_6 hL.ratFunc_3)).2.1, Algebra.smul_def, Algebra.smul_def]
  ring_nf

theorem valuationIdentityEqZero_23 (hL : CardInjectiveSupportMonomialPrimes) (derivationInProof_138 : DerivationValuationIdentityCondition) (f q : F) : flipCondition X (valuationIdentity_11 X f) q = 0 := by
  have h : ∀ P : PlaceImpl k F, X.finrankBound P (q * valuationIdentity_11 X f P.aevalIff_4 / X.D P.aevalIff_4) = X.finrankBound P (q * f) := fun P => by
    rw [((derivationInProof_138 k F X).2.1 f).2]
    have := Frame.valueNeZero_19 hL.ratFunc hL.frameCondition hL.derivationCondition X P (P.evalIdentity_6 hL.ratFunc_3)
    congr 1
    field_simp
  obtain ⟨S, hS, hsum⟩ := hL.ratFunc_25 k F X (q * f)
  unfold flipCondition
  rw [finsum_congr h, finsum_eq_sum_of_support_subset _ (s := S) fun P hP => ?_]
  · exact hsum
  · by_contra hn
    exact hP (hS P hn)

theorem haAddIdentityEq (hL : CardInjectiveSupportMonomialPrimes) (hCf : PlaceValuationIdentityCondition_4) (derivationInProof_138 : DerivationValuationIdentityCondition) (coeEvalRingHom : DerivationPlaceCondition) (derivationInProof_134 : DerivationPlaceCondition_3)
    {d : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (ha' : RedAlgebraMapMapAlgebraMapOnFunData d a') (q : F)
    (hq : q ∈ X.R 2 0) : flipCondition X a' q = flipCondition X a q := by
  rw [((derivationInProof_138 k F X).2.2.2 d a ha).1 a' ha', addIdentity_852 X hL hCf coeEvalRingHom derivationInProof_134 ha ((derivationInProof_138 k F X).2.1 _).1 q hq,
    valuationIdentityEqZero_23 X hL derivationInProof_138, add_zero]

end FinsumCongrCoeSmulTheory

open FinsumCongrCoeSmulTheory in
theorem derivationLinearMap : DerivationConditionCondition_5 := by
  intro hL hCf derivationInProof_138 coeEvalRingHom derivationInProof_134 k F _ _ _ _ X
  choose A hA using fun d : Derivation ℤ k k => ((derivationInProof_138 k F X).1 d 0).exists
  refine ⟨LinearMap.mk₂ k (fun d (q : X.R 2 0) => flipCondition X (A d) q) (fun d d' q => ?_) (fun c d q => ?_)
    (fun d q q' => ?_) (fun c d q => ?_), fun d a ha q => ?_⟩
  · rw [← haAddIdentityEq X hL hCf derivationInProof_138 coeEvalRingHom derivationInProof_134 (hA (d + d')).1 (liftIdentity_9 (hA d).1 (hA d').1) q q.2,
      addIdentity_852 X hL hCf coeEvalRingHom derivationInProof_134 (hA d).1 (hA d').1 q q.2]
  · rw [smul_eq_mul, ← algebraMapEqMul_18 X hL hCf coeEvalRingHom derivationInProof_134 c (hA d).1 q q.2]
    exact (haAddIdentityEq X hL hCf derivationInProof_138 coeEvalRingHom derivationInProof_134 (hA (c • d)).1 (liftIdentity_8 c (hA d).1) q q.2).symm
  · rw [Submodule.coe_add]
    exact addIdentity_1238 X hL hCf coeEvalRingHom derivationInProof_134 (hA d).1 q q' q.2 q'.2
  · rw [Submodule.coe_smul, smul_eq_mul]
    exact mulIdentity_1053 X hL hCf coeEvalRingHom derivationInProof_134 (hA d).1 c q q.2
  · rw [LinearMap.mk₂_apply]
    exact haAddIdentityEq X hL hCf derivationInProof_138 coeEvalRingHom derivationInProof_134 (hA d).1 ha q q.2

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
