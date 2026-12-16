import P.TranscendenceValuations.ReductionModPrimes.ValuationOver
import P.TranscendenceValuations.ReductionModPrimes.Move
import P.TranscendenceValuations.ReductionModPrimes.UncurryAway
import P.TranscendenceValuations.ReductionModPrimes.QuotientLiftsAndDegreeEqAndMonic
import P.TranscendenceValuations.ReductionModPrimes.MemRestrictTotalDegreeBas
import P.TranscendenceValuations.UltraproductPlaces.OfPrimeLocalSubring
set_option autoImplicit false

namespace UniformBoundedness.ReductionModP.N.K
open MvPolynomial IntermediateField Set Function Submodule ValuationHeightToolkit Filter
noncomputable section
variable {Ω R σ : Type} [Field Ω] [Field R] [Algebra Ω R]
section
variable [Fintype σ] {x : σ → R} {O : ValuationSubring R}
theorem valuationIff_20 (O : ValuationSubring R) {a b : R} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]
theorem valuationBound_34 (i : σ) : O.valuation (x i) ≤ valueGroupInProof O x := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem cBound_6 {c} (h : ∀ i, O.valuation (x i) ≤ c) : valueGroupInProof O x ≤ c := Finset.sup_le fun i _ => h i
theorem valuationLeMul_2 (o : Over Ω O) {n : ℕ} {g : R} (h : g ∈ span Ω (range x) ^ n) : O.valuation g ≤ valueGroupInProof O x ^ n := by
  have c := fun r => (O.valuation_le_one_iff _).2 (o r)
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact (c r).trans_eq (pow_zero _).symm
  | add _ _ _ _ _ u v => exact O.valuation.map_add_le u v
  | mem_mul a m _ _ _ u =>
    rw [map_mul, pow_succ']
    refine mul_le_mul' ?_ u
    induction m using span_induction with
    | mem a m => obtain ⟨i, rfl⟩ := m; exact valuationBound_34 i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ u v => exact O.valuation.map_add_le u v
    | smul r _ _ u => rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le (c r) u
theorem _root_.UniformBoundedness.ReductionModP.N.PrimrecPredEncCondition.aevalBound_6 {I : Ideal (MvPolynomial σ Ω)} {κ : ℕ} {ℓ : Fin (κ + 1) → MvPolynomial σ Ω} (h : PrimrecPredEncCondition I ℓ) (n : AevalMatrixCondition_2 I ℓ x) (o : Over Ω O) :
    valueGroupInProof O x ≤ valueGroupInProof O fun a => aeval x (ℓ a) := by
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (aeval x (ℓ a))) Finset.univ_nonempty
  have z : aeval x (ℓ a) ≠ 0 := fun z => by simpa [z, n.2] using m 0 (Finset.mem_univ _)
  let := ((algebraMap Ω R).codRestrict O o).toAlgebra
  have : IsScalarTower Ω O R := .of_algebraMap_eq fun _ => rfl
  refine cBound_6 fun j => le_trans ((valuationIff_20 O z).2 ?_) (valuationBound_34 (x := fun a => aeval x (ℓ a)) a)
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.int O (h.smul n.1 (aeval x (ℓ a))⁻¹) (fun b =>
    ⟨⟨_, (valuationIff_20 O z).1 (m b (Finset.mem_univ b))⟩, by rw [h.natDegreeNeEval]; exact div_eq_inv_mul _ _⟩) j)
  rw [div_eq_inv_mul]
  exact (congrArg (· ∈ O) e).mp c.2
end
theorem isAlgebraicAdjoin_10 (w : σ → R) (i : σ) : IsAlgebraic (Algebra.adjoin Ω (range w)) (w i) :=
  isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin Ω (range w))
theorem rangeIdentity_18 {α β : Type} (w : α → β) : range (uncurry fun _ : Fin 1 => w) = range w :=
  Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨p.2, e⟩, fun ⟨p, e⟩ => ⟨(0, p), e⟩⟩
class subringPadicAlgCl (K : Type) [Field K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
def IsAlgClosedCharZeroCondition_3 : Prop := ∀ (E L σ : Type) [Field E] [subringPadicAlgCl E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), frameInProof (k := ℚ) Z D₀ → DerivationIsTranscendenceBasisDual ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, OverValuationCondition_3 ℚ O u → aevalInProof_3 D u ≠ 0 ∧ ∃ u' i D', frameInProof (k := ℚ) u' D' ∧ ReductionModP.Dv (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (arithmeticEqMvPolynomial D' Z * u' i) * aevalInProof_3 D u)
theorem matrixEqExp : IsAlgClosedCharZeroCondition_3 := by
  intro E L σ _ coeffIffRange _ _ _ _ _ ψ Z D₀ n D y hZImpl cr hy
  let _ := ψ.toAlgebra
  have := hZImpl.fin
  have memSupMapAddMem : IsTranscendenceBasis ℚ Z := hZImpl.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, j0Impl, hj⟩ := RangeFinSuccSubAddSubCommTheory.isDedekindDomainNeIsIntegral memSupMapAddMem hZImpl.dual cr.tb cr.dual hy
  refine ⟨j, j0Impl, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have submoduleInProof_36 := RangeFinSuccSubAddSubCommTheory.isTranscendenceBasisInProof_8 cr.tb u0 ht hw
  obtain ⟨u', isTranscendenceBasisInProof_34, h1, h2, pr⟩ := RangeFinSuccSubAddSubCommTheory.comapEqValuation memSupMapAddMem e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (isAlgebraicFieldDual E σ u' coeffIffRange.fg isTranscendenceBasisInProof_34).1
  refine ⟨RangeFinSuccSubAddSubCommTheory.matrixNeZero_17 submoduleInProof_36 cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (RangeFinSuccSubAddSubCommTheory.algebraMapMemEval submoduleInProof_36 hk u0 ht hw (fun N K h c hc => ?_) e isTranscendenceBasisInProof_34 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.powDvdIdeal (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

theorem coeffIffRange [subringPadicAlgCl Ω] [Finite σ] {w : σ → R} (t : adjoin Ω (range w) = ⊤) : subringPadicAlgCl R :=
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap Ω R).injective
  { fg := by
      have := fg_top_iff.1 (subringPadicAlgCl.fg (K := Ω))
      have := fg_top_iff.1 (t ▸ IntermediateField.fg_adjoin_of_finite (F := Ω) (finite_range w))
      exact fg_top_iff.2 (.comp ℚ Ω R) }
variable [subringPadicAlgCl Ω] (Φ : S.FamImpl ℚ Ω)
structure subgroupInProof_3 (ℓ : Fin (Φ.κ + 1) → subringInProof_4 Φ.M Ω) (x : Fin (Φ.M + 1) → R) : Prop where
  oneLtValuation : PrimrecPredEncCondition Φ.I ℓ
  rat : ∀ a, ∃ c : Fin (Φ.M + 1) → ℚ, ℓ a = ∑ i, C (c i : Ω) * X i
  valuationIdentity_7 : AevalMatrixCondition_2 Φ.I ℓ x
  ind : AlgebraicIndependent Ω (matrixInProof_43 ℓ x)
  top : adjoin Ω (range x) = ⊤
  ker : ∀ (P : subringInProof_4 Φ.M Ω) d, P.IsHomogeneous d → aeval x P = 0 → P ∈ Φ.I
theorem existsSubgroup : ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (ℓ : _) (x : _ → R), subgroupInProof_3 Φ ℓ x := by
  have : Φ.I.IsPrime := by
    have := Φ.aMemIntermediateField Ω
    rwa [show MvPolynomial.map (algebraMap Ω Ω) = RingHom.id _ from RingHom.ext fun P => MvPolynomial.map_id P, Ideal.map_id] at this
  obtain ⟨K, _, _, ξ, k, t, d⟩ := coneImpl Φ.I
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Ω K).injective
  rw [Φ.dim] at d
  obtain ⟨c, -, i⟩ := spanBound_3 (k := ℚ) (K := Ω) ξ (Φ.κ + 1) (by rw [algebraicIndependentEqZero, t, topEquiv.trdeg_eq, d]) 1 one_ne_zero
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (Φ.κ + 1) → subringInProof_4 Φ.M Ω, ∀ a, ℓ a = ∑ i, C (c (a, i) : Ω) * X i := ⟨_, fun _ => rfl⟩
  rw [show (fun a => ∑ i, c (a, i) • ξ i) = fun a => aeval ξ (ℓ a) from _root_.funext fun a => by simp [hℓ, Rat.smul_def]] at i
  have h : PrimrecPredEncCondition Φ.I ℓ := ⟨Φ.hom, Φ.aMemIntermediateField, fun a => hℓ a ▸ IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun j =>
    (monicEqZero_5 (i j)).imp fun p q => ⟨q.1, (k _).1 ((Polynomial.hom_eval₂ p _ (aeval (R := Ω) ξ).toRingHom _).trans (by
      rw [← q.2, show (aeval (R := Ω) ξ).toRingHom.comp (aeval ℓ).toRingHom = (aeval fun a => aeval ξ (ℓ a)).toRingHom from
        ringHom_ext (fun c => by simp) fun i => by simp]
      exact congrArg (p.eval₂ _) (aeval_X ξ j)))⟩⟩
  have := isAlgebraicAdjoin_5 _ t fun j => (i j).isAlgebraic
  have z : aeval ξ (ℓ 0) ≠ 0 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω (fun a => aeval ξ (ℓ a))
    (by simp [d])).1.linearIndependent.ne_zero 0
  have n : AevalMatrixCondition_2 Φ.I ℓ ((aeval ξ (ℓ 0))⁻¹ • ξ) := ⟨h.smul (fun P p => (k P).2 p) _, by rw [h.natDegreeNeEval, inv_mul_cancel₀ z]⟩
  have e := smul_inv_smul₀ z ξ
  generalize (aeval ξ (ℓ 0))⁻¹ • ξ = ζ at n e
  generalize aeval ξ (ℓ 0) = u at e
  subst e
  obtain ⟨v, v0, v1⟩ : ∃ v : Fin (Φ.κ + 1) → K, v 0 = u ∧ v ∘ Fin.succ = matrixInProof_43 ℓ ζ :=
    ⟨Fin.cons u (matrixInProof_43 ℓ ζ), Fin.cons_zero _ _, _root_.funext (Fin.cons_succ _ _)⟩
  have := isAlgebraicAdjoin_5 (Algebra.adjoin Ω (range v)) t fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← v0]
    exact (isAlgebraicAdjoin_10 v 0).mul (h.isIntegralIff (Algebra.adjoin Ω (range v)) n
      (fun k => ⟨⟨_, Algebra.subset_adjoin (mem_range_self k.succ)⟩, congrFun v1 k⟩) j).isAlgebraic
  have a := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω v (by simp [d])).1.comp _ (Fin.succ_injective _)
  rw [v1] at a
  obtain ⟨x, hx, s⟩ := adjoinIdentity_3 Ω ζ
  generalize adjoin Ω (range ζ) = E at x hx s
  subst hx
  exact ⟨E, _, _, ℓ, x, h, fun a => ⟨_, hℓ a⟩, (iffAndCongrPolynomialIdentity E.val.injective).1 n, .of_comp E.val (by rwa [← matrixIdentity_168]), s,
    fun P d p q => (k P).1 (by rw [hsmImpl p, polynomialIdentity_3, q, map_zero, mul_zero])⟩
variable {Φ} {ℓ : Fin (Φ.κ + 1) → subringInProof_4 Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem aevalBindMaps (z : AevalMatrixCondition Φ.I x) : AevalMatrixCondition Φ.I (eNNRealIdentity Φ.F x) := fun P p => (aeval_bind₁ x Φ.F P).symm.trans (z _ (Φ.maps P p))
theorem spanMembership_5 (x : Fin (Φ.M + 1) → R) (j) : eNNRealIdentity Φ.F x j ∈ span Ω (range x) ^ Φ.δ := spanIffMvPolynomial.2 ⟨_, Φ.isHomogeneousInProof j, rfl⟩
variable (g : subgroupInProof_3 Φ ℓ x)
include g
theorem subgroupInProof_3.ackMembership : 1 ≤ span Ω (range x) := one_le.2 (g.valuationIdentity_7.2 ▸ pow_one (span Ω (range x)) ▸ spanIffMvPolynomial.2 ⟨_, g.oneLtValuation.one 0, rfl⟩)
theorem subgroupInProof_3.trdegEqCardinal : IsTranscendenceBasis Ω (matrixInProof_43 ℓ x) := g.ind.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_5 _ g.top fun j =>
  (g.oneLtValuation.isIntegralIff _ g.valuationIdentity_7 (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, rfl⟩) j).isAlgebraic)
theorem subgroupInProof_3.hom {L : Type} [Field L] [Algebra Ω L] {w : _ → L} (n : AevalMatrixCondition_2 Φ.I ℓ w) (i : AlgebraicIndependent Ω (matrixInProof_43 ℓ w)) :
    ∃ ψ : R →ₐ[Ω] L, ψ ∘ x = w :=
  (existsIsFractionRingAeval g.top fun _ => ⟨g.oneLtValuation.existsInjectiveTrdeg g.valuationIdentity_7 g.ind n, g.oneLtValuation.existsInjectiveTrdeg n i g.valuationIdentity_7⟩).imp fun _ => _root_.funext
theorem subgroupInProof_3.idealMemAdjoin (c : R) : IsAlgebraic Ω c → c ∈ (⊥ : IntermediateField Ω R) := g.oneLtValuation.idealMemAdjoin (z := fun _ : Fin 1 => x)
  ⟨fun _ => g.valuationIdentity_7, g.ind.comp Prod.snd Prod.snd_injective⟩ (by rw [rangeIdentity_18, g.top])
theorem subgroupInProof_3.existsMatrixTrace : ∃ (φ : R →ₐ[Ω] R) (c : R), c ≠ 0 ∧ (fun i => c * φ (x i)) = eNNRealIdentity Φ.F x := by
  have v : ∀ O, Over Ω O → ∀ u ∈ span Ω (range x), O.valuation u ≤ valueGroupInProof O (eNNRealIdentity Φ.F x) := fun O o u m =>
    (valuationLeMul_2 o (le_self_pow g.ackMembership (by have := Φ.two; omega) m)).trans_eq (Φ.mNePolynomial R O x (fun _ => o _) (fun _ => o _) g.valuationIdentity_7.1).symm
  obtain ⟨j, z⟩ : ∃ j, eNNRealIdentity Φ.F x j ≠ 0 := by_contra fun c => by
    simpa using (v ⊤ (fun _ => trivial) 1 (one_le.1 g.ackMembership)).trans (cBound_6 (c := 0) fun i => by rw [not_not.1 (not_exists.1 c i), map_zero])
  have a : ∀ u ∈ span Ω (range x), IsAlgebraic (adjoin Ω (range ((eNNRealIdentity Φ.F x j)⁻¹ • eNNRealIdentity Φ.F x))) (u / eNNRealIdentity Φ.F x j) := fun u m =>
    (valuationEqUnder_2 (Ω := adjoin Ω (range ((eNNRealIdentity Φ.F x j)⁻¹ • eNNRealIdentity Φ.F x))) fun O o =>
      (valuationIff_20 O z).1 ((v O (fun c => o (algebraMap Ω _ c)) u m).trans (cBound_6 fun i => (valuationIff_20 O z).2 (by
      rw [div_eq_inv_mul]; exact o ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩)))).isAlgebraic
  have := isAlgebraicAdjoin_5 _ g.top fun i => (div_div_div_cancel_right₀ z (x i) 1).trans (div_one _) ▸ (div_eq_mul_inv (x i / _) _).symm ▸
    (a _ (subset_span ⟨i, rfl⟩)).mul (a 1 (one_le.1 g.ackMembership)).inv
  have d := trdeg_add_eq Ω (adjoin Ω (range ((eNNRealIdentity Φ.F x j)⁻¹ • eNNRealIdentity Φ.F x))) (A := R)
  rw [trdeg_eq_zero (A := R), add_zero, ← g.trdegEqCardinal.cardinalMk_eq_trdeg, Cardinal.mk_fin] at d
  obtain ⟨c, w, e, p, -⟩ := g.oneLtValuation.adjoinEqTop Φ.pos (x := fun _ : Fin 1 => (eNNRealIdentity Φ.F x j)⁻¹ • eNNRealIdentity Φ.F x)
    (fun _ => ⟨⟨g.oneLtValuation.smul (aevalBindMaps g.valuationIdentity_7.1) _, j, inv_mul_cancel₀ z⟩, d⟩) (by rw [rangeIdentity_18, d, one_mul])
  obtain ⟨ψ, q⟩ := g.hom (p.1 0) (p.ackMembership 0)
  refine ⟨(IntermediateField.val _).comp ψ, eNNRealIdentity Φ.F x j * c 0, mul_ne_zero z fun t => (e 0).1 (Subtype.ext t), _root_.funext fun i => ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq₀ z, AlgHom.comp_apply, show ψ (x i) = _ from congrFun q i]
  exact (congrFun (e 0).2 i).symm
theorem subgroupInProof_3.sd (fx : CharZeroIntermediateFieldCondition_7) (nu : ValuationSubringVolumeCondition) (aevalLeMul : CharZeroFiniteDimensionalCondition_2) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [subringPadicAlgCl R] {Y : Type} [Field Y] [subringPadicAlgCl Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = matrixInProof_43 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : mvPowerSeries_3 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.SubringLamCondition ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x := by
  obtain ⟨φ, u, u0, e⟩ := g.existsMatrixTrace
  obtain ⟨_, D, d, m, m1⟩ := linearIndependentMemSubmodule Y g.top (g.oneLtValuation.isIntegralIff Y g.valuationIdentity_7 fun k => ⟨y k, congrFun hy k⟩) g.ackMembership
  have isIntegralZMod : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have b1Impl := N.trdegEqCardinal ht (isIntegralZMod.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_5 _ ty (isAlgebraicAdjoin_10 y)))
  have b2Impl : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.trdegEqCardinal ht g.trdegEqCardinal using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at b2Impl
  have b3Impl : IsTranscendenceBasis ℚ (φ ∘ z) := (b2Impl.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    b2Impl.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z subringPadicAlgCl.fg b2Impl).1
  obtain ⟨⟨E', f'⟩, j0Impl⟩ := fx R _ _ subringPadicAlgCl.fg b3Impl
  replace j0Impl := j0Impl z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.valuationIdentity_7.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.oneLtValuation.aevalBound_6 g.valuationIdentity_7 o))
    fun a => spanIffMvPolynomial.2 ⟨_, g.oneLtValuation.one a, rfl⟩).and (nu Ω R _ _ x (eNNRealIdentity Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.mNePolynomial R O x (fun _ => o _) (fun _ => o _) g.valuationIdentity_7.1).ge) (spanMembership_5 x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => letIToAlgebra (φ : R →+* R) (a / arithmeticEqMvPolynomial E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change letIToAlgebra _ (s • a / _) = s • letIToAlgebra _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← mulIdentity_157]
    exact congrArg (fun w => letIToAlgebra (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t subringPadicAlgCl.fg ht).1, (fx Y _ _ subringPadicAlgCl.fg b1Impl).1, E, f, j0Impl, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ spanMembership_5 x i), c2⟩, rfl, rfl, rfl⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (aevalLeMul Ω Y R _ y a j isIntegralZMod ty fun O o => (valuationLeMul_2 o s).trans
      (pow_le_pow_left' ((g.oneLtValuation.aevalBound_6 g.valuationIdentity_7 o).trans (cBound_6 (Fin.cases (by rw [g.valuationIdentity_7.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact valuationBound_34 k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @adjoinIff R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self j0Impl]
    exact LinearMap.congr_fun s _
end
end UniformBoundedness.ReductionModP.N.K
