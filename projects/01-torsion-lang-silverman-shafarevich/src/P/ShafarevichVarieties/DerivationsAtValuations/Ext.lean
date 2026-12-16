import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.AlternantForms.AtPrimeLocalization
import P.ShafarevichVarieties.DerivationsAtValuations.MatrixEqSpan

set_option autoImplicit false
namespace ProjectiveVarieties.UnitMulMemIffMemCanonicalTheory
open MvPolynomial IsLocalRing
variable {N n d a b : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem mvPolynomialIdentity {J : Ideal (AddSubmonoidSubmoduleCarrier N O)} {e : ℕ} {γ : singleIdentityLeD N n a O} (hγ : IsHomogeneousEvalCondition n a b e J γ) {L' : Type} [Field L'] (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L') (hO : O'.comap φ = O) (hx : subringInProof_3 J (φ.comp O.subtype) x) (hXMemValuationSubring : ∀ i, x i ∈ O')
    (i : Fin N) (hi : O'.valuation (x i) = 1) : ∃ S, O'.valuation (eval₂ (φ.comp O.subtype) x (γ i S)) = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O →+* O', O'.subtype.comp ψ = φ.comp O.subtype :=
    ⟨(φ.comp O.subtype).codRestrict O' fun y => ValuationSubring.mem_comap.1 (hO.ge y.2), rfl⟩
  obtain ⟨x', rfl⟩ : ∃ x' : Fin N → O', O'.subtype ∘ x' = x := ⟨fun i => ⟨x i, hXMemValuationSubring i⟩, rfl⟩
  have e1 : ∀ f : AddSubmonoidSubmoduleCarrier N O, ((eval₂ ψ x' f : O') : L') = eval₂ (φ.comp O.subtype) (O'.subtype ∘ x') f := fun f => by
    rw [← hψ]
    exact eval₂_comp_left O'.subtype ψ x' f
  have e2 : ∀ f, residue O' (eval₂ ψ x' f) = eval₂ ((residue O').comp ψ) (residue O' ∘ x') f := eval₂_comp_left _ _ _
  have xiImpl : (residue O' ∘ x') i ≠ 0 := (residue_ne_zero_iff_isUnit _).2 ((O'.valuation_eq_one_iff (x' i)).2 hi)
  obtain ⟨w, c, li, -, c0, hvImpl⟩ := hγ.2 _ ((residue O').comp ψ) (residue O' ∘ x') (fun z => xiImpl (congrFun z i)) fun f hf => by
    rw [← e2, show eval₂ ψ x' f = 0 from Subtype.ext ((e1 f).trans (hx.2 f hf)), map_zero]
  obtain ⟨S, hS⟩ := ProjectiveVarieties.LatticeSubmoduleCondition_2.singleMemSubmodule li
  refine ⟨fun _ => S, ?_⟩
  rw [← e1]
  refine (O'.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 ?_)
  rw [e2, hvImpl]
  exact mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ xiImpl)) (Finset.prod_ne_zero_iff.2 fun _ _ => hS)

theorem ext {L' : Type} [Field L'] (O' : ValuationSubring L') (ρ : O →+* O') (tendstoGtAtTop : ∀ u, ρ u = 0 → u = 0)
    (powIdentity_6 : ∀ u, IsUnit (ρ u) → IsUnit u) : ∃ φ : L →+* L', (∀ u : O, φ u = ρ u) ∧ O'.comap φ = O := by
  have inj : Function.Injective (O'.subtype.comp ρ) := (injective_iff_map_eq_zero _).2 fun u z => tendstoGtAtTop u (Subtype.ext z)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* L', ∀ u : O, φ u = ρ u := ⟨IsFractionRing.lift inj, fun u => IsFractionRing.lift_algebraMap inj u⟩
  refine ⟨φ, hφ, ValuationSubring.ext _ _ fun y => ?_⟩
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_contra hn
    have hi := (O.mem_or_inv_mem y).resolve_left hn
    have y0Impl : y ≠ 0 := fun z => hn (by rw [z]; exact O.zero_mem)
    have e : (ρ ⟨y⁻¹, hi⟩ : L') * φ y = 1 := by
      rw [← hφ, ← map_mul]
      exact (congrArg φ (inv_mul_cancel₀ y0Impl)).trans (map_one φ)
    obtain ⟨v, hvImpl⟩ := (powIdentity_6 ⟨y⁻¹, hi⟩ (IsUnit.of_mul_eq_one ⟨φ y, hy⟩ (Subtype.ext e))).exists_right_inv
    have e' : y⁻¹ * (v : L) = 1 := congrArg Subtype.val hvImpl
    rw [inv_mul_eq_one₀ y0Impl] at e'
    exact hn (by rw [e']; exact v.2)
  · rw [show φ y = _ from hφ ⟨y, hy⟩]
    exact Subtype.prop _

theorem existsMvPolynomialAeval {J : Ideal (AddSubmonoidSubmoduleCarrier N O)} (h : IsUnitIdealCondition J) (l : Fin N → O) (hl : ∃ i, IsUnit (l i)) : ∃ (L' : Type) (_ : Field L') (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O ∧ subringInProof_3 J (φ.comp O.subtype) x ∧ (∀ i, x i ∈ O') ∧
      O'.valuation (∑ i, φ (l i) * x i) = 1 := by
  obtain ⟨Q, P, hQ, hP, hjj_2, MvPolynomialIccCondition, LatticeSubmoduleCondition, endInProof_4, memOfValuationLeOne, -⟩ := h l hl
  obtain ⟨L', _, O', π, hAlgebraMapNeZero_2, adicCompletionInProof_2⟩ : ∃ (L' : Type) (_ : Field L') (O' : ValuationSubring L') (π : AddSubmonoidSubmoduleCarrier N O →+* O'),
      (∀ r, π r = 0 ↔ r ∈ Q) ∧ ∀ r, IsUnit (π r) ↔ r ∉ P := ⟨_, inferInstance, SubgroupEquivSubCondition.surjectiveIffValuation MvPolynomialIccCondition⟩
  obtain ⟨φ, hφ, hO⟩ := ext O O' (π.comp C) (fun u z => LatticeSubmoduleCondition u ((hAlgebraMapNeZero_2 _).1 z)) fun u z => by
    by_contra hn
    exact (adicCompletionInProof_2 _).1 z (endInProof_4 (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hn)))
  have ev : ∀ f : AddSubmonoidSubmoduleCarrier N O, eval₂ (φ.comp O.subtype) (fun i => (π (X i) : L')) f = π f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C u => rw [eval₂_C]; exact hφ u
    | add p q hp hq => rw [eval₂_add, hp, hq, map_add]; rfl
    | mul_X p i hp => rw [eval₂_mul, eval₂_X, hp, map_mul]; rfl
  have smImpl : ∑ i, φ (l i) * (π (X i) : L') = π (∑ i, C (l i) * X i) := by
    rw [← ev, eval₂_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval₂_mul, eval₂_C, eval₂_X]; rfl
  have u1 : O'.valuation (∑ i, φ (l i) * (π (X i) : L')) = 1 := by
    rw [smImpl]
    exact (O'.valuation_eq_one_iff _).1 ((adicCompletionInProof_2 _).2 memOfValuationLeOne)
  refine ⟨L', inferInstance, φ, O', fun i => π (X i), hO, ⟨fun z => ?_, fun f hf => ?_⟩, fun i => (π (X i)).2, u1⟩
  · have : ∀ i, (π (X i) : L') = 0 := congrFun z
    simp only [this, mul_zero, Finset.sum_const_zero, map_zero] at u1
    exact zero_ne_one u1
  · rw [ev, (hAlgebraMapNeZero_2 f).2 (hjj_2 hf)]
    rfl

theorem isOpenMemTarget (o : CramerGeneratesSolutionsGlobalData) (I : Ideal (AddSubmonoidSubmoduleCarrier N L)) (h : IdealMvPolynomialCutMoveData n d a b (I.comap (map O.subtype))) : CondSuccCondition n a b O 1 I := by
  have fl : Flat (I.comap (map O.subtype)) := fun u f u0 m => by
    rw [Ideal.mem_comap, map_mul, map_C] at m
    exact (Ideal.unit_mul_mem_iff_mem I ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 m
  obtain ⟨J, hJImpl, finsuppAntidiagIffDegree, rfl⟩ : ∃ J : Ideal (AddSubmonoidSubmoduleCarrier N O), IdealMvPolynomialCutMoveData n d a b J ∧ IsUnitIdealCondition J ∧ J.map (map O.subtype) = I :=
    ⟨_, h, o.globalInProof_11 N n d a b O _ h fl, (o.closure N L L O O (RingHom.id O) I fun _ => rfl).1⟩
  obtain ⟨-, on, can, -⟩ := (o.sat N O J).2.2.2.2.2.2 L O.subtype
  obtain ⟨e, γ, hγ⟩ := hJImpl.canonical
  refine ⟨⟨e, _, can n a b e γ hγ, fun l S α => ?_, fun L' _ φ O' x hO hx hXMemValuationSubring ⟨i, hi⟩ => ?_⟩, fun l canInProof ⟨i, hi⟩ => ?_⟩
  · rw [coeff_map]
    exact Subtype.prop _
  · obtain ⟨S, hS⟩ := mvPolynomialIdentity O hγ φ O' x hO ((on L' φ x).1.1 hx) hXMemValuationSubring i hi
    refine ⟨i, S, ?_⟩
    rw [map_one, map_one, eval₂_map, hS]
  · obtain ⟨L', _, φ, O', x, h1, h2, h3, h4⟩ := existsMvPolynomialAeval O finsuppAntidiagIffDegree (fun i => ⟨l i, canInProof i⟩) ⟨i, (O.valuation_eq_one_iff _).2 hi⟩
    refine ⟨L', inferInstance, φ, O', x, h1, (on L' φ x).1.2 h2, h3, ?_⟩
    rw [map_one, map_one]
    exact h4.ge
end ProjectiveVarieties.UnitMulMemIffMemCanonicalTheory

namespace ProjectiveVarieties
theorem projectiveVarietiesMap_6 : CramerGeneratesSolutionsGlobalData → ValuationSubringCondition_9 := fun o _ _ _ _ _ _ _ _ O _ h => UnitMulMemIffMemCanonicalTheory.isOpenMemTarget O o _ h.2
end ProjectiveVarieties
