import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.SeparableDerivations.TransitionMap2
import P.TranscendenceValuations.AlgebraicIndependenceCount.MulIdentityNatAbs
import P.TranscendenceValuations.AlgebraicIndependenceCount.ProveClosedDistanceConstraints
set_option autoImplicit false
namespace UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.S
open MvPolynomial Set
theorem aevalIff_2 {k L W σ : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {w : Option σ → W} {r : Option σ → L} {R : MvPolynomial (Option σ) k}
    (h : ∀ P, aeval w P = 0 ↔ R ∣ P) (p : Prime R) (i : AlgebraicIndependent k fun s => r (some s)) (y : aeval r R = 0) (P : MvPolynomial (Option σ) k) : aeval r P = 0 ↔ aeval w P = 0 := by
  obtain ⟨Q, -, -, q1Impl, q2Impl⟩ := UniformBounds.InjectiveOfLinearIndependentIsTheory.qDvdA r i R p.ne_zero y
  refine ⟨fun u => (h P).2 (((p.irreducible.dvd_iff.1 (q2Impl R y)).resolve_left fun v => (v.map (aeval r)).ne_zero q1Impl).dvd.trans (q2Impl P u)), fun u => ?_⟩
  obtain ⟨S, rfl⟩ := (h P).1 u
  rw [map_mul, y, zero_mul]
theorem matrixGtEval (uniformPoints_50 : UniformPoints.S.MvPolynomialTotalDegreeCondition_31) (uniformPoints_22 : UniformPoints.S.MvPolynomialAevalCondition_13) (uniformPoints_25 : UniformPoints.S.GeneralTypeIsTranscendenceBasis) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.S.TM := by
  intro va mp existsSubalgebraIsAlgebraic k L _ _ _ _ _ N δ X ξ isUnitComap id top
  refine ⟨existsSubalgebraIsAlgebraic va k L N δ X ξ isUnitComap id top, fun W _ _ gt => ?_⟩
  classical
  obtain e | ⟨⟨j₀⟩⟩ := isEmpty_or_nonempty (W →ₐ[k] L)
  · exact ((ENat.card_eq_zero_iff_empty _).2 e).trans_le zero_le
  have fg := UniformBounds.IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top
  have := mp k L W fg gt
  obtain ⟨d, sumSubDistribSubEqAddNegGt, w, tb, mapDomainEqDegree, h⟩ := uniformPoints_25 va k L N δ X ξ isUnitComap id top W gt ⟨j₀⟩
  obtain ⟨c, polynomialEqMvPolynomial⟩ : ∃ c, (δ + 2) ^ 2 ^ (N + 16) = c := ⟨_, rfl⟩
  obtain ⟨n1, n2Impl⟩ := dNotMemAdjoin sumSubDistribSubEqAddNegGt polynomialEqMvPolynomial
  refine le_trans ?_ (Nat.cast_le.2 n2Impl)
  rw [polynomialEqMvPolynomial] at h
  clear n2Impl polynomialEqMvPolynomial
  choose a b a1 b1Impl b0Impl e using h
  have argInProof : ∀ (j : W →ₐ[k] L) (P : MvPolynomial (Option (Fin d)) k), aeval (fun o => j (w o)) P = 0 ↔ aeval w P = 0 := fun j P => by rw [← comp_aeval_apply, map_eq_zero]
  have sumLeMul : ¬ AlgebraicIndependent k w := fun q => (AlgebraicIndependent.option_iff.1
    ((_root_.funext fun o => by cases o <;> rfl : w = fun o : Option (Fin d) => o.elim (w none) (w ∘ some)) ▸ q :)).2 (tb.isAlgebraic.1 _)
  have algebraicIndependentElim : ∀ j : W →ₐ[k] L, AlgebraicIndependent k fun s => j (w (some s)) := fun j => tb.1.map' j.injective
  have r := uniformPoints_22 k L N δ X ξ isUnitComap id top c n1 (Fin d) (a j₀) (b j₀) (a1 j₀) (b1Impl j₀)
  rw [← (_root_.funext (e j₀) : (fun o => j₀ (w o)) = _)] at r
  obtain ⟨R, r1, -, r2⟩ := r (algebraicIndependentElim j₀) fun q => sumLeMul (.of_comp j₀ q)
  have addBound : ∀ P, aeval w P = 0 ↔ R ∣ P := fun P => (argInProof j₀ P).symm.trans ((SetLike.ext_iff.1 r1 P).trans Ideal.mem_span_singleton)
  have tendstoGtAtTop : R ≠ 0 := fun q => sumLeMul (algebraicIndependent_iff.2 fun P z => zero_dvd_iff.1 (q ▸ (addBound P).1 z))
  have residueEqZero : Prime R := (Ideal.span_singleton_prime tendstoGtAtTop).1 (r1 ▸ (RingHom.ker_isPrime _ : (ValuationHeightToolkit.colLeSpan k fun o => j₀ (w o)).IsPrime))
  obtain ⟨β, hβ⟩ : ∃ β : (Fin N → Fin (c + 1)) → L, ∀ a : MvPolynomial (Fin N) k, a.totalDegree ≤ c → ∃ t : _ → k, ∑ l, t l • β l = aeval ξ a := ⟨_, optionEquivLeftEqZero ξ⟩
  have : ∀ j : W →ₐ[k] L, ∃ p : Option (Option (Fin d)) × (Fin N → Fin (c + 1)) → k, ev p (natDegreeEqQ β none) ≠ 0 ∧ ∀ o, ev p (natDegreeEqQ β (some o)) / ev p (natDegreeEqQ β none) = j (w o) := fun j => by
    choose t ht using fun o => hβ _ (a1 j o)
    obtain ⟨u, hu⟩ := hβ _ (b1Impl j)
    refine ⟨fun q => q.1.elim u t q.2, ?_, fun o => ?_⟩
    · rw [sumIdentity_415]
      exact hu.trans_ne (b0Impl j)
    · rw [sumIdentity_415, sumIdentity_415, e, ← ht, ← hu]
      rfl
  choose p p0 hp using this
  obtain ⟨H, h1, h2⟩ := hom R r2 (natDegreeEqQ β) (totalDegreeLeOne_5 β)
  obtain ⟨T, t1, t2⟩ := proveClosedDistanceConstraints k fun _ : Unit => H
  obtain ⟨𝒵, z1Impl, z2Impl, powMemAddSubmonoid⟩ := uniformPoints_50 k _ _ T fun A m => (t1 A m).elim fun _ l => l.trans h1
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at z1Impl
  choose Z m1 prodEqMul using fun j => mem_sUnion.1 (z2Impl.ge ((t2 (p j)).1 fun _ => (h2 _ (p0 j)).2 (by
    rw [_root_.funext (hp j)]
    exact (argInProof j R).2 ((addBound R).2 dvd_rfl))))
  refine (ENat.card_le_card_of_injective (f := fun j => (⟨Z j, m1 j⟩ : 𝒵)) fun j j' q => ?_).trans z1Impl
  obtain ⟨κ, _, z, tendstoGtAtTop_2⟩ := existsIsTranscendenceBasisElim_2 fg (algebraicIndependentElim j)
  obtain ⟨D, isHomogeneousIdentity, -⟩ := (vEqZero k L fg _ _ tendstoGtAtTop_2).1
  obtain ⟨g, hg⟩ := ackMembership β (w := w) (powMemAddSubmonoid _ (m1 j)) (fun x m n i => mvPolynomialEqT w mapDomainEqDegree _
    (aevalIff_2 (r := fun o => ev x (natDegreeEqQ β (some o)) / ev x (natDegreeEqQ β none)) addBound residueEqZero i ((h2 _ n).1 ((t2 x).2 (z2Impl.le (mem_sUnion.2 ⟨_, m1 j, m⟩)) ())))) (prodEqMul j) (p0 j) (fun s => D (.inl s)) fun s t => by
      rw [hp]
      exact (isHomogeneousIdentity.dual (.inl s) (.inl t)).trans (if_congr Sum.inl_injective.eq_iff rfl rfl)
  have u : ∀ i : W →ₐ[k] L, p i ∈ Z j → ∀ o, i (w o) = g (w o) := fun i m o => by rw [← hp, hg _ m, mul_div_cancel_right₀ _ (p0 i)]
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k w x).1 (mapDomainEqDegree.ge trivial)
  rw [map_div₀, map_div₀, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, _root_.funext (u j (prodEqMul j)),
    _root_.funext (u j' ((congrArg Subtype.val q : Z j = Z j').ge (prodEqMul j')))]
end UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.S
