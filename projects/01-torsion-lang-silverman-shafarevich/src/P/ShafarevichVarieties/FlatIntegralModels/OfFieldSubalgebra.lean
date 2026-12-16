import P.ShafarevichVarieties.GeneralTypeCase.ArithmeticPointsLogHeightData
import P.ShafarevichVarieties.FlatIntegralModels.OfFieldSubalgebra2
import P.ShafarevichVarieties.FlatIntegralModels.TlMove
import P.ShafarevichVarieties.FlatIntegralModels.DetEqMatrix
import P.ShafarevichVarieties.EffectiveVarietyCounts.IsHomogeneousXPowEmpty
import P.ShafarevichVarieties.FlatIntegralModels.SMemEval

set_option autoImplicit false
namespace ProjectiveVarieties.G
open MvPolynomial hiding funext
open ProjectiveVarieties.B.SpanBoundArithmeticActionCondition UniformBoundedness.ReductionModP.J ProjectiveVarieties.GeneralTypeCase
namespace Vright
variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R]
theorem idealEqLog (A : Subalgebra K R) [IsFractionRing A R] [IsIntegrallyClosed A] (O : ValuationSubring R) {q : R}
    (h : ∀ W : ValuationSubring R, (∀ w ∈ A, w ∈ W ∧ (O.valuation w = 1 → w⁻¹ ∈ W)) → q ∈ W) :
    ∃ a ∈ A, ∃ s ∈ A, O.valuation s = 1 ∧ q = a * s⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Submonoid A, ∀ s, s ∈ S ↔ O.valuation (s : R) = 1 :=
    ⟨{ carrier := {s | O.valuation (s : R) = 1}
       mul_mem' := fun {a b} p r => (map_mul O.valuation (a : R) b).trans (by rw [p, r, mul_one])
       one_mem' := map_one O.valuation }, fun _ => Iff.rfl⟩
  have le : S ≤ nonZeroDivisors A := fun s m =>
    mem_nonZeroDivisors_of_ne_zero fun z => (valuationIff_24.1 ((hS s).1 m)).1 (congrArg Subtype.val z)
  have := isIntegrallyClosed_of_isLocalization (Localization.subalgebra.ofField R _ le) _ le
  have i : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le) R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 this
  have : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le).toSubring R := i
  obtain ⟨a, s, m, e⟩ : q ∈ Localization.subalgebra.ofField R _ le := by_contra fun n => by
    obtain ⟨W, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (Localization.subalgebra.ofField R _ le).toSubring) n
    exact b (h W fun w e => ⟨a (Subalgebra.algebraMap_mem _ (⟨w, e⟩ : A)), fun u => a ⟨1, ⟨w, e⟩, (hS _).2 u, (one_mul _).symm⟩⟩)
  exact ⟨a, a.2, s, s.2, (hS s).1 m, e⟩
theorem aevalEqPolynomial_2 {x : Fin N → R} (l : Fin N) {f : AddSubmonoidSubmoduleCarrier N K} {k : ℕ} (h : f.IsHomogeneous k) :
    eval₂ (algebraMap K R) (fun j => x j / x l) f = aeval x f / x l ^ k := by
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _, EqOnAdjoinAddMemCancelRightTheory.aevalEqPolynomial_2 _ h, inv_pow, div_eq_inv_mul, aeval_def]
theorem rep {x : Fin N → R} {O : ValuationSubring R} {l : Fin N} (x0 : x l ≠ 0) (m : ∀ j, x j / x l ∈ O) {a : R} (h : a ∈ Local K x O) :
    ∃ f g : AddSubmonoidSubmoduleCarrier N K, O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) g) = 1 ∧
      a = eval₂ (algebraMap K R) (fun j => x j / x l) f / eval₂ (algebraMap K R) (fun j => x j / x l) g := by
  obtain ⟨f, g, k, l', hf, hg, y0Impl, m', u, rfl⟩ := h
  refine ⟨f, g, ?_, by rw [aevalEqPolynomial_2 l hf, aevalEqPolynomial_2 l hg, div_div_div_cancel_right₀ (pow_ne_zero k x0)]⟩
  have v : O.valuation (x l' / x l) = 1 := valuationIff_24.2 ⟨div_ne_zero y0Impl x0, m l', by rw [inv_div]; exact m' l⟩
  rw [aevalEqPolynomial_2 l hg, ← div_mul_div_cancel₀ (pow_ne_zero k y0Impl), map_mul, u, ← div_pow, map_pow, v, one_pow, one_mul]
theorem valuationBound_20 {c : ℕ} {J : Type} {G : J → AddSubmonoidSubmoduleCarrier N K} {z : Fin N → R} {l : Fin N} {S : Fin n → Fin N} {ι : Fin c → J} {κ : Fin c → Fin N}
    (D : Fin n → Derivation K R R) (z1Impl : z l = 1) (evalAlgebraMapInProof_6 : ∀ j, eval₂ (algebraMap K R) z (G j) = 0)
    (r : ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) (V : ValuationSubring R) (hV : ∀ t, algebraMap K R t ∈ V) (hVMembership : ∀ j, z j ∈ V)
    (δ : V.valuation (eval₂ (algebraMap K R) z (adjugateEqPerm G ι κ)) = 1) (u : Fin n → R) (hu : ∀ i, ∃ f g : AddSubmonoidSubmoduleCarrier N K,
      V.valuation (eval₂ (algebraMap K R) z g) = 1 ∧ u i = eval₂ (algebraMap K R) z f / eval₂ (algebraMap K R) z g) :
    V.valuation (evalInProof D u) ≤ V.valuation (evalInProof D fun k => z (S k)) := bound D fun i => by
  have k := evalMemM D (algebraMap K R) hV (fun t b => (D b).map_algebraMap _) hVMembership (fun i => G (ι i)) κ (fun i => evalAlgebraMapInProof_6 _) δ
    (M := Submodule.span V (Set.range fun k => natDegreeBound D (z (S k)))) fun j h => by
      by_cases e : j = l
      · rw [e, z1Impl, show natDegreeBound D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
        exact zero_mem _
      · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
        exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨f, g, b, e⟩ := hu i
  have m : ∀ f : AddSubmonoidSubmoduleCarrier N K, eval₂ (algebraMap K R) z f ∈ V := fun f => eval₂_mem (fun _ _ => hV _) hVMembership
  rw [e]
  exact isHomogeneousEqEval D (a := ⟨_, m f⟩) (b := ⟨_, m g⟩) (valuationIff_24.1 b).2.2 (k f) (k g)
theorem valuationLtOne {D : Fin n → Derivation K R R} {m : ℕ} {g : R} (h : GT.Regular D m g) : UniformBounds.TwoFamGenSymData D m (fun _ => 1) g := fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
  rw [e, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _
end Vright
open Vright in
theorem cutRangeIdentityMap : EffectiveChartAtData → ValuationSubringOverCondition_2 → IdealSpanCondition_5 := by
  intro o instNoIndexOfNat N n K R _ _ _ _ x y D O ⟨d, I, smImpl, cut, rangeIdentity_3⟩ isHomogeneousIdentity hO
  have m₀ : IdealMvPolynomialCutMoveData n d 0 0 I := ⟨cut, smImpl.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (smImpl.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨q, G, hG⟩ := B.hDataConditionGt_2.evalEqZero_3 I d
  have g1 := fun j => (hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨frameInProof_97, -, ⟨hd, sc', e, γ, can⟩, -⟩ := B.hDataConditionGt_2.inrBoundIdentity_7 o.toIdealIdentitySummandData.toRingsProductRootAdaptData.toCramerGeneratesSolutionsGlobalData.toInrGtFlowData.toSmoothHypersurfacesSatGenFlowData o.adjoinEqTop_2 m₀ g1 fun f p => B.hDataConditionGt_2.aevalEqSpan ((hG f).2 p)
  have nN : n + 1 ≤ N := ((o.bGt N n K _).2 smImpl).2.2 inferInstance
  have bddSigmaLe : x ≠ 0 := fun z => (ProjectiveVarieties.W.ContainsSpecialLinearModelCondition.isPrimeIdentity o.sat m₀).2.2 ⟨0, by omega⟩
    ((rangeIdentity_3.1 _ 1 (isHomogeneous_X K _)).2 ((aeval_X x _).trans (congrFun z _)))
  obtain ⟨B, hB, dom, ⟨l, x0, matrixMembership_4⟩, h4⟩ := instNoIndexOfNat N K R x O bddSigmaLe hO
  have onePoint_3 := (h4 l x0).1 matrixMembership_4
  have mBImpl : ∀ a, a ∈ Local K x O ↔ a ∈ B := fun a => by rw [← hB]; rfl
  have mvPolynomialInProof_10 : ∀ j, aeval x (G j) = 0 := fun j => (rangeIdentity_3.1 _ _ (hd j)).1 (g1 j).1
  have z1Impl : (fun j => x j / x l) l = 1 := div_self x0
  have evalAlgebraMapInProof_6 : ∀ j, eval₂ (algebraMap K R) (fun j => x j / x l) (G j) = 0 := fun j => by rw [aevalEqPolynomial_2 l (hd j), mvPolynomialInProof_10, zero_div]
  obtain ⟨S, ι, κ, valuationSubringInProof_7, r⟩ : ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N),
      O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (adjugateEqPerm G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := by
    obtain ⟨φ, w, -, b, e⟩ := mvPolynomialEqT (algebraMap K R) hO matrixMembership_4
    obtain ⟨S, ι, κ, -, u, r⟩ := o.hMap_18 N n 0 0 _ d K O _ φ G _ l w hd can (Subtype.ext ((b l).trans z1Impl)) fun j => Subtype.ext ((e _).trans (evalAlgebraMapInProof_6 j))
    exact ⟨S, ι, κ, (congrArg O.valuation (e _)).symm.trans ((O.valuation_eq_one_iff _).1 u), r⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := EqOnAdjoinAddMemCancelRightTheory.mvPolynomialEqEval (top_le_iff.1 (rangeIdentity_3.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ x0]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have sBImpl : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.hMap_38 N _ d K R _ G x l hd sc'
    ⟨bddSigmaLe, fun f k h => (SetLike.ext_iff.1 frameInProof_97 f).trans (rangeIdentity_3.1 f k h)⟩ x0
  have powBoundInProof_14 := o.hMap_40 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have iterateAttributeLe : ∀ w, w ∈ Algebra.adjoin K (Set.range fun j => x j / x l) ↔ ∃ f : AddSubmonoidSubmoduleCarrier N K, eval₂ (algebraMap K R) (fun j => x j / x l) f = w :=
    fun w => by rw [Algebra.adjoin_range_eq_range_aeval]; rfl
  have AB : Algebra.adjoin K (Set.range fun j => x j / x l) ≤ B := Algebra.adjoin_le (Set.range_subset_iff.2 onePoint_3)
  have nlImpl : ∀ a : R, (∀ O' : ValuationSubring R, Local K x O ⊆ O' → a ∈ O') → a ∈ Local K x O := fun a h => by
    obtain ⟨a, measureInProof_2, s, ms, u, rfl⟩ := Vright.idealEqLog (Algebra.adjoin K (Set.range fun j => x j / x l)) O fun W hW => h W fun w m => by
      obtain ⟨f, g, u, rfl⟩ := rep x0 matrixMembership_4 m
      rw [div_eq_mul_inv]
      exact mul_mem (hW _ ((iterateAttributeLe _).2 ⟨f, rfl⟩)).1 ((hW _ ((iterateAttributeLe _).2 ⟨g, rfl⟩)).2 u)
    exact (mBImpl _).2 (mul_mem (AB measureInProof_2) ((dom s (AB ms)).2 u))
  have δ0 := (valuationIff_24.1 valuationSubringInProof_7).1
  have ackBound_4 : (evalInProof D fun k => x (S k) / x l) ≠ 0 := fun b => by
    have h := valuationBound_20 D z1Impl evalAlgebraMapInProof_6 r ⊤ (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
      (valuationIff_24.2 ⟨δ0, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) y fun i => by
        obtain ⟨a, b, b0Impl, e⟩ := IsFractionRing.div_surjective (Algebra.adjoin K (Set.range fun j => x j / x l)) (y i)
        obtain ⟨f, efImpl⟩ := (iterateAttributeLe _).1 a.2
        obtain ⟨g, eg⟩ := (iterateAttributeLe _).1 b.2
        refine ⟨f, g, valuationIff_24.2 ⟨fun z => nonZeroDivisors.ne_zero b0Impl (Subtype.ext (eg.symm.trans z)), ValuationSubring.mem_top _,
          ValuationSubring.mem_top _⟩, ?_⟩
        rw [efImpl, eg]
        exact e.symm
    have j1Impl : evalInProof D y = 1 := (congrArg Matrix.det (Matrix.ext fun a b => (isHomogeneousIdentity.dual a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
    rw [b, j1Impl, map_zero, map_one] at h
    exact not_lt.2 h zero_lt_one
  refine ⟨⟨fun k => x (S k) / x l, ⟨fun k => (mBImpl _).2 (onePoint_3 _), ackBound_4, fun u hu => valuationBound_20 D z1Impl evalAlgebraMapInProof_6 r O hO matrixMembership_4 valuationSubringInProof_7 u fun i => rep x0 matrixMembership_4 (hu i)⟩,
    fun M g coeffIffRange => nlImpl _ fun W hW => (valuationIffPow ackBound_4 M).1 ?_⟩, nlImpl⟩
  have BallEvalCondition : ∀ a ∈ B, a ∈ W := fun a m => hW ((mBImpl a).2 m)
  have hEvalIdentity_12 := AB ((iterateAttributeLe _).2 ⟨adjugateEqPerm G ι κ, rfl⟩)
  have hValuationEqValuationIff : W.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (adjugateEqPerm G ι κ)) = 1 := valuationIff_24.2 ⟨δ0, BallEvalCondition _ hEvalIdentity_12, BallEvalCondition _ ((dom _ hEvalIdentity_12).2 valuationSubringInProof_7)⟩
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _] at hValuationEqValuationIff
  have hUniformBoundsEqBy : UniformBounds.subringInProof_4 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ IsHomogeneousXPowEmptyTheory.inlEqOne n) := by
    have := IsHomogeneousXPowEmptyTheory.isHomogeneousIdentity (IsHomogeneousXPowEmptyTheory.inlEqOne n) isHomogeneousIdentity
    rwa [show y ∘ IsHomogeneousXPowEmptyTheory.inlEqOne n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  exact (o.effectiveInProof_6 N n d 0 M K K R _ Empty Unit (algebraMap K R) G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd
    (fun _ => ((o.gen N K _ G).1 R _ x).1.2 ⟨bddSigmaLe, mvPolynomialInProof_10⟩) (fun t => Subalgebra.algebraMap_mem _ _) (fun i => i.elim0)
    (top_le_iff.1 (rangeIdentity_3.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) hUniformBoundsEqBy (IsHomogeneousXPowEmptyTheory.valuationLtOne (IsHomogeneousXPowEmptyTheory.inlEqOne n) (Vright.valuationLtOne coeffIffRange)) W
    (fun a => BallEvalCondition _ (B.algebraMap_mem a)) (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ)
    fun _ => ⟨r, x0, fun j => BallEvalCondition _ (onePoint_3 j), hValuationEqValuationIff⟩).trans_eq (congrArg (W.valuation · ^ M)
      (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
end ProjectiveVarieties.G
