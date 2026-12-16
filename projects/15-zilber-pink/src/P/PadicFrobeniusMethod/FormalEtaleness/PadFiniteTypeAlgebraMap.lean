import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesIsRegular
import P.PadicFrobeniusMethod.WeightSupportedMatrices.HomExtOfCompEq
import P.PadicFrobeniusMethod.FormalEtaleness.DualNumberEps
import P.PadicFrobeniusMethod.FormalEtaleness.ComapLeComapIffOfSurjectivePrimeSpectrum
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open PadicFrobenius MvPowerSeries AlgebraicNumbersCondition
open Ideal (span)

section
variable {p m : ℕ} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
theorem AlgebraicNumbersCondition.natDegreeEqQ (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (hS : IsRegularIsAdicCompleteCondition p S) {η : R →+* S} (h : EtaleIdealCondition p η) : KInProof p η := fun B _ => el p R S B η hp hS h

theorem AlgebraicNumbersCondition.aevalIdentity_5 {P : Ideal A} (c : IsAdicComplete P A) : IsAdicComplete (P.comap (constantCoeff (σ := Fin m))) (SubmoduleSystemMatrixCondition m A) := by
  have : P.comap (constantCoeff (σ := Fin m)) = P.map C ⊔ MvPowerSeriesSliceCondition.idealMvPowerSeries_5 (Fin m) A := le_antisymm (fun f hf => by
    obtain ⟨g, e, -⟩ := MvPowerSeriesSliceCondition.mulEqSubring f
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)) (Ideal.mem_sup_right (sum_mem fun i _ =>
      Ideal.mul_mem_right _ _ (MvPowerSeriesSliceCondition.idealMembership_3 i)))) (sup_le (Ideal.map_le_iff_le_comap.2 fun a h => by simpa using h)
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp)))
  rw [this]
  exact MvPowerSeriesSliceCondition.isAdicCompleteMvPowerSeries c

theorem AlgebraicNumbersCondition.etaleLamIdeal {U V : PadEtaleLamMvPolynomialMvPowerData p A m} {π : U.S →+* V.S} (h : MvPolynomialIsHomogeneousCondition U V π) : EtaleIdealCondition p π := by
  obtain ⟨f, f1, f2⟩ := U.etaleLam
  obtain ⟨g, g1, g2⟩ := V.etaleLam
  refine ⟨Ideal.quotientMap _ π (comapIffValuation_19 π), etaleInProof_7 f1 ?_, rfl⟩
  convert g1
  refine Ideal.Quotient.ringHom_ext ?_
  rw [RingHom.comp_assoc, f2, g2]
  exact MvPolynomial.ringHom_ext (fun w => by simp [show π (U.j w) = V.j w from DFunLike.congr_fun h.1 w]) fun i => by simp [h.2]

theorem valuationSubringInProof_5.perfectFieldResidueField (h : valuationSubringInProof_5 p A) (w : A) : ∃ a b, w = a ^ p + p * b := by
  have := Ideal.Quotient.nontrivial_iff.2 h.2.2.1.ne_top
  have := (Ideal.Quotient.mk (idealValuationSubring p A)).domain_nontrivial
  obtain ⟨a, b, e⟩ := h.2.2.2 _ (Polynomial.monic_X_pow_sub_C w h.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C h.1.pos]; exact Nat.cast_pos.2 h.1.pos)
  refine ⟨a, -b, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at e
  linear_combination -e
end

theorem padEtaleLam (el : IdealIsAdicCompleteCondition) (e1 : ProdSymCondition) : SubmoduleNonnegativeCondition := fun p W _ m U hW z hz => by
  have L := natDegreeEqQ el hW.1 U.pad U.etaleLam
  refine ⟨?_, fun θ hθ r h hr => ?_⟩
  · have := normLeCardCondition L hW.2.1.2 (Ideal.mem_span_singleton_self _) (AlgebraicNumbersCondition.aevalIdentity_5 hW.2.1.2) z
    rwa [show z.comp U.j = RingHom.id W from hz] at this
  have := (e1 p W m U hW).1
  obtain ⟨s, a, b⟩ := detLog L hz hθ.1 hθ.2.1 hθ.2.2 (fun f => (MvPowerSeriesSliceCondition.mulEqSubring f).imp fun _ => And.left) (fun B _ I c => MvPowerSeriesSliceCondition.existsMvPowerSeries c)
    (span {(p : U.S), h}) (Ideal.subset_span (.inl rfl)) r (by rwa [Ideal.map_span, Set.image_pair, map_natCast])
  exact ⟨s, a ▸ isUnit_one, b⟩

theorem padEtaleLam_3 (el : IdealIsAdicCompleteCondition) : IsHausdorffCondition := fun p W _ m U hW => by
  have L := natDegreeEqQ el hW.1 U.pad U.etaleLam
  obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ := normLeCardCondition L U.pad.2 (Ideal.mem_span_singleton_self _) (AlgebraicNumbersCondition.aevalIdentity_5 U.pad.2) (RingHom.id _)
  obtain ⟨d, hd⟩ := evalGtElim θ h1 h2 h3
  refine ⟨fun V π => etaleLamIdeal, d, hd, fun T _ u δ c => differentialEqAevalAeval L hd c (D := δ.toLinearMap.toAddMonoidHom.comp u.toAddMonoidHom)
    (fun a b => (congrArg δ (u.map_mul a b)).trans (δ.leibniz _ _)) (perfectFieldResidueField hW.perfectFieldResidueField c (u := u.comp U.j) δ), fun τ hτ =>
    ⟨_, idealQuotientMap _ MvPolynomial.C hW.2.2.1 ?_ ?_ fun B _ I => arithmeticEqMvPolynomial L hd hτ I, rfl⟩⟩
  · exact RingHom.finiteType_algebraMap.2 inferInstance
  obtain ⟨f, f1, f2⟩ := U.etaleLam
  have : ((f.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C).FiniteType :=
    ((RingHom.FiniteType.of_finitePresentation f1.2).comp (.of_surjective _ Ideal.Quotient.mk_surjective)).comp
      (RingHom.finiteType_algebraMap.2 inferInstance)
  convert this using 1
  rw [f2]
  ext w
  simp

theorem zMod_11 (el : IdealIsAdicCompleteCondition) (e1 : ProdSymCondition) : NontrivialIsSaturatedCondition := fun p W _ m U hW => by
  have ms : ∀ {A : Type} [CommRing A] {a : A}, a ∈ idealValuationSubring p A ↔ (p : A) ∣ a := Ideal.mem_span_singleton
  refine ⟨fun 𝒪 h i => ?_, fun V π hπ => ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      intro f hf
      obtain ⟨f, rfl⟩ := h f fun z a b => (dvd_pow_self _ i.succ_ne_zero).trans (hf z a b)
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih f fun z a b => ?_)
      obtain ⟨c, e⟩ := hf z a b
      rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
      exact ⟨c, hW.2.1.1.1 e⟩
  have L := natDegreeEqQ el hW.1 V.pad (etaleLamIdeal hπ)
  obtain ⟨f, hf, e⟩ := etaleLamIdeal hπ
  have sc : ∀ z : V.S →+* W, z.comp π ∈ U.mvPowerSeries_2 ↔ z ∈ V.mvPowerSeries_2 := fun z => by
    show (z.comp π).comp U.j = _ ↔ z.comp V.j = _
    rw [RingHom.comp_assoc, hπ.1]
  have key : ∀ b, ¬ (p : V.S) ∣ b → ∃ a, ¬ (p : U.S) ∣ a ∧ ∀ z ∈ U.mvPowerSeries_2, ¬ (p : W) ∣ z a →
      ∃ z' : V.S →+* W, z'.comp π = z ∧ ¬ (p : W) ∣ z' b := fun b hb => by
    obtain ⟨a, a1, a2⟩ := idealEqP hf e (b := b) fun h => hb (ms.1 ((e1 p W m V hW).2.1 h))
    refine ⟨a, mt ms.2 a1, fun z hz h => ?_⟩
    have mulMemAdjoin : ∀ w, z (U.j w) = w := DFunLike.congr_fun hz
    have := hW.2.2.1
    obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := a2 _ (Ideal.comap_isMaximal_of_surjective z (K := idealValuationSubring p W) fun w => ⟨_, mulMemAdjoin w⟩) (comapIffValuation_19 z) (mt ms.1 h)
    obtain ⟨y, hy, rfl⟩ := (e1 p W m V hW).2.2.1 Q q1Impl
    obtain ⟨y', y1Impl, y2⟩ := L.intermediateFieldEqTrdeg hW.2.1.2 (Ideal.mem_span_singleton_self _) z y fun r => by
      have : y (π (r - U.j (z r))) ∈ idealValuationSubring p W := q3Impl.ge (Ideal.mem_comap.2 (by rw [map_sub, mulMemAdjoin, sub_self]; exact zero_mem _))
      rwa [map_sub, map_sub, show y (π (U.j (z r))) = z r from DFunLike.congr_fun ((sc y).2 hy) (z r)] at this
    exact ⟨y', y2, fun h => q2Impl (Ideal.mem_comap.2 (by simpa using sub_mem (ms.2 h) (y1Impl b)))⟩
  have G : ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ idealValuationSubring p V.S ≤ Q' ∧ Q'.comap π = P := fun P Q hP hQ l h => valuationLtOne hf e hP hQ
    ((Ideal.span_singleton_le_iff_mem _).2 l) ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast π p ▸ Ideal.mem_comap.1 (h l))) h
  refine ⟨fun 𝒪 h b hb => by_contra fun c => ?_, fun 𝒪 hV h b hb => ?_, fun hU hV => ?_, fun P Q hP hQ l h =>
    (G P Q hP hQ l h).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩⟩
  · obtain ⟨a, a1, a2⟩ := key b c
    refine a1 (h a fun z z1Impl z2Impl => by_contra fun k => ?_)
    obtain ⟨y, rfl, y2⟩ := a2 z z1Impl k
    exact y2 (hb y ((sc y).1 z1Impl) z2Impl)
  · refine ms.1 (AlgebraicNumbersCondition.mvPolynomialEqAdjoin hf e hV (K := span {(p : V.S), b}) (Ideal.span_mono (Set.singleton_subset_iff.2 (.inl rfl)))
      (fun a ha => ms.2 (h a ?_)) (Ideal.subset_span (.inr rfl)))
    rintro _ z1Impl ⟨z, z2Impl, rfl⟩
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 (Ideal.mem_comap.1 ha)
    show _ ∣ z (π a)
    rw [← k, map_add, map_mul, map_mul, map_natCast]
    exact dvd_add (dvd_mul_left _ _) ((hb z ((sc z).1 z1Impl) z2Impl).mul_left _)
  have n1 : ¬ (p : V.S) ∣ 1 := fun h => one_ne_zero (isHausdorff V.pad.2.toIsHausdorff fun n => one_pow (M := V.S) n ▸ pow_dvd_pow_of_dvd h n)
  obtain ⟨a, a1, a2⟩ := key 1 n1
  refine ⟨fun x hx => ?_, a, a1, fun z hz h => (a2 z hz fun k => hW.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (ms.2 k) h)).imp
    fun _ => And.left⟩
  obtain ⟨M, m1, prodEqMul⟩ := Ideal.exists_le_maximal (idealValuationSubring p V.S) ((Ideal.ne_top_iff_one _).2 (mt ms.1 n1))
  obtain ⟨Q, -, -, q1Impl, q2Impl⟩ := G _ M hU m1.isPrime (Ideal.mem_span_singleton_self _) ((comapIffValuation_19 π).trans (Ideal.comap_mono prodEqMul))
  exact ms.1 (q2Impl.le (q1Impl (ms.2 hx)))
end PureShimura.PadicEtaleCharts
