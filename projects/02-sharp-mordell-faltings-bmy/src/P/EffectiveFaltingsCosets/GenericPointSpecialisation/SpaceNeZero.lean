module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubsetAdjoinIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AddSubgroupPointCondition
open MvPolynomial LogForms
variable (S : UltrafilterTendstoTendstoCharZero)

private theorem aevalIff_14 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.Point L}
    {x : Fin (S.r + 1) → L} (h : P.SrcCompatAevalIffTgtData x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h (Point.repInProof P)
  rw [hx, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem ncardEqAlgebraMap (A : Set (S.G.Point S.E)) (o : Fin (S.r + 1)) (ho : S.ω.Λ o = ∅)
    (P : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [P.IsPrime]
    (hA : vanishingIdeal S.E {x : Fin (S.r + 1) → S.E | x o = 1 ∧ ∃ p ∈ A, p.SrcCompatAevalIffTgtData x} ≤ P) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K) (_ : IsScalarTower S.k S.E K)
      (η : S.G.Point K), S.MvPolynomialIsHomogeneousCondition_8 A η ∧
      ∀ (p : S.G.Point S.E) (x : Fin (S.r + 1) → S.E), p.SrcCompatAevalIffTgtData x → x o = 1 →
        P ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) → p ∈ S.supportMatrix η := by
  let B := MvPolynomial (Fin (S.r + 1)) S.E ⧸ P
  let ξ : Fin (S.r + 1) → FractionRing B := fun l => algebraMap B (FractionRing B) (Ideal.Quotient.mk P (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap B (FractionRing B) (Ideal.Quotient.mk P q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E B (FractionRing B)).comp (Ideal.Quotient.mkₐ S.E P) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  have hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ P := fun q => by
    rw [h1, map_eq_zero_iff _ (IsFractionRing.injective B (FractionRing B)), Ideal.Quotient.eq_zero_iff_mem]
  have hvan : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      (∀ p ∈ A, ∀ x : Fin (S.r + 1) → S.E, p.SrcCompatAevalIffTgtData x → x o = 1 → aeval x q = 0) → aeval ξ q = 0 :=
    fun q hq => (hξ q).2 (hA fun x ⟨hxo, p, hp, hx⟩ => hq p hp x hx hxo)
  have applyNonneg_2 : ξ o = 1 := by
    have := hvan (X o - 1) fun p _ x _ hxo => by simp [hxo]
    simpa [sub_eq_zero] using this
  have hAevalIdentity_64 : ∀ i, aeval ξ (S.ρ i) = 0 := fun i => by
    rw [← aeval_map_algebraMap S.E]
    exact hvan _ fun p _ x hx _ => by rw [aeval_map_algebraMap]; exact hx.aevalIffEval S.homogeneous i
  obtain ⟨η, hη⟩ := Point.existsPoint (ω := S.ω) S.homogeneous hAevalIdentity_64 ⟨o, ho, by rw [applyNonneg_2]; exact one_ne_zero⟩
  refine ⟨FractionRing B, inferInstance, inferInstance, inferInstance, inferInstance, η,
    fun q e hq hA' => ?_, fun p x hx hxo hP => ?_⟩
  · rw [aevalIff_14 S hη hq]
    exact hvan q fun p hp x hx _ => (aevalIff_14 S hx hq).1 (hA' p hp)
  · exact (Point.aevalEqZero_5 hη hx applyNonneg_2 hxo).2 fun q hq => RingHom.mem_ker.1 (hP ((hξ q).1 hq))

theorem spaceNeZero (A : Set (S.G.Point S.E)) : ∃ (n : ℕ) (C : Fin n → Set (S.G.Point S.E)),
    (∀ p ∈ A, ∃ j, p ∈ C j) ∧ ∀ j, ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K)
      (_ : IsScalarTower S.k S.E K) (η : S.G.Point K), S.MvPolynomialIsHomogeneousCondition_8 A η ∧ C j = S.supportMatrix η := by
  classical
  let I : Fin (S.r + 1) → Ideal (MvPolynomial (Fin (S.r + 1)) S.E) := fun o =>
    vanishingIdeal S.E {x : Fin (S.r + 1) → S.E | x o = 1 ∧ ∃ p ∈ A, p.SrcCompatAevalIffTgtData x}
  let s : Set (Fin (S.r + 1) × Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) :=
    {t | S.ω.Λ t.1 = ∅ ∧ t.2 ∈ (I t.1).minimalPrimes}
  have hs : s.Finite := by
    refine (Set.finite_iUnion fun o =>
      (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (I o)).image (Prod.mk o)).subset ?_
    rintro ⟨o, P⟩ ⟨-, hP⟩
    exact Set.mem_iUnion.2 ⟨o, P, hP, rfl⟩
  have hgen : ∀ t : s, ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K)
      (_ : IsScalarTower S.k S.E K) (η : S.G.Point K), S.MvPolynomialIsHomogeneousCondition_8 A η ∧
      ∀ (p : S.G.Point S.E) (x : Fin (S.r + 1) → S.E), p.SrcCompatAevalIffTgtData x → x t.1.1 = 1 →
        t.1.2 ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) → p ∈ S.supportMatrix η := fun t =>
    haveI := t.2.2.1.1
    ncardEqAlgebraMap S A t.1.1 t.2.1 t.1.2 t.2.2.1.2
  choose K hK hk hE hT η hclImpl hloc using hgen
  haveI := hs.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨n, fun j => S.supportMatrix (η (e.symm j)), fun p hp => ?_,
    fun j => ⟨K (e.symm j), hK _, hk _, hE _, hT _, η (e.symm j), hclImpl _, rfl⟩⟩
  obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := Point.existsPointSmul S.homogeneous p
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E)).IsPrime := RingHom.ker_isPrime _
  have hle : I o ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) :=
    fun q hq => RingHom.mem_ker.2 (hq x ⟨hxo, p, hp, hx⟩)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨e ⟨(o, P), ho, hP⟩, ?_⟩
  show p ∈ S.supportMatrix (η (e.symm (e ⟨(o, P), ho, hP⟩)))
  rw [Equiv.symm_apply_apply]
  exact hloc _ p x hx hxo hPx

end Corollaries.LogCotangent.AddSubgroupPointCondition
