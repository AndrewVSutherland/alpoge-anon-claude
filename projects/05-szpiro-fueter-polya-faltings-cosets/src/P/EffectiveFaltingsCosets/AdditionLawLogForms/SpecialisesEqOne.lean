module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HaveIIsDomain

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GConditionCondition
open MvPolynomial LogForms

variable (S : UltrafilterTendstoTendstoCharZero) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem existsPoint_2 {K M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {A : Type} [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.AevalCondition o fun l => i (x l)) : ∃ p : S.G.Point M, p.SrcCompatAevalIffTgtData fun l => φ (x l) := by
  refine Point.existsPoint S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [CharZeroMvPolynomialCondition.aevalIdentity_21] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := CharZeroMvPolynomialCondition.aevalIdentity_21 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem pointSubmoduleIdentity_18 {E Ω M : Type} [Field E] [Field Ω] [Algebra E Ω] [Field M] [Algebra E M]
    [IsAlgClosed M] {n : ℕ} (pointSubmodule k : Fin n → Ω) (x : Fin n → M)
    (φ₀ : (aeval pointSubmodule : MvPolynomial (Fin n) E →ₐ[E] Ω).range →ₐ[E] M)
    (hφ₀ : ∀ l, φ₀ ⟨pointSubmodule l, MvPolynomial.X l, aeval_X pointSubmodule l⟩ = x l)
    (R : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (hR : ∀ l, (R l).eval₂ (aeval pointSubmodule).toRingHom (k l) = 0)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ χ : (Algebra.adjoin E (Set.range pointSubmodule ∪ Set.range k) →ₐ[E] M),
      ∀ l, χ ⟨pointSubmodule l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩ = x l := by
  classical
  let A := (aeval pointSubmodule : MvPolynomial (Fin n) E →ₐ[E] Ω).range
  have injectiveAlgebraMap_26 : Function.Injective (algebraMap A Ω) := Subtype.val_injective
  let ι : MvPolynomial (Fin n) ℤ →+* A :=
    (aeval pointSubmodule : MvPolynomial (Fin n) E →ₐ[E] Ω).rangeRestrict.toRingHom.comp (MvPolynomial.map (algebraMap ℤ E))
  have hMvPolynomialEqPointSubmodule : ∀ l, ι (MvPolynomial.X l) = ⟨pointSubmodule l, MvPolynomial.X l, aeval_X pointSubmodule l⟩ := fun l =>
    Subtype.ext (by simp [ι])
  have hAlgebraMapEqAeval_7 : (algebraMap A Ω).comp ι = (aeval pointSubmodule : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((algebraMap A Ω).comp ι).comp MvPolynomial.C)
        ((aeval pointSubmodule : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom.comp MvPolynomial.C)) c
    · show ((ι (MvPolynomial.X l) : A) : Ω) = aeval pointSubmodule (MvPolynomial.X l)
      rw [hMvPolynomialEqPointSubmodule, aeval_X]
  have algebraMapInProof_164 : φ₀.toRingHom.comp ι = (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((φ₀.toRingHom.comp ι).comp MvPolynomial.C)
        ((aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom.comp MvPolynomial.C)) c
    · show φ₀ (ι (MvPolynomial.X l)) = aeval x (MvPolynomial.X l)
      rw [hMvPolynomialEqPointSubmodule, hφ₀, aeval_X]
  have hLeadingCoeffDistinct_3 : ∀ l, φ₀ (ι (R l).leadingCoeff) ≠ 0 := fun l => by
    have := RingHom.congr_fun algebraMapInProof_164 (R l).leadingCoeff
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    exact hlead l
  set f : A := ∏ l, ι (R l).leadingCoeff with hfdefImpl
  have hValueNeZero_30 : φ₀ f ≠ 0 := by
    rw [hfdefImpl, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hLeadingCoeffDistinct_3 l
  have hf : f ≠ 0 := fun h => hValueNeZero_30 (by rw [h, map_zero])
  have hint : ∀ l, IsIntegral A (f • k l) := by
    intro l
    have hNeInProof : ι (R l).leadingCoeff ≠ 0 := fun h => hLeadingCoeffDistinct_3 l (by rw [h, map_zero])
    have hp : Polynomial.aeval (k l) ((R l).map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hAlgebraMapEqAeval_7]
      exact hR l
    have h1 := isIntegral_leadingCoeff_smul _ _ hp
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ι hNeInProof] at h1
    rw [hfdefImpl, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, mul_smul]
    exact h1.smul _
  let T := Algebra.adjoin E (Set.range pointSubmodule ∪ Set.range k)
  have hMulNonneg_2 : A ≤ T := by
    show (aeval pointSubmodule : MvPolynomial (Fin n) E →ₐ[E] Ω).range ≤ T
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_mono Set.subset_union_left
  letI : Algebra A T := (Subalgebra.inclusion hMulNonneg_2).toRingHom.toAlgebra
  haveI : IsScalarTower E A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : T →ₐ[A] Ω := { T.val.toRingHom with commutes' := fun _ => rfl }
  have hχ : ∀ y : T, ∃ m : ℕ, IsIntegral A (f ^ m • χ y) := by
    rintro ⟨y, hy⟩
    show ∃ m : ℕ, IsIntegral A (f ^ m • y)
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨0, by
          rw [pow_zero, one_smul]
          exact isIntegral_algebraMap (x := (⟨pointSubmodule l, MvPolynomial.X l, aeval_X pointSubmodule l⟩ : A))⟩
      · exact ⟨1, by rw [pow_one]; exact hint l⟩
    | algebraMap e =>
      exact ⟨0, by rw [pow_zero, one_smul]; exact isIntegral_algebraMap (x := algebraMap E A e)⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      have e : f ^ (m + j) • (a + b) = f ^ j • (f ^ m • a) + f ^ m • (f ^ j • b) := by
        rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm j m]
      rw [e]
      exact (hm.smul _).add (hj.smul _)
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hm.mul hj
  obtain ⟨ψ, hψ, -⟩ := IsDomainFiniteTypeCondition_2.castSuccEqLast (F := Ω) injectiveAlgebraMap_26 χ f hf hχ φ₀.toRingHom hValueNeZero_30
  have hpEq : ∀ a : A, ψ (algebraMap A T a) = φ₀ a := fun a => RingHom.congr_fun hψ a
  have hcomm : ∀ e : E, ψ (algebraMap E T e) = algebraMap E M e := fun e => by
    have := hpEq (algebraMap E A e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  exact ⟨{ ψ with commutes' := hcomm }, fun l => (hpEq ⟨pointSubmodule l, MvPolynomial.X l, aeval_X pointSubmodule l⟩).trans (hφ₀ l)⟩

theorem specialisesEqOne (δ : S.G.Point L) (normEqCastGt : S.G.Point Ω) (finiteIndexInProof_14 : Fin (S.r + 1))
    (pointSubmodule : Fin (S.r + 1) → Ω) (hx : normEqCastGt.SrcCompatAevalIffTgtData pointSubmodule) (hxo : pointSubmodule finiteIndexInProof_14 = 1) (hΛ : S.ω.Λ finiteIndexInProof_14 = ∅)
    (hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.Point M),
      normEqCastGt.Specialises S.E X)
    (κ : S.G.Point C) (toSubringInProof : Fin (S.r + 1) → C) (hκ : κ.SrcCompatAevalIffTgtData toSubringInProof) (hToSubringEqOne : toSubringInProof finiteIndexInProof_14 = 1)
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ))
    (hR : ∀ l, (R l).eval₂ (aeval pointSubmodule).toRingHom (algebraMap C Ω (toSubringInProof l)) = 0)
    (hδ : δ.Specialises S.E (normEqCastGt - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [IsAlgClosed M]
    (X : S.G.Point M) (x : Fin (S.r + 1) → M) (hX : X.SrcCompatAevalIffTgtData x) (hOneIdentity_24 : x finiteIndexInProof_14 = 1)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ (η : S.G.Point M) (y : Fin (S.r + 1) → M), κ.Specialises S.E η ∧ δ.Specialises S.E (X - η) ∧ η.SrcCompatAevalIffTgtData y ∧
      y finiteIndexInProof_14 = 1 := by
  obtain ⟨φ₀, hφ₀⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) pointSubmodule x
    ((Point.aevalEqZero_5 hx hX hxo hOneIdentity_24).1 (hgen M X))
  obtain ⟨χ, hAlgebraMapIdentity_29⟩ := pointSubmoduleIdentity_18 pointSubmodule (fun l => algebraMap C Ω (toSubringInProof l)) x φ₀ hφ₀ R hR hlead
  let T := Algebra.adjoin S.E (Set.range pointSubmodule ∪ Set.range fun l => algebraMap C Ω (toSubringInProof l))
  let sqrtInProof_3 : Fin (S.r + 1) → T := fun l => ⟨pointSubmodule l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let traceEqMul_2 : Fin (S.r + 1) → T := fun l => ⟨algebraMap C Ω (toSubringInProof l), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
  have hMvPolynomialIdentity_52 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ).SrcCompatAevalIffTgtData fun l => T.val (traceEqMul_2 l) :=
    S.G.pointGtHIdentityGt S.homogeneous _ hκ
  have hAevalConditionIdentity_5 : S.ω.AevalCondition finiteIndexInProof_14 fun l => T.val (traceEqMul_2 l) :=
    ⟨hΛ, by simp [traceEqMul_2, hToSubringEqOne], fun i => hMvPolynomialIdentity_52.aevalIffEval S.homogeneous i⟩
  obtain ⟨η, hη⟩ := existsPoint_2 S T.val Subtype.val_injective χ hAevalConditionIdentity_5
  have hyo : χ (traceEqMul_2 finiteIndexInProof_14) = 1 := by
    have : traceEqMul_2 finiteIndexInProof_14 = 1 := Subtype.ext (by simp [traceEqMul_2, hToSubringEqOne])
    rw [this, map_one]
  have hκη : κ.Specialises S.E η := by
    refine (Point.aevalEqZero_5 hκ hη hToSubringEqOne hyo).2 fun q hq => ?_
    have h1 := CharZeroMvPolynomialCondition.aevalIdentity_21 (IsScalarTower.toAlgHom S.E C Ω) toSubringInProof q
    rw [hq, map_zero] at h1
    have h2 := CharZeroMvPolynomialCondition.aevalIdentity_21 T.val traceEqMul_2 q
    have h3 : aeval traceEqMul_2 q = 0 := Subtype.val_injective (h2.symm.trans h1)
    rw [CharZeroMvPolynomialCondition.aevalIdentity_21, h3, map_zero]
  obtain ⟨J, hJImpl, -⟩ := S.realEqCell T.val Subtype.val_injective χ
  have h1 : (normEqCastGt, X) ∈ J := (hJImpl _ _).2 ⟨sqrtInProof_3, hx, by convert hX using 1; exact funext hAlgebraMapIdentity_29⟩
  have h2 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ, η) ∈ J := (hJImpl _ _).2 ⟨traceEqMul_2, hMvPolynomialIdentity_52, hη⟩
  have h3 := J.sub_mem h1 h2
  rw [Prod.mk_sub_mk] at h3
  obtain ⟨z, hz1Impl, hz2⟩ := (hJImpl _ _).1 h3
  exact ⟨η, _, hκη, hδ.trans (Point.specialisesInProof T.val Subtype.val_injective χ z hz1Impl hz2), hη, hyo⟩

end Corollaries.LogCotangent.GConditionCondition
