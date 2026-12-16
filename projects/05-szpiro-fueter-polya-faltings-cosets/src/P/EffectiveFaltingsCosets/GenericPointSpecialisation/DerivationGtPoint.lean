module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.TrdegBound
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.MvPolynomial2
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.RestrictScalarsSpecialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CharZeroMvPolynomialCondition_12
open MvPolynomial LogForms
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}

theorem specialisesToAlgHom (G : ω.GroupLaw) (hρ : Homogeneous ρ) {E K L : Type} [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E K] [Algebra E L] [IsScalarTower k E L] {P : G.Point K}
    {p : G.Point E} (h : P.Specialises E p) : P.Specialises E (G.map hρ (IsScalarTower.toAlgHom k E L) p) := by
  intro q e hq h0
  have hm := G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k E L) (Point.repInProof p)
  obtain ⟨u, -, hrep⟩ := hm.existsAlgebraMapRange (Point.repInProof (G.map hρ (IsScalarTower.toAlgHom k E L) p))
  rw [hrep, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E L) (p.1.rep l)) q = algebraMap E L (aeval p.1.rep q) :=
    CharZeroMvPolynomialCondition.aevalIdentity_21 (Algebra.ofId E L) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem aevalIdentity_368 {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim (fun m => C (c m)) X) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim (fun m => algebraMap E T (c m)) t) p := by
  have := CharZeroMvPolynomialCondition.aevalIdentity_21 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim (fun m => C (c m)) X) p
  have hfunImpl : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim (fun m => C (c m)) X l)) = Sum.elim (fun m => algebraMap E T (c m)) t := by
    funext s
    cases s <;> simp
  rw [hfunImpl, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem valueNeZero_145 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, hJImpl⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J hJImpl => h J hJImpl)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  rw [AlgHom.comp_apply, Ne, map_eq_zero_iff ψ ψ.toRingHom.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact haJ

theorem aevalNeZero_24 {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {V : ω.Point L}
    {y y' : Fin (r + 1) → L} (hy : V.SrcCompatAevalIffTgtData y) (hy' : V.SrcCompatAevalIffTgtData y') {Q : MvPolynomial (Fin (r + 1)) E} {e : ℕ}
    (hQ : Q.IsHomogeneous e) (h : aeval y Q ≠ 0) : aeval y' Q ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hy.existsAlgebraMapRange hy'
  rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hQ]
  exact mul_ne_zero (pow_ne_zero _ hu) h

theorem aevalMemAdjoin {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K)
    (hE : ∀ c, algebraMap E K c ∈ O) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ O) (p : MvPolynomial (Fin (r + 1)) E) :
    aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

end CharZeroMvPolynomialCondition_12

open MvPolynomial LogForms

theorem derivationGtPoint : CharZeroMvPolynomialCondition_12 := by
  intro k _ _ r ι ρ hρ ω G E K _ _ _ _ _ _ _ o ξ P hξ hP hgen
  classical
  obtain ⟨d, L, _, _, _, _, W, rootsInProof_2, derivationGt, hWcImpl, hWyImpl, distInProof_16, hmax⟩ := CharZeroMvPolynomialCondition_12.ncardEqAlgebraMap G hρ E
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct k E K L
  let Z : G.Point K₂ := G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) W
  obtain ⟨finiteIndexInProof_14, z, hz, hTensorProductIdentity⟩ := LogForms.Point.existsPointSmul hρ Z
  let K₀ := IntermediateField.adjoin E (Set.range z)
  let ζ : Fin (r + 1) → K₀ := fun l => ⟨z l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have hXInProof : ω.AevalCondition finiteIndexInProof_14 ζ := ⟨hz.1, Subtype.ext hz.2.1, fun i => Subtype.val_injective
    ((CharZeroMvPolynomialCondition.aevalIdentity_21 (K₀.val.restrictScalars k) ζ (ρ i)).symm.trans (hz.2.2 i))⟩
  have hIntermediateFieldEqTop_16 : IntermediateField.adjoin E (Set.range ζ) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, finiteIndexInProof_14, ζ, hXInProof, hIntermediateFieldEqTop_16, ?_⟩
  intro q hq
  obtain ⟨subringMonomial, coeffInProof_59, hSubringMonomialAevalIdentity⟩ := aevalIdentity_35 q finiteIndexInProof_14 q.totalDegree le_rfl
  set Q : MvPolynomial (Fin (r + 1)) E := X finiteIndexInProof_14 * subringMonomial with hQEqAdd
  have hQ : Q.IsHomogeneous (1 + q.totalDegree) := (isHomogeneous_X E finiteIndexInProof_14).mul coeffInProof_59
  have hQ1Impl : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y finiteIndexInProof_14 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [hQEqAdd, map_mul, aeval_X, hy, one_mul, hSubringMonomialAevalIdentity R y hy]
  have hAevalGtElim : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y finiteIndexInProof_14 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [hQEqAdd, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y finiteIndexInProof_14 ≠ 0 →
      aeval y Q = y finiteIndexInProof_14 ^ (1 + q.totalDegree) * aeval ((y finiteIndexInProof_14)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← hQ1Impl _ (by simp [hy]), CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  have hQz : aeval z Q ≠ 0 := by
    rw [hQ1Impl z hz.2.1]
    intro h0
    have h1 : K₀.val (aeval ζ q) = 0 := (CharZeroMvPolynomialCondition.aevalIdentity_21 K₀.val ζ q).symm.trans h0
    exact hq (by simpa using h1)
  have hMulIdentity_14 : W.Specialises E W := fun _ _ _ h => h
  have hcoordEach : ∀ (p : G.Point E) (x : Fin (r + 1) → E), P.Specialises E p → p.SrcCompatAevalIffTgtData x →
      ∃ (s : G.Point E) (c : Fin (r + 1) → E) (j : Fin G.n), W.Specialises E s ∧ s.SrcCompatAevalIffTgtData c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0 := by
    intro p x hPp hpx
    let lieInProof_7 := G.map hρ (IsScalarTower.toAlgHom k E L) p
    have S := G.restrictScalarsSpecialises hρ i i' hi (CharZeroMvPolynomialCondition_12.specialisesToAlgHom G hρ (L := L) hPp) hMulIdentity_14
    obtain ⟨b, δ, x', hGamEqBy_3, hx', traceInProof_6, hxc, -⟩ := S.exists_etaleChart hρ
    have hsub : (G.map hρ (IsScalarTower.toAlgHom k E L) p - (lieInProof_7 - W)).SrcCompatAevalIffTgtData derivationGt := by
      rw [sub_sub_cancel]; exact hWyImpl
    have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range x')) :=
      (hmax K₂ Z b δ hGamEqBy_3 traceInProof_6).trans (distInProof_16.trans (CharZeroMvPolynomialCondition_12.trdegBound_5 G hρ hx' p hsub hWcImpl.2.1))
    have S' := S.specialisesInProof_2 hGamEqBy_3 hx' traceInProof_6.2.1 hxc.2.1 ht
    have hAevalNePoint_2 : aeval Z.1.rep Q ≠ 0 := CharZeroMvPolynomialCondition_12.aevalNeZero_24 hTensorProductIdentity (LogForms.Point.repInProof Z) hQ hQz
    have hpW : aeval (lieInProof_7 - W).1.rep Q ≠ 0 := fun h0 => hAevalNePoint_2 (S' Q _ hQ h0)
    have hxL : lieInProof_7.SrcCompatAevalIffTgtData fun l => IsScalarTower.toAlgHom k E L (x l) := G.pointGtHIdentityGt hρ _ hpx
    obtain ⟨j, analyticAtInProof, hjl⟩ := G.complete L lieInProof_7 W _ _ hxL hWyImpl
    have hsdImpl := G.sound L lieInProof_7 W _ _ hxL hWyImpl j analyticAtInProof hjl
    have hT : aeval (fun l => aeval (Sum.elim (fun l => IsScalarTower.toAlgHom k E L (x l)) derivationGt) (G.law j l)) Q ≠ 0 :=
      CharZeroMvPolynomialCondition_12.aevalNeZero_24 (LogForms.Point.repInProof _) hsdImpl hQ hpW
    let T : MvPolynomial (Fin (r + 1)) E :=
      bind₁ (fun l => (aeval (Sum.elim (fun m => C (x m)) X) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q
    have hGetInProof : ∀ {R : Type} [CommRing R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
        (t : Fin (r + 1) → R),
        aeval t T = aeval (fun l => aeval (Sum.elim (fun m => algebraMap E R (x m)) t) (G.law j l)) Q := by
      intro R _ _ _ _ t
      simp only [T, aeval_bind₁, CharZeroMvPolynomialCondition_12.aevalIdentity_368]
    have hT' : aeval derivationGt T ≠ 0 := by rw [hGetInProof]; exact hT
    let A := (aeval derivationGt : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).range
    let submoduleSubfield_4 : Fin (r + 1) → A := fun l => ⟨derivationGt l, X l, aeval_X derivationGt l⟩
    have hAevalIdentity_66 : ∀ p : MvPolynomial (Fin (r + 1)) E, ((aeval submoduleSubfield_4 p : A) : L) = aeval derivationGt p := fun p =>
      (CharZeroMvPolynomialCondition.aevalIdentity_21 A.val submoduleSubfield_4 p).symm
    haveI : Algebra.FiniteType E A := Algebra.FiniteType.of_surjective
      (aeval derivationGt : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
    have sumCondition_5 : aeval submoduleSubfield_4 T ≠ 0 := fun h0 => hT' (by rw [← hAevalIdentity_66, h0]; rfl)
    obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition_12.valueNeZero_145 (E := E) sumCondition_5
    let c : Fin (r + 1) → E := fun l => φ (submoduleSubfield_4 l)
    have hSubmoduleIdentity_7 : φ (aeval submoduleSubfield_4 T) = aeval c T := (CharZeroMvPolynomialCondition.aevalIdentity_21 φ submoduleSubfield_4 T).symm
    have hCBound_4 : ∀ i, aeval c (ρ i) = 0 := fun i => by
      have h1 : aeval submoduleSubfield_4 (ρ i) = 0 := Subtype.val_injective
        ((CharZeroMvPolynomialCondition.aevalIdentity_21 (A.val.restrictScalars k) submoduleSubfield_4 (ρ i)).symm.trans (hWcImpl.2.2 i))
      have h2 := CharZeroMvPolynomialCondition.aevalIdentity_21 (φ.restrictScalars k) submoduleSubfield_4 (ρ i)
      rw [h1, map_zero] at h2
      exact h2
    have hcb : c rootsInProof_2 = 1 := by
      have : submoduleSubfield_4 rootsInProof_2 = 1 := Subtype.ext hWcImpl.2.1
      simp [c, this]
    obtain ⟨s, hs⟩ := LogForms.Point.existsPoint (ω := ω) hρ hCBound_4 ⟨rootsInProof_2, hWcImpl.1, by rw [hcb]; exact one_ne_zero⟩
    have hWs : W.Specialises E s :=
      LogForms.Point.specialisesInProof (A.val) Subtype.val_injective φ submoduleSubfield_4 hWyImpl hs
    refine ⟨s, c, j, hWs, hs, ?_⟩
    have h2 := hGetInProof (R := E) c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [← h2, ← hSubmoduleIdentity_7]
    exact hφ
  obtain ⟨Ls, hBaseChangeIdentity_2, hcov⟩ := CharZeroMvPolynomialCondition_12.spaceNeZero G hρ hP (fun s => W.Specialises E s) Q hQ (by omega) hcoordEach
  refine ⟨Ls.length, fun j => (Ls.get j).1, fun j => ((Ls.get j).2 finiteIndexInProof_14)⁻¹ • (Ls.get j).2, fun j => ?_, ?_⟩
  · obtain ⟨hWs, unitInProof_2, complexInProof_11⟩ := hBaseChangeIdentity_2 _ (List.get_mem Ls j)
    have hy0 : (Ls.get j).2 finiteIndexInProof_14 ≠ 0 := fun h0 => complexInProof_11 (hAevalGtElim _ h0)
    have hx1 : (((Ls.get j).2 finiteIndexInProof_14)⁻¹ • (Ls.get j).2) finiteIndexInProof_14 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy0]
    have hAevalIdentity_5 := unitInProof_2.smul (inv_ne_zero hy0)
    refine ⟨hAevalIdentity_5, ?_, ?_⟩
    · have logHeightInProof_11 : P.Specialises E P := fun _ _ _ h => h
      have S2Impl := G.restrictScalarsSpecialises hρ i i' hi logHeightInProof_11 (CharZeroMvPolynomialCondition_12.specialisesToAlgHom G hρ (L := K) hWs)
      have haff := (LogForms.Point.aevalEqZero_5 hTensorProductIdentity hAevalIdentity_5 hz.2.1 hx1).1 S2Impl
      intro q' hq'
      apply haff
      have := CharZeroMvPolynomialCondition.aevalIdentity_21 K₀.val ζ q'
      rw [hq', map_zero] at this
      exact this
    · rw [hQs _ hy0] at complexInProof_11
      exact right_ne_zero_of_mul complexInProof_11
  · intro O hE hint
    obtain ⟨t, ht, hyO, hMatrixIdentity_24⟩ := hcov O hE hint
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ht
    refine ⟨j, ?_⟩
    obtain ⟨-, -, complexInProof_11⟩ := hBaseChangeIdentity_2 _ ht
    have hy0 : (Ls.get j).2 finiteIndexInProof_14 ≠ 0 := fun h0 => complexInProof_11 (hAevalGtElim _ h0)
    have hAevalEqGet : aeval (Ls.get j).2 Q = (Ls.get j).2 finiteIndexInProof_14 * aeval (Ls.get j).2 subringMonomial := by
      rw [hQEqAdd, map_mul, aeval_X]
    have ha0 : aeval (Ls.get j).2 subringMonomial ≠ 0 := fun h0 => complexInProof_11 (by rw [hAevalEqGet, h0, mul_zero])
    have hinv : ((Ls.get j).2 finiteIndexInProof_14)⁻¹ ∈ O := by
      have : ((Ls.get j).2 finiteIndexInProof_14)⁻¹ = aeval (Ls.get j).2 subringMonomial * (aeval (Ls.get j).2 Q)⁻¹ := by
        rw [hAevalEqGet, mul_inv, mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      rw [this]
      exact mul_mem (CharZeroMvPolynomialCondition_12.aevalMemAdjoin O hE hyO subringMonomial) hMatrixIdentity_24
    refine ⟨fun l => ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using mul_mem hinv (hyO l)
    · have h := hQs _ hy0
      have : (aeval (((Ls.get j).2 finiteIndexInProof_14)⁻¹ • (Ls.get j).2) q)⁻¹ =
          (Ls.get j).2 finiteIndexInProof_14 ^ (1 + q.totalDegree) * (aeval (Ls.get j).2 Q)⁻¹ := by
        rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]
      rw [this]
      exact mul_mem (pow_mem (hyO finiteIndexInProof_14) _) hMatrixIdentity_24

end Corollaries.LogCotangent
